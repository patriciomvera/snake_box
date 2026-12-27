import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266648) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 123158724870216) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 7010429355525432049672) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 6494001601647080685604) (lf 17114718383) (lf 17114718383))) (node (node (lf 900799099506311300) (lf 15301927012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1026926274868363328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770998051014) (lf 101164197216264) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 137454792966332) (lf 891809488611885104) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 5570256915) (lf 17046683672) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 1130484879725854732) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 6493992581253686394892) (lf 6241869853) (lf 6241869853)) (lf 3408169)) (node (node (lf 1279072873654419468) (lf 1008906378532012072) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9371806279240076607646) (lf 138001058709546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 129757741613220) (lf 999880488116797460) (lf 129757741613220) (lf 129757741613220)) (lf 3490139))) (node (node (node (lf 1597573) (lf 85771235967004) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 7969669054559328321544) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 792723701350400036) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 9371954905720602493000) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 7453376393276635529224) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 999907981276201030) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 1008922871206674456) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 1130488178931875862) (lf 1531963) (lf 1531963)) (node (lf 6510338079) (lf 7453340366678639755276) (lf 6510338079) (lf 6510338079)) (lf 3359031)) (node (node (lf 6375596059) (lf 1035951066443415592) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 138000521297968) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7453232285785140805654) (lf 135805726941351) (lf 135805726941351)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 864791190053584950) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99740291233317385788735498) (lf 7305649318299359805448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 7305703377987562766374) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 1144037459111002208) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7986536471) (lf 5682263784414951669772) (lf 7986536471) (lf 7986536471)) (node (lf 3195149) (lf 7969885260326791331908) (lf 3195149) (lf 3195149))) (node (node (lf 100066162565254) (lf 123155772080156) (lf 100066162565254) (lf 100066162565254)) (node (lf 12685107373) (lf 1130496975293464602) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 6272631656766815633428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 15101075615) (lf 8265042159511796252716) (lf 15101075615) (lf 15101075615)) (node (lf 5704851525) (lf 1130525565414785092) (lf 5704851525) (lf 5704851525)) (node (lf 61030211084363) (lf 1071957876451164182) (lf 61030211084363) (lf 61030211084363)) (lf 3482023))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (node (lf 59926672416811) (lf 1144014369366818870) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465227) (lf 6494019600652427411464) (lf 5436465227) (lf 5436465227)) (node (lf 1769656) (lf 891803991053746214) (lf 1769656) (lf 1769656))) (node (node (lf 3288473613) (lf 10469212184) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1130494775062216712) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 6124994649384040972300) (lf 14564368585) (lf 14564368585)) (node (lf 3522841) (lf 8191327255104513048646) (lf 3522841) (lf 3522841))) (node (node (lf 85231410240267290920763402) (lf 1144000075715657756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 1130514568150859812) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 6644097059) (lf 116560715481146) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 5534653800828964536328) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 972859989864153110) (lf 7315693613) (lf 7315693613)) (lf 3539325)))) (node (node (node (node (lf 286727) (lf 9328869400) (lf 286727) (lf 286727)) (node (lf 125355399856260) (lf 139651399532616) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745223) (lf 7969660047360073564168) (lf 57730333745223) (lf 57730333745223)) (node (lf 1949932) (lf 747687703466000420) (lf 1949932) (lf 1949932))) (node (node (lf 1138699) (lf 15435874315) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 8486529200181396406336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 696403) (lf 7305766411889671651336) (lf 696403) (lf 696403)) (node (lf 69826975096895) (lf 891817192172601406) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161191059) (lf 1144014369366392856) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1130496974353940492) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 738667311682322444) (lf 761941) (lf 761941)) (lf 3195179)) (node (node (lf 121506572230805) (lf 900822184887795752) (lf 121506572230805) (lf 121506572230805)) (node (lf 21475369022) (lf 1130514568553513002) (lf 21475369022) (lf 21475369022)) (node (lf 57731273252903) (lf 7969687076654419230742) (lf 57731273252903) (lf 57731273252903)) (lf 3375457))) (node (node (node (lf 1597575) (lf 1138728) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 828747002958528520) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 101166076461092) (lf 2023651) (lf 2023651))) (node (node (lf 774704907479523466) (lf 102263910252602) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 116555346821204) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573217428) (lf 891787499989942280) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3252619) (lf 118759604551760) (lf 3252619) (lf 3252619))) (node (node (lf 116558702747794) (lf 1144037459110920216) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104751532957909034) (lf 1130500273559961622) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604047) (lf 7969903243938975268876) (lf 8523604047) (lf 8523604047)) (lf 3359035)) (node (node (lf 1302683) (lf 102266124582956) (lf 1302683) (lf 1302683)) (node (lf 5570650179) (lf 16845832272) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720846502) (lf 747680008495218710) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7822320307239519846454) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436432453) (lf 738665112659066888) (lf 5436432453) (lf 5436432453)) (node (lf 7986798647) (lf 855785095410728998) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 9329000538) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 138000521404464) (lf 11879702701) (lf 11879702701)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 909834883848290372) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 139648446742556) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 1130511268944838682) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 7969732111551181389844) (lf 123710025212121) (lf 123710025212121)) (lf 3211591)) (node (node (lf 15101075601) (lf 1026915280154820652) (lf 15101075601) (lf 15101075601)) (node (lf 125907571876035) (lf 1130534361642156102) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076801067) (lf 855766399552307222) (lf 61030076801067) (lf 61030076801067)) (lf 3473779))) (node (node (node (lf 1368199) (lf 12885426187) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 900822186095870010) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 8191120055436793167880) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 999890383050244134) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 327704) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 855758703843328008) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 7231799293808627335180) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 999910174259544138) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 12482723880) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117023) (lf 1130534359360454692) (lf 140200686117023) (lf 140200686117023)) (node (lf 59930430971941) (lf 999900282278887444) (lf 59930430971941) (lf 59930430971941)) (lf 3424597)) (node (node (lf 11476967587) (lf 12483117114) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 6493884492663606050824) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 828753601236353050) (lf 15906676909) (lf 15906676909)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 126453166161944) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 6051207670890045292552) (lf 57729796874309) (lf 57729796874309)) (node (lf 1933488) (lf 7010528450110397169700) (lf 1933488) (lf 1933488))) (node (node (lf 614411) (lf 1138794) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 954873078205808712) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 855758702970912776) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 104465953521726) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 102261695397912) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 137998105182220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 7305676342096147333132) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 12684861589) (lf 1026926274868150312) (lf 12684861589) (lf 12684861589)) (node (lf 106115691389105) (lf 138000118644778) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 6493992586751244533782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 139653412798566) (lf 26940786663433) (lf 26940786663433)) (node (lf 118760746303684) (lf 693629114774667272) (lf 118760746303684) (lf 118760746303684)) (node (lf 2056371) (lf 8191246171619522560036) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 102263910383674) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 1035951066443415642) (lf 16040452267) (lf 16040452267)) (node (lf 6376071239) (lf 909801898499457032) (lf 6376071239) (lf 6376071239)) (node (lf 3350935) (lf 122058139566174) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 10469310492) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276715) (lf 1130514567211335702) (lf 105015911276715) (lf 105015911276715)) (node (lf 139653010940110) (lf 5682272796012252938260) (lf 139653010940110) (lf 139653010940110)) (lf 3211583)) (node (node (lf 10671579287) (lf 11543461932) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1130511271360757822) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 8191120063133374562326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851))) (node (node (node (lf 11074117765) (lf 94567328858156) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 954863183674900534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241738765) (lf 7010510420318724866056) (lf 6241738765) (lf 6241738765)) (node (lf 2023607) (lf 101166210482214) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 16845283408) (lf 12953460881) (lf 12953460881)) (node (lf 6510288921) (lf 7305577262904345001996) (lf 6510288921) (lf 6510288921)) (node (lf 3293455) (lf 972885278631592004) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853262856) (lf 7822320292945868685340) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823350956087) (lf 1130525562596212762) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095064) (lf 828753600833699860) (lf 123709958095064) (lf 123709958095064)) (lf 3457353)) (node (node (lf 1008911880251736208) (lf 12214550582) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907571875973) (lf 138002266128458) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609002) (lf 891795194960723990) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 13422911560) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577771) (lf 1026922976333479994) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 792708306576998408) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 7969786166841337839658) (lf 893021) (lf 893021))) (node (node (lf 1187977) (lf 12885426200) (lf 1187977) (lf 1187977)) (node (lf 65425170161687) (lf 1130514566271811592) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357961290) (lf 8191029985643268849676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 1071978764487606352) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759242) (lf 737320) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 140200551866543) (lf 1130507971215212582) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 7453367392674450538516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359063)) (node (node (lf 12013854883) (lf 12885639232) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 7453115184498247565320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 101165405175834) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9059893259)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 15301640282) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259970569) (lf 7010438362724686807048) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 7305703376888051138596) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 837769595577647158) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 109958277054536) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 882780299124572168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1148555360443678910) (lf 107764488208452) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46730922074131) (lf 954873077803057176) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 1130488178797658132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338139) (lf 7453277316283856453644) (lf 6510338139) (lf 6510338139)) (lf 3211569)) (node (node (lf 8117414155484147122316) (lf 1144030862041055272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 1130512369932877872) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526599) (lf 6494001593950499291158) (lf 131407143526599) (lf 131407143526599)) (lf 3424613))) (node (node (node (lf 1089541) (lf 9328869416) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 837769592289312822) (lf 57727649128485) (lf 57727649128485)) (node (lf 118760746287240) (lf 6272631650169745866760) (lf 118760746287240) (lf 118760746287240)) (node (lf 1126035161941164210) (lf 972867686445547556) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647199) (lf 1008916276754251848) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1144040757645852762) (lf 1450033) (lf 1450033)) (node (lf 6376022039) (lf 8191327221019652587528) (lf 6376022039) (lf 6376022039)) (node (lf 3211529) (lf 891817186803892286) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488019) (lf 100066027552796) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150619963546) (lf 137998776467478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943691934) (lf 7010438369321756573716) (lf 139652943691934) (lf 139652943691934)) (lf 3350935)) (node (node (lf 14966579351) (lf 11543593004) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1130525565012131902) (lf 15235342531) (lf 15235342531)) (node (lf 57731139051561) (lf 882806692101259286) (lf 57731139051561) (lf 57731139051561)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 1144008872681259052) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 1144014369366687798) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285802479684) (lf 7969741112153366380552) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16577667257) (lf 1071957877524906022) (lf 16577667257) (lf 16577667257))) (node (node (lf 1695919) (lf 1144039659006836836) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 1130484879457419272) (lf 12550856883) (lf 12550856883)) (node (lf 48933972287513) (lf 8191020978444014092300) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 8781560015069509140550) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 900805694495195164) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1130496975964553252) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181492323) (lf 6494019607249497178132) (lf 7181492323) (lf 7181492323)) (lf 3440973)) (node (node (lf 2617548835) (lf 12214681654) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 138004682096720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742821) (lf 972859988790345750) (lf 7315742821) (lf 7315742821)) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 737291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511141) (lf 9371972912422530613306) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 855785093397463048) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 101166881570864) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 15033171992) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 137997836943368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 7010456379322219577356) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 51129237069837) (lf 868392) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371810785588751548590) (lf 1130525563401519142) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 129757741859012) (lf 891794097059708948) (lf 129757741859012) (lf 129757741859012)) (lf 3359067)) (node (node (lf 1351717) (lf 12885770304) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 6051198663690790535176) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 882790196339834906) (lf 17114718439) (lf 17114718439)) (lf 9328459800))))) (node (node (node (node (node (lf 155653) (lf 102263909990424) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 125357748158536) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 7231790284410349322248) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773452495) (lf 828753601907441700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 900799099506311300) (lf 15301640203) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 1035933474257322048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223433) (lf 999900281473581064) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 891809490222497840) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 837769590141796376) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1130485979237498892) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 828752500785184780) (lf 6510321749) (lf 6510321749)) (lf 3424553)) (node (node (lf 10537361557) (lf 1035927976698888232) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 1130507971483648042) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6125012669280108625942) (lf 1892455) (lf 1892455)) (lf 3539291))) (node (node (node (lf 1138823) (lf 94567328481320) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485877828) (lf 8191029983444245594120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 679987) (lf 855785095276511268) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 1035927979182309430) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 9371981927318366765128) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 891787498379329544) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 108864000032838) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 116555346771992) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 1130493676490096662) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701855) (lf 7453367388276404027404) (lf 69825498701855) (lf 69825498701855)) (lf 3408183)) (node (node (lf 4228112407) (lf 1144037459110920232) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1130534360165761072) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 747680006884605974) (lf 131407143297191) (lf 131407143297191)) (lf 3408231))) (node (node (node (lf 1409392645) (lf 139647037456424) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8265006136212335362102) (lf 1400875) (lf 1400875)) (node (lf 13826089098) (lf 738665111048454152) (lf 13826089098) (lf 13826089098)) (node (lf 1040503) (lf 792724799251415078) (lf 1040503) (lf 1040503))) (node (node (lf 1302673) (lf 123154631229530) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 137997837049864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856315781190) (lf 6051198665889813790732) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3244301) (lf 8191246189211708604484) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 125354795368476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 1130500273828397082) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457348696) (lf 6493992585651732906004) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522881)) (node (node (lf 12953297041) (lf 8486403088396713525292) (lf 12953297041) (lf 12953297041)) (node (lf 6778593349) (lf 1130514570432561222) (lf 6778593349) (lf 6778593349)) (node (lf 61030211084331) (lf 7305766419586253045782) (lf 61030211084331) (lf 61030211084331)) (lf 3359091))) (node (node (node (lf 581639) (lf 12482723851) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 7379562422871689527354) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 7010528434717234380808) (lf 5436465223) (lf 5436465223)) (node (lf 2056315) (lf 8191246172719034187814) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 900805692213133336) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 1130496974085505032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 6272568601973985820684) (lf 15101272265) (lf 15101272265)) (node (lf 3162395) (lf 972886378143219782) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 11543085096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117051) (lf 137999715794980) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007331) (lf 882806691967041556) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 3422904355) (lf 12482986042) (lf 3422904355) (lf 3422904355)) (node (lf 6912811079) (lf 6051162634893771505672) (lf 6912811079) (lf 6912811079)) (node (lf 892973) (lf 999881587628425238) (lf 892973) (lf 892973)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 123154362794008) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 14227816532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 8191020976244990836744) (lf 48933166964745) (lf 48933166964745)) (node (lf 15973843120) (lf 7969741127546529169444) (lf 15973843120) (lf 15973843120))) (node (node (lf 106507) (lf 15436177510) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1026926275271098432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 7453340364479616499720) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 909831590682116158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 864793387331960856) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1130507969470382092) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820701) (lf 828753600296828940) (lf 6241820701) (lf 6241820701)) (lf 3244331)) (node (node (lf 103914386186381) (lf 102260621656104) (lf 103914386186381) (lf 103914386186381)) (node (lf 21475369008) (lf 138000118448170) (lf 21475369008) (lf 21475369008)) (node (lf 56631493189671) (lf 8191048005539336503318) (lf 56631493189671) (lf 56631493189671)) (lf 3408225))) (node (node (node (lf 1204363) (lf 100064618266664) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 15301689444) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 7010456377123196321800) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 7969849213937586257956) (lf 2023635) (lf 2023635))) (node (node (lf 774704907278172292) (lf 1026922978950807610) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 1026937270387376212) (lf 16040468655) (lf 16040468655)) (node (lf 972894631594852500) (lf 8781541966586139164680) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260675) (lf 122058139484240) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 1144039658134208536) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909018) (lf 138001058545686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 8191264172823892541452) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391803)) (node (node (lf 1302679) (lf 105564659515436) (lf 1302679) (lf 1302679)) (node (lf 6644392003) (lf 138003608961118) (lf 6644392003) (lf 6644392003)) (node (lf 1071983720075411622) (lf 6494019608349008805910) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 11543863340) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8265042165009354391606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436432397) (lf 6272640657369000624136) (lf 5436432397) (lf 5436432397)) (node (lf 974903) (lf 882806693175001126) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 139647037456474) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 138001460928574) (lf 12953460911) (lf 12953460911)) (node (lf 5973385289) (lf 828743704692031500) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 972885277557784644) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 7084369465202851627036) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 8191093040436098662420) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 105563720745104) (lf 105565330604086) (lf 105563720745104) (lf 105563720745104)) (node (lf 125908377182403) (lf 138002265931850) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7453367393773962166294) (lf 61030076604459) (lf 61030076604459)) (lf 3506547))) (node (node (node (lf 1630343) (lf 12886040640) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8265042167208377647162) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 828759097586614280) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 91266445082662) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 11543085080) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 1130507969201946632) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 7453160222693544607756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 111057654382666) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 12885426216) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 1130496976098770982) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 101165002719252) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 7010393326728413020168) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 139647305891864) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 14227947604) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 6124994647185017716744) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 7969759141945038684196) (lf 1007735) (lf 1007735))) (node (node (lf 1155211) (lf 17046757502) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 8265096218100487585864) (lf 3288719399) (lf 3288719399)) (node (lf 116562394103954) (lf 8781505937789120135176) (lf 116562394103954) (lf 116562394103954)) (node (lf 140204310388959) (lf 1071961177267748926) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 1144016568389681176) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1130525561656688652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 7453250294686092181516) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 14832345237) (lf 954873077803057192) (lf 14832345237) (lf 14832345237)) (node (lf 12953575609) (lf 1130534359763107882) (lf 12953575609) (lf 12953575609)) (node (lf 108203214782563847118798886) (lf 7453223278585886048278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539297))) (node (node (node (lf 1597587) (lf 105562444922920) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 17046683754) (lf 57727649128487) (lf 57727649128487)) (node (lf 972888033719779464) (lf 8191047997842755108872) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 8191264186018032074788) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 1144016569262653498) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 1144037459110920282) (lf 12819226791) (lf 12819226791)) (node (lf 6376071191) (lf 972852292208951304) (lf 6376071191) (lf 6376071191)) (node (lf 3449251) (lf 1071978769453793374) (lf 3449251) (lf 3449251))) (node (node (lf 2080579607) (lf 837755296490520604) (lf 2080579607) (lf 2080579607)) (node (lf 105015911211163) (lf 137998776270870) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269275294) (lf 6051207677487115059220) (lf 123160269275294) (lf 123160269275294)) (lf 3244351)) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1130512370872401982) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 7969786155846221561878) (lf 57731273498697) (lf 57731273498697)) (lf 3441003))) (node (node (node (lf 13221601413) (lf 1026915282369413164) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 9371900852629469298742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7315480589) (lf 7305658325498614562824) (lf 7315480589) (lf 7315480589)) (node (lf 17114783975) (lf 972878685722574886) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 1144037459715145824) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 138003608412254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973286937) (lf 7453151215494289850380) (lf 5973286937) (lf 5973286937)) (node (lf 3326223) (lf 999906876395864132) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 900805693421453340) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823350956063) (lf 137999044902938) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 7969741118750436147220) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 123158188507280) (lf 123157516910646) (lf 123158188507280) (lf 123158188507280)) (node (lf 125908377182341) (lf 1130534361910591562) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 891795196571336726) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460059301) (lf 1035930175722438714) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7969786148149640167432) (lf 7449862223) (lf 7449862223)) (node (lf 1711434936395595868) (lf 855785095679164458) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456905) (lf 13422362648) (lf 11879456905) (lf 11879456905)) (node (lf 65424633159703) (lf 137997836746760) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 6051225687487578062860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178789) (lf 999917871512141912) (lf 3178789) (lf 3178789))) (node (node (lf 837756402512576650) (lf 15033172008) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551833775) (lf 1130512369261789222) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304034852) (lf 882786896194338836) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408215)) (node (node (lf 15235080355) (lf 123158187999296) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 630578719991365640) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503584176538449985582) (lf 999900282681540634) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1105931)))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 15435874394) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 7305586267904576503816) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007699) (lf 7453277329477995986980) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 900819990092513334) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1144024264971337800) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 7969876220142187741192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1148555360443547838) (lf 999906881764573252) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190542357) (lf 109957203165208) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 1130493676355878932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 7969786150348663422988) (lf 69825498701915) (lf 69825498701915)) (lf 3244337)) (node (node (lf 1302559) (lf 7114276904) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 1130514568956166192) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526567) (lf 828753600967917590) (lf 131407143526567) (lf 131407143526567)) (lf 3457381))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 837769593363054646) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 999889284209819684) (lf 958565) (lf 958565))) (node (node (lf 647215) (lf 1035937874518523976) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 139646433312858) (lf 35737416605737) (lf 35737416605737)) (node (lf 5570617367) (lf 972852293282758664) (lf 5570617367) (lf 5570617367)) (node (lf 3227913) (lf 972881980096708670) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 105563585773596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224218816401005428890) (lf 1130534358420930582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 7453160227091591118868) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 14966841503) (lf 139649520484396) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 138001460822078) (lf 14161633475) (lf 14161633475)) (node (lf 1621353597059760200) (lf 101165136740374) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3285391))) (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9371954895824997842998) (lf 1417261) (lf 1417261)) (node (lf 12249124504285399777292) (lf 8191102041038283653128) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2015448) (lf 7969849215037097885734) (lf 2015448) (lf 2015448))) (node (node (lf 7600842271574581133446) (lf 126453166194790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1130485978969063432) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 666609717644263436) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 972886377069412422) (lf 3277079) (lf 3277079))) (node (node (lf 50029859659795) (lf 9371846795140289593372) (lf 50029859659795) (lf 50029859659795)) (node (lf 96111964126363120197550110) (lf 1130500274499485732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 7969759133148945661972) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 138003608305758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893035) (lf 999881586957221910) (lf 893035) (lf 893035)) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 1138778) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1035930175990972474) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 882806691161735176) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 101166881767472) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 15301640216) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1130534357481406472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 7453178237092054122508) (lf 6510321755) (lf 6510321755)) (lf 3309863)) (node (node (lf 1279072873654468628) (lf 17046683688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9371810785588751548574) (lf 137999850209318) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 129757741858980) (lf 909808493958610964) (lf 129757741858980) (lf 129757741858980)) (lf 3391835)) (node (node (lf 55528357437477) (lf 139650862661696) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 6124985639985762959368) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 7969903251635556663322) (lf 16040911055) (lf 16040911055)) (lf 94567328481304))))) (node (node (node (node (node (lf 286725) (lf 109960223064088) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 126457259802696) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 7305577260705321746440) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144045712428351662) (lf 7010510435711887654948) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 109960827576454) (lf 15301959780) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 105560230543424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 101164197412872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826975227999) (lf 8191327243009885143088) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10403094675) (lf 864791188308672536) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 1130488178260787212) (lf 105015777091735) (lf 105015777091735)) (node (lf 794717) (lf 7453223273088327909388) (lf 794717) (lf 794717)) (lf 3522857)) (node (node (lf 10537361549) (lf 1144014369366392872) (lf 10537361549) (lf 10537361549)) (node (lf 175926223028272) (lf 1130511270018580522) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 7010456384819777716246) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 1204359) (lf 1105960) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 15033253984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 675614717875765256) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 111830139851395718072385586) (lf 882806693040783396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 702640716170477700) (lf 100064887128118) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 1144024264971468872) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 7969885227341442498568) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 7114276888) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 1130494776001740822) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 7453376395475658784780) (lf 6376087631) (lf 6376087631)) (lf 3424567)) (node (node (lf 6375596055) (lf 1144040757645852712) (lf 6375596055) (lf 6375596055)) (node (lf 6644342851) (lf 138001461477438) (lf 6644342851) (lf 6644342851)) (node (lf 135805189808295) (lf 7969741119849947774998) (lf 135805189808295) (lf 135805189808295)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 139647305891880) (lf 2483134469) (lf 2483134469)) (node (lf 58826892337187) (lf 864791191127326774) (lf 58826892337187) (lf 58826892337187)) (node (lf 13624688778) (lf 7969732104954111623176) (lf 13624688778) (lf 13624688778)) (node (lf 8523800631) (lf 7969786164642314584102) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 126452897726554) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 137998105485324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856315781142) (lf 6124985642184786214924) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3293453) (lf 891820485338775620) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 126454307012636) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 138001058578458) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 7231862348601457147924) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 15100780689) (lf 9371900847131911159852) (lf 15100780689) (lf 15100780689)) (node (lf 55531042054213) (lf 138001997496390) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930564976683) (lf 7969849206241004863510) (lf 59930564976683) (lf 59930564976683)) (lf 3391859))) (node (node (node (lf 1122439) (lf 12483387450) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 864793389076840506) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 7305676339897124077576) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 891803992664358950) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 954848888546885656) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1130500272620437512) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 6493929530858903093260) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195163) (lf 999907975907491910) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 1026915279751708712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117047) (lf 1130525563267301412) (lf 140200686117047) (lf 140200686117047)) (node (lf 1035953273856082082) (lf 891813891221798932) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375445)) (node (node (lf 6644129827) (lf 123157785346106) (lf 6644129827) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 6124949611188743929864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 6272631660065350516762) (lf 1941733) (lf 1941733)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 125353386082328) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 123159530176596) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 666607518621007880) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973843120) (lf 747687705076613156) (lf 15973843120) (lf 15973843120))) (node (node (lf 221195) (lf 1106026) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 9371972915721065496640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745555) (lf 7969849198544423469064) (lf 745555) (lf 745555)) (node (lf 14093884496544902529118) (lf 104465953325118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013723795) (lf 102260621656088) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1130512367516958732) (lf 105015642742935) (lf 105015642742935)) (node (lf 761885) (lf 7453232280287582666764) (lf 761885) (lf 761885)) (lf 3309867)) (node (node (lf 121506572230797) (lf 102261695397928) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 1130522265135022122) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 6125057705276382412822) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 1335435) (lf 100059182333963) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 7231817306008113594376) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023603) (lf 855774096133701668) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 1035930177937129530) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1144030862041235540) (lf 11745452199) (lf 11745452199)) (node (lf 990909030104334484) (lf 909801896888844296) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293443) (lf 12348883024) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747780) (lf 1144040757645852696) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957843482) (lf 1130507970141470742) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862863) (lf 909804097522712588) (lf 140202833862863) (lf 140202833862863)) (lf 3440955)) (node (node (lf 1564831) (lf 109962706092076) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 16845832296) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 828755799991205910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 837764098019508268) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 9371846809433940754486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315480645) (lf 6494001586253917896712) (lf 7315480645) (lf 7315480645)) (node (lf 2089207) (lf 891813892429758502) (lf 2089207) (lf 2089207))) (node (node (lf 1695883) (lf 139646433181707) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 138001997799494) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 7010429357724455305228) (lf 5973385241) (lf 5973385241)) (node (lf 3244303) (lf 999906875724660804) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262868) (lf 7379517370382741323804) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 35738356244535) (lf 1130514567479771162) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321433) (lf 738671709728833556) (lf 15101321433) (lf 15101321433)) (lf 3293511)) (node (node (lf 123155906789520) (lf 109963377180726) (lf 123155906789520) (lf 123155906789520)) (node (lf 125908377215173) (lf 999910175803162698) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830516477995) (lf 882787995705966614) (lf 58830516477995) (lf 58830516477995)) (lf 3252619))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 8486403096093294919738) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 7010555456314998652936) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 8191327237512327004198) (lf 2089211) (lf 2089211))) (node (node (lf 1187981) (lf 12214255640) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1130511267736879112) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 675616915288408076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 118754235842640) (lf 3375389) (lf 3375389))) (node (node (lf 6862900449933387776138) (lf 13422362664) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 1130500274633703462) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280644) (lf 7969849205141493235732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 7231754255613330292744) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438324327) (lf 7969786158045244817434) (lf 69826438324327) (lf 69826438324327)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 85771235426332) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 139652204838996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 6272568599774962565128) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 17046683659) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 9371900862525073948744) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 891820490707484740) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 105560230330392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 137998105378828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135106716) (lf 7969759128750899150860) (lf 123160135106716) (lf 123160135106716)) (lf 3522861)) (node (node (lf 12684861581) (lf 1026930672914726952) (lf 12684861581) (lf 12684861581)) (node (lf 12953575601) (lf 138001058758704) (lf 12953575601) (lf 12953575601)) (node (lf 108203214755541699262988326) (lf 7969732112650693017622) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375461))) (node (node (node (lf 1597603) (lf 109960223064104) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 7084387493895012302902) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514207752328) (lf 693629116385280008) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 90166933454884) (lf 1859763) (lf 1859763))) (node (node (lf 385031) (lf 1026926277485690944) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 1144039658134208602) (lf 16040452263) (lf 16040452263)) (node (lf 5973270551) (lf 999873890375827464) (lf 5973270551) (lf 5973270551)) (node (lf 3383707) (lf 7969876249829001691198) (lf 3383707) (lf 3383707))) (node (node (lf 3691192343) (lf 900805692213231644) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1130522263792844822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139653010940062) (lf 6124994653782087483412) (lf 139653010940062) (lf 139653010940062)) (lf 3277119)) (node (node (lf 14966579355) (lf 125355869110316) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1130514569895690302) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 792716004769005590) (lf 57731273498665) (lf 57731273498665)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 1035922481624170540) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654346) (lf 1008906378532306998) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7315529797) (lf 7453232278088559411208) (lf 7315529797) (lf 7315529797)) (node (lf 17114783927) (lf 999900283486847014) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 1144037459110920203) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 138004682154094) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 666609716033650700) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 909835981749305414) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 8265042150715703230492) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1130534358689366042) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 8191102047635353419796) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 123158188490896) (lf 125356540198966) (lf 123158188490896) (lf 123158188490896)) (node (lf 1026937276696404162) (lf 138003608223824) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288176132714901618730) (lf 909809593470238742) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 14227767307) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 102261695660090) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 8191147077034557440008) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 891806191687614506) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 14227767320) (lf 1450129) (lf 1450129)) (node (lf 11437260579116744491030) (lf 1130522262853320712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357895706) (lf 6272586616372495335436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162407)) (node (node (lf 1286173) (lf 15301640232) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 1130514568285077542) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 882786897804951572) (lf 125909316706469) (lf 125909316706469)) (lf 3424599)) (node (node (lf 12013887651) (lf 125357211287616) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 7969624018563054534664) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503584176538181550126) (lf 8191210137324945391642) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85771235328024)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 868442) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 7453160220494521352200) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007667) (lf 7969786163542802956324) (lf 1007667) (lf 1007667))) (node (node (lf 3020136461) (lf 100064886997046) (lf 3020136461) (lf 3020136461)) (node (lf 7449468971) (lf 8486511190180933402696) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 8191237149027105013768) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555359906676926) (lf 107764488405060) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 46730922074117) (lf 1008916274136809496) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526455) (lf 1130512368053829652) (lf 12953526455) (lf 12953526455)) (node (lf 6510338127) (lf 882806691430170636) (lf 6510338127) (lf 6510338127)) (lf 3309873)) (node (node (lf 2080595991) (lf 139646433181736) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 138000521101360) (lf 12953526449) (lf 12953526449)) (node (lf 127008828350631) (lf 7010510428015306260502) (lf 127008828350631) (lf 127008828350631)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 125353654517800) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 9371783759039157452854) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181393995) (lf 828752500516749320) (lf 7181393995) (lf 7181393995)) (node (lf 958549) (lf 828755801064947750) (lf 958549) (lf 958549))) (node (node (lf 81605370723245044590002182) (lf 116557292978260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 9371972933313251541088) (lf 26941055115281) (lf 26941055115281)) (node (lf 6375923735) (lf 999873891047030792) (lf 6375923735) (lf 6375923735)) (node (lf 3293449) (lf 999903577860980798) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 109961632350236) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224227823600260169882) (lf 1130493676758532122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 7969669061156398088212) (lf 53332690018385) (lf 53332690018385)) (lf 3408193)) (node (node (lf 12953313437) (lf 7822239236948668891180) (lf 12953313437) (lf 12953313437)) (node (lf 15235375299) (lf 1130534361105285182) (lf 15235375299) (lf 15235375299)) (node (lf 13282128667113555558440) (lf 999900282413105174) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309935))) (node (node (node (lf 73735) (lf 12214255627) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1026920777712959542) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802430476) (lf 747672311913824264) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2015416) (lf 8191210143922015158310) (lf 2015416) (lf 2015416))) (node (node (lf 1187857) (lf 1144040758518464614) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1130488177992351752) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 8781316788803793485836) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293463) (lf 999907975236288582) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 1144000075715526684) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608588390430) (lf 138001058660388) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 7969786154746709934100) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1130534363252768862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742765) (lf 82470352060438) (lf 7315742765) (lf 7315742765)) (lf 3473789))) (node (node (node (lf 79791760605869320014209030) (lf 15033491552) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 1144016568390074426) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 891813890416492552) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 7969849220534656024624) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 15435874328) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 666609718516678668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 8191048000041778364428) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 1279072873654468620) (lf 837769590141796392) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9371810785588751483038) (lf 1130534359494672422) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909249589412) (lf 81370840432660) (lf 125909249589412) (lf 125909249589412)) (lf 3440987)) (node (node (lf 10773096719422698307588) (lf 116561655005256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933166964805) (lf 6493920521460625080328) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 84669375315994) (lf 16040911023) (lf 16040911023)) (lf 1105944))))) (node (node (node (node (node (lf 548869) (lf 9060433944) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 13422641224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 666607517010395144) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960177) (lf 7305658340891777351716) (lf 16040960177) (lf 16040960177))) (node (node (lf 109960827576452) (lf 15436144742) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 1144019866924826688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 7231979435594699227144) (lf 1728595) (lf 1728595)) (node (lf 69826975227967) (lf 882809992917844030) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013707411) (lf 100061598367768) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1130494775330652172) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 7969732107153134878732) (lf 6510321693) (lf 6510321693)) (lf 3162411)) (node (node (lf 14832345243) (lf 864793387331960872) (lf 14832345243) (lf 14832345243)) (node (lf 175926223028272) (lf 1130512369530224682) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 7453178242589612261398) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 1335431) (lf 327691) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 139653010145376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485861384) (lf 6125012661583527231496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056439) (lf 101166076264484) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 954865384912748602) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 1008922871206723668) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217476) (lf 8191246156226359771144) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227907) (lf 111063023091786) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 139646433181720) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 1130496975025029142) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523604059) (lf 891789699013197836) (lf 8523604059) (lf 8523604059)) (lf 3506487)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 138002266783818) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 8191102048734865047574) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 9371810780636921724982) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 8191093033839028895752) (lf 113263322349706) (lf 113263322349706)) (node (lf 974951) (lf 792724800862027814) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 9060565082) (lf 1695889) (lf 1695889)) (node (lf 11215908654132547092496) (lf 138000118751274) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 909834882237677636) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 10469851164) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559197) (lf 1130507970409906202) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 7305649324896429572116) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162439)) (node (node (lf 15101075613) (lf 9371954890327439704108) (lf 15101075613) (lf 15101075613)) (node (lf 6778691653) (lf 1130525565549002822) (lf 6778691653) (lf 6778691653)) (node (lf 61030076801099) (lf 8191210135125922136086) (lf 61030076801099) (lf 61030076801099)) (lf 3424627))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 9371810782835944980538) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 7969759126551875895304) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 8781559997477323096102) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 85767946993688) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 138001058430984) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 828744804203675660) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 972888576092667978) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 12214255656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 137999715991588) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 101165002522644) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 6272523563778688778248) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941677) (lf 6493992588950267789338) (lf 1941677) (lf 1941677)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 126452897726488) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 5682272789415183171592) (lf 48933703852101) (lf 48933703852101)) (node (lf 1949872) (lf 6494019616045590200356) (lf 1949872) (lf 1949872))) (node (node (lf 352267) (lf 868363) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1144019866924957760) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8191210127429340741640) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 999903583229689918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161207443) (lf 1035930175722176536) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1130514566540247052) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 828755799320117260) (lf 15101305045) (lf 15101305045)) (lf 3326251)) (node (node (lf 10537312397) (lf 105559156588584) (lf 10537312397) (lf 10537312397)) (node (lf 12953575613) (lf 1130525563669954602) (lf 12953575613) (lf 12953575613)) (node (lf 65427854647335) (lf 6272631657866327261206) (lf 65427854647335) (lf 65427854647335)) (lf 3490145))) (node (node (node (lf 1597579) (lf 100064886702120) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 15435907174) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 7305604282303086018568) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056419) (lf 882795693897973796) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 1035930178205564986) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1026943867054456922) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573102740) (lf 8191264170624869285896) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 139646433312792) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 1130512368188047382) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862815) (lf 8781559983183671934988) (lf 140202833862815) (lf 140202833862815)) (lf 3473723)) (node (node (lf 1826975) (lf 116559775957036) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 138004682702958) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 7969759134248457289750) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359083))) (node (node (node (lf 10000375941) (lf 954857688331354156) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8412670160794827784246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5033730061) (lf 828753600028393480) (lf 5033730061) (lf 5033730061)) (node (lf 2023655) (lf 909828290939273254) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 139647305891930) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 138002266234954) (lf 11879686289) (lf 11879686289)) (node (lf 6510288969) (lf 7231790286609372577804) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 107759119499332) (lf 3260687) (lf 3260687))) (node (node (lf 10330573011789929414664) (lf 9371765730346996776988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956091) (lf 137999044706330) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305049) (lf 6494001592850987663380) (lf 15101305049) (lf 15101305049)) (lf 3342663)) (node (node (lf 123158188507292) (lf 116560447045686) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111478853765) (lf 1130525565817438282) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261609034) (lf 7969876227838769135638) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 13422362635) (lf 22541666164741) (lf 22541666164741)) (node (lf 97318390292621) (lf 9371846811632964010042) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 7453277332776530870314) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 12482723864) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 1130512367248523272) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 7969669056758351577100) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 122052770775120) (lf 3440925) (lf 3440925))) (node (node (lf 711654513434574986) (lf 14227767336) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200551866551) (lf 138001058676774) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 7305793440084505690132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539285)) (node (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 7305541231908302716936) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324303) (lf 882806692369694746) (lf 69826438324303) (lf 69826438324303)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 15033172058) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 6493929528659879837704) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 7010555471708161441828) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 17046790270) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1008916274136957000) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 7453367386077380771848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1148555360443678942) (lf 909834889216999492) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 1144019866924613656) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1130534357749841932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8191120057635816423436) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 14832345229) (lf 1026937269984591912) (lf 14832345229) (lf 14832345229)) (node (lf 106115557171377) (lf 1130507971886301232) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563297027211302) (lf 738672809240461334) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 109960491499560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 7379535399074901999670) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760746303624) (lf 6125057697579801018376) (lf 118760746303624) (lf 118760746303624)) (node (lf 1728691) (lf 8191327236412815376420) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 1035933476740448320) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 126450951569498) (lf 16040583343) (lf 16040583343)) (node (lf 6376022087) (lf 74773770665992) (lf 6376022087) (lf 6376022087)) (node (lf 3178761) (lf 891817185193279550) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 94568469331996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029082) (lf 1130525562327777302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621381278) (lf 6493929535256949604372) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309887)) (node (node (lf 12819095703) (lf 126455380754476) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 138001460625470) (lf 14161600707) (lf 14161600707)) (node (lf 57731273269289) (lf 855785094336987158) (lf 57731273269289) (lf 57731273269289)) (lf 3162479))) (node (node (node (lf 13221666949) (lf 94567328989228) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 100062672404534) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436383245) (lf 747672310303211528) (lf 5436383245) (lf 5436383245)) (node (lf 16577781943) (lf 101166210678822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 1144037459983581280) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1130480481410842632) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 7969660049559096819724) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 8191264204709729747014) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 8486403079600620503068) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705591) (lf 1130494776941264932) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 747678908983590932) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (node (lf 954873085387358340) (lf 16845176912) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 7969903249436533407766) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 14228217940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125901) (lf 1144016568389943354) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 792708308187611144) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 855785096081817648) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 737304) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1130525561388253192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 828747003226963980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211559)) (node (node (lf 15944730714125) (lf 15435874344) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 137999850012710) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307497435301) (lf 891794095449096212) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8190984947447971807240) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361574202983892762670) (lf 882790194729222170) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060024344)))) (node (node (node (node (lf 1335429) (lf 837755301926486044) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 17046683738) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 675614716265152520) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 8191147092427720228900) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 1008906381149601846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1008916274808094792) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 882780300735184904) (lf 121510599237829) (lf 121510599237829)) (node (lf 9408965512754617893054) (lf 108863999836230) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 83418980732527781374738436) (lf 1144024264971190296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 1130534358286712852) (lf 12886417590) (lf 12886417590)) (node (lf 8523620447) (lf 101164465651724) (lf 8523620447) (lf 8523620447)) (lf 3326257)) (node (node (lf 4228112411) (lf 1026943867054456872) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118384) (lf 1130525564072607792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941383) (lf 7231871356900223533078) (lf 135805726941383) (lf 135805726941383)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 126452897726504) (lf 2483101701) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 7379562420672666271798) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829979607107) (lf 7010501413119470108680) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 116557561413716) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 9371981940512506298464) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7986733079) (lf 5534689831825006821388) (lf 7986733079) (lf 7986733079)) (node (lf 3326217) (lf 891820483728162884) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 10469720092) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559227) (lf 1130494776270176282) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517712) (lf 6125057704176870785044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 15100797085) (lf 7379535393577343860780) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 1130512371275055172) (lf 1613893) (lf 1613893)) (node (lf 1621353597059530792) (lf 101165136936982) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3342703))) (node (node (node (lf 188423) (lf 12214951990) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1035927976967716918) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8781397851398063046664) (lf 1695823) (lf 1695823)) (node (lf 16510550200) (lf 7453376409769309945894) (lf 16510550200) (lf 16510550200))) (node (node (lf 1140957193) (lf 139647305891946) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1130493675550572552) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 6051207673089068548108) (lf 15101272277) (lf 15101272277)) (node (lf 3424537) (lf 108858631127110) (lf 3424537) (lf 3424537))) (node (node (lf 50031738707987) (lf 9371954881531346681884) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251522628260181950494) (lf 1130507971080994852) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 792714905257377812) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 3422871587) (lf 109963645616186) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276696404100) (lf 5460866824533992112136) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 893029) (lf 8191327228716233981974) (lf 893029) (lf 893029)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 15033524320) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 9371846814931498893376) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 909828288926007304) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 855780693203468336) (lf 1810621) (lf 1810621))) (node (node (lf 3422773267) (lf 868376) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091763) (lf 666609718919331852) (lf 105015777091763) (lf 105015777091763)) (node (lf 761947) (lf 8781343810401557757964) (lf 761947) (lf 761947)) (lf 3375401)) (node (node (lf 10478164980977407000588) (lf 864791188308672552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9371810785588483047582) (lf 1130500274902138922) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1062975421309026468) (lf 972858890352525332) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473755)) (node (node (lf 125905692565667) (lf 13422510152) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 828743704423596040) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718415) (lf 6272640672762163413028) (lf 17114718415) (lf 17114718415)) (lf 1138712))))))
set_option maxRecDepth 524288 in
private def p29764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e1538f9aa08f411c832c66f13d1418e336866f07220de2823d04713b1417e3f3877b8fb21dea823d05f0cc641847be90470fcd41862938a1ca08f1f643959046a0bf19b4519505d8cda24bc2938924a0b717ac30550598da202f282bcb471f5a2cb282ac7770f221fb23b3c7d90ecd413e12c8b82948b0e0c3378a45209e3c42801c0610cde3ebc10a90031681414e59f8b470c62189c3378b2106360bb45228a3aa0a30e445a24a458cda29141a68357151d29163368a61069e2912827c35114754136321851f0d21412e04a866f04ae095401880d51f1d41260d48fda9f5b06c47d6504785ae0d5c1954fa381da3e8a822cb410b962d3229ac53515b9410e15c903aa0830e9c00b502b88de11ac815503f8cda19bc0db8305070140f607586b0a07719d43085039817a3f3c38447078fa21c1a81bcb891e862e1a7f0c097055e19bc12a825904b6075c7f05035817a3fbc7d750338f9a1be2818c0e501c22b5a35dc7cd0d7540be0338140a05b2bc47a18aeea0370184118901aa0572dd47a18b72a05303a405e47298fca1ca2813c0d70701409604c8442a047024c053501fa03e1b02810c709203f1c64160501d8092020280dc03d00ed4066337866d0c62189c0d68fc7062e0e0280bc7d30d8140567d482c09e1318943398f090f85404e35a86909f7715bc3128fbb0f29028e02880a2a0231bdc807c7d30e113fbe7f786f8a01b01848004feb88f63ffa37ac053014d1ac6049804701451abe3a780bd0d621b4a351c6f50df61a8c35786b70e9a3faa805c6cd01791aa605e86c90d9a1a8c35486b70e963fae7f5807aa01302f41f286cd200f1f343a5500580c2018c5b9500383ae0962800c1dd042d3ffe33685389ffb00c412c4ffb88da11c45cd8f4317313fe62e583a709da11027d6c0951f590026047825f01c200227fbcf43178d000e03b8003026d3fd633a860c9fe7027c15f86c10e331f4c38c46db8db602f27f8c06900fd3fbe3e686cc8db71b3c36d8136858702f436882c30e3b1abc38e4fed833a068459b4feb800e0f92004c297057e3eac38b800900be018c3518b27165e1c1c7a1824b0b962cc27f4c08d011e2d027d1c093031e3e8a36bc7d10dad3e9e03b80bd1f4e1ada7f3c2b31fcb01a418182208dd31eec3744b95972a08dc5734fe38cde07bc12c4fe185260184337866d017a3eac36683830d520de437c82e504293f7e04980a49f7b3ef437a4fa59f4a2f627eec19d026d3f6e0c28fca9fb31f4437a4fd59f9a3f527ebc7d30dc93f5633c86750cde0a241468097055e3f4e0f482588e8f1f443a34fd18dca3f3e3e986ca9f9b06b4337866d05520e541be4fcb8cde3f2604a81709f8f19bc33681ad07260df27e2c0eb00fd3f0e0d98f8e9f8304dc03b8fbf8dae3ef63e886b68dab1f4c36a4fbb8fca1f0a106c09704193c9604c8f249f731abc37d4fb7808e01fa7dac7e70f631f643d84fb38df602f435786d09f5b19bc7d6420d855e0952102c205003e08327d8c0951f593ebe0ee82149f5b042c0b94fab857e3ea605e87171f4f1f443644fa581d20afc38b86a30d9202f4230846317a53e8e02780a29f4311bc2358bd397923d0c5e94f9f8cde19b47cec0c3018a0e027cdc1e704413e66251812a9f2f19d43044f9580d60eb41f94f93804200d410147e38d1e1ad63f186b50fab1f543394f9181e201fa7c7c66f1f1b02540b9437b88f614e21bcc37b01aa0de27c5c5f90d3107ce0f881f30c713e26270865a9f0f141c2a1417b82b205ea7c2c64707c6130a7c1c651063a197a7c0cf7b0a853dfe0f680369efb1914348473b8e761c863f287209ef71d9c3ec878a9ef3199434846b38d661cfa7bbc4891eb51f1e09a82f88ef31f1c31247698f9e1da2376c7790fca1bb27bac66d0c9a1a627b9c07509a630827b8c64f0cba0e443074f6f8eca3db63f287789ed703d41694f698d661c9417c4f6789e618943be87cf0f8d3d962618f638eca1dc63f287709ec319bc19b833905be094a7afc2d10596036a7aec1f70562094a7adc64b09a23d6609a84c49eaf0d1c3404f55855e09427a9c2ad04a53d462bc867b094d3d3e322835105ed3d3631e84cb0912125a7a5c1eb03d23cea7a4c3371e76025c0f482af04a509ce0f4827304a13d1e0328f4581e601fa7a1c09908ea0ed42234f419e8232cc2028ca49e833cc465b840919453cfe092803104113cf637a87d10e2d0cee337834106753cee337833a9e73030c06385329e6f19b479ac3450d013cce06380d703993cc620d840319513cbe03583ee8103019407880808db71eec36d4f2d819a034c01b4f2b8c7615cc794c6730f321f3c3ed41ed83d607b431c4f2780d611d41f74f2588ee111a791c64d0a613c86035865b0c9e0fda78fc47f01b53c760d785329e3703c478cc06500fd3c5e0788065085e02020eac103024d073e0ea80c3039d3c5627186609e27193432f4f118cda19bc53e4f0f80ca03cc041453595e213b457b45318a6a035c2984f0d8ce60e1c3eb87d90e793c2e27f8669087a176c27886730ef23c263f287d49e0f0ac412a4f0583de09423cbc7d90f2d3c0e33484ff087a13da780c5a31ded3bfe3f287e29dfb044c0b74efb8c6618ac2d685a7056a088277cc48f092200da77bc1ef055a08a277ac4fb0cd2146424684f08847133c24183e30845) (ReplayFast.packedGroup 6 0x17415084730146424c35682170df61e1c36880bd216e037c5da8b0b09da420454285cb17051ab62c68bb3070b3d0c5da84ed131d028e150805d01ca4262004c1a9168e0234827819b01860354064805d0cde06f41ce909301ca0a4c1c28bbd08e63eac12d82551706002412e8b0b01462d7a1c2c29301ae035433686050b06085c179cf3d05890bae09781a901aa253c0d782eb20322d1a175c94f058604bc06a82eb046a40645dd42eb81aa04bc4a790c10586035c064866f2186432417582930532431c84942eba1920bcc175904f01fa017435682170df61e1c85b8bb508d613b41c250b79e8612f45d946ad81ae035433685830c0a2ef42c38bba870b2b2c046819b00ba198c36886ad0dd602f40b180e502ea42dc1c280170e7a0ea41d587c58fb21f1431250c9a09e02340cd805d2192085437d87870da212f45d98f43176a11ac05e80e7176d432606b80d5019219bc1498299172e431e5c18259210200d45858447176e43162258bb4a18704bc06a9018a18340645dc494f858604bc318862706960bb418d894f035e2c1c81546c5811a0a7c06a80c900ba19bc1928159171e096412a908103ae096c589821501be00ec04f86c50df540ae336866f130a2db61a7897c960f08d45ed4a5983ba0c9412d8248948b06bc5a8494f948a0bb452c894f035212f45a58f4314b710f45a6494f94b219b4533834f02b2253c0df851914b5299e336866f147b149c51e42c3825e06a406a86310c4e2cfc80c81af06362dc45bc82c314ca13b45ba8f43097a2dca532c66d0cde29641a6835114ed0b0e0d78b7920560354097901916e218c4313831b03522cfc046819b01ae032402e866f14ce2dac12c8255006a096c2238b7509da29041668b6d01ca0a541614a418cda19bc5208a8706ae2992533c1af16f20354097901916e206a459f866d0cde0c945838a670a4e2992583c0d5025e40645b8829b035e2de481581bd160e2db45abc39d16dd2c1e0d48b3f011a066c06180c900ba0394161825b04be097458380a316ad42fe02a8124a17b0174116803f00ed42ee192835aa1731aec38d50b78186032401c803b014a2c2a827c0d5019219bc0eb81dd209d2da65c9905316d142d63028ba2a0f741ec5a150b381ae032422150b181ae0354336846908da2f1c5ee90af8b461812856c5cb179d42ae2218bc2a1530a8c5c950a788020f927e0c58304451b7634585f48007017400187870df6085400880051f81000e02e86bd0dba000a7d0c4731f413fbe7f7821894b319b43378a59069e28e2852c443179d428e05e835d21431b3c84fc7bb0e69427611a8bbaa137110c5da5099817a1b243e887170589425e8408b02a12b11ac2378b311e862cba849cb9705da2ca27e7c017017a3f3c352470d8f0e1c325adc66f16b62dfc7e9c0971fa54246081908ca11f0aac302508ba1162d52829c1e920a504fe033813ea11b019c0dc813ca1170c945c95089888e2e6a841c0670206420a843c1e9051142160339083835604f23a7c7390e9d4206049866f04de095283fc1e9040541de36580bc9fa30c9405e8fd102c141c61558608a0bb025c58c50538cde025c1358256a0a30ad43054fe783ce3f9a361c6bb0d853f8e19282489fab13ec246851909e53f0e28c8abc963703d458d4f9b80d23e6a7a2c2a906f92c6e0d48f8f004a00c47d680950c62189c7e68b1b06351a46047824882e3411c03781710d223f0c7d680950cf218c4313867503523e3c7ed80251faa0c6c58c828901ea2c6e15380db04461c0e2fd8f968d2305c4037809503523e3c7ed80311e8905c60378fad0d221c0c59180950cde06a40b881831636051447f470380de411c38182031f873eb431886270062079c7e1831a972b0aec1c54703812a19bc00e81a902e51ace35987028d2325e411b806f1f5a411c036869117293d1633c86750cde0a34145872b854a0962348d0470cc619b43378a3313d2418418e89f907160d3c39e87430fb21d1439587ef065618643484b958c62189c18a8fcd17292c663379070922b1f64395406f922a2c640378add0d8f01940248f9080df25e40378b43047a2d4a037c915163201bc03280491e8901be56e806f20a201bc82386310c4e1b1c1ce8314968b0b3410146c780de411c31886270d8e24461ce831280df25e403786c7167e08d45a946c7a08e0c1c5a2406f92f241dc7e6891100de01cc5a3905d00ba245458c9053054e03d4169825b1fc6074c0e5853b0a9a05d40c78b4f16a22c1423284850116027c3b187390d8d3f8e59081a3019206bc7f18b5116823fa414d907f097a2d2a83fc0691e862d3423580bd0d961b443e987870e121d543de824b03ae005411184410b06168c29385f716a941764bc866d0cde01d448882a906fa06ec82e8b5092232d1c336866f12211b163c386c4a0fb00ec01f8b0520f72cf483cc0ef04f60b4a83bc6270cb541d604980ef04f6028a48acb4520ea2cf448a8add20e7012c78d4915a0e6411c336866f13d228cc4fc88ff069e05145a38305164124464978911069e245283ad073208e25e4336866f13d228cc4fc8b45069e2d1c1818b3f045e2d4a839d047063a2d12838c1ef055a0962837c11b128d41b629d8530a0d71e1c3565069966e1a2c59d5065854e0882823d04720ca19b44ec83571465419e0338103027d)) (q (ReplayFast.packedGroup 6 0x2e0c5c38a6716b928d65ae8a349687035c06a8b431f422f1c8588a429687299c5e384651789170e5d98bb91e8613b45da42eba06e13b45c7412f8352002482e8fe9033601741758b43025e2d545a085c3053a02f2564c5cb176912fe07e8b26825f04bc25f81ad160e2b2251acb83053a2ef2097c4bf16860bac0d4800920ba3fa40cd805d025e06dc51a8b83177a0a7405e86cb0fa61d545ad8ff917692d6e0d4800920ba3fa45a1819b00ba12fc1758bbd17060a7405e80d701aa033c064844716b60ebc5d84f3d9fd219b43378f3d14ee059c07e90689e7b0c945bf4b978186032405445c98d160d7a2e1cb4305d600240d480d701aa033c0648ba3088e2d6c1d78b4885d3170c2e482e8897f002482e8b9705d642cc5d181a9001241747f48b43033601745ae80bd0d961f4c38483251e7a092412d84be9e7b0bac00483e101aa033c0eb862f0c4e169c11144bf85d642cc5d183250352002482e8fe91686066c02e8b5d017a1b3c3dd873507c212fc06180d5019e18bc31385a7044e0b4c172838306b52e8e004905d035205c45d0d04516a92e662e58440972f06ac0d78b7f964e2d7e25e8b8e96bb0a6c8544b5b8d9a1f343a583a1006a01742008fc107c92d66172822096870bac238846f035e2f72175c0d701920bac23484631653110c5e542eb81ae19b406a86050b0600240d4905d1fd2066c064805d16520bac5c88bd70536101c05e86cd0f9a1d2c22183e5074e2f42175cb2901ae19b406a86050b0606a4004905d0192017420682eb16860f9425e83a1074e111c0d58b3096873fa40cd874b0f9a1b3405e829b03562ce625e8b2685d7017406480d70336002482e81a91fd2035433686050b062ca42068b39035e2e3c5ea829b090a02f429d86d30e9e017433683e5074e14c41754b398ec21d8c3e687390e961b4c1f280bd07420e9c14d844717112ca656481ad03562c1e25e8b2c959306bc0d68bb88b8f41b424244bf897e171c0d68b968b8f002425f80d701aa03242e38ffb1746299c5cc846908862e6a2e3c00920ba12fc5bf829b03522d0c1928ac91fd2066c06b80d500ba198c336866f017a1b2c3e987090b8e2e647a18b9b14ce2e8c2e58a7d14ea093c126868709d213bc0f1c1e503c62a162f18f0894cf19b48574a4785360c94009801502ce10fc12745c78352002482e8fe9097e2dfc14d819b00ba02f436687cd0e96035c0648ba1081a171c1f283a1074e42222e3c0d701aa19b42c185852169170601a8220897f06a4004905d1fd2066c06b80d50cda3e5c30285830b4612fc14a81ab035e171c52385c114ab2f6c25e8b388b8308f420685c0948f06a4004905d1fd20a540cd805d017a1b2c3e986e501ae2d2c5e38b87165e0c9407e816709da1aa68128bc28b8f035c06485c7178e11ac85545c781ae032423784692149170602e86a8897f06bc7cb800901ae035433686050b4606ac0d684b9965a0bc65d984bd17710bae06b80c900ba2f3c7a18447178e0e841d782ea85d30bc41748f0886471a2c07e84ed0b8e17040b381630a560c8c28384bf09723c22521cf43179d28d65dc81b91659263e36480bc801306ac004497d81ae19b406a86050c5e189c2d68bd51e8611845e7494f9fd22d040ee85289297252c15082a316e1252e5be829f17791b167fb8bce85d7429c5e042c385de0b9c78440a38b9629d2004c1af001206a40cd80d5019201743378b21164a2cdc04680a3212a0b0c5938259006a07a4591822d05d62cec15086c50a52039406f909716511b1606b80cf0b0616341fb8b2e85d700240d48b21035e2cdc06480d70cde03541618b2704b22c940f48b23045a4254051808d0336017433686050b061ab4294829f05d514a67d98216858700240d78b37212a2c9405181a9164202340cd80d701aa017433682990a522cec30285830586085c37d87870da202f4356c0e7166514a600481af166e06a459080d50cda42cc59884ed0b962aec34582eba0322cb2161c2351671028e06a80c90cde075c0ee8259164d00263188627025e0b0c175800906960bb418d894b129e25f429480df035e0bb436282ed053e035c06a80c900ba19b433780a3064a1ab410c82150b06075c0ec860504b22d6c5ac8b9316121a2c83a81bd148d1ab60cd86f90f9a1ccc1ae851f0a4e29040e08a548a530bb44a5894f011a0a7c0cd805d035e1b1435681d9042a1bec37c87870f9a1b4439980bd0a520d72362c66f17562e7c1ce8a410d8a28d24bec2c305d60024176812f0c62189c1a5831b1296253c14f805d01ca263c52181af17ba023414f866f14ce2e3c192897c94cf066c06b80d5019219bc12c8255006a096c2238fab08da2f3a521c05d053e0bb44a580e5131e253c04681a90336035406480a314861a2c23990a2948b428405e4a438cde3e94845825b04a9263e06b80d50cda18142c182f30431253e14f81a901aa032452290030df61e1c36886bd0352066c02e8b4f16a6039c232841f017a000403d494b835208d45a9822d04620bb40d78b070d5b035433680a3064a2d6c1c2839d1482291c0ac851b129606fc52143859702414c5ae40a38cde299c51c40098586430c84e81a921862d1c161812f01aa06bc86082eb21922e9400480a3177a035c33680d50c0a18bc31383850b59028e0d48b47011a413c097819b01aa) (ReplayFast.packedGroup 6 0x2f1c238829d00ba02f436687cd0e961be427580690d9e1eec39a86cb0fa61c241538bd502ba139c2c18223044e075c172824f0bda0d7a0aec09902b913ae5ee829d178e002402e862f0c4e19bc5bc85b103ba163410d88ad05ca0bb40a08b368587039c5ea42618b1a29ea0afc2a5210105761d0844482b702f436887870f7a17d20abcf970b86057c5e784e909de2b4c0ae808d00ba198c5ea80e708c2055c14782ab056a0adc1588b9f16f22ee45c7823103ba067c05e86cb0d9a1f4c3e687090df240541278faf04c21734161415782be2f3c5ea846101ce002402e866d0cde056c0ab8b8f09d602dc0cf8fed17720e041be8fcd05ca0c341c18b9f16f20bce11882f289d719b4302858302be2f3c23080e7011a01743438bb909d609345e38a6716f22f6c14c81dd0d4308d4294424d88c201741d3824c8d0f19b4302858308c2039c046805d053602f436586cd0fa61f3437287090e961be452384e7178e299c5bc8ba317b5139e02e824d880e0f920abc15f17aa039c0ae808d0012017433c86750cde025c58c825504b22de412d802703d2036c5b282cf045a2e7c1468293202a02840ab893282b7057c5e78bd5019a031c23e8bc7074e101c2738bb902b62e3c1268b5b1fd90bce1798fae849b19bc004866d06fa057c5e780e702ba023402e824d05222e7c1c88baa849b118412644eb979e1184073808d00ba1d2c3e686cd017a0a44596415b801219b4337838105ca2f54073808d00ba2c6412c8b7903ae07a45b2822d007e01ec35b87d10d42005c0ad8b4289cf057c23e8bc7080e031c066846101ce0574046805d033e078c5c7829b049b02f436587d30e1210f4224844b049a2f04589825b0de9078e02e866f163209645bc81e9053e078c5b2415f82be0adc06c80cb09da426c0af82b505560a3c06c80cb09ce13ac27681a102ba023434384430d5904be09780bc8d5b01743318acf17962e6c5ba80e708ca077411880bd0a521b2436586cd0fa21f4c3e687170e121be4160824f042a17742ac82c28d0f057c15884ed03421a1a0afc6ad204a057c2768bb51f9a40ea356c15f09da11f423c8bc3159612f47fb415f8b86057c14d8b2909da06840ae808d00ba19b47fb8bcb01fa039c23280bd0d921b2c36687d10fa61f343af86e50e121d2c37c81610d5a18142c18b5d1786299c5ba82ed03ba086a356cbcb08ca033406980c708fa2f0c2038a850d5a0922594c15d02be0a6c2e184ed0342023402e866d1796039c23280bd0d921b343e887cd0ebe1be459486050b062d745e18a6716ea2f445d1c23520012d7623280e7080e14642424b29811a13b45e580e70342017423280bd0d9a1f343a586cb0fa61c24372806700120334063847d1786101c54282490d5a058407b813c950b01740eb801503ba0f947e08b748d5b05d412d80a9013a2c3a0afc4ed034202340af8ac90d0f1a1c81b415f8cde2f2c5c48465012e2c6412c832303ae07a4542415d82ba057c3568b5d056e2ca45dc4b5d96522ee47e38baa8d5b170c35684ed176a0adc7e38ba696b740fc5d54b4397aa02342308b43171e0a6481a4b4397aa11840468fe1165b3f345cf4b29811a19bc1928b8f012e2c641588ac904b22de45e781d703d20a7c5b2822d007e2f5402e866d01ce118429480bd0b061b2c30287d308fa1a948208bc695972ed415b903f174d1ab6276815d011a19bc19286ad05d6025c58c82b104b2075c0f48a85159319bc563c0970562096401a8479088d2a1602e866d17862f2c5ba8b6108fa039c232829f045a18142c185288d5b0c940ae868788de13b404685c3064701743378b891796025c58c82b101ce0c8a342c5ad0c09170e04c847908850c8e12c840716ea07a414f8b6103c702f4116803f025f1b3435d807a801306a409780e7169e04bc073800901ae035433781ad035e0c8c81281e30756170c3428bb9179e2f7419280a28d0b170c0f180d7204a06b4336866f0d0a29d453b86870d162b22343c0d501ae002409780e706460eac5ec4685835a04bc07385c3064a2eda2e1c009025e039c25fd05d17150eae5338bc487532f7425e8b3a864706bc0d5812f01ce1ab425e8bd483c704bc06b81af01ce03245ea84ed165104be00481a901ae035409781e316963d0c5338ba283c704bc0d4800920ba3fa40cd80d701aa01740f181ab035a06bc5ad8b43017a1b2c36787d30f761b9438487550f0a2cb4533832302c61a1c25f4323965a3d0c331866d06461b4c2e180fd02ce0c941938acb17722ed42e58b99157600541d483ab0a1a1a14542824a8da72cec3698bbc8647198c3368ac7170640dc5938b8f17261a2c1918aba965b2cbc5c38bb30da703f419281668d0f058c0b280fd064a2cb22e1cb2d1662291c5cc45c18d1642b2174c6d30179078e09781a9001241747f4819b01ae035406780c900ba06ac0d681af0b862d6c1758b43064a02f436586cf0fa61eec37287090e6a2d742e08f431f4a3fdc0f180fd02c1078e19286630a02078c5e78acf09d61a2c78882e906bd078e28083250cc619b433785cb09da13bc53e824d049e2b4c34381e29fef2cdc2768b309f4b2f742768bd28b834174175832517922f1c276868b17860d7c22382e50b812d7600480d501ae04bc0d780c914ce2f1c27690aa96b72d6c14d829d1766299c5de4b5ba0ba))) (q (q (ReplayFast.packedGroup 6 0x2e3c5ee8f43064a028c5e7432386463e5c3438013054e41740348157001219bc4568bb3170e0c94454838486b31b2c3e9875500264174004866d0a7205760ab808d17ba2e3c0ae86c5179d0c8e7cb868700260a9c0348009064603d406d809301324314585432380260a9c343866d0c0a160c0348157011a002402e866f01ea036c04c88a9119e0c8c1ac80bc8d0f3f3434346c5874e2e62343c6871f2d171e82e8b8f0d921f443af85c68d0f004c82e8157011a0174331866d0cde11fc23c847d0d421a1c5d98acd170e2f1c5e186ad864a0a6c53a8a77017a17142e686890d961f4c37281650d8a059a350c19f03422ee2343c08d00ba1a8405e86870d5a0a6c5d246ad802641743438b808d431a1c203847f0026417436487d10ebe12145d58b81174a055c336866f064a147c53b468788fe031c00982a720ba01a4046805d0d4202f42fd8227060e1a1c59c829b160d1a8620380090d921f443af84850a760e740e9468797720a6c5c743238d9a1f343a586cb0fa61b9412684e706462ed2009cfcd0025170e7f780bc83fb0a647d74013802607f45db45c18a1a3c220fec01302ae002433681fd08be14e422f85c11f422f74238846d14862cea2e0c45f0d0a3d0c5ea846b179507f60fe80130da2055c31786270cda19bc06680d908f611fc23b873514ce2ddc5e585b10b1a2adc5398ab90b960d3c3438a83059a09520fec01316ee067c046805d002607f4350894b017a055c336866f0b863d0c5ec86ad064a29d42e08a768d5b2f540358157001219b434588cf01ea036c1528b8a8b87252c0ab80090c5e189c336866f0b622cec2e1858d118a29cc55c83250d162cb45c745c38d961f4c38486e5033e055c04686630cda19bc5ee8ad50b860c940ee8a7514ee05940b3824914e61a2407d810101fe096c2ee858b1e122c7c0bc8fa3162d1a860048685055601ac5918b7717160a7c0ee86a083fb067c0098157011a0174336866f019a0364356894b017a1b243e886f317aa2ddc5ec868b14ee0c945c5893320a6096412a803b16c6075c12d822d03f91b4e53b816502ce17142e686890d8b143408080ff1e111ab60cf8013011a017423c847d17962ddc5e283a7053e02f436687cd0e9614ac1f2840d17ad14ae2c48bd68027004c004866d14f614e2240c097054a036a0f1c3251151004e04681e309020fbc0098bb916e22ecc0d0806b1e863e5c004866d05561814591858317762e0c20f829916510fbe23284610d89004e24081e302ae0024336866f162a252c59d806b00262de45be868b14ee233c1928b6b054a0e1607a80da80273d0c046819f00ba02f436587d30eaa055c336866f00260e141f7832514ee1ab40cf808d02ae1b2c3e986e5064a059c07b806b001204f436943ef8d9e1eec3c2819f02ae29642e1438587f201ac1d083ee80273d0c36587d30eaa1b940cf8157011a19b43378013070a0c9453b816502ea14ac356cb99150914ae00486ad175d0e167a1806b0d9e1eec3c2819f02ae002433685c312221a2c2958a9b0a7a2cb481b8b8d085211245c240138d961f4c37286c90fa21adc0cf8157011a002402e8007002601ec0b38163045a0c940ba83850d5b03d43564b3b8cda19bc5e38bc90d1629dc4658325170e2cb61528b22962b067c0ab808d00120174336866f0d0a0aac302806b1e86160c5918b1516f22dec5b5841f05360c9405e8a770d921f443af851f09092c560cf8157011a0024337829f1652107c5e88b9108960c9458a88a901de036a594cb25046a08b45e88bad16ce112c58a839d20f12c9602e80bd0d921f4435b807b000a14a2591c66f012e0954586c2cf01b512060f18481176611f47cb4a858d162f3a52cc9110d16120c2954911979e2e3c0af844b162512060f1805d09023e5a356c39d039512060cf845f011a11e423e8bc316e60a7c05e86cb0fa61c2414f80c7019a0234224844b177e2c340af8053170e296405341e387c2078c1d4c6851f2d078e0f18bb916e206847cb8463011a017423c8bb5075209342c48bba87531d2c3e686cd017a112c14c8b0b02be2e0a0f1c40708c60f840048911129612040f180d3019a04f4019844483c702340cf805d017a1b2c3e986e501b203340ab81550cde3cf41d481e320a6096425e8b2303ae1ab45924911833e036406980cd08c60234004805d0cde244405e829b053e2de45b584bd04b22c94018813c922311e4203846300121b2436586cd0fa21f4c3e6875f0dca1d2c19184e7090a295429d80c701a618c431381411222074a52aca550b122de425e8b248647067c0ab808d00260e9c0b383250645055e0ab866d00122a1429c4b1987420e9c2238bca959f0c341c04acb9f9a2eda223c099088d2a160ab8a7b88fe3e5a533c47b1789291e03482a701b524ce588815f17151a1631786270cda1a12456c2b514cd1a8602e866d0c0a160c3508bd68d0b0aac342473588fe2f6237ac09908ee110a2e3d05d0cda171a368c0091ffd171e5c584070b8d1ab602e858d045a14a2343c2a3011a067c02e80bd0d9a1f343a580090cda2e245b5868706f62e1a343c58d049a2e2a2e1c6cd0f9a1be45c9809716322df41a5894b001201743378b69054a08b40ec8259042a009c01882e505da04ec59d44eb85da000a161c46117890576161808d033e0c947fa8f4317ba) (ReplayFast.packedGroup 6 0x4ee35081019fd605c2051c4ed1fee0bb45bc40119f2e004400482ab01462b745a7806501e6040423e84bf01b504065908171169612f45a840a38022040409d806b08fa3fac15586310c4e0c6c05180f301b6024c0a08bb5176e112c58541418cde0c9444c88a911623fdc21e82ed16e904ee3188627063605c425c8171064a05047fb813b178612f45e741418cde0bcc51c839d121a04d4595413b8cde3fdc2768b7905da10f451d40a38c62189c18d80090cde2b8456d8aeb0a6a028a080c2ab0c62189c18d800915c62e0c5c48b6b164e019407982ed020211f406d88a5087a2272080cb2702e22d7c5c3401185e200440378141020101be5d0806e8203002431786270cde2b845758af115f60c942e58a750a6a3fac2d8826115dd0046178806700120aac07a80110d0a036c7f5814115ba0024337853503c62baa008c0090022050456e40ff820204ea008c47f001203fc008814115ed03fe004814115e1004617882491fd200443e986f701fe0506033813d020300747c840ff88fa4014033800915c22bbc0ee814105ca086c2c48af88023019c2218011176e112c1f78b0a802311fc22187090dca13b407a86630cda19bc1928323002229dc53a816702ca096c2ee86890b9a040407f81750a1a112c3588ac51e11110e38486e509da0024331866d0cde2b845758ac303ba0c94369824e810f013404342f180ce0bc221fc0db005604f2178c2f117150fbe0238fc485e32e240048ae30892112c5c28b09009a3f12124c24905360a645b842498b8e2e0a008c249002207740b38b7509da2de20b8c47f0d09002681d8fcd0011029e02e80bd00ba1b343e686d916b204da004c0092075004e1c181d280133e5c00980090cde0aac17882ab0026002433780a70886029c0098009097e1a1c21f868502e23fac1f741718cda0aac05386050b0605c435280130012017431886270d0a01ac7f58b231ebe0eac179831b1f5a2cfc5a9829f046a253a343c3e1087e1a1225fc09501260264582844b169910fe00486f2814f004c21f80a70d5110fe009847f075611f422f80d3019a1a94155800900ba19bc3438b4b011e0a6c7d68173017a2cbc07b81050d9a2c743e681450db204dc39a82ed16e5029e009847f08f21b1421f905d002611fc1d5845f01a6033435282ab001219bc0538fad02e600c4111858302ae0a6c5bf40a7812210fc82e8407002611fc1d5845f018e033435282ab057201745a0829b017a112422586c916922c143e88053014e1adc1668b5320fa41ec11d807a887f004c23f84790d8a004c23f83ab08be033415580090cde10fc7d681730062096425f829b0b8f0a7c5b544bf8d4a29540ab443f802611fc1d5845f0d4a2cfc14f81570b122d4a0b8c2ab00260024337817105e32d1c04a8173004a0e14009905708fe11f417841718d4a0aac00980090cde10fc0b88443969e02540b98025070905c6352843f002600242218171115a2d2c04a86f282e31a9421f801302e21a147a184bf012a296a25fc6a5087e1a1403582ab00120e12221c6a5087e171c14d808f0026017423186d1075602f425f86c90fa21d7c5ae8b51179e025422146a58026002406f80e716223f6c5a7443f802611fc1d5847d08f2117c06980cd0b8e0a6c047805d017a1b343e686d9087e1a9439ac013001201743378b4b1f5a05cc597803101ee041458e8145026e0b9483246a580261cd221fc5c7011e0a6c009847f0756117c02e80bd0d961f4c352847d08f203343a3808f002605c4004805d0cde2d2c5b98bc302e6077421f80f7020a005c01e8b1c8e8f004c23f84790e6b12fc362cb4d179e3eb425e8b308b8f0aac00980090b8e41745a080950d8a1bce07a8a468d8b004c5a08fad164e025423f847d171e12f434346ad8e8e1ada295c0950a55171e35682ab0026002433685c70d0a181403583e11e86160c591903717162dac5c8809108c20a7c20f8feb07562ca22e3c2ab019a11e425f85c68d5b037c07389328d532d3c3568fad097a2cca343c013001219bc5a5852b170d171e00980090cde2d345c4852b9ffa05ca25fc013087a05c21d5c1a3034e2cdc7d68b5086b32e248298b6082af017404886af0499004e00980e501ce2e747e6801301ce037c07281570cde2e745db8933064a262c00981570cde01cc486432386b219bc5bb852b0bf629ca179ca651481057602e82f281470c941768a38802740ec00982a70146117c0ae832307563e5a191c15d08be11a48128bca82bb117c231846708c22f4c45686a881470c8c051819f1595028e7e6815d0646004c153905d02ae028c1d58bb70de62e2c2e38bd88147299c1ac8b8b097e2edc05185c78cda19bc192868b14ed12fe5ec835988fa2f120aecfcd0646004c153905d011a01740ae85c7146a02f45db8359011a004c82e82a70646057425f85c780ba19b43028b8b0b062edc58c8bd705361034804415d8646004c82e808d00ba1a1c3568a35017a2edc36587d30eaa0c8c356801320ba055c04685c702ba11dc39a86c517951ab623f8bd48d0f0c8c009905d02ae01743438bb7064612fe0ab866d0cde12fc1928a770d162f6225fc323097e004a343c08d0cc619b4337847917962edc56886ad17150c8e004866d0d0e0c8c7e685390d410c8e7e683228de741740ab80090cda14e4051c66f178e)) (q (ReplayFast.packedGroup 6 0x59e046816687cb018c1f2409f8116027a10dc0610435085e03082168433018410c413780be04da24dc63d0935126631e8498849f023c127444181221102346c6650d190ca6335832889ef19a427b44f38cd213ca196c66b06590cae335832a892f18f424b468f8cca1a3a2b9c63b0ae515b631d856c8adf18ec2b747798f9e1de23d2c7cf0f491dd63e787748e4b1f3c39246df8f9e1b7a3ccc7cf0f311ede3ec87d68e231f6438846a78f9a1a9a3d4c7cd0f511e463e8898e8e8b1f443db47438e8a1d0a38ac7450e291c163a287048de31d1437846e18e8a1b823c7c7910f1d1e063c887808eef1e443bb476d8f221db23aec7910eb91d4e3c887528f6b1f043da47a78f821e9a3adc7c10eb51d463e087508f371f043cd46ab8fca1aaa3d7c7e50f5d1e863f287a08e731ce43df47ad8e721eb23b1c7390ec51e1e3c387bc8f571e1c3d546738fc219ca3edc7df0ce51f5e3eb86728f971f7433947c98fb619ca312c7cb0c491f0e3e486248d571f0c31240178d56005a353c6a7002d1f4e192819f05360d6a0fec06103f91eee07e805f1fb91e1603490648ebf19a47ea47578cca41323aac64f1f111d2e3368f8a8e8f025c7ae4737812e3d4a39ac0971ea909ce04b82728157024c055472b80d23c02110c0690441111604c8444845301a4114422580d20892111c0690445089e034822684b3025c12c4251812e0942129c09704a5095604b82548e33025c7824257812e095a34fc66d0d3d1a76336869c8d3319b434c43378cde0cda34bc66d0d2d1a6e336869a87e301ac1f8414380ce050a042c065010902a604980a8827b019c09e408380ca020a19ec66f06790ce63378338866b19bc19a4713812a3bf20b7c09502dd05b604a816c87e701ac1f943f580d60fd2384c43b05e5040604b81008e07002481646fb8c9e196a37cc3b51e4d1b960258f0e8dc7013478b46d980d23bda369c00915ed1b460048af48d9f002457946cd80122bc2365c00915dd1b260048aec8d8b002457246c180122b8a358c00915c11aa60048ada8d4b002456e46a180122baa344c00915f11a1e3e087128d0b039480d4679868a0a12331c1ab205d03fe03381ab01fd173638c87088b8f08ac16040a5812603b405245358a4e1494522835e89df06bc2a681cc89d315340e743f780d60fda25fc54d097306bc29b44438f0e1cda1f7c29f00c2067c85d8faf0df21f3439943ab8e721d5a179cfcd002105ce3e886e28147022c0708265008a027a03fc01720d61bea008c07f00220254004866f035205cc012801d1f222bc4575809103523f2c0c181751fb63eb40048ae515b640c456b8ad9052a017c0d1804305e6027c36087d30d96028c57942f38012096c12f904b15c501fe03f80690022025433781a902e600c458d906485e300cc1ee41018cde1caa03fc66f002202540d48173003a009407a8fad0c62189c18d8009020201fc57541018cde02540d48173003a009407a8155208e040403f82c380122b9a080c0f5073a01fc1798009087a2bc2008c01102022d340048add01e201a403f8047009a2c142278b4882030404008800915d603c45da806900fe011c0268b0b089e2ec2080d03b1f2e03d40088069001204041618af08203004407a806905e20404161cfb701ea0a9c82e86790cea0b0c1ce907305160b4a161c0f5054e01a431886270756007c00d906504460c5438182618356036a080c261058600245778101074e09840048aef15e62be42028063064a0a6c07a82a720ba3fa4317866d0cea19bc1f782d320f2096c56f857b03b63f8c38587cd0e960f942c1860508fe14d44c585b514e10fbe004839d15cd0bc6008905d00122b8c5c583ef008e0bc21f7c00920ba2b8c1d5c0f51fe10ea60f3820686b3030c0638538858711a41614323880a4022175d039049d098623e88ac8493025c7834165856218120afc4ef09d23c22008c011207502f636780bc81471184814406f808e01947e240118022028c5a38b4d02ca01bc0af8b0508962d3a0b2cb3f053e01845a680910336035c06a80c90cda19bc3028b53169e160c230816520a6057c12c8b3d160a075c117824882cb2d345a7846101aa035c33686050b062d4c59f800915ba066c13080e302ca2c12130c29f00c2002456e894f045e05c459e424981c614a2051c0a3002218c431381ab06362e940f1c39d063d05c60258f4682cb011c7a340a39f2e004406a80c90c62189c0518b7517a206ac18d8b3105da05c40b281af179d05c63378b8906b2095411782cd205625fa0b2c2ed0cda19bc1928a3d1471028e00880d5019218c4313866f04c20c6c0b8905302be095416682f3035e13b406a80d70cda18142c1808d03362d940b28b13014625f45bc8bd517b608bc02f829f01c6170a0b8c011035e18c43138261063609241f0801102e20c8c17982eb01460c940f14323837a0b345cb417182ca0c8c19281e301460bb40b8432397160bc62258b0884c306ac00841e38cde078a124c01101ae0ea20f1ca3b087a28e20b8cb5705e500460088f9682831234785413b81e604ea008c01102e211f40a041718cde025c1528259004e2c8a0a0c011012e0a94337825902be1a14063813b02810596599844b16050506004810115e104ee013801f00fd04060048af308962b5a008c0111f2e04ec5a381010755) (ReplayFast.packedGroup 6 0x235e28c852711ad37fe09a8dbc9b8f00b41104d859746150a67bc1590126025404e8cf68c4b18946c1c76d092d33ce0ac875e8d3b14cc34e4c0f8bd60d2c34c4bdb84120a2a442c093012e0a2414185e917b521de1a28093012e0b346c2484b8f0e416240ec82903f62212352cd8b019602fc04c80930036025c0168f19044220741ce839310be219441486a50406212c43b8891048e21ec21e8d1304ca39ba43bc09710ed1a961c9839d068e025c352801b005a371c2f4820890ef33cc43b83251c0a30fc1188e1690ef38446c782ed1bfd21c621e84f08933122c24c481d819600b41108d8b10ee207442f801b017e3c643ff8865105221ec0ac8135012a360c607821100ea222c3aa887090ef21dc76b885e90ef20743ff811b10ed3b5e40e88650056006c0928d8b0ffe025443d8159026a34c23e3c64b0f8d3b5624484cd093137d6285864b026a133408d84c51ec612626f2c557048e10f42e94cf38126025c04a8cf31bca097c6f34dc78126025c1ce82829b17032401581429b0b179c1444bdd8f961e6c2b6489d919e0d5c44e4b1588d22c525edc01b005a082259dcb3b0ba11ca6335872897b33da43f44bd796be125a5e7c2ad03de088a4cbc2a7179d264e4cb83c31325185630a861f09851ca62ee82470faa1ca41944bd583ea07dc31c4bd38ef61e2c2a14bd1811e0a4482c4bcf83ce088a5e5c0f5073a0b4a5e4c09108d61e425e3c23d1cad2f1614f81a720152f0e077826f204505b60d9833302d92f06320868e977f03d45dec1ad01b52eee07a8bb9835e036a5dbc47d07e90946152826b03d209422b8c5570ae12ed62258bb38892333a5d8ccd7029232fa5d7d05f09e5186618f865e85fb03b466a42f585ea186417e47e18b961f825d6c41d0826373a5d5c05502552e9e0ce80fd02c12e96361809e97471e3c3ed4ba1812e0abc06d4b9f856608825cec1111f192e6e02c80369733076c13186908b9b0a4415f85cd0d212e5e238858507c92e4e0d8810b02852dc623a8b70972306cc19982af06ed2e3e1998734971b09f407790229717064c34046a5850a0a248398197030a09fc35286c1064a1a825c4c36105b20cd25c3ceff0d192e162aa856e97071224264849897031e843ca4b7f8aaa3eea5bec51f0eae2dee2a18b798f1e1fb25bbc50f0d012dd6328865c825304b400e812896e70abc1bf4b71876a0fc25b5c7990f652da62f2861096cb17943404b6386920f7e2f3868087ab0f5401083de96c3196c314857a96bf1db43ed4b5d8bae1f6a5adc51b16b313ec2a1432d869e0cb25abc7cb0f6a174a5a9c78b0a7d2d461e68f5089eb146c27a4b4f855e0df25a4c55f0aba00da586c2c916192d1e1a08680965313f45944b438c0217fc0e24b3d8c02036a0e2c1c5037e036a59dc7b50f952ce61a58388966f1d6c3bf4b33859a1832598c63b0cce1f52597c091011e2caa596c63b0f952cae2ab85d29653122c27b4b27812603b406d4b23803a080a590c3ad08523cba58fc0531fbd2c76192835e963701541044b199636067458c4b1b963636140d28df49637068c0cf81a71b152c660d0819f1b8d2c5e11e8b15874e1034356c3e50d5a01ea589c47b03521c4c0e2853296230104072823d083201ea585cd2f0b1a3492082c1050352060c0b64b0780a6408a582c1ad03a5181e303868096072c0c232846f1da92c0e77484631dad167e2cc859f0c7115962b2863895f7144c3404af987720edc31c4af7811e0a6c7e842eb811e0a6c19282ea95eb3ef410b4af387660f5a1cdc39b0d012bc63bc877d09e12bbe78d81ab003a04f2576c5ff0d2d2bae15480f5072a0b4a573cfbd04292b96216808295c71adc232879095c300c40924adf872e1a0256ec2e5205d2b6e20e807915b31afc3b1848495af06dc1548391060a0dda561c37d06fe0d0c5614a4585320774047806120164164819870d14892b5615582d284c3019c1304ad1853a402a566c04f1fbd2a16077805115092b2e192819f02c12b160d681ca95870b6479d4ab98692179c1454a8584f6408a53ac1bb14e92a0e23d83f694f70a4c2c385f094eb0adc78f4a7388f60fd251cc383147109fe140827f0d0129c61d68f2e94cf00d41ec4a658cfa184252dcf4b040529661d683f694ab14344864a45842a093c172832106ed290e2c183f694831a5429c4a3d80a23f7a51dc04b1e3128e6172831e946b0e8c1f2498f87260c7a4c5c0471fbd25f615b828788fa036a141c2870cfa0a0a4a7c695056e0dfa4a5c0ed204524ce0db902e92230c841c18376921b19cc3a18388918b06540cb868087670ecc1d886388fcb01443f248ad80a202923f2c28120451f86148825d03b64084125404980923c623efc7db0f1e14fa022c0e1008a09943ec47dda03e027a398c04f031e029218cd00f0e610c46188862d0631029e03480a68a6b069c29a46dd88e61b723ecc08b1fe514a603085288b8701842e147d78cca404a0abc46902ad0576149815c8d47018c35147d1811e3f8a3e7c0551e7d1f363378f4889cf118c27347c180aa080a3dfc6651ef91ef620e8f3080f7017403d407780ba01da03cc05d00f101f602e807c8bab199c2ea45d38cce174a2e8c6670ba1173e33385ce89eb19a427a44f18cd213c22b8c63b0ae105860468160842b018410a424b811e092a0b1c08d02c5)))) (q (q (q (ReplayFast.packedGroup 6 0x20041ce8db49003009400c812b100201a40328d57028a3172400cf31004a00640958065004e200478f8209168a05141168d4c9003369c798463f8fee131c32e863f0c9e20047aa8d551142162475848a1914223044688503091204d4704480f8ca20c7432e45418fee1504033806510da3a844158407080a3094798882b080e0194202806918ba196400c8027101e3c7c1048b45989208ac1ce8c76901f0194415840500d2101c62e8483101d20ae035806900ca390c6298ca9105608bc1198c41168a31ba415c06500d6019c4158c1a9c8701ac033841f00ea390c6e94ea18a82019432e88011eaa39a62038405197920ee2f486808fef01ac033806510761fdc7348f83086e196c402889b100204d46ef4e699cc620ec18f8e689cc7194432d47f7907615043fb806b00ca32e42038ee0842742f435b82130f21381e24484969b1b12d46c6483b80d6019421b883a9bb7381c11b8e409b4f216c1088886988708ac1168c72917308c40a58d42913f305c0a38bfc8fef200432d45418fee20042a0865a907720ec26884d3117120ee40584cf1009203e44f821111a1200606980cf18851fde6ed854100d2019c75087f71bbe39b47a3831d1e6208d477947f79e8e01a40338e631b4e15046ed831d0df61fdc268889f11a2084441d47f78fee203c4004e63896a150475081490fee01a40358e63046a3b92750c06b00ce019465c8c23096a329a6edc5411bb6019c0358eaf1d4212d46de4ddb81a6033c6ed4e6981a6033c7578ddb8cbe310e32685368a83034c06785410a6e310a6c0c025003204aa621cd810ffa033c06080671d5619640e9831d1bb6310c7984dff819e03040e98347039936063fe854101a6033c06084e10a6e35546ff81d3073a0c746f18d811049378e0338065184632f463a82331e6136066aa80671b0208d46f14dff8ffa033c2a080d30a6e2dd44678e691bfd35a66418dbd028a35a26ffc0cf01a614dc0338dff114136066aa80cf018205140e9802500320c74798812b046a36026aac06900ce0194012801918b6369c0a2812b1aa939a603580691dde3b742c48e68970f2e1c3c44f5580d63a827a9c3510f7e3d2e1c387ef8e861fba406c22b18ed150646b806b00ce15047a3831d101a20d47a58f311ba237762068ddc9e97019c0328f31183d39ae78f83da9c870c74798480d91ae15047a3831d0c9a2034621c06900ca00640138c430412080c78f8e43196e315c11982cd18e1390e0348075113622ec1088e6b047a0e74721480d8c9a01a400c8027100a2004621880d04123d2478f8e6b101f08444074f4980d601a420682351cc12036035806900ca328c65b8c570b1216e44078f1f101922061a58f748a83235c26384e10a81206640c87fc8a833d1c18e854110e5211e44088468a8321f428185410f1a1dd442d8f770ff93d1e0678f3f8182074a6afcd5f17fa08d46a74e09898a3d8c24b4b458032009c5a2831e988701a40328f3f1e8e382411a8c429e8f01a4032822f0476315a79fc06900ca32dc735822d1c693cf640783e310093cc63fb882b826a20aa793c231045a385278fc06b00d23c5e2ad85ac9e231dc43c44f0f9e323c2600f82209e0f0a4c29446a38d46085a39dc73b07113c1612c82531e030b6477ec341066d3bde0d8813c9dd3076476bc2a1042d3ace23e83f09d27035c06381d2959f0acc5674e73875e111a737c6550d3138160f982209beb13b40b345c9834e0a8c2e44df380be069482c4de587260e6419a484b877a18e2387c29904350af60878142849702442e581dd0496085c42586fc84970af4125870f10971ce42f842bd857a212c2f84dc18f961ed42e74dad8f6a1dfa69dc13d06352e2619f8b889a6323ec4a1811b141d206640c811b10e5220644081fb104933de6a38d49096a34ca21fc067087d2bd60348223005a036a464c5010cd20b5c0ac8f668ddb13cc0bec6ed02f9230e326865a917f19bc19f8680916717e4454c6530d2d229e1e2889d8aae15b244cc65506ca1a6a42fc1ad174121662ad857890af16cc2aa85df0ada116442ac75d0f39214627d851b09e1213e1e483d1006d0bc600e82f0904317840fd82bb04d1207e1a88388902f014c05548139c7a393c2e58e58901321dc3fa480395ea01ea3fdc5f90c111fd63fa86a50ff6197406680cb0c9e193479188af1166230c45886050bda3aca3fdc8991b160264015801b012a071c40f87fb09be229c09388030912046c09a8df51a6234ec27688a88ff71a9444c8d8b019a032c32f864f0c9a22bc30288b3116217b46e0813510051fd63528d8b10be204c0e387f50ff6197c40488568ff7205c04c802b0036025426f8127109e1fec244811b026a37d46988d3b09da2142404c0cd01960324327864d10aa18141c088590bda0d5c74947f58d4a071c6c588091042091c04b87f5026a36b2404c6a519ee1a9444e8809048e232244ec34b113a193432f854d0d35202616b80cb0192025c194872d0ed239cc1c0864d0cbe137c45f88091b9b142c08d8ed48e97194c3a54db183f615ca676c5db1bc9204e352881311ae230a674cdb119da11246744db18896113c6e648138d4a217c40988d78c9a1972409c6a51b16033406580c9070214dc40948cf8c9e1972409c097012a37cc7478357064a204c09a8db09187235c461851f119d) (ReplayFast.packedGroup 6 0x3b5a2b8c5d90ae12b3e0db8ace967f042c77b4ac986a21efa4a7c1bb129d1b4e2818b828b6302340488b4d1e862d2c0478b4120ba2cfc5648b550c5e189c2d846a9819e019403586cb01a619b435485390da537760da8ddc84e70abc1394faf836a1c4a38cc2ad0e313e6613b8f7d1f32408a7d0c3af09593e6600f802104a63e5e06c84469f2316343514f7d818a031c1298f69806a111a7b3c47f0562036a2d8c58d0b6222227aac47b16413d2633287ca9e8f13742a84f3f8cba196c2d485a705660c0c23d8b210afa2cc60f38220965f137c37d488f911e13fc43c488f8bca220c2eb888f165e1ebc5984f3d8c56196a798c3651cdd3c7e2da81fb0bc22e12772c2a7044d08fe11f8b850e031e5c3804ee1806200741044ed78602089275cc1e704493ade31a85ac8d5b0e7462b46a38d5a1a8a387c1dd0e1d3a061e385709cd7143c2544e698cae0fca730c40711a137fe32b855b0b4d378e79d826b0f992e9601d8ba49bbb044c7c64ddb83b20a7c10a498b81d6262a0bdc50102f5374e31c83b31ba3158c01b438187020dfc6d8c33f1e751cde0f78736974b037c5d280768fef376c11887f69b4f179c1694c5781ea072c0e982d3180b14445b14b45854e088a450cf350395221e0428081018e16be0108f2e8adb177c2b645258b1a3b5a0f0c1e10a4a019c03288a1183d149629281e100ce101c6ee41e18a4a16bc2008407081a078476745af83c23b82204c4fd0916125a0f0cb4507f210242d7852503c230140a28f3f110e127c1fc80651b4e378c2a684bd1969221e014801907b6221c32c8f1e910f01a40328f67110e162462b4c058812149460284df1b6130162d784090cb20fe42928029003230126d8c4bd0a8130167358f3c974707647b44b458a4a10242d78f31168a153403284bd1cd12d1624f83f91e7e37fc6d84ae39746151a139c32f04e520ae101857e900f0b945c847bd8bea0e443de47f18716151c342c78f0e81102620485248b5f16bc0328b45190116be292840d080e3ab2292c5af00d61494751841f1d3d14962928f910b5d14960f085af180a01ac034805b105605143f88dd107263d1c2a68ae3083e39847408edd0526039434281a50d6e1e44292880695c70514035806900b6399476f8e831dca0a4c0738685034a2b8a6e8c82b00d601a46e88e651dbe3a0c75c829301ce08c47aa4dd180d601a420f8f491cc23a0475b829301ca3d52415c06b00ce20aa602cc0507f201ac6d388d191a2104c20c8ede980b01ac602839d1e8e153c1ce806b00ca1b2c06880cf0182072c3408349179520ae6e8841f1ba51fde1168e188f7b1a0c1bf45af80ca01ac65185af0f7a32922d7c5af07f200a400c84df07ae3b822d7c06500d631f4032806b019e030465181d3063a20ac3fb41e18b5e0784770c06b00ca3b8464a8ca3082232a2770c0651dc2360464f4ee187fe0fec7b34d81880a3b82354c06700ca12f435445af9b02106420985af00d63b7a6c0c5af03c201ac468cebf083e3b12355c5e510b116be206840708023b3c0f0c1e107f200a400c86ab07ae128c2d7806507f200a400c83d70946234460346ab80d601946c086aa9e8306147ef4d819b0207860f08f41081201ac0328067194a12cc60d4f419f323e4279fc0d301a200a42238ef39f8e0042204c06b00ca3e647a08409080632da204c06b00ca3d0465d41e187f2078477984091f2e101c200840b1efa3cfc7654f7d83c23bcc2048f971efa3e827d6c1dd0a513e9614c8b989f43102c206840100120fe43408da71da13e66205840d080e3bb27cbcef308123e460358c049f170a648064f55834613aa204cef303c20fe4035806508123d547c88ca51946103c7c58c949f2301942048f5507f23e4465983fb1f16326a7c8c06508123d541fc840307fa32647c5cf3f1b623df60128019032204927bbd033042d32261bb8c889ed308ac7834f5581a6033c7ff4f3f8052006425283d6881301940358ca71972102465e4ef383c23bcc79f8f551ed20fec7bb4f3187f23cc27bbc02500323e640328c9e8d9b1c243664f6983c23bcc79f8f551ecf019465b4f5d995a113c5f94f5580ca10141ff8d8119313cfe77981e100d601946518f3f0822360464a46158c2a164224cc4fd09313cfe779806500d632a2779c54100d63bcc20984010a9a3b72779c1e11de615026c0c4a31b013cc6014801907ad3bce01280191f3201ac77984070a9a3b0a779c54d1d993016602841d083e3b8a602cedb08423b7a0f0c06b00ca0784355cc051aee107c6bc41e183c216be20385ae83c30194605854100ca3bca0efc1e103be1aaa779c54d1812100c6034ee187fe3262757c6830a6d3a862ab85d90add31762ad857a901b203462e4e438aaa15b2704c29f09d5378e6ff86808b5f10346be45ab8b5e18a42d54db588023a626d8c02900322d941ec4da7805200642f283d89aab034c01484469a9b18fc63e4b4580d6019463e8405190923460358065181a101460248c18a06150a356c015000a1ab22a0c0cf0a823cfa450c06b00ce01946128405183515062a087fc901717942bc48018bc236c23fbc483101518fe20384131d2915063fb80d3019e203c2a084e10c7e14cc6aa463f901e1fdc2a084e100d6019421a83bf0c7e209432c880101a6033c1ce85331bc5200603382350462)) (q (ReplayFast.packedGroup 6 0x13ec33387d51eda1f2c3da851b09ea21440aa861f0c2e174c3eb82432165400e246900282d3194416c834302d13e8616c836f066d3e1e16c836f066934ee33490a482d30cdc19a816902d61cdc69d4dd38cde00dc16f8dd29aab147c7c3482b8efa1dd47ad475b875e11122eac7750ef90eee04c85d51aaa1d6c2878b29204a111406c80d7006a00cc01083bb075e3e8412990bd095a0d0c0c190d28eb7409423c875b10ae111441589c9144a10ec515863b143a13ec3348fcb8faa3db477a4b298bce2d1a42bc5d510ae2ac628784df0aa1215e81288570cf640c242bc5d5204a11141dd83af094e138423c909b1f96175c1de8f431fda3fa421d90d51652436c55888570a363ed450283c3215d2ac628284ff1562410454b4b29a1762ca286dca012082288a7e5c8bf168e3f2a86aca2d1442435451450d986a21d5a86bc2a70c15435628f8fb4a1a7430c7b08ac30c5a2bb2862c6452189434632b85630c71433e28290cd89fe285a865ce93204943262f38578a18f05547b050c586a21f5a861cf3b066e0abc12950c1943213ec51050bd8a1e071c7d050bb8a0a13fc55950b79ca208c464050b582aa42ce1a58338a15b035c85650418c86155c2f6904107c616cc3d987a50b2142c60fd8972a15b031c0e550998a0a14344a0482b8bca20aa2eac5d52132284a84dc5e50c1142668128fe9088a0ef423c8f431fda175421d85db1416285450885271f6941a633782d90ca218e22bfc57f04a52cce2f29025088a11e4599882aa09b0b6419e4fb5a0823ed485345d5a09a1752832c5e10f6d360e6c1889c914f0f144538d839b061e72826cfe9204941162f2909a8eb7179c30445d59e86426c2f29025088a11e41de83af0baa3eec7f6875b146628745158a2f140e0f1c29383e31d851d6e84d85d5204a11147a183bd08f23fb42f380d9006a094c21d85090bae179c2f2867b0aa2131c3ad867d20891d6e51689bb143e14241e3848b092e1dac3cd875b0f6a2e0c834845a8bab426c8128445004217941d783bd08f2031c7a1843b1fda17542848fe121593bc62638bd68bab426c22283bd204a11e47a18fed0bce036401a8253004217941d780c70cfa175c21d90b10a123f84778909910ae17548328a0490af285c50d885713fd411631e90450baa26dc8268a28a16311141de902508f23d0c7f68509004217941d780c708763f8459450af89063b32856ca2b144a28bc42b8a068aff157c2bf50aba0521a32851c5df213b0f1c5eb45d58916199c31e85590bda190482085d50f661f9c3bc90a30d1d42662ed8b291de242643ca83c7113942667b687af21313bc65108a19140628a428d84830bda3bc2594ca27145a28c442b8a088f6317743ed45d58ab2122c333863d0ef61ec43e28b29213a1752854c15504863cea822c6671362411450d50a78bda190434650a589162f5a851c34b05aa0cd284ec2432139428608d8900a13b055416a8f3aa13740c48125099a082286c7f58a22a12f1a1c3da826920a6173a84ac5eb0c1d424e25e8cd896ab03cc5aa4b2b84862caa847c7ab0e994086810879c97130b645c483610ca20c7439b8312a09b1424333904ca117158c3c250898a3e1a327ddc67b1f75420626388c2a0fb15642f68fc4a0e341c4308507ba11e1842261c78f0eee1db432184890a3e130a3e6c6350f9941e616c8657062d41d63a18b94a0db1944272865a97af18f45eb506b826a05363b786e1029940ae81589faa0d3098c59550658b7225da82fc64d0d2d4176326905789c6196a829c5eb209f0ae4307504d878e176c31e87db0f922d5c3ae879908b6098c5c1484b8776212a822c5dd0f961ed48204dff98ba16ac3078dff1f3520ae01a802110553f2e06c80c71f9541062ac85ed0b9d40fe04e845aa0730ae4308503788f2036a81ac33f05b20d8419b49c98bbe178c4e44fcb85a63f2a818c4790c1120ae1de83af105540b61668610a05717b44fb50298bd61822810c76d0935407e1d78f2d088d215e2418856a0370dbc32a869a96bf2d7c24d5019878e381a809c51f1b09403623a8446a013199c2ab85d9200b3ca42b74dc18cce155c2ec8dc0968f19bc5a350038a4e13c2800c5191b092de632185270fad14fe5bc853e9fff2de47c34fa1813200dc0928fa09ffb035c1bf4ffb8f661e6444e4f97806200cc7cb82589ed3035406b8f688d0b1a141c54b538ef62d4a7fcc033004204aa595c5d916553fde32283510d1d3fce3b6879c83ef07dc0f4857a9ed33da412c4ff18362042c0b74fef8ab63fb632785a69ee704d47b94feb89162142261c49709860fec29f4f538a4e3d4a7f4c64d15d93f8e2458b291ede125a7f0cf1908693f762938e8e9fb715147eacf6d0f113f4601082089f9711e43064fc781aa074a7e2c3e30b2117562ac85ed0ba915fe0f4857e9f830f147a64fbb89c615427dbc1a901b521b60f0886c9e1f0ac43074ef783de0ab412c4ed78c9a1a6a5abc6670bb2155c5ab4e818cd6199c4f44df58cca199c51946ed8a021bb258bc469162d2bde0cf8af685d7067c17547d981c21f626c0c0f10109215e1e18856978b03a41624bbf80c22f1258ec29b1639055e073815682bb03940ae4b838bb23a025aac2a71e1d2d362068d80969706846fa48a78bb2229a5a0c2a9177d13d627d84f48fa30a6c3e841f183e2) (ReplayFast.packedGroup 6 0x3c0c3be877f0f3215c41df83c3152a425c271845708623d0c773468d877a0d0c288868c918f13f45454269a28209a245ec64f20ad184e30984ff0a12282a30dc3710c021a62309c64d0c26186c246866913924274509461b891a0d0c8988155139218ec54746139392184c46388bd0cce2aaa309c343077a43ec59c85170cb6184c4e4861b1685184e1de84e314b6272431d8b570c26199c8828a57153224943b98f5896af27245a1d00114152ce65a18696966f0dc486a83349537144c2544a8b8a4e2a2a547c66709fe42ca546c5611ba12a2e24687db16f21e041a5904109e52a26321813515922a1e82a84c495031d9c85544f5891a13d24ccc1fb13311c46388873c94bf0f1c8108b8294bb3fec8a148578c96189227ac64b026a146427a47cd89c22a6a2eac6010386036a2e9cff3170513d62ea84f288b32cdc22c43bd89ea0ef43e68a2089eb0ef451283bd068613d42e98a27142e18ec24685271e151f56321848d0a4e2ebc7bc44f5877a0d0c27a8a5d05b205a41a590cd0faa176431d8b79142d1f562ec86670c762acc85d848d0faa10f47b6885694bb0ef431d85d909ea27cc5138a1713a64334483c35116f1215e27b90a916ad214623d85aa8f933b5c89d853289eb296c267c31f11ad0ef61de8b89099e1f3427a8a2d0a3e214450c468da242430a27ac63b077a2e2426787cd0686241c332853121d61a3428988bf0bae14143db877314ba18ec33285050f6e1f9c27a90a710ae286a346c6650c762e241a1850513921edc3e487730ed21a3487984f58cca18ec27a4a5da1e62872483c63b099e28cc50f90eb02811d4e3a9879c90a328ac4ea88fb091a3d6c3b9877b087a214242bc9b10eaa27fc102897103f616e471d468d9416132480c43bd8f9a1a3428289c9099e37d41a18531077a2864516851f120e28ac21e88571799241e1a187b7215e1f9c5648a5d0ead0ef65458a8d150210f428f90af179a3ed48128f43088a11e41de8fed15111a363e684cf120e13ec31d89c91bea0d0c5438fe30a3642bc3db87e7159213ec31d87d51eda1edc3f3851b0686190c3ab8a8f1dea1d7c346834b0e6e2ce40aa85eb02d2154c2aa833714be18b42d44fe389f618ec6fa87d51eda3f8c51944f58aae13d459cc4fb0faa3db43db87e70c861d5c3af8b3902bd2a1e31d8a870c760d0c85789f896730d2c0aa82d5066d241e3e684cf1bea27c450f85050c7627243db873d0a3e43144838b3902d12f4e27d84d117a63bd2483d145120d2a3e3af90b50ead2a1e54390db151d451e0a28db294bb0d2c0b48a5c970f2e1c2a1514589a236128a1c5570ba1450638a879ea27f13ec83a513d8422164a89dcf7508fe3b5a2eac5d5098936b623b85329247212c22344db9b5a173a143c06b050d133e3e684db1456136c49187cd0a0a280c50c8483087a133c5a944db8a0a136a7e5c5b31709136e49187cd13923f2c5038a1d0c7619a424184db11fd3f2e3e689c91f96120c333863b1186131c5714fcb8f9a248c7e589fea273145c59c8ed69f97199c31d89c91f953f8e21e8ef4965710f41e384091fc61dac0aa87b516563cea89bc64d0c31248e89b892311861384505513792461f3428188c3098e28744e4866720032864555c3c72201248e52d87cd139219a427d90011186138489b8aab124618ec3b887d4a26f283c31d90db891a436a800c9c92002230a4e4c5db13914006263863d09f64002415c48d105544c633790c31e7600c4898482b8a3220ac3af51358c2205c421a513395f20fda898c03509262f52804c63b201144be7f985729b070f1c6c15121803e00c4890512d856a3812895c57900b2080a869c66f21a5246626784d11231247626584cd12391ec633387b09e7f156c79f51298bd6145c82f469d81b20ac434e48818bd62202893c5d51de942ae3f390aa8f9b0d0c3378b65030e1f3283ad0750ce544962728660a247007c018812aa24304ac4a5511f8efa1da420450ab8c86147c855511d8a2e0d2c76b511b929629460298198924729444919119891a14647ad51178a2e173c2f5905e96e73cec5b98336a20700c401a849294b70dbc0b447cda20617943e6857b00b2296a7a6c3c11e993f2e21e8fcaa22b0efc40551138bfe1822888c2b50441443e2f28c5c954f1424553510d8bca160200bc6e9002d442e2ed85e31371252e4a58198a213007c01a83d695331d9c3db86690c36199c54c8496a20f17fc2994aa78a0a13fc5534a9987822a62882c6690cce2aa2881c6350abe430a1c3c2bb070d44062448bd6900b078440250ff812a008c8744fe389fa3f8a87ed0e1066943ee04a802d2185174e3268363217a3dd423f85330192174a87cc48316a543de81290f588ee11e482f50f391fe2764877848d1eb543c63348667143943be28c8a1ca1db133c26888f2a1d7147c28c8a1ea1d30cdc19c809721c1439e04a80970671375e09a8dd6a1cb11fc78e50e3817e03240e950e185be0b8401b50df812a024c0cc50dd833203b40e950db8a323c2a52bc6690cce295a2e9c1b50ba543561588698a1a70cd43a38638a17b0d8c34d50b38faa3db478150af887a13d2800c66920012d4e28c8b531de9136e26d8ae2a083055419b4f4b8c56127432d468f9e961a3a3e6c5790f9a1602818c5ad0b52185e23e8f2e8ba703540dd8f6089eb))) (q (q (ReplayFast.packedGroup 6 0x39ec1158e569db33b6411c822f1c7d3b6670a82331c05207e1e1856c8fdf1fbc40f4e6789be196a72fced91cbe16147334ed98b12161c76c51538042020a8a8c9d503f6269a6e3cdc701b544ce01f9132a29f089c111830903e5453601d809e857f42e415f513987b200cc0925133846e01da86ec03b00f13d1e00e8f46a15306e481747f380b200dc1e587f2a073023c0468cf49f530a5c7d48bc48b9b076c12e85cc9e8f00cc1ec4999806a00cc4cc4ee9811e0a4412e8faa97b30a441624baf91f2147c4804b5983de0ab411048cb83564372449c0f103a521f623a83b507ed1eb62c38ee90dfa1eb42de48738bba17c2430c3af1e4919e62f3867890b70ad411347fd8a322d623f9c05904151fae10e82028f8b141c6c247bf8a1e3d1a3d3c76f0e8640e41c545418f4e1faa1d2c059175d0e3e46184c70f6e361439e91388657179c45f42f98c8a2f643df412f80ba04ba0f2c09701260a0c411411d82c642a403c411983e20fdc89980350612089202dc38f0d01005e00b88c31195005e42d864b05ca232c449887d01a2033c02d84c70a82145c29085190d360d2c3fe81350fe621b427088730c7a140c244914d06ee218417c866b05ae1c8c3e289150ece1b4c703811d023604641d2832b0652058c0f28016a29b224c06780c1217a074a79bc5e71e6d0be634d90bd0696218416b82f8a297039403d485b90b6033c069853290b7232c06780c110b622640e951498c862f643ab48cb919615028a2c7ef1685450e28287b6a2830d0c19b513785ae0bda449c87d0a82193428f8892a263100476748cb90fa147c465512b8a263d5a890c3cd1015447e25e8e54a20b0b5c1a682f6a20304d46d4509d8cae427431a831aa1ff0f3442c50fb85622f547824ddb8b462aa203fc1d900fe376a5e2c29717892c760cf8b1c9607145c58145cf8bb2173a879c5d92285437e3368b64913b176444e50438bd2410a53bc66514ed084e030821282bf19a40af453580be14d236ec2a30db91b6e02f86da97170d1c5c548b9845a22e279fc64f1e7d436e209804100f13dfe0258f7ea0cb18ec83250d58c7a2d7a866c5611e5d3d363268697056e3b5a59ec5091e990f5e02b83d6966f1a641588b37067204440b74aed8bfe2cf2296c52d15d943161cf90bb85562eea1b4c36906ce036a83dd07b0c1142d6315862d02292b0e1a18095012e03240658ac321fd03ae0759022a16715741e585789a7713f469d50af869e277a854cfd70d7116862d0863892070d3c481509d8cae16b284bc4911f1941562228010a087157c0ff857a9f8f03147e35041a04a0042815c03702d643a2164c28b051a0b2412c47df8a3e1f7a7f5d11f1fd5408621e8970a033091c13350018cde0d0c16f4ffb92de0f044b649e18a12278253bc6690cd629da7f1c1ad1656074a709c095012e3cea68dc34f070d3456545860e975f02645d74d079a0e39c468d82631c39341e683825d04ca3452683cd0704be384a7dac04b01013d6605f80cb05a535b606c8d6c9e9f091c1944f27809a0202781c2bb04813b9e5458ad49ba317942bd4d6d818e0b4a646d0430d8907ae31a81eb225531ae0d98f8c964700c45914bcd80b215e25d7c3af006d2e261ce861097070b341464b0388d62c0a5b9c44700212db6159822296af0adc3024b43869e0e2252bca571ad92ab632b8aad0c71261e1a78a3692ff261c5b6897e937b26f461e8f271c052ce618b810f0c712cae06280c306f92ace202841f18f92ab616d8aac951703140638604937b2a2c4de4aad85ba00da555c6050c1d261e1a88357130d2aa615a8222953343ac500424b8542092a2a3c4830a8d2a5621e8ab2951f40ac4fc4a8b846e08ac6274a898cb61984469c651063d232e46985191195296e6428e7b0462395a52bca571b89244e1a6891294af05146464919899224624dece3f1e4e31aa4ccc2e3076504ae02b812a820f041c0848638924b0b741894907835a0df230cc6191c7e08d463547d584223d3a30cc233047a313a16fc5110d0106fe23d843682d31a343ea81690c5a0b6430c4169877a0b7c3ea81690a2206fc7358f4b095d06fe1de8e63068606fc0c18b7288671b1c21948c7818a030c1bf42df82d20ef428883430faa231c48386370c5a0b7c254861b04a6060c19c4907877a14441a188c7066e241c31581830951241e1a1833521f60ef430d869b04a614b401381c4918f0dbc89b48578aa214b40e247d582d2137c1de45cf8aae173a309c5270c251a360e383bc8c2712347ac41698c2605a2312c31f0cb9184e1de81c7077a0d0c288866f0d021f546fa85d70c261a3450946138faa37d416c82d50c76155c30989250a12122c42b8643078e189242bc63b13b60f1c42b4613877a0d0c288866f0d021f542eb82d9124a13fc30947d5877a18b482b88c310da18b41a1851105c21f542a68b388fab006c09590de8eff2a2447f46138c7627bc4e78907142905a630983bd038e272431d83431bea05a43bf87d5146618ec46347d5955a13fc545477f9bea2aa4346c3c70a1244020b4c9c9124a1a346fa81550c760d0c3bf88c702d11ec6328905682d31ec40b4834b09fe1f523d8c527091a18ec4f784ff09e61e043f68ac90f6226f23bfc48d0d1a05541de834316561dfa492cdf51392282c2848b428eff155c4e28999087a) (ReplayFast.packedGroup 6 0xc1c1818469074e037c01d8d91209a385c458819d01fa213414d82451f9d0e061c081e5063d0f6e06580bf003600b4169820306150e0601180c9019a02fc0658dc703ca00ac04b809511ae0dfc32e862d067a050c29c8381046a39546cd84bd1c990e0606480cd0a72032c1bf8833105e21144188839069a3f720f2c80f1012008c06480cd017e032c4078dc70036025c0168095185e0d8c1c0862d0cba0e440f2820310520c2e11a823d047638020f2c0930036025c01682830a6e08220bcc17916d20c2c06580c90132203c0f286cd18ad0ce604b809505b20cea185c1790616033406580c9004602fc6e3864f1e2d0c2e2b481790616032c05f801b012e00b404a82d30bca30e4404838d1e76080c31a857a861715a404b80950616202419c833b072218b432e430b82f2079406680cb0c4a1934185860507b6328229bc093012e17a429b47f9906e1fe45f1825d17d11fe612f8263187515a65b4817887b7032c0668605005a08a4655858907b514de1a082888647032c06487f506ed0c663168eb68417330c2b58cce82f305e40f2c0bf00363c620edc097012a0dbc826417983ca0c8c0bc87f9111616142c4868305ca032c049801b012e00b404a88d70446082461b8c4b184e2f9462f81db04c6082c6288b1d06321f42105c3050d2a304c25e8c5a83cb0c8c0bc80cb0192082c0f288dd115e203c1be88b7069e032c00d802d044621041048c51045e30fa0f2c20b064605e43fc85890a6e16d406580c9005a203c1be8223108a20c40f28c508a6f032c064802d11b222ac407837d116a0d3c1118c5084170c8c0bc87f90196006c04b802d012a0b6419d820b1116162429b8853103a088c61b45378b6a20a2191c17906461fe21edc0cb019a1814065802d0452026462a80970a6e317c2c288da86470f6c2c488a301920264049802b0286204409a8be1064630721edc02b0192032c016822907b6050c60943db819600b411480cd019212f462d84b518b21534299430b8c9a18b4065802d0452032404b809507020cf418588a511b6237c458858906ae3142185cd8b019600b411480cd012e181418583db0a6e162445188dd06ae22ba29bcc4b0b96317a1edcc630b96324a185c0cb005a08a404c8c8b183a315472f82ed114505e606580c9012e02545f38179061618b432b8380861714dc1ed817917ce160c3fc80cb019202fc00d8097005a025418586350702203c32e820906fa2fbc19d82d317e612f404c8089012a32bc6198c4718b631d4234819d17450c2e0bc80cb005a16b418585ad02f22f9c5f7865c8a6f2f9c60d43db87b60324015813c87b7026460e809317c20c8e2258c1e85173e241ee417997ce160c3fc80990126022404b809502f2362c1458c1b16320f6c5f08c151846307414d846f074e307c03180e306450f6e0bc8d8b0516160c049802b012e025425e8bf7186631a4192829b07b61d248078fd717322e9c623817502ee42fc60543db813232bc1d38469005e006c1f283f907fe0f6464e428b8516306425e8c8e85170264645809317d6193c017801b051622f473383db089e321a145c0cd019214da0bcc095012e41344078179112e21940f2c34f10d505e600d802d0412025404b904d01262fac6158c6315d230fc13181e502f220c20f2cc3f019a00bc5b980cb019208e462b8c6c82f3032c05f8093012e20f4419882303ca15a415c8da71e1a0a2c0bc8349102930e64048c2f812e02546174be797ce1d2a19cc097012a0d0419c4c2f867e0ce25f3cbe711ad2fce0498c2f17d203a45f94c2f81c2038c6384be78bf2032c0168fe50b5520de5f38c3904ca31823fcc8370ff1306e06680c90a712fbe06580c9012e02541818380906f193c32e80930d96032c064801b012e00b441b880f041231045f78c5705052fbe0498bef012e31941318f59104608e463748378c9e160c0658097005a025411085ad0c6a20dc6d886a4906f032c016822118a6006c8c0809718ca08bc41b90111f1520de04b8c6503ba0254617809317de032c06482631f4a1f441908c888ff346148c185b50b6603240158837230e46240a1882f183604d43fc5189819202fc40781d2a307032c00d802d230620f28c3c02f003610dc8b58434995732ac2c38c52a30b2104065801b005a460e1118c53045e46061048c409943025c6328099194232ac2e58fef11b545fe01a803305c5437e289834721bd45f63368680a17342e4162517b92e628840fd89b2a2f315545ee517781ce436a8bac1e9074945ce85d86089f5303a47d4513d8c9244f28b8c85b1dca182a862c36322763b5c7ba833f21890286050828c9e1b19ac786516f86922bea59cc313062e06dc59c813c94cf007c533430b8616088279fcf751e7e417a8b6c5f9213542ee23f90baa26f084489b4e47918a17a4583480d9c8e20346244e479c8e08c41168e209c8f383411b8e46a2d70f7426e83d8a2d3017402f80631835459e072823d17b1459601a802d004e007c1a190fca2c7079c58d4a87a26608dc15f467f8c862a1c7bc40eb8cf619fc1444047808e03aa8b0cb73075e00428afc057094d3d9670384891ec90ca61ab82d7065121c62468870a2bb18f447a515b8a2612b28acce890b1239228abc29f04313e462388f90a2ab037c03d51058562096276cc6490422441273dced91c52)) (q (ReplayFast.packedGroup 6 0x1ce42fa8583044e2f3c1728b1d198d29ee5ac808f198d25f61728220916b01ac00480db17420a3c15982a9198e331466481dd12fa085c37e873914f6172c39a4523854208d422f847b08ea17d466c8cd519a6107c07384eb0a461212457c0e7025d211678c8bde8f5b03d466445bb844200c409f426181ea09821f0c7ad0b760f8466847ad8b76334466d9073198622d466a45bb8416336c07885bb199641cc0428cc3085a08e46648b550612196a2ddc5bb0416228c07f45bb99b6082c03280f10b7633640d7800908f6036c15a8a470c1d16ee65f85bb0966335a105ccc519b603c44228cdd0f5a33240b880851e32330c1fc804d045e082a3d6cadb19a2336c11980f1010a41cc1fc842b1986082e10587ac908b331466d80f1115e332456d8cd1150e0214839842b041644344224adb99b608cc1f0c5bb07c2335a2ddccdb01e202148398cd5085a330c2dd8cd0915f336c0788adb010a335421688af19a12b6e66b806519b6002485d8cd9055603c466a88af19a211f413088a5896632fa2ddc5bb07c2229255cc3f908320fc41d68cce950f11f40788065012e0ac406d8261035e32fc66c84b319ae10b404080210c2d25f600485890b0e33444be8cdc849711b41254a5b997e0c346664987930e03c45ef49878b46334466d80dd007e103411d807b0d7a03d438e8cc905220974160494999a621f466849118722253a348c29104ba2a1c4888690926f12f4468491788ce3352489cccb1fce330a484c06501e6036a057c0af0172118c230846508ce33446698cd919ba026443e90bb057a3322482c3b31735240e6658307197d237e65f8b3f198123761fd8ccf009a0fe404048db87ca23662c48cda911706940d0888b197d23460a18cbe908b331c6618cc90506097411c89648b7b06b462b45bb874622ac23180090b7615ac2de8589198a0ad4468847910892346078806504c2036c65f88b7835e424a45ac23b04722f7c4578cc89163039c03d45bd8b7a0f92457cccb0b76019400490bb19b20aac580839d18ae06ac3d5c4bd197d16ee1f08cd70dc6333c1d188ab19ba001c2c28b9719921d340b887ab041616ea1f0c0f107c2131c4578431010922be0268f1a81d303a424248ab880e100c1fd8bdf114b335c3718cce8b8f09742e348a3860e332a2ded08f0b79225e1818cca90e70cc41398de29073023c7d64803972233023dcc23319b51ea607482a10462101c7c84745835e336239acf4319a51c7e14980610a522e8c80a81d703ba330c12d8cc704e62e3c39a8331218516fe2c385211071166666a858305261484592846308ce11946688cdd057a3362290c001001a200a15ec583035e11ec03585a3198a336c1498233001217f406d8cd501e22f7c20f84eb19a60af437c44eb8122118459242bd99b633540788bdf083e168c66282330b0606bc5808521199a0af465f84eb05da333c8ab8fbd16210af61f48009046616642c1806b057a0b948ab8fd90d6e01ec01c813d021e2ab2290c0f108f61a5425f843909d70eb479242bd82860af4086859e875332fc5d884ea874332fc1868142800f0e8400383a91789001e00383a9847a08e45ef8353a0e6330a003c585080a118c00383e50e9a003e3d585be800f003c14b80e907420b042c2840508c6018c57e80070ec21ee480584850bea21cc28285210c860d4c3eb40078746333c00a8007052e03a41d082c104b6161420286bb20661ea403d82170b7a2f7c6628567009a0ea4661825d0e6e331a1d0c585080a0a5c07484630e361c5c38f90070e8a1d8c5cb85f5090a0e841d3851f19a63c9466c488b97263302442c19b205d21de66d822f02e2330a435c86b1936101c765486b87f6100465948659046244c48b482390462422131c86504c60974672486599be097c6c8485391d624dc08d89ae909b2ed46b9444f909a35ec2278cd4909b115c422c44919a521064208e0f052a3842420c2910536385a41ec05907b920e61508235164920de0738ada8fe311f41fb45078a0e1fc2419c8331c52395c1168c84906720cc11a822f187920ce701823b189d20c630c8a5a905f06d47e448239206241240ed0a1129120360f582048a6f357c29b8c0d0462355a29bc53704662fea185c80d10460c2c40e880d10460c2c61d482986a2261a411c80d047208ec1178c4c903b08cc61b46858d0a150a40ac3470251204620383fb193d1fd607980848fdf21dc1de46af8126025c55c44db8fde2b22011c43d0bb6136c278400980120334017802307ed14de11a823d1a9d008e011802f0036025429b880f119e0794352839321d114de29b90e28ad3098c12f8d428a6f0024066802f1e5e22f41fb43db8c7637021c0c62d0c6a169a122c507121907961a2833f0fe905e60a28d60819700ec3ec40c9881a2342004c1790012032c06481e5048a0e0462b8884870320a41c081e5017e032c169823b047a017404c80930112006c04b802d012a080c1ed8e151c36379c70c8d011c1e088c183830308d20e9c20680df0b06364470b83e5033a0a6c3574245905208ec11e83810ca2079406580bf0036025c01680950cba091429b82d304060f6c6f38e0f06060c9470b4537819202fc1a481ca848b091419c8864848b08ec11e805d019602fc04c80930112006c04b802d012a0b4c10183db1bce38646808e0f1c36) (ReplayFast.packedGroup 6 0x1d1418281630f7233246658ad707220cec16941638e8a0c14663810b1982058c668847b08ea11f466c8cd319ba13b42e5899a82c7335405d8cc50e8a0c1466381dd08be01840858cc1011a02d407b8afd15fe0c3c66e847f08f2336466981a109da0e9c05e82e90a521ba41d5858b0b1e2d2c0b18441064e12dc2e285c0861f077422f810b198202d400e85250b1a1bf441c874f0342139c66c83a708ee334a182c15f199a0c3c665830511090c3e187847700620eec12c44e788be031c1f284e70b750c3e0858cc1011a02d422f80bb198a018405e86e9061e33748059007018e03dc00e803119a609641908b4b19b211ec6688cd50b1a0e9c12683e50b772f7c1fc8082861f03dc018847f08f233641878cd282bf042c660810d01ee00c41a585bb0f561ba40af847f08f2237466c415f8b761d140858cc1069602ec662810f021a00ac0188b0102be160c2cf8cd119b60bac34f85a5833e02d401988390aa711a4177c44719a50bae0618233046a33244848bde82bf00cc489815f05cf3c94669415f806616ec48987450216330404680b5033e02ec6628061021a043c45190590e1a1eac84f86e9069603dc0188b0115fa16943028cc70d061a4c0ee8325163a1f4431c82eb02ce0bbc17385530bba057a489c10b198200cc08687ab0dd20d2c07b803119b2111c46eccd316960c9434f48a39146336423788db8fe23342451c7f119a23c942348cd28f5716ec3a2810b1982067c05d8cc500c20234087810d016a2c0405e87ab08c611846688cd30b3e21f23d5c10b1982067c04680b5017633140308745017a00ac01280c308be1d2617e80da8b7716ec3a2ca8719a91a7e2d28cc68b7733742dd810b1982023405a819f01763314030846d20b23ee434f86a78b0e336a34fc34b01763314086810b0062030c2d28cc715ba1c3a236c47108da25222ddc0c30b76195c81745bb8b0633740858cc1033e0d2c05d8cc500c2043c08680b5006600740188b010c72156c2d28cc7067a077419285bb0fa2093c12d85cb19a61a9c41c820719863c940fd8cd90d3e1a2c53c46a78066117c22345bb811a02d4807891720ed169612c8efd04a502ee45180ba8b3b16742d28638861f2d2c186c32104b10a6e061902e853300c411140bb8062088205ac0b5051e00c411080b501763374151874481770a6423e847f19a233643d58031016a0a3c05d82291602042c087830f061a333487d85ba81770a6423e8cd108f2334c1d3847f19b2335405a80bb01ee00cc00e802500562c042c18cdb080a0f943a48fd705360c848708b4b0b42044c660429b8532180c23f8cd908fa334405a828f00620964663829b199a2b3c3d54299816a0a3c012802b0062030c06d829904b2331c14d8ccd0446261c489429980560a3c01280b5006600740188b0121c20a6411185a18b36168214cc0330056009400e90e1016a0a3c01880c3021e044c65f82990b46334419784bd14823362197cefd0e6e0cf214cc2290c0a0dbc782904c816b0a3c012802b0062030c66282930532332466380b5161a094a05accc50532331c147803104b20a8466e847919a611f466883a708fe33640128cd50532331c1498cc9053e333405d80b5016603dc019801d00560c848708333065e33045a586e7200e378c66181d90d4e00fc5ef88dd11b5237e0d281a111bd229609e8cbe8a47161c1508235042e1bf43b187390a4500b601880c311a2119c5438583006a017c452802d198a07bc663808f053a41643c385f10b964034669402d914a00b401380c31732023c0488cc719a60a9423a838497330a8402f8467150e075c061900b20b240cc3c3821b05da332c66682a90f7922de1bf86830be922960168027034a068c66c8ccd08f62d022ddc29b198d16be20f8cda84bb030c09e420b8462452a0dbc08f04ba4052061c20b17be06dc1fc88b719a2035c06185ae841706dc66a88b719a2035c20e8413114a335a0dbccd5036e22dc66884610e6906de66a8a87036e16ec662819b041606a40d68bdf19823334046829f164a2e5e11a8cda950f039c36e41b78dba160c45b8cd119aa035c54381b707e22dc41d68adb976a334a543c5bb178a33120dbc5830b76331456d8cd7150e336c11a81b700022e6256dc8b719a216ec662819b0852336c6678235008204bc0488b96916f22dc56d4bc5853e06b466648a59642333a0dbc5bb198a08d40d78cd9084201f435d8bbf199a06dc4524b99950e16ec662806103363e9c0468cc1036206cc5cc45bf846a0a842df4b9b97aa09625ccc3a919992e5e43e8cd296ab19ec3084ae981ca1b761f08bde8b771b7406a85bb19951b761f086dc8e8b225c66646dd8e8a337436e8bde8e8b32fc3a28ddb116e33423a2c0c3003e3c645ef874503ce330c01f81ef198e023c574819b035a333414d8cdb19aa107c0738465025d16be2d7808295d32d5465f80c301aa2ba45ef8f19003e228c1104ae996aa32fc06a8ccb15d20c1c5984b5587c22f7c36e8cdd15d206bc0f38cd91bb62c6625e8cd095d3330c11d8cda950f06ac5d846dd99b6332c06a86dd198a2a1c65f85bb860e16ea36ec587046a1b7456dc1ab197d1b7615081af035a336466682ed04321bf439c86dc950f017c54380e719a92a1e0d68ccd054606bc66c868b08e606a4660808d0336035405e82e9213e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c83b8fd706b60af40b04327817633440398cbf011a067407b80b5096a335c25e8cd900be416422190771fae2b2c3e982bd82ea0e0c274424b999a055405d8cd100e6009401580c3057a0ad412582c588be118c3a4424b80e602ec0aa82bd056a1d1465f819d011a334402f80b501864164221824b097a336423f82c50d0614e2162cb1d06be331c1908ef6857b42d41c085a70c66045205ec1110226167205dc3e117be0af42c180bd05ca01cc65f80b50066009401580bb198a0bb46668ccb058a02b40d2819d02623364660847b07262e445a08cc71992077411882171fb21adc19342c5817633141f08bdf172e01cc65f80bd05da333405a82bd0b060eec1f08bdf08820b940618ccb058a33241c8837719aa2a1c41c8cc717223304046852903b221cc66142c5816a2ba41dd82bd0b060f845ef82311072331c0398cbf017a0bb466682e50e3e0b14046838310050b16574871f058a00347bb871a88830aa41578cc9198e2ba4118883881770f845ef83bb017a0b940398cbf00be00c43c28b590442336c6648cc705662ba411e8ccd034602ec5e8834d0e3a2f621ddc025015e335215ec033057a0fda1d3c4490e690c3e1998cc6857b02f41728073197e00cc01880d908be11ec23e822919b2335466e8cc5034a2a1c1f983f907c20e9c5ef40bd80e632fc01980bd08f611d466c8cd319aa12cc66b82bd07e610a45d942bd817a11ec66c8073197e117c0d28cd5150e02d423a8cd30122017c174876320b21e1c23e8cdd018e00742c183eb01062f7c66d841f090a147c2fa40bd806602f47974163861e333a085c2310416001410a40bd87f201cc65f803301862c041dd8ccd057a02b405c81a5033a042c66c8cc119920f84088811317be02f4662823107ee11042cf82fd02c63372220c0b50066030c58083f70b06167c10c8cdd0dfa1d8c39c84850bea14ec75740bd856602f215ec3bb199a0fe405a8033004a00ac1f083f717be160c66a8cdb16822a1c05782bc87770fe40398cbf016a00cc01281a307ee160c1f08bdf19aa336c0578a8702160af60b38cc50537168c3074167846a14842e1410b80e632fc02f80b50066059c15382a9054a33146668cc70346023c08587452015059e012802b01860e1205ec02b004a030c06d8073197e00c458081a5033a33646608b130222167411140bb8056030c05d8cc902ce331405e86f2849700c44be40bd817633240b38cc5054e01cc65f81a3011e017c05a803108be11ec23a847d017a416466c8cd319ba427c3c385cb0b921a2c17285f70b0608a20b3c073197e068c047805f016a0bb40b3845f08f611f405e8cd919ba427c2e4416780e632fc17681dd017633240d1808f00be02d401980250056030c085870b0e66402c127835f0bde33741558384817701cc65f81a3011e017c05a80331e86334c05d8cc505da059c085900b08c233520b3c45f08f611f45e88cd90496337205dc0bb1982044c0888073197e068c02f8031160216740b380d908be11ec23e822917a2336466e82e50497110c2e44167960202ec6608111022616741dd410ba066290c38740bb8e6a03dc0398cbf034602ec0b380b5011e0a6c0858cc505da14d466c805f00660fdc2c1824b057a337214dc47b08ea33642768cd2821702d40398cbf0346017c0858bd10f0e00cc14d8cdd0776160c7a18cd30b9617c21d5c2e504490a6e2d183f6817701cc65f81a3011e017c05a86e9017a02ec662810b8536042a19ecbdf061f2c4466d429b856a245c66e410b88be00cc012802b0186036c1fb85a319ba119c17e40bb8dd6110c38686e72066077417687d1042a0aec3e94073806601cc66e830f11b602ec0398cdd056a331408582b1198e007406282ab19920c140fe82e505350c161188844821702ec0398cdd056a3314030810b19820aac6648ae9060a036404680b5006640cc2a9900a861f02ec0398cdd056a33141588cc70556332457482b7199a03640858cc1021e043458085830b3e334466d82330b4901ce05d830f19920a941538cc7198a0eac37b80730b063e2c43b8b9717bd01ce1d586f701760c3c66482a7198a01840858cc1055233341528cc7064a0774086833d060a023405a846d20ee1104668858d0a4a21dc5ef8073121d110605d80d9077700cc1fb43ab8216330405d830f19920aa466682a5198e0c941538cc503ba036405a8033201e093c2e582ee861f0c3c6628ccb060e0a6a187c7b9061d0d4e574858d17460d4a1d3c5bf19b50c9e03e83f91e5d0c3e48b8ae90dba0c140858cc1011a02d405d80d90066030c1878cd10b1a2b742e1430f87ee3cbc2c183f916490c1605d80d9018a042c6608025005602e40d0819f19b2333453a83e116820acc66e8bdf19923314118830519a21ea466a43058186058e45a8cda817700ac0b180bb19ba09848298cc882bf334c2c1887c81770c3c0b1815f199a043c086803316022d5c2c1859f19a20bbc182802b004a030c0b180db01ba02ec66280b508d20f8417e88ab0d462f7a187c30500560094061816301b603740af8ccd01763314030810b1982023405a80f7006600c434a8cd90342111c669846b179202f482c87170dd23ee45a5832104b2331c0fe82e506ee0e0c7af82c519910c16015816301763314175c2eb19b5058e0af8ccd01763314085810d018e) (ReplayFast.packedGroup 6 0xbb44524007800e0ad4827800e800f3354034800f05720f845ef80c319b6002411e80db022a055c668800719ba050c23f822919b212f4481411599b6003c15c81150536334208ac58308be0f845ef841f001e08f457480c3000e337423c8cd3049a1d34803871d0ec203a429d81d30706459c1638cc704b61cda007ccc9001e336a07bc407116100b656c88b0801f00540618009001e160c0168cc501ee0454668858519ba11fc12e4115854e0f8408a8bde805b003c00480c30b0e162466e8cd105560a1a007c3e117be003c0348cc5046a20fc007806b00d2019c18c802d0cae0c5c06880c316021ab2016cccb001e00b403580690b5603440618911072222cc1bf402d87c22f7c0348cc5046a01ac6688745199a0a7c1ad81de801f0f845ef80c31602003c11a8cc519960a9c356400f836e337400483e117be030c125800f198a16ac15082190902036c66387450552023c7c58ccd206600b40158cbf03460bb448b8166805b0f845ef84190842333c66b8f55122e2efc66c400f849606dc66e80090186291c0078cd1070233541f08bdf081a002400a8b01150e0a646618f9b03ce195c4828ccf02c201043a786bf1161003e00a83ed19aa003c01c8f2d043a00b2007c3e117be335420f88b1001e1af2125c00907c22f7c1258cc501ee0a9c4cb8cc30e8a0a646688115822a335214cc3e117be00fc00a80c3162a334c23b825d99b212f44818936849706dc66e83e117be030c15082190902331c3a28f8b1fb21adc1258cd108e2077a125c3e117be2ae41f08bdf00fa01ec020802b199e2ec41d6842907e1086615083e117be117c3a281df19a211ec23a8cd519b2334c20f84eb0a4606840d381dd19823334663833304a2076466141df881a1a8a0dbc0c305562c043568cca809b013478c416188c60fec51a414399ba11fc66c8063150e117c0f381ef1986331c14881b70286222a0abccc915d211f423a8cdd19a6088c0f381ef1986331c11c87e0828706940d38a5a822b045466c8465150e265c661803f028611d46698cdb083e08ec03d84490d7e333c3b183ad090a14f466b842907e5050e07a80c315e9045623d83f7075a0ed456d40f781861bca05dc015018612d41d040b584620a4c574801501861aec819807d02162ec41728142814f08c4574859880e732fc0d183a88057097400ac0330176334400a845f0aa500563a280bb19a201cc65f84b519ae029c66281df19b200940158015034633341f0854d058a2f7c66e80b519aa1ea46648bbb072a3a4a05ac54d01b23c7200ac0a7198a02ec66880f7199a005415482af056e33246638cdd011e07742c687b91e0d005614c8073197e029c662801519960b9407b8ccd017633440ef8cd900be02d406182e90e72236408a87b9199224441c888b719b904560538cc5022a33040398cbf00be02d401888390a52331c0ec8333171e2e44661825104b60e0c7d58cc8802b02ec66880a7198a077c00a8cd881ef02ec6688073197e029c66281df19b20bb400ac0f7002a33740b0847f11b202d40538cc500560bac2e14015814e331405d8cd100e632fc02f80b50b1a0a6480585c3200e40cc3dc821b199200540ec83e519863354203817117bd03de01980d901ee024417740f781ee332406280a7198a01cc65f805f016a0074805903302ae33741588cc7060a07f20abc0bb19a202d42c687b9043103de0538cc5017633440398cbf00be02d415582a519ba331c2c6808f1f661c3a053c0a700e632fc06c81df19b202ec66884b519ae153478e40a799aa077c66c80bb19a201cc65f80b5006212d466b80a702660f845ef854d055a334c1258156814f1b740398cbf0e8a02d407b80310532029c0d18ccd00620af2162c47f0d2a12fa156c4771e390a660ef8cd900660244173424b8b06088a0b0c0330122058466941df80e632fc05d8b1882c311e42234115817633440398cbf2126045466e8161199a1a5401582ad1992077c01280c305320d6406d4161855a33241258cc500e632fc1768160855b045466e80250056030c15583850533045466e8073197e02ec668847f212505860ef8ae900620a641938161061a331a14cc0bb19a2009401580c30589077e574811519ba092c6628073197e02ec668803301b20adc1588ccd198e0bb42a98326822b092c6628073197e067404680bb19a202d42c68471022a0a646648ae906a6077c5ef82ed0882333214cc115049633140398cbf05523334176874503bd04563a280bb19a211c41258cc500e632fc0ce808d00be02d482c8fb903be045466487b906a614945ef8005026a3e9a08ac073197e092c66281df19960bb466680bb19a211c40ce80b5011a017c82c8787022a163406187bc83bf02ec668847100e632fc0ce80b5011a017c174874f20b23ee41258cc50b1a03dc36d85c304361ee400a81d919920f9466183f900ea1b945ef411581763344238824b198a16340398155197e0674046805f016a03dc57e8aff05ca0b7408a84870e8a416417486db0b863ee43a784c10f72086c00a81d903be0f9437f8cd500ea1014120424b8062092c14c8ae9168a332214cc24b077600c414c82ad0566331c66683ab064d0a66125829886b7118c66a424b8062092c15982bd912e08820b0c0bb19a201cc65f808d033a03dc05a84b519ae12f466c805f20b2)) (q (ReplayFast.packedGroup 6 0x40da03bc09908ee2ee2039cdbb1ace05146404071859a0e7a020c86b08263292015c651167e0c5200ac4ff0bb610f422c88708027091c194400f89120f1c2848496801705c43084009868619bc57d4007967e4132002c2b71779000e411886506a20d5c48540018002001c07a8cc9052a333414b8cdd052633140158cbf0006334405d84bd19ae0b1466c400380020a546668291198e0a5c66e8293198a225c3954001800e030400080af05f900060008cc50012332c181898e80030024665839307c22f7c06180011986076400380dd018a002400980050d6e3f6410a82e500161c1c0078cc90d22331c10b802b197e000c5c88213033a3302005c0011986076400980050d6e3f6410a8ccb0012001c06e83e117be0174098879107260102002c00119860f845ef803f002600ac00380dd018e01dc5d882fd014e03dc0058cce8003004c00380c107c22f7c00a800105fa01c435b80a7199e00148198073011e0244663917519a501ce1f08bdf000e037402e8133201500160098007005632fc1f08bdf00020bf403886b7014e333c02c811507c22f7c0538ccf000e030405f801503ae001401b80f7075a3342038c00907c22f7c0158cbf0002332c1c98013000e037402e801516023f6402087910262067410a81fd1982075c663816d171e09cc0c382750d010106047808d001a331c660880704290006009800701ba003c6648073070642e4009800701ba0f845ef807700e200040204073801e33240098009005632fc00380c507c22f7c0618003008206740d28cc119b20bf403886b71fb201cc66887a919ba253c34a82e506fa07f41874073800e0bf400980c7018202fc00a8073074e333a039c059075a00dc0eb82170b062962038c007005632fc17e81a519b203741f08bdf21b601f466788ab083a33447aa8cd68083004c00380dd018e0f845ef805d0f22402c7d386b72066001403e821707f20f8c2c183f519a1000e0158cbf000e03741f08bdf011e02340588cc71982201c0014013800e031c06280bf05d5002e5908cd08013001c3d6800907c22f7c0058237046201cc66181e71989002e00380dd07c22f7c02e802b197e33340d1800b201640cc3c886b7018e004c667807b198a0bb470485c3021601042c1807101ee2964668407b80120f845ef807b007e330c0f38007018a088203dc009005632fc66681a307c22f7c02e800701ba002c3c886b7018a0bf4598807b1985002e0048ccd005632fc00380c5018200540478091001a331c669800b198607a41d28ccf00e6004c35b8fd9016a2cc466240b585da0852039c007018a0f845ef823104423312009c00707c22f7c05382fc801700240158cbf199a0f845ef823700163314176882c801729ec004cccd001233140098073199e00540478cc703de0244669800701820e94661800b05ca00ac65f81a301ba031c1f08bdf001e332405a8bb11642334425e8cd901731534156407b87c22f7c11b800701ba16bc03d40b5826e3efc8994073800e1eb4009809119a6023c663800701ba0f845ef80730d7a1c7466d823d0582096c7be407387c20cf2009c02b197e068c00380dd07c22f7c02e87910d6e0104007801302c63322020c2fd000d004e0158cbf03460f845ef800701ba030405f80151602003c6648ccb06020c240098cc3007e08dc2d7812e8027079c482400f81ea001a004c02b197e33340d1800701ba0f845ef8009172e3822004c2e5005632fc66681a3000e037406383e117be2ec417e80f5199208c40048ccf16423344203814300020034573820a801301040538413025e1adc0068fd90429001e0ab8cd10012001c23d88df19b1001e004815719a201ac0038cc5001e0f845ef80c3005632fc0d181a5199a33645d08cc700e604c45d8815d0a9a004a039c15719a20f845ef800f000e33141188009005632fc0d18ccd018601ac5d08cc705262ba403986b70d7a3f6438e8f8b0582171c2c1825b19863e4c1fb407399aa055c66883e117be003c0038cc504622ba4053807d199e0fe4538400999aa01cc0ab8cd1001e001c662829307c22f7c1188ae90012333c0208413025e1484048815e801302e4663809700e6055c668806b001e001c662829307c22f7c1188ae900ba030c1d6800920160244669847501b60ac466e80b50b0614841fc86f8816b001c66286a7111100260ab8cd1016a3cbc05a807302ae33441f08bdf001e001c662823115d211d4669809107e6160c004871f199902e666a807302ae33440078007198a0a4c1f08bdf04622ba402e80c3011e077441c8bd12016160c38687870d76029c66783ad016a2dc475983f119a6337406c85cb1f52093c2f98383069e291466640b587c22f7c0078007198a08c466a86bb014e333c0ab8cd107f210a405a40a78082104c458400980e6003c0038cc505260f845ef823115d2005406180090b8501ce66a80b919b2003c0038cc505262ba41f08bdf046200ac0538073199a055c668806b08ce118466e8cd3013229d2053c0a719b202e62328cd4814f055c6688f55199e33541f08bdf0172055c668800f000e3314230841319a6029c43e413185ca0054061813111a104ce00a80c3026622920abccd5001e001c662829307c22f7c1188ae9080e118c46c86a2828701743c8900b025e1adc819800500fa045609a82148013) (ReplayFast.packedGroup 6 0x289447f81df142618f428282b1049e27e45b482b90d0a145c28f82c114650c160c08a25049e27e418281df1426141415885d708aa0c3a182c1df142643c418485d70302289428282b1049e27e4182830f8f4e381a184c1df142618f40c08a250a0a0ac457143058302289428282b1089a2d4c50e41df849e27e40c08a250612251c28282b1060a3e2450384830a8e1e243c98eff0e8625e4187850707122e5415c834b1372179c0ef8a330c86416c84441df85621d2c7ba8a2f0bd60f8c2db81de861f06048778a2486130ac41848a0703022894282824f13f2151c3c98743090628745a9843b12f20e245ca834b13720044186c5e722dd0c2650e82b1049e27e40c08a2509c23e244618651146643ac246877f13b10c1612789f90302289432686511466276428f84da85f316e432583e30aaa08442ca42758c9244da127c2f91466203c4ec864504ea17ac0c08a25049e251c158851f1ffe422217ec223132e157c2bd427584ea426c51542f984ea28ac84d8891111a09d4515824f0bfe0ba41b488c309de3b5a174c2d116d109d6158897905d2223444882f9218a09d217cc2fd145e23fc174831d13b2084409a82f904ea193485e861b2152089c6d242f991fe0c744ec813505fa28bc10885b505d2196413a90bd0c3642a41138da884eb18ec13a818105f2289217ec63b04ea060451282ef05f337d4519851f0bbe3612174c181144a27a4174880f13b223fc17782eb14650bbe46783930e950ba6517864705d2203c4ec42e993d20b5c51785551d0218ec12789470302289417487790efa33cc50e424f8302289487780c3049e25e2175c1350555093e0c083bd13d23a044dc824f069609d451282eb1466190c3ab87e70fd24194392880f145627645b491370722233c51742eb849e0d944ec82d711fe093c1b289d90c9a0d2c0c08a250f8e1c8c39387970eee3d6c30f84891426437c7c48a2b140e16e440f424f85620d1c13a8181111a22440de82eb073e01c47af83bd13d20604512913b1466093c2a142eb91fe06f40c08a25111a224418e80c313b20ef409a89e9055628cc7ba913b0ba90ba62468a1c85cf179c16681f717050b163278fef1e2e317415a8b3085833b5c1a58181144a0e3c1c4861d1d021cfc80d87250f8e276215ec43914b210da158c181144a134447f424f8f123bfc3ab8b75049d0aae1ab82d722910a8628184c2853f135c460429b8c761f5a14cc2d70f8d098e26f84a8821f137c09e8103021e39aa127c35713b109362aa913c83030604461824d09be284a126c8ff098e09340c088b3145e098c50383c1167a0f8c3b5875112f201d42db8424830323fc12681811562284a0c0c263140e136428483c10c7a37d41278a33053240044a3811b09362d7c3b2876f1eda1bc40c084532006287214cc263140e175c2f285e714560f0c14c8a130a12136486a816920dd0a661318a0709be1bec50e8a2f09fe0a1a127c24f13d109ce2f38f34849f093c4fc8a33101e27641ab824f13f228cc40789d9026a0b5c83082f8849f09cc12742878c7616cc2aa85df1e52207a127c263140e134c5178263140e093c5198a2f0c8237d41318a07050e17941f1829914260f0428490611ec90a6626f90b307e63b8a143c263140e28ac31d85550bbe207c3cd87cb04eb13fc50e427394660d3c1318a070c9e399c5098643167a1d9477f90611ef109a63c385f084c709347dd905709c63c5446186110ca228cc15c89d9073a28747a989f884bb3ebc8a7424d912222341268228849f16dc4bc424d835e09345198df50bca28ac31d85e70cfa175c28b8891143a14e427f848d01b2093c4fc8b790fb60d2c1a7878113d2431c279424f849a06bc29c80d9143a12341ac85e7137219f428b8891038e23fc4a380a9013a1bb40aa815913d23d841b0839313b242a409a8ce6849b1534461404180823b6a038c34500e1092e2b18258845345cc30842199232247454984d3124106de0db826319c5085e07a81d2842b137c33042138aaa02ea0eec1dd0d35082e264800e83fb0d3c3ab41f7840a08242f3908683df18d416e82db109e202a0efc6470ee21e8430a41dd873e42ec34c41d99932112c64b41d799d2372a0dbc09b04c6363c1328daa83472be4797416f878e27f20b6c99302da0f044ca416d878e264a0b3c9451422046c47e416581da02a20b1c5e503ed05861a6835714fd057619285cc80ab01540288198828705945ab8334826f06a40b740158a1e050c00a87cd087a1384550891f0a322f4a00ac1430a1e13e42638015143e04dc28c8a2682af2be41f94137891a21c43be877b0eea1e2c7c28abf0906151200ac143026e127c28784f90cf6055c494848310b2249c5d7892b078600520abc5db098e21640ab8a95157a0f0c0ae845b013a271c0afc0c3039d05762ab87590f32207c2dc89a282af120c0ab8ab50aae0f0c4ce80750b72109c3a9856c82af10f428c8fdb1de9050e09b850f098e2b0455d84e1154a24bc2418519091a15143c5878d0ef61dd43af8f5b02aa05645308a7d206a073a09bc96112ba10f4287895f09f2131c27090f912b504ce28d8b86826309a42b741158a6206ec3a5410b86c644ea061c5e7205902ee1e3856c816b179c30840b18a16254a057c03300420492053c11b128101f6505811b127d01ee04c8069056a))) (q (q (ReplayFast.packedGroup 6 0x45609380a9065e179c336834516ee1fec50189df0c76177c0ac90f71e6e13e475c8ee1027e04544e689ff11e643b427a432f8cda049c1868205140643dc336830d021f13ac4d6896d139a27fc479818103f604d421e8d9281531934093866d0152186c267836f20361d2c27b85cf021e09741b787c884bb0b640dc81b5065e0c6a087c2d906de193433684df0a5e3c4c087831b04ba0cba2e7c17b077913de16c830d08ea3bf45e78ff10635076631d8bdc822b13dc4a940a9899e076450180a9022a27b42ef863b0b9e17ba08ac5f911661d2c08a88d70606214429945cf8bbe25b42e785050c7643c483a89ac8bdf43c45358989137e44fc53445d58bc241d22e7c9c1153a0b4c54f41d982f6049a0acd0f1153a2a5c5258a9f09fe10f424681d8815319b4093830d1406056405444f38bb23612054c93d13da280431d90f121da177c054415993fe19b4186893d02b2277a0bdc64d1ccd05660ac850d0cda143c26f830d11e6154424685170a5e20bc279810f21ee06043c1843d0de237ec6c3814702f513de4ab894d12b2238c49a843d026a08446d0448b861a0ef20bec17d09ed0dc612390f2867f0d8c61785510a5e193419f8371091513d60ac84f48b9b1e543d790f28b97143428289548b933a8c75884bd1b7d171e0fd8a028acb0e5422c401980323d74224845717e10da64cc82e30ac90c8e1b2832306d11716297869a8b871a6c87286988b8326641ec45bf869a1cec14c45bd967e232a2ddcb93119513c61b184f12179122e0e480da848b144424540a98f8a4474122409781de02a200bc017012d130600b84c088b3005c22c443b802e10ea18bc017062d048600b8120860b005c18241dd802e0772114c017045107be00b81ee80ef005c03b45af802e2412002c0170009169600b8aac8b3b005c3f94599802e43f21b4c01706d1163e00b8aec8743005c1d0458d802e43822c5c01721d115a600b8dd28ac7005c427455f802e217a2a9c0171681152600b8b0c8a8f005c59341c5802e071206dc01701b500de00b80368a8b005c77c4539802e3bea292c5e70ff513c6883869889af30140b4449b823623ca245c01710ad0e5e27286fa855f096488282af0d3102c627e80b0840f081c75041d98ab20762169cf1f03f60aec103c49b0f3d049e09389fc83b30b5c324877915e21ecc88b4127940627fc034c3c70bbe01a2069cef10df502d621e84d680d710f427f83c70916230c26384090ed61d943da8f6d0b9e44a42784069a10234ea033ced31d9213b46fc40658156205c02784ac805302ec7f9800e804f06a40c181ca804b0e542de401983b22fb200bc82510da005c05a80c30032009c014867b0a4a152401282d3040602d4069806900ca374488788330c5241ec1c8869a804b00a428785250a92144400c8027040e0094093806b00ce20644238d331a8e12f46a54029816a1aa4035806900ca00a400c802704060b4c2928833086a0e5c5b2916a845b353c5fe822d1a8514d6602902285a7019403584350a4a00a400c8b6922d507868a38d5c81a3304c1158c10818308b46cc40b5804e006405a81e100d2019406080d105a6080c18540cf9cce137c3158e6a816b034405a86a9019e315a1bfc5e922dd07860f08835002e138c1bf81e10df6149445d437f9186210c06880cf1186196c328837f03c2219c035806900ce1494402889b06a204d46ce8dc30b123722294c349050914960358065086d148e251812a8a4308dc62c451b80ae2942201c403196e44c476f43818c6a18b431886370b5a44b41c04423855e108a201ce61080632a2283c2d713a513ae85489331dad13a628984ae89cf18a431584e116a1079e2af81e70af5135e44e84c396d6173a260c0951f6d11c68758471142d12de05f808289371c541fe44818116024467d447586820cd20ebcce903ae33ac22b8dd4841306bc2a8405180a208220bcc17918f1025e04b8f6688e3149c513446d8a4e2af2235c33f0669119e712822f1c9511864bd81fb1375116e2b4800088b31a6485d869a8523023c148900a88ab023c0458d10887717a421d9043109d04c62f082bb03f604c2229c5b30aaa207a226c82914dd0df660081491a710ade15b837c887710ec2bc4441903a285221dcb49040216020aec0e502b9109e0cf819d1b8901f603e88f6884b3bfc5e044238c5a18c431b8b9a8543132c15040158a260052205c6432111100e202881087fb177480c43ed89fe21c20b4c56702d10d7e06a835e87cb08c45e342638a1e098a1f0c1c70fdd0eee06f90dc87570b3433c43a9807645521a9c02f06a50cf62f3833c874f022c81c41b183623ec21b8c371166d0e960328f7e87430d0c815439f8bce0b221c4c5d91b050e16321861286cf142452f435f86ce1a721adc0e5162d0d4e00d8ac2867b0d145c143338bb22972193c2db21a10c661d683b709590c5e19f90e881d7081410481e901d50c3e0768b1e861303b47a0425f84be4532182c1b31741038607087dc82b7069c345815a858317942fd83eb1bfd0106020886b0816100c1fe8c98808301041608417081e328a160cebf083a3252020c0411d810ace6a68e9e82af18a431a862f02ad0486091812115190ac61598226849f121c3199115092d077e3a9842283030ac40ef8a13060a060451583c71a7628720c0c3050302) (ReplayFast.packedGroup 6 0x51c60c441b8a6e106c3d681470296305c1198c128f5b078462c823318e5106e20d814702963092141cb591dca0a0a3d5ce5d191e08d475e47a9826a2602255cf3d09550a36037828d01091e9e1c38e188f2f0ac442d8f748f27084409a8d348f0f0fd41f980c722a5197e328865e8f0719541b2831111310c5626e83148e9f18ac3a7446f9c9a11bc72a4781969e3d14144477f89c23e0a3becb6d15523dd23bdcbcf16da0cd23bbc5191345008e28c80228eeb179438dc71b07350f361e68aa68ee317b451347658cae1aac88785f500b21faa3b0c643214e150483e474389061d0a24ccf630931055e0ab8f950af11d7e31e8a0e8eb30f54717446d8c7611b23abc75f1faa1ff23a2c74503011b4e0fd89ac8c3f1b4c7bd871683b32f5c30f81d883bb0d140ee475392e207ec4d8445b8002116c1328d5886c3199480942db815e0c62106c03105b60832015c2d906c200ac81a475189be3e0a3a7c6330c6e2ce20efc3c303be114a3a6c48903ad1d261ea80c88e8b122426588a68e8719943ef473f8a8e0a2226ac4d50c820f8c28f8f648e7718ec5bf473981aa035c302433384860cca39bc16b1e751cae31386808d2b00d47e8450d8bc21a52104c4dd041110965c284250f291406293872a89cf17640c0435f8a121434472433f813a3422198c4a906be44e4253424d8b6a09320fac1f5066100967e6802485bb19b4895413985ba04e2189c4e71f110a8e16e83128217042c19f417d8a0205f20adc2a302b50096154802480fb05d403e473590a6178469847338386163a395c48d00451c9e223917f10950cde00f8224802f3ce400b416185b2058419b47238a922da238fc21d06351c6e59982f286232494846831083bb0d9432a81dc851b03cc14645e38bbe178a38bc4d11aa9178e2f189648273195409c4711819210d4052461d8d8e10da301c5f90b4d04e61ba813906350e1e3fb8c53045631ba133c2670e220e1a1a6c603069917362e68ea080ab01544a540a18bce02822d3c65311521a642d381bb0c391c3e5c28b8104991a560fd86948e1b12242648388862b06fc3df4249842244020dfc1bf0579083632a8315211a1a6a07bc249041a1a6201fc03f01ed1c2e0a280008e0f116c6a045938aaa164a37fc2b920b519ce2ef8672883b18ec8bc41d78a12428a00cc41d003205140eb46fd866a06cc79d41b7836e05143fc46f7976e1822379c0d91ff91bc674984be8dcf38ac75a856b1d751a5631d9004889f3f0c55a417982f236da210cdbb1d1a0bb4728441b9afe1a5465d441589da32c2207c40f0dce108420a841b19311076227884d1ae1105e5fc822b17f5103e373841d082e103c65b441d993e107476746ed9bb22eb461046e78dce1bb4208841319751bb665984191dd91ba63748c4e8dd7394c0a48d9a8b0f22bc09780df1a3d16162c285870b123a922c2ce4d0b0a3962374ce4d080e3942373ced11d96107c64d45218a42310c62282311c39148672285211c151b9671b8e85046e32e20f0c6e504620782372cd53028a369236ec6f90d991b6e7478dbd05da3952261c0c501aa0732201c4c31d41032606484028c7f1b3c36483fb0d950dee1bd863f083e104463d463f990a104c74e46018c021b6a159c2b30c7e36d464046db990a3ab42038ea28d6b29cc5db905e829f01d40a7420783f6081a31fc63f07f631ea357c0d9204d1ab6788911888670f148978fc086f73ab464084191d31082628784af0f7e10cc104837a8d533b644b946a78ab217b489e40a18d5e152405080da866318b488283310d311a8e10889f68d3f23a40fd88ea89ff25ac0fd89aa891719b4186425d86da0972240c66f09150c8e1b1832284bf037c12f4423811a1202198c331084512860c984a102510bf63338b3a80570c74015407f80ba3e9a030c06100fd04ce27d8132854f0a9c17e402389fe008a34ec0ed1c8d0e2628483888b33439c2cc46978bf2183a34ac1451bc11a4e2848a108d2304fc83384911cd510fe28f843e8cf319ac333898c8c6317b40c044738bca3d5a1fec23307f9056e239815a8c3b0fac299461589fe27fa2fdc5fb0c1d184e4bf897a84f709ec30740c981922d3464a8411194518065598c81081a3a7a2fec1e7040516962ba85a48bef1fc454186968beb156c78b83ad206117ce2a9861087a70dcc3008e6e87970f2c1e9444d8a0a1ad420543f781b20fda1e9c55b07a611322f8cbd7138917be2f2907a84a7094c1528f0e8ac7088c55490d6874b0e942b184348b5303147ef421f8cae17f410f85a88b9f176c0c045c58fe218222d2c49d0c710ade0d982b683d718d40f545459f6a3c9c2c041eb83d615ea297c2a7229d13de32a83750b89135e33784d6808f205c023843888db177c8a1443f88da2aba173c34505cd0c4e32b8313062a087c09c843e89eb1b34646444d8a8a16921d5c76704150dae1b5836d01b50a162d585a908f64332028c28500a20a221afd15f09510d361f585aa865f226423f8f3082c32cfc18d41598cca1f8a093c5eb0cf6182a08ac0a51411043e09a9148816302c44a8850b0a022a42054c0a9147e02a40b08a62815311341a6882914990296054880f024e02a4052864d021605ec78e90bc814b029487b8a03040a043a052c127015219b41a2832f0bce2ddc08a833d07560d7c12c801f0149)) (q (ReplayFast.packedGroup 6 0x39340c78d0b0896393c0cd8d9b097a02de4308e54815b017c09480ab831e1ac2049c09300be0864729409380be1392038c0711ca5017e02f8092813f12cc6cd40939e2600b2038c4b1096a39548488d9a80bf39442518e4b007f115c3988d0a805b00942988baf1ca9009e09481250212129a012ce51004e00940378c4e804b00b4012802707ca01c40e6854f1ca62b3429f402d804a009c038898b189e024c1f2802500e2072c01680ad016e0e0c5b780271316017c726825b114209fc13e8e3f137a0afc01f407180be39340d58d9b035e447a016c071004a009c0e0898b189e00b4049cfa30156354400e8145027a366a016cb6f07ca009c01280710382262c62780e70706017c726846300c609fc4508e0304ee09f40164071804e01bc1f28025039a06ac6cd81ad039e009c62781451aa201c47d14025804e0f940c78d510126313c0a28d9b0356009402dc1d300b639540d5902f0f0611c202dd0a90f0614c202ac383189e039c0468b6f00aa016c1cd8e491c7e0a5441888ae80ab014c1f287e51c062c1c5c68277005b38fc4de8ee91c790096013818f1aa2024c627814b1ca6039c0c28de9032a065c02f8e4d08c6018c1f28b6f0a9a395434081a1004a392c02987e5171a408c01f8e3f04ee1aec1488e3c804b009c0c78d510126313c29d803d00be1ba4726802d013e2dbc0138197032a1a040498c4f01ce063c6a881851bd203ec0ba805f1c9a118c0318f9900aa38f44de8af7004a3922016c0e708c600b2049c06f004d017e013806f004e017c3988d5080bf313c02f8e4b012621f404f4093989e05146cd81ab205e017c725810d210a03a45b7874f004e024c1f283eb0546167c2a9860e81d31be404fc4491c9d017e01383ad0e6235440a2814b1b36394c0d58429205e39a432e40278d62392c074802701ae04b462786eb1642342c01381af1caa04b40748d9b0d62392c62786eb028a354425181ad1c92027c02f80e301162dbc72b80fd025206440c98606825b1ac472583e50099009e0748d9b0d62392c0138e530dd6051c6278d51203a10ac25a8e4c81fb39642c2815a804f1ac4725809f01d2366c02f8d0b01c60f945b786e3189e05146a88057004a392409681cb042e009c0ba8191032615346f486811caa03f4232844b15ee393c71e83af054a09c42c58254825b1ac472580e91b361b8c62781451aa2128c02b825f038e04b212fc09f01d2366c1f286b11c961b8c62781451aa20094724805f1a16038c5b781cd02ea060c5c58de901fa097c72a846515ee38f415282710f8d097e07183e51eaa39342318af71c7a0a9403b863e81d306ac5ba902e813f0f943588e4b009a313c04f80a3883e395a04fc0e902ea342c1f286b11c960134627803b1c7e027c70189bd01461b0c458409f81d205d468583e50d62392c0268c4f007638fc071805907521ae480b825f013e38f412d907e8337040c29140e99cae0f943588e4b009a313c71f8d0b01c618640cd841f075224d435e86bf0e3a1d8c33084ef1caa1194074853b013a073c1c182c683370fe471f86b11c96342c04583e5189e186401d88b10d821afc27784290ec611bc074853b039a066c0d68587052a3922360cc4f1ca61bac0a590831aa11ac622b8d0a8d4301bc685410d821a42121f2ce5101da342c1f2863f8896393a1f2ce51018e115c7398e4a807f313c4de803f1c050ea61f283a88b13112c7a18e4e8a7f052c6a845299bd22cfc6cd44c983ce4442157c7b903a507d63378f691f1d06e677b83d303ea0cbc44c82af01ee0c6c0dc81e90a8e0cf2133c34f04cd126e268875688b724f424d89fc83c7154433d86110cb6198432881e28183030429043258a3e14fc2054233899a132447c420f8bce14a20dbc63b0ebd0406336823a8047123401140a9836e116c3834083803e2b82017c08f15a10016010802f0cde19b404180a9020200443668f9f0d5e00147fa4101804200cc01a8f43203e18fa054c02101060b0c3ef8021010619bc01a82330d6202a44c4820f0fb902a60108083006a1f7c11986b10c5e189c336866f2076418c08086cd0e121a843608f430e0602a419285ad0b120b348238247138508ce33a878520a20882107c62f0c4e083c11985ad0dba1b123efc02101061a223eeca371312084453640838cda19bc04180c71f3a41023ebcf93056b156c32790311662036415a8f2f1fdd1f4e8a281fc82c317941a090430ca2158c0b0465785b211d21e5c6570cde0f2c16c8af28e3f18ec50144b78c6e18ac38f435b9c7638c46238e3306b6387a00dc01b096d08f685789ec83ff08040ff8036846b08d411e8ca90466314a11ec23d0462399211ace8318de08d472047d1856a453c2d0830107011f3627f89f48f97016402982c88f8f0ef412a47c58242456a369c6d312d91efe63f8c8309da30a22e2c5c508691ef675986088a07132428f850316f6102a227c5b50aaa165221fd10303d9015613f8054870f10fc22740c181821ef43df822b070e12d460947bf988212d460847bd8fee08dc1188d8c8f7306b40d78ed68f4f052c45c81491a6917de71b8e85045639b211dcaf90bed03063d384b51b22030460b4239847238b473f8237192108e611c8c6d0476385a3d6cd5b18ce05146d742678576099a11cc239047a30fa146c5e705190df652b837d0296) (ReplayFast.packedGroup 6 0x26c08183c311e61d5438788fc81370d8c7ba85eb005623b42ef88f5078e03f2043c109010e23d203fc66d11f6177c03f81f901560d1404388f501f623cc1e183df0bce05ec19e84f90ff623e404d88fd0906117442a845281f7021c47a864d1f11021e32680fb025901fe47788fb0bbe021c08f812511ea23ac1e3807f0ae617ac3ca87af06e20602043c8fb11e60f0c08688f507aa021c1028e2e821b23ec2ef88f3078615cc3ca87a111d2043408e88ed05f204b629288fc810f193424a80fb010e23f2092c64d11f6177c08f88f5078e03ec2b988fd0f3a22f43b6820b11f1047e477866b11d223ec2ef811d0eaa23b447e82d70c9208445c2873b0f2a1c843d082fb0976113a086c64d021a02ac08f817b11f1047e47d83c311de19ac2ef85051e5504763ff831d0efe1d440ee88f311f2081405584831c4d042601588ed0c9a23a40848103078604367c488f2821316e446184e111e5040e1b18f750bd6177c07ec0fd0bf223f207ec24d1702390a07dc5550bbe0d1428483c701761e543cd87a101f623bc1b186990bd603f4476824d11d103f67c38333030103ee3358b2c81eb17b435385411fed03a622d83e302cd039e5e6857a81c7091c13340df81be1794071854f0c2241c40748f6b04f22ca4340917d120e039a074c5e501c618442a7871a81cf411400840e381be17940f1854b04521844304809905e60e6c30382791eb1037e6e8862f0bca2d842a786290c220e6c31285e516c2184407a8dd10c5e153c1cd90712136443c06f8b6315a9037e85681cb09ee181205cc54b03c502de8a88966815b118451640ab8d3e23ea051c63d139d027e08d89ce81270844012405f8ca21ec47c4865b098e017a043c8f522da23ec47488f30b7212242658389030101a679f88fb11ea01a447b407f810e3dd41b1807e810f23d427e88f680ff3cc4477834b0c7623b416b8729030101e65b481710bca202c89a83b90b89017e8ae88f500be01c624488f91202199422681d70bd6018e84d88fa80bf23e48ae8aa700bb43c41c7405b8f72085c5b440558b9e194433581b70f62197432d8aa7063a131c02a805b0e9a283202dcaa70cd6016c0c0838f13de01ac4f8405b954e016c4f789fb0416147c7c0405b8cd624343ed834f0eda082c50a40558cd628844fa87d3071e28b2029c05907b2138441e404f8c9e1892021c6290c4900fe16685e7068a0d9419788990caa0f4c0d781b90e7d00f6327910f0fae196c2f2910f0d56156c1e884290bfa16b2017c7fb0f2d00b68ac8e90804b013c725802d008639440178e4f0896342c1878b6f075a014c0128087189e0fe401f8d51007a039c03c86b90daa05d41848de901f6047c24a8054809f00bc72784491ca1010e728802f1c9e010c01683ad1e5e11ec72a8e510c2e3e540438c4f005e393c012804f167e37a42768e57083e246a027c02d08f639540438c4f1ca2039c72c845f0b0600fc6a8803d005e393c04880251b36069402d804f1c7e0a5c418807e80b7021c62780e71cb200bc72780911c7a204c14e82691be5013e72c802d08f639540438c4f01ce160c02e802f1c9e02441f2804f02b63922027c0d701b20e545758da704da09bc459878120f21bca021c4491c9500b602d802d008606ac0178e4f007e354401283e5210a2cfc00e84ef039a37a472a8f1b09da1ba448d88e709ba01f2016c043035600bc727803f1aa200940ba804f189e00f402d805f167e40bc6f4802d0a9a395472886e9034213b4073811c805b0f94016405b808606ac32f902e80ab1a741ee404f95de010e6cd8e51005e393c726844b0892342c7258053061e0c240ba81971bd2010c0738c4f0dc612d47294043833a00fc6a8802f1c9e393423480630122009425e84b51caa394c0d786e3189e1ba401e807900aa02ac35b402f9ca2013c012875b1c96021c62791770d76039c02e80431a16016c1f280711b36421459f81ab205e00746f4808d005e06840cf8e551c9211dc03b8373097d00be231809907ca402c14780db08f2396401782971c7a2f0c71f407180b612f4038405f807e017c6a8408780861a82038c0b91ca9017e07c80fb0a51016e7a186f51caa394c2588e4c8087394402f8e510c7e3d0c02d8e51007e3544021844b1c9e0ebc7928e511c9a118c729802507ca395429e8837009a313a02dce5100b6017e22b8e4a80b7016c1f2842f010d016e7288025189e115c725805f07761afc22587631c9e01c472680b701c6118c24284bd00b6366a038c4290df1017e72880a3189d016e29d81ab07ca016a016c1d30f0600b2027cf431c9900fe0278e4d007e01c2027ce51009e1624685404f87ca013c566403f80be394401f8e4b094600fc725804f07ca2c7c1eb8d0b075e18fa02fc05f009e1374094404f96de017c0498d0b07ca013c29a40938d8e024c725805f189e14ec728809f1cad02ae0ce80250dae05cc3c887bb174e0a3c1aa82e506420ddc724409f81be009420f83bb08961afc72787631ce6117c242409388ae394202fc0ad00be1874049405f815a017c72a847b1e2612e202fc05f0156366c081809f0256392a055c0ad0966394a04fc0e91caa02b47298e51013e0f940d580aa81d30f940d78e51015702ac0e640ad9ca2024c02f83e5015a392c02b84291c9a03a427781d51caa12f46cd40e99ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x16e01e80c3001f073c01e85e700b6288c3fd8181142e003c506916f08e214c45698140801f060450b90cf0bb6016c51186fb098e003c500866707824292007c181007a016c511852500f2288437d8755098e283450b847107da3dbc00740798cce176c02d8a23007a179c87f8a0d0d560f341df848901a5016e01e887f0b06016c03c89730b6e16d45008a210bce410c2b1807f144e444c035407f830215642f681810a02285a03cc4cf08e2016c03c803d068219bc4f989d3144e0d443248ac90fce1fa43b387250f4a25cc2db85b504221f545008a2105ea18842f386810626189427c8a0d0c52202c1df8e07030212d42f6859680f3289c4e989f313ca01e47fb87e90e4a1aa203cc631144d01a61a5865680b701a4500805b0302289c238876080d3016c513866513e600f403483131f12018c510862713a618ec2ef830d06a229544a04069941a18f42448a1708e23c2c0c0405b80b601a2035c43b02721c8a034c1810ab219345108069154e283405d83c70f3a1db432d84c71c0d01a601e848b039d015632785f50af900f60c08069144601e44f2805500d618ec01e8a2080ab25cc4d982470c9e19742ee831d13e60154510910f22da07e41338a2680ab26cc4b9864f0cba0c744f982bb0ace081c2dc8a010eaa0152035c069144625cc4e9806b141a1d5401e8a01004628848bd820500ea16e409a8c4901fe365a035c07913ca141c4e9818100d2288c4d982470c9e199c244864b007a28842ab87790e5a1ecc194806b144d01e60348a2300f2288435583bf0bca156c073887f221e19bc37d84c70c9e26cc0c085dd0cce2c8c4068f930ad216942438aa717ae283203cc3bd00d2288c0c089b3128202742b386fb098e25cc858820500f228043aa8a0d0046029c1b34079878616e468488171c5d01a62c18181136625cc04b8a010b6e01a42f2807913ca091c03f90b30f7a0f8c73a816304ad01fe0c08559136617745538a0d0c7a01fc3b882fc80f317944b98a010b6e0ef404d406992e6025c50085b7030228848bd806900f1025e4b98181012e28848bd80690b6a01e6804807913c9025e0c089b30bba199c1898aa7141a18f43db807f0fce289c23890a680ff25cc2f2864d00fe0ef404b8a010b6e026e50089b3128202742c1815707c6349c81e88170191025e4d98941013a3e240118a0d0252029c000809716d101fe46184c7213617ac326866d12e617940c085590b0626cc2ee866713ca091c2e887b30f6a1da43d2864700fe28047c48a0d0912381c3e183bf05aa443411d913480ff191c2db8fc480d326cc12385670ab225cc8bd85b51e3e0b4c2e6879513e617ac2f687210f42289c0348f3113a501e61de909880e30dbc16c90d30e263e82035c371181e3d3a034d13d110209d2031c6511f11017e37d85e50d560b1421483ad056a317202ece0d1c522d9c42d852f0c1d01668939118808f3c4c1c98ed6804700ac01188fb00fe01a447c850511e2177c31d805c804700ac06f909b0bd606048b688fd0ab2008c47c402b805623d4480807911f601c447e806300d6016447984e30186071c47480ab040a23ac02388e10b6a0cfa02cc5091f823fcc229402b9202016418984e10eaa23ec01583150d8e033a015c02b01350166479890100b223e406f88fb00e223f4320855508a616cc3ca806b0f420f8c3a8859511da08444744059920243b4479805f11f6120c2828059064a18c447e407981be018a011c02311ed018e55388f522ba23e433282330912018c03c88fb078e125c3b6876716ba42aa03cc5e521561d9c70383bf10b201e4886406391ea2a9c47c88f309ca0a843f6840b0bd61bec47e84d5078a018a04dc6430d062ebc47c85050bbe0a6a015c65b0ca223b42b38357005623ba02fc5050ace199402f807191f6177c31d864f0df6131c03888f509be3e2447c88f30a0a1d0a038c8fb0c9e1424038905711e623a42dc874480e323ec37d84c70d06177c31d807080d701ac043d05711a63c52035c06b11fa23ec03489010c8623cc22985b30f2a1e8483e818080d723ec45e88f300d62cbc47a406b878601a448086650bbe1224265850917ad016606f855b11e6193c47c850521da120c6e886ab0bca45b437d80590bea240427288cf03ce3f9c192849f208a080c2f58011107609e4305406980d623f459785f900d101ae035905d11e501ae03588eb010e0602035c45301361e743ae87950f5e0f0c47b81810c9a177c3ff8ced00d610f447788f5207e186c26f824511c1026e282850911f205ec47a407f8ace23a417788fd0b6a01fa043c64d0ffe179c82b87fb0a5a23cc47e83c30b6623dc05a85eb0c1a417c7ba81bb0a91017e14388fc805700ac47e81810bda23ec2aa850111ed00ae34188e911f6177c31d802b0b7223cc32786fb1f1222f4263807111e900ae47d805f11e600ac32786fb010e131c24188f90302399c2ab802911e9021e47d88f3078619bc3ff864f0df6197418f82d91d9e299c7a383d50b5e127c71a8b290155017e47d805f0057030c055802a80bf177c478864f00be1892015c8fb00fe240401588ed11d2060475087950f421a9c47e890111f60604750879b0bbe18ec04388f90a0a3d22043c6fb098e193c45e8e6709ae23cc47a835f086501fe03f836311d223ec2ef802b1eea23b42f580870156) (ReplayFast.packedGroup 6 0x637d80271186000404287f51a29000602e804711861984013806f02820cf40008021004601047c180ff008a06440248f19009a072c00f80830b6a059c3468393073a095c3738d07033d020e013805d118606447c180010042008c020806f02820cf407f804903960134698817b0861017601385e511860172023c001004601047c1802701fe011c09a8de080bb2d840c88a3a808f009c0a0800100460104013806f008a3e0c19e91511c71009e0118f830042009c2f2865b0cc6189c8b880b9102a04a40c98b648083134402d4027804201143308f83004e0f540cd8047006a0102023c021004e0bc40958f83027e0f7400f82250181009e7c186630872008c0228f830cb6103c061862b140627345028205025e16d4108805c804300043308021004e020c2748123072606f478d87c90a62011a041c0211e962a6c36380830042196c327817b086d020e7c18661008a009c32d86290c9e37445338041844a0692013c0210a260d1c0138f3d094e15dc395865a804f0084102865b0c4e0c32010c021008201bc7da804b02e20c4c07587cf004e3d2c25440418082008432d862701063e0c3278eb901862c8c09f80c1804602e602280c10cc1020e04187cf094a1f042bb8f348083008432d84ab0c5618a47a887ce80430084000810b008d00860008f230cb500060e380210a1e000406f8f3d066100860e38f830cc61bec0008041110e1be41fa8f9507e6031c0108fdf004604a400c4041825200047c1804102ce008c50284d31a7a04d44eb40418cc204a400080451f0602e403780cb0082116c1ce88ad023e0592065c06f0252442458f822501de03f205cc12900023e0c05c9109044a008c3308f27008a03061ce841a817319840948001008a3e0c01180b91b0203441c9839d16b206843cb80fb06fa02a40cf40b98cc204a40228f831f6a3ae402080b90f260e7452484cd01c902e604f8167042204d46cf8ce108ae368a000c0b901be030400080228183071c330839d1f0622f402286c701061f3c112830a800319841c98f830cc622f4000887d0022030406780cb0aa1033e022866100421a5478d80d08183089c06c8118800307240e38661073a3e0c33188bd008a00040378a3d1fbe0cdc0604001819e000419e9073033500060e38661073a3e0c33188bd008a05940678205000233dc39a809f02ce34c409a82110372052c6ca4001a2a204d40928001039634dc2668265135d04be8a88f730b8e26b2096c1350556279a092c85303f634c2023c6610046016c2688045073a011c23886e482171984011805b09a201147c1839d0986011c8398f1b08e23c242fb40fd846a03a429b40e58046116c0f08c08819711ec790404581fa008c06584d100b6143c7c1869109a625b43aa8977062625d42aa8967026a011449880e5023a25c42468125119225a4096810b02ca258c04e8cf106b2082402681be825b01144988f8312ce03f401180cb09a625b43aa8977062625d42aa848d01ca0474268805b0a1e0494464832b12d1049628b8550819701140118f830196419c057844512ce04b46eb40cb824a03f409780450046032c09a8d3d12e205744b68d8102e605dc677830f0dd905ce09a8d89105606a402d871304c5057607e815d008a0c4c25583cf061e0b9a0aecf8312ce3e0c022812f0cc6008c09a8963013a0594677412f808a24c207ec023008a040c0948f8301fa259c09a86631a7904967c1866281fb008c266896e808b008c02284d1038e016a022c04501fa144c189817308e503f602281c700b6230c07e897a81cb191c325898281973e0c4b340458cc20d1c0118f8307060e4c1ce8663037a070c0e3819d01ca011409a80cb067a01bc0cb86d116c5032e12d817520e61b44097812501962fd40a2800103262d8a092d073024a357473e818322c62c6c6f68e4503d20fbc73840cb81960a3c14982951662396a065c7d9007207da022c25b02ea2cd46e28db3052a01146ca9073184204bc0658cee825f0a044624045852a2cd40ba8023008a33bc037818f030a231413b8c211b1205743d640e58cc605d40118205039a36546e28db322f60a540228cef00de065c0c78185160e408c6108d89095e373c01c80e5011a109c0b683f9025e117c28e85331bbd07362f1811d026a1ea42828361130a163c7ba41cb840a34f46a48135016d07065ac8de48283050410241b98b6a08fa0d7c0df0a2903461ce80d0834b0e74185411f823e089411380fb003e16a20d0c6d903e20ac4235409f91da027c49c419f934e26a41ab89ba81a30344290419da1ce1a920cdc695107a10e20c8c0c5018e0b44555417b8cc2070c0bd802107ce3c6415e417b8fe20e7430741739b021b420b1cee11755056e05c827282af046c011414180de012c173413d85b63cba09cc55308b104b68108180823b18ec4ba4005800a2dca00bc65506823e841b78f87203606d400b869881a3047c3d3811d028e0342092cdb3028a31ca08fc22d082e08dc1188d3e823b1e9c44f410d8b6a0922084c7b91125009e01384ae8173153c05c40e38bba038a02ac55b00a9040e4b7811b1261010e021857881fb17944b790290a0503ee75c828281a716cc0ef40a18692028205dc00520a902d631e838e814f1aac88782c5075a0ad204dc475012f09ac308407f9f6a0a3203cc2b10049)) (q (ReplayFast.packedGroup 6 0x1d9442c910f07a2080a022c09100161794022876510b2156c0694097811a17ba048c04f008b2da4005909b011a3b9a021c0011511002e04880c301be073c00585e900861604317904306921a741cf404396d20b3c005855b0aba08042ba804301363f82021c00b0c5e025c1bf85750186037c83680428017030c06f81cf012217a406180df001642cc065837f088a3f8c008400b8bd215ec06f80c321c6002c022831f11ae233c161909b16d241c439c8c56808b037c55385e90af6432400580c3008a1944836865b079207bc2638b69088a0ae416784f50c720abc060824f13de282c1c587410f1e2d6c50a40c18ece1e2c238854281371fc484d409781be057a048c0d12192030407280910c9e17d2048c0d10bd215ec1a080c30136024404b83350c5a1892048c0c3013602443798b572135026e06890c90122026c07383b120d1039e1b682d9067217a42bd83410186037c0ff80e7067605ac0e882cf151609ec14440e78bd2025c2bd409b85b217a4068809b0af503961a0904301ca089416c877a81cb17a407390c90682410c0728b9f16b20cd42cc83ad070103962f480e72192410c19c83ca81a70b0432786fb164216b2060c0d121920f242f480e70af602441a080c301820d4c21d858d02d6025c79d40c181a2448406040d18ab60344061862902c21892068c0c301a2037c74940d18ab602441a086350286384c31480c30bd2182c167836b0c49024604880cf8186133a05ac0b512d5032e245808c8087179402140c1868219bc0d783de81730d2403f40b58d46272a046c64d011a037c871909b0bfe04e45b440a98152258a030ca0906ae277a006c00d00c102ce00690588123037c00b408f878605ba007c683005e0fe4007808f01561d4c04840ab8e96233c0558303099d024604882b9001e1a0c0178a1b136216cc2f08b850f3e1c144b8824100ea008a048c08f001e1a0c0178567012216cc4f889b1040a1d4c4b882bb1c41024634b8a1a811f1ee4000800f012207242a6808e8123235c34180910f91003e341800f0166235c01783f90ace0c7c05a874b060602aa05ac5e707f2193435a83f90c22399c3fa87488167003c336815a801f030c3dc87c90d0600bc1fc88d7063e0c0c00780ab8c9a22cc2fc8284801f003c0698a1a8123030c50f831d06c60d2c0178753015602442fc8f708123177c1e1809081571e54390802313a20a644f140918ae23f2c55b4089863a0d94044404189be0002017ca1f0082029401785e7143206043a9864d20ae3e24505806b00b5023e7f483231dad01ae2e9820a805f287c02080a500d6203c27587fb005e286401189d112e2043450d406b8c9a3e2482b86090bf2060450c8a1b1416003c38685b512e1010604789ff0c9a21ec02080df1f122a9c4f8803d2216282c87880b48083037c02084cf20861794889856300d5023e061808d85d21794889832301be19342e1408b892610fc1d240898c9a1a6c106877d0621020e73388d3042901de4c189a5134204d4087851f0c4619fa02cc393039d0036006881b011a02440458879091a05f2023c63b0ce5011606f805a801b011c041800d077a21a402c808d011e218c44a832d122a011202cc00d0cda193402c90f5011201dc76b8f4d01ee1c9c1ba8547074d01de0448059001a02ac1d380ed1f8e01da055c64d01ed0226326800d01ee016404482ad21ea1934336808b011e3b5c7a681b306ee343c17f892280b30034326808d0122023c02c80f71bd501660068059011319b40c5818d111e1a0202cc64d0122022c04780f71a250036048808b011e016405c80ab0112344c211800d1dae3d340658c6a801b033c02c80890846022c048808f1a2602e40068d2116560c12006c0910112022c02c800d1a5e02ac0608d2a801b01640458091011202e421182b71a42033c0d88ceb015634ac25e84b31a4a34a45908d23016600341c385e910b102ce211808b01222c3c1a48bb707be10b40c48baf0e162fc2006c08b0122023c689800d0166160c2d18d0d1a5a0bb42b5821b1a0a3f6412886b71a322c445f8804b01e22b92067c0b900b2022421180910116023c68980d901ae14aa065c03104b1022605580b900b20224047808b074e06c46718d171e8612f422a4089815602e4563905f01962d3c04480ab20be0164046808b19fa33fc0608cf8819702e47b440c18d16235428c88cc815702e402c808d0116023c05581b50376108c67a8ac71eea14c2055c0b900b236b4791809101162c3c2118f8d173a377401886390a66022c048808f1a26036423f847b049602ac44440b9a1960164211866f0692061c1ef40ab9616088c686405980b216c42f388c480b3063402c40838a22020c02cc05916c502267b48f971f190166048808b011e19bc2d88089161201645874089a09216c2041c08b011e020c2d8904b20922c22041c047111e020c04484e30452078a041c08310d221bc424808b01be220c37d88890aaa16cc09888268107131c26f8083068621d443184890cd6037c0eb88828107223c16f40599f2e07d2023c0590002137c43a8047038e206a023c0470dde1da46e68022808f142c046808b008d016602d887900460244407805910b9017610880498206008a023c15702fd011639e8b428083156c30140278aaa16d42864021815634c442981fb0205) (ReplayFast.packedGroup 6 0xc2c3be81f1002a04043884051808a195400b85e7001619b41a4848b041e10fc0284071801e01fc02d84fb001e005c21e909507b5005e02283d30caa005c5e5865c807f27bc4d7802f12dd005e003804500fe0b3c01f82ae800f001c03f8017019d001e0038044802b00d400f80be800f01fc1de8655011a0dbc80d8e6f04ba01c4532800703b60f4c32a836f002a406c12e80db006a007c0798e6f01561fc438880bf8516299a003c65506de0f4c16c80ab0446094c003831a808b011426740ab8d2e02ac3a585f900fe149405f836505a20c8c2d3908b069902fe3a588b30ff60aa403f8f391b4d02ae05f80ab0ca6159205fc5f90c12033405f874b0bce0c8c05540b185c21cda053c5b3001102965ac82250562459204ec7c50c71026e02284be812f0f04004409189c60002045c4cb0011022608d8dcd099a41aa043ce9b1d2e13b46f7407f9186153403f864d0d36235c1c9862480ff417c326869b1186138c004807f010e360406440879186138c26f807c80ff1934336861711ae0bfc57c407d80160f52023cc2d09da325a017c63b0ba900ae1bd8008801f003c4f88089008e00ac011802f000201f42728a1f13a2016c175848113c501f60e3804680d30acc004402f801600bc2718661005e017e27180010f620c7a017ca1907f200bc341802b00be000426384e100b611c40118a0b0c86274409a8489098a0eac3b9405f801e27c2015c00f101e27c2007c06900be003c50f804713a225c403e87b1005600242dc8075010e278c04589b10692301403f86888117013c3598d1a810f003c0158009008e134c26b407d92e2003c50f8047030201f44d88753077a038c4f1407d80fa278c02d800f143e199423687e703f901f62f3805b001e287c023848114160186540820a80bf25c40078a1f00c2017c0c04061943628e4467405f8b6a03d2023c02300be00240308047010d017e030893f00fa137c5058dcd0ede1b8402f808a80fb398c269893f00c2274409a807d09be1a4406f86fb1432286c2d98de080fb282c03e814d1b99022e505807d09b2054a030c1cf008f203c00084c7008e002403084df127e27440118a0b00fa373409a876f12e21b840a7406180c2287c044c00f00d3002c50c4061808e002400084c700b624fc4e880230e2e04d43c686df02a2017e03a8970808f0fe40178047127d013e0fd8f02808f000427084e30046282c009805a804f04ec5a240138236187a004c00913fa008c8788489099a002c0eb8a028013009c5028b2f00b6011c4f680910fa6277c0278013001224f402385cb00b643b4011896d13da147c38b86850f120ae415d8eff135a102c0938b46808f203c023404f872e017a023c05f0026011c0538a02808f008c02380131412016c4e6804f05d6277c004893d13fe1ab438b404f809e016c0238a0913fa000426389ff011e3fac21e8180809f013c02fca05004f017c061802680bf06040058a0300be25b42da87a300c2024435389cc80bf002c501863b0c2a43c402f40618122190401386150016280c38f8555011206042ec82fd00c205641218068811318c40484061847a0562013c00b0c2a43c4501896d004e26b2023c00b014900f63388bc1084a1a3c3f4822b0f4a164a009c00b022a060401e8a050bda156400989ed0bce26b450190f112da1b4c013808b08061144098403d8df6002c50185e7007a131c0b48089002643c44f689ad127a011c04e8715104225b201ec67d0cea19ec1ef801313da26b40c0896d007a280c0fd80a513be038c504403d8cf619f433a8b6480270604407867b0cea175c01e8321001609cc0528a030da625b42ab8a09135a2734030864500260b5c396872f0f321c94343856f07fa0bda045c67d0cf619d42da808a807b0004263867b0cea002c1398a03040a1b4c4ef8169012e00f408a40979406137c1ea845b0252023c6a2403d8cf619d413985d700020224005871f0002131c1b0803c8123002c08a408b96ca280a044c0b109be172a02fc4e70f6d00a62aa85b5005101163268045217a00042a687b909e10116005804505de017c53980a51b02032432680010cda299c1ea8f47093a02241b4405f8c9a0bbc46b83931eea000404487b9101215943cb84e100be022c048907302c614dc3998d30812319342b287b90121022e02f88d707263dd432682ef011220242b287970f72022c0fc8091861603c42c7408b800201142a684e100b6017c17780890f2e06040358a11139e030c2da8211040a383202fc001008a15342708aa7036e145c26386790302016c2798974808b3b5c1c988d6802b1a6c23f86988017002c04680df0a6201144078663008a2da43ba8015008a002c407805f012d005600a800b008a2da46e886290136197200ac015008a0c4c0058b23175603345b48f9302e2426c23e867701be0004046808b0cb2008c2388d68802b01145b480d10bca037c06580c112da203c005808d139a07ac2a280010596017c272917101222a6456f87ab093e00542bf835708d6277a068c5e501be2da402280cb101e002c04680c1139a25b416588cf044e024c3318aa3153a147c36d40cb80020e341c8865d224a18a4395849f0af1030606085e5008a203c2a2805f0dee1802060c04500162da404dc2cb179502461619063017501160488b690016179402282a703ce))) (q (q (ReplayFast.packedGroup 6 0x27da032c00112d5018e00089f480b300044e5405580022772026c00b0bbe293a022c0010de1010600080cb008900ee000810c80670004582400d800e25ea004c023001a32045ba8008801b2dd400080f10d8e03fc6c090731e3201346b38dbb1c4e007c01c8e99028e03e475484e3085a3f1c4498ead1d3e08840d683a3004a3a34210822f001900260008ba900da00240e78fc702ea010468f803b0016233c113802500b239e4019805480b300047b58c5716c606ac0c9807280ab347c73c829301c2096c10280f4808300040e78197031e06542dd8072801300243318072806701b485b82371662389a004c03309be138c80e8c8100ea002c00440339d52197c0198d6720ce36ec0a486c7190100ce0a58147190203fc6dd4031800227ea015c06309c2198400ec001063d00261ea816d1d3100161f8806880030024011809100b60004003800b101e28b400e89d501860ef409640018302176c004809100b600145538001098e18ec015800706c22852015c1810002131c0048091078e12242ed8667000a2a9c5eb4021814e084a004c00500fa00c418e800500021394010807f004600244b7897b12ce0424007400980020014015812909ca00840118075001235d460188871ade03946b94009804601d40008005005604a42728021001230340648c068013221c0048d79019235da004c0c1001235f2018c005005604a400084e50042008c0188d63006601d45ff88871aca00246b34033800a3fea018c005005604a400084e50042008c7938bff119e01d44bb8f9501563592015c0050002071c272401d8046001450789430112203c4ea401181962002002c0c3013a00040428659063a00ac2708011167e04fc8178933006200740198b2301aa035c0028221062e01542e04011813a00ac00084e1010a3c9c32c831d093e128c24e8011008201641ce8f330986040c04680050702026c70286390b560c2c3a3802300ca02a204ec085073a004402084c300220104799805081372c8c0f6859c810b043c01540819f2a03aa015c80f00021384015901d010202143fa8887003e0314063809b095a14e4028409b8002138401587f516a900ae00084e101361964015409b8cba0e6432e809b0cf62e2204dc09b0002203c32e804109c200440338059073a3ccc2618103013a0cac3078051070216b431990d2813b2d640858e04813701040088f3300021384008809b013a003c256848f0922111c09b8046813b02bc082800f088e011a008c1bd0021025e05f80c11945021e04380d10192039464a40878176327c0048ca880f73b7c0718cb680cf1a2436480c90d9d00460038087101e0e4c04681c3000213846c08659002201040078531012e019c1c080bd013a18cc2d68fed16b201ec2359097008d02f6077868880cf025c020800f0a6200042708d8100221be40238001010e196440780110a2613840c184ad063218cc31b9097038240c2023c067017a011c06980bf01e630c2069cec709da37da023c0d10192011a05ec0bd01a2032464e40bd996a02fc7664097810e0e7400084e1012e2edc307406781ee019c06980fa812f025c00740bb81a6036c7624097810e0e4c407800109c202ec02080111b0214c405e839d008200042708513068e3604407800b07be183c102885b0616149c3bb40878a26004432e862b095a235c00084e100824074007853109c201a437c8183010e025a05ec0bd193a32d40048ca6817b02f406980db1d8502f676680e31db900462898347017a0b7434088bf000213844078d810d1203bc37c8b210d5e004205ec00109461274289834709c2010433a880f021e196408d811f0bd2156c2fa80ed22360ef431c81f3017a0b8a08fc6750a260d1c00084a309c201041ef848122363d1c0de8f8c8237002c00084e114ce3d1c0878659101e19d424e804109020da2087c00109c2233c7ca8d8101d7046c075810f1d45046e0758c7c80ef2684268807682333e5408c8e86805b160c016887d08523a2c74384491d1904660698e8c822b31e471182371ced043e0688e9e821b060c0e740178bbe005a085c6370dfa1c4c79d4017802e1072084c4cd09320e1204bc183012e003a081cf330279021e04380d30f7d03ae07580cf01ca3202075c0eb190904060808c7b01b63a52080c00901a631f207ece8701c63a2207dcdfd1dde13b477540f3995a13b465a40df87c20d4a04bc0f31d4d023e6b5808f1ac63e546b280e51acd023e0648d66804302440104049812e2f5a010c0c3038e010402480df1a62032c01082051a620f540478e2e81ef32f420a8c3481eb347c73c82651c4d03ce75584ed1be103be36580e50d9d03b63278f171fde156c1c084c90cea3d2c31c40838082020a075c0db1d59039e293800e80130fec00440e5880a0022071c4010011036e203800881a7104c00440d1883e0022067c40d001101d603a8008819b16dc00440cb8b720022064c411001103061ff8008817f106400440b189b20022055c3e30011028600f87ca802b002c00a408d83ca0672038c343016101460038aaa808b002c4fa401787860022003c181000e0114407800b07a601fc00b8fd3040a01440e7401780e20114407800b001e19a41e9807f039e1ee47498017014204744cf8991218227241c74017808a02ac32a865d002e203c005807f0212) (ReplayFast.packedGroup 6 0xce204800e805b006c0318065019602241e3889d0f2a1e842ab864101561642015c0630062010c00d808909c6016c2f38060804f1424244808b0091001616c8004803b00743fa8ca8803b31dc4438e82803700ac00d80250ca2399c02d401b8a7601cc001809d07ea360407080bd0006014418680ba803332a480e8d78802b0fd437b860f0bce02ba006c00d0ca2002c015865b0112131c0148062801b016417280248013194401240038006002400680e1002a2f2c5aa400d80060024070801517962994001800901c200545e5861100060024039801b004a193c33a8019003a0c0457c83b3086a003200ec561000e1bec004809d0c9e16b425c83e916420edc1da84e5095a00b400740198006175c37d800900e6006c0488015001608140708bcb0c9e0064185801d077a009c2708121206100760048073003600642eb801d00061bec00a800b004a081400480e1179601cc00d830b000e027406d802709c20324797909c804f001c4bd8665023a2a9c3db873d00ca2d0c4b4401d802a00241de8072803701bc36380bf0352066200cc015001201cc1de8003004a087433a800900e6024407080151796193c00c80370c1e166c0134019800600941808675002a1bec00480e117960274327801b09c2068c006849d0031006e0018015001203845e5860f00060054012871906020c1c18186750b4616848b485d7004a005437d8009013a0384039800b098e160c22380330006001c2438039179610d425c83bf0a36130406e801b036e2a9c1b0805a8037001c53b8aa7040a0b944bd80ad145a08e41ad8841034e2c0c059844306ba00bc2f840198fa2183a00ac003001201cc00a801d0122027400c867b030e17cc7804019801201cc00a866f16c500560018009013a038403985e7002a23148128ef2802b000c32786fb0016002403980e1013a007400380db002a0d2404885e70c22098482083df0942006416484b7064d0066004809d204a1844070826120e6006401140158bce0d2400a9161014209644628bda8013002c37d864f0106415c2a6854f1b0200d437c801b07aa019c00481a900762d8c7e4403b8df6153c594801b8df600d400d803f1641006e37d864f20ae00d437c8d810a9a029c00d8067001206a401d8fc9007e07147978561043d00fe05785fa8077415c05382d915f2068c30b80af0c1d00d6327808320ae3604005803387aa003200dc0950132006c004402d807640740234027820e01ec4a54025803a000a00fc05f00050036043803e80072dd433180028013011c0074005a282003c0aa849a8007233c03c805700b6000c02c802300ca01b4012809305d6029402a400380ae0014013805b0cc21384553800312ce198426385430f123bfc564800c8007015c002802700b619842708aa7006600240018a108013198427084c7014600b4332804d1b09000e004801f000500ce02b8009000a009c02d866109c22a9c011829f0f161d9c76a81171ad2001c022402780ae016c28f800d0007000c012c0b500621e5c0124003801201e40138003000e28c404985bf014a27aa001c007125a024c1588ee51d7202940018114805b001c5294027800e276a00fc21106a201fc0124005801201e402b80070016001408e897b0cca007c01385e3005a00cc553816d0f6e38943f3917b016e43640604033800e120403e80d500ba01c2016c00b000e01e402b866107aa1204251802300fa03540bc402780160b0c330830d16c60f540b684a11b7231ec6b181450045007e00280790012002c16181750cc2081434a8ee104b6179c186805302da31ec6dc801f150a34745d281451756358a002c05700f2002400582c3000a08141869124803f01a4759860c800b00240058833044e089406c803514ce0012004c0790066001c330800900de1b8c02b802d003e009c3fa8025085a14c42e48467045e115c681401f80f200cc025801f044a39ea025cf19018a031c028402d80f2015c0164033801601bc025820502e20d240fb402d8046001c3308d81017e0384019865d0352089c316914101aa00b403b407f85623b9475c811480f301cc02bc8cf01021984271807f00ae1e1c1fa80c300bb046463c40578cc2137c02b8085013e059c04084e301d23a2402e8078810b198426f8057025202046b0807f0152038a040c66109be015c09484e300fe023c220809f06a202140ab808880af19842718d8100ad01c607e8c7880af015c038866109c6233c04040718012198416184e30202233c1fa809701b2035c046883080af0024038866109c601fc02b80d518f20344748405780e201fc33084df09c6037c06791231ff20e8402b8101119e0fca067c661004601fc4bd854d01ce35a2038c07f12f61984011854d018602a403e8009001e157c03880cf0a4e35a2067c66109be138c7fc812b1e5e040204bc225044e00d41fb4033815200ca03dc113022218e201fc03f012e01ea01fcc991d9e033c75f4001800200fa05ac0010169038e0008ac481c300047e340db80023f8a06ac0010c25034e00084fe819300042de40c380021bca001c0010005030600087cc817f000444940bb80023daa057c0011ad902a600088c6814f0004312409d80023a4a04dc001151d024600090e2811b000462b4089800227ba042c001127501f6000837880e700040e7406d8002)) (q (ReplayFast.packedGroup 4 0x16c00380a7145a008c0098b7d0fa6250c1a5800513cd003e00d80010016001c5078a2d0cca173c0134009800200342c1800900b6010c27180cd0046002c03a80ab001e26d415d801d176e0052007c01b0016179c37b8ca9003202e46984009803600040058a0f000e003c5164003803600040058a0f099a008a000c01b000e000c0008009142a28c41e38023016200443b5879b0041004600d800700662852004c01b0002032c001800d004601d40048011135e284400b8f1e80230024000802300ea032c001800d078e02c400889b70aaa15b43ce876d006500460658011002f1c04027400980360004065800300121a4c00d802314220f1c05886650bbe0762004c0010cca032c00b86310c82003400080cb00120d3c01e4009803613e459489e08003009400d80290cca0024001800d0f622a9c02d8001005e26dc007c6310a05002600f80090cb600a432184c70036003402d8aa70bce003c28c81330dfe1a12014c01b0012196c2638003000e28540148a30801b006c044802b005a002c03180c1001a22f402d806b03010036032802d001a01b2016c02d0016018a016c01b00ca010401580890ace034c1e382050eb100ae003800b0036018c0c080650056032c04483c7113a1e743b68031006a1bec036809b005900d600d8089098e) (ReplayFast.packedGroup 2 0xd80070016000c000896f12ea25ec332808b0e99000e005801b036e00040068975000e25ec00189770c6200143d8896701ce136a002c01b0002001c4bd896f0a06016a001c01b0002001c4bd8665117a1bec553805b0302131c28f84f28003006c006800100060024007800b141e28a432788bd154e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29764 : (runProg 6 (evenMask 217) (s29764,get4 s29764 0) p29764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s29764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3990 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5356 u26 26) u90 90),Z909,Z909⟩,⟨Z1822,Z6739,Z1822,Z1822⟩,⟨(R u120 Z2860 120),Z7490,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4290 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R Z5626 u109 109),Z1121,Z1121⟩,⟨(R Z2024 u104 104),(R (R Z6843 u28 28) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z7713 u104 104),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨(R u62 Z2358 62),Z6948,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3509⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5095 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1605,(R Z6456 u28 28),Z1605,Z1605⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7170 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5397 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,Z6760,Z1838,Z1838⟩,⟨(R u57 Z2946 57),(R Z7520 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R u7 Z1148 7),Z5692,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z6863,Z2175,Z2175⟩,⟨Z3317,(R Z7751 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z473,(R Z4861 u76 76),Z473,Z473⟩,⟨Z1447,Z6172,Z1447,Z1447⟩,⟨(R u43 Z2408 43),Z7003,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R Z5173 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z6528 u116 116),Z1659,Z1659⟩,⟨Z2657,Z7221,Z2657,Z2657⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R Z5435 u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1897,Z6799,Z1897,Z1897⟩,⟨(R u57 Z3029 57),Z7581,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),(R Z5849 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u43 Z2209 43),Z6885,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3373,Z7799,Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4945 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),Z6248,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2476 u16 16),Z7083,(R Z2476 u16 16),(R Z2476 u16 16)⟩,Z3618⟩,⟨⟨(R u80 Z794 80),Z5251,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u38 Z1723 38),Z6620,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2722,(R Z7256 u28 28),Z2722,Z2722⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4258 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R Z5505 u117 117),Z1080,Z1080⟩,⟨(R u7 Z1981 7),Z6818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R Z7613 u104 104),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5980,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2282 124),Z6904,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3439,Z7827,Z3439,Z3439⟩⟩,⟨⟨Z620,(R Z5053 u117 117),Z620,Z620⟩,⟨Z1580,Z6380,Z1580,Z1580⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R u1 Z827 1),(R (R Z5330 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z7288 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4020 u76 76) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5362 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1826,Z6744,Z1826,Z1826⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7496 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z194,(R (R Z4295 u26 26) u90 90),Z194,Z194⟩,⟨Z1126,Z5638,Z1126,Z1126⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6849,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3230,(R Z7734 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z422 65),(R Z4812 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z6056,Z1376,Z1376⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6957 u116 116),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3519⟩,⟨⟨Z685,(R Z5103 u84 84),Z685,Z685⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6472,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7184,Z2623,Z2623⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5403 u26 26) u90 90),Z969,Z969⟩,⟨Z1846,(R Z6769 u28 28),Z1846,Z1846⟩,⟨(R u121 Z2955 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4392 u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u122 122),(R Z6867 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3322,(R (R Z7759 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4888 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),Z6192,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2418 43),Z7023,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5194 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1677 1),(R (R Z6552 u28 28) u104 104),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2661 u116 116),(R Z7225 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4191 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z5444,Z1044,Z1044⟩,⟨(R u38 Z1925 38),(R Z6804 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3033 57),(R Z7588 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4636 u109 109) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5910,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2243 43),Z6890,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3382,(R Z7806 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z555,(R (R Z4951 u26 26) u90 90),Z555,Z555⟩,⟨(R u126 Z1546 126),Z6264,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,Z7091,Z2481,Z2481⟩,Z3644⟩,⟨⟨(R u80 Z804 80),(R Z5299 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1741,Z6652,Z1741,Z1741⟩,⟨Z2732,(R Z7263 u116 116),Z2732,Z2732⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4263 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5524 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),Z6826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7624 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,Z5993,Z1353,Z1353⟩,⟨Z2304,Z6909,Z2304,Z2304⟩,⟨Z3446,(R Z7834 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z628,(R (R (R Z5074 u26 26) u84 84) u90 90),Z628,Z628⟩,⟨Z1589,Z6400,Z1589,Z1589⟩,⟨Z2573,(R Z7134 u28 28),Z2573,Z2573⟩,Z3710⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z6720,Z1794,Z1794⟩,⟨(R u126 Z2816 126),(R Z7322 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4032 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R (R Z5377 u26 26) u90 90),Z926,Z926⟩,⟨Z1830,Z6750,Z1830,Z1830⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7503,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5664 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z6854 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),(R (R Z7739 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4822 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z6084 u104 104),Z1388,Z1388⟩,⟨(R u126 Z2390 126),Z6975,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3528⟩,⟨⟨(R u80 Z690 80),(R Z5121 u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1637,(R Z6488 u116 116),Z1637,Z1637⟩,⟨Z2634,Z7204,Z2634,Z2634⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R Z5411 u26 26) u90 90),Z976,Z976⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6774 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2960 121),Z7549,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4408 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5818 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2194 43),(R Z6872 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3328,(R (R Z7766 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z499,(R (R (R Z4905 u26 26) u84 84) u90 90),Z499,Z499⟩,⟨Z1484,Z6212,Z1484,Z1484⟩,⟨(R (R Z2448 u107 107) u109 109),Z7037,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,Z3608⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z7235,Z2665,Z2665⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z5469 u117 117),Z1070,Z1070⟩,⟨(R u38 Z1933 38),Z6809,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u124 (R u121 Z3048 121) 124),(R (R Z7592 u28 28) u104 104),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R Z5934 u104 104),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2249 43),Z6894,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3388,(R Z7813 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4992,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1560,Z6284,Z1560,Z1560⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7097 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3656⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1754,(R Z6668 u116 116),Z1754,Z1754⟩,⟨Z2741,(R Z7273 u104 104),Z2741,Z2741⟩,Z3866⟩⟩,⟨⟨⟨Z156,(R (R Z4268 u26 26) u90 90),Z156,Z156⟩,⟨Z1106,(R Z5560 u109 109),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z6834 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),Z7639,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1360,Z6008,Z1360,Z1360⟩,⟨Z2316,Z6914,Z2316,Z2316⟩,⟨Z3458,(R Z7847 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1594,Z6416,Z1594,Z1594⟩,⟨Z2585,Z7146,Z2585,Z2585⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z6725,Z1814,Z1814⟩,⟨(R Z2848 u56 56),(R (R Z7357 u28 28) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4058 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R (R (R Z5391 u26 26) u90 90) u109 109),Z942,Z942⟩,⟨Z1834,Z6755,Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z7515,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4316,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,(R Z6858 u104 104),Z2159,Z2159⟩,⟨(R Z3259 u128 128),(R (R Z7743 u28 28) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z444,(R Z4839 u76 76),Z444,Z444⟩,⟨Z1392,Z6108,Z1392,Z1392⟩,⟨(R u43 Z2402 43),Z6986,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3546⟩,⟨⟨Z703,(R Z5156 u84 84),Z703,Z703⟩,⟨(R u80 Z1644 80),Z6508,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2651,Z7216,Z2651,Z2651⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R (R Z4160 u84 84) u109 109),Z35,Z35⟩,⟨Z983,(R Z5423 u109 109),Z983,Z983⟩,⟨(R (R Z1870 u104 104) u116 116),Z6794,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7562 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z4486,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5831 u109 109),Z1182,Z1182⟩,⟨(R u43 Z2202 43),Z6878,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3352,(R Z7780 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z531,(R (R Z4937 u26 26) u90 90),Z531,Z531⟩,⟨Z1497,(R Z6228 u116 116),Z1497,Z1497⟩,⟨(R (R Z2453 u107 107) u109 109),Z7044,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3613⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6592,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2682,(R Z7249 u28 28),Z2682,Z2682⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R Z5487 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1945 38),Z6814,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u124 Z3107 124),(R Z7596 u28 28),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u71 Z332 71),Z4692,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5960,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2257,Z6898,Z2257,Z2257⟩,⟨Z3425,Z7822,Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4998 u117 117),Z609,Z609⟩,⟨Z1568,Z6356,Z1568,Z1568⟩,⟨(R u57 Z2518 57),Z7107,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3674⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u102 102),(R Z6688 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2777 62),(R Z7283 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩,⟨⟨⟨Z163,(R (R (R Z4283 u26 26) u90 90) u109 109),Z163,Z163⟩,⟨Z1113,Z5576,Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z6839 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),(R (R Z7692 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z6024 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2348,Z6923,Z2348,Z2348⟩,Z3501⟩,⟨⟨Z661,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z661,Z661⟩,⟨Z1601,Z6440,Z1601,Z1601⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7156 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3733⟩,⟨⟨Z864,(R (R (R Z5348 u26 26) u90 90) u117 117),Z864,Z864⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨(R u120 Z2856 120),(R Z7375 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3996 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5357 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,Z6740,Z1823,Z1823⟩,⟨Z2868,(R Z7491 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4291 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R Z5627 u109 109),Z1123,Z1123⟩,⟨(R u38 Z2041 38),(R Z6845 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3211,(R Z7716 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4799 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z6036,Z1372,Z1372⟩,⟨(R u62 Z2360 62),(R Z6949 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3510⟩,⟨⟨(R u80 Z679 80),(R Z5097 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1606,Z6460,Z1606,Z1606⟩,⟨Z2613,Z7175,Z2613,Z2613⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4124 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R Z5398 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1839,Z6761,Z1839,Z1839⟩,⟨(R u57 Z2947 57),(R Z7522 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,Z4352,Z294,Z294⟩,⟨(R u7 Z1149 7),Z5701,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,(R Z6864 u104 104),Z2177,Z2177⟩,⟨Z3318,(R (R Z7752 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z484,(R (R Z4864 u76 76) u117 117),Z484,Z484⟩,⟨Z1459,Z6180,Z1459,Z1459⟩,⟨Z2411,Z7010,Z2411,Z2411⟩,Z3574⟩,⟨⟨(R u7 Z722 7),(R Z5177 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z6532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z7222 u104 104),Z2658,Z2658⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4186 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5436,Z1023,Z1023⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6801 u104 104),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7583 u104 104),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4624 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),Z5874,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2210 43),Z6887,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3375,Z7800,Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4946 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1536 126),Z6252,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7084,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3619⟩,⟨⟨(R u80 Z798 80),Z5253,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u38 Z1724 38),Z6632,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2723,Z7258,Z2723,Z2723⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4259 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5509,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6820,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3124,Z7615,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),(R Z4739 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),Z5984,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u124 Z2285 124),Z6905,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3441,(R Z7828 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z621,(R (R (R Z5057 u26 26) u84 84) u90 90),Z621,Z621⟩,⟨Z1583,(R Z6384 u104 104),Z1583,Z1583⟩,⟨(R u121 Z2548 121),(R Z7129 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u43 Z1773 43),Z6717,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7290 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4022 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,Z6745,Z1827,Z1827⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7497,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4296 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5639 u117 117),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z6850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,(R Z7735 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4813 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z6068,Z1378,Z1378⟩,⟨(R u62 Z2367 62),(R Z6961 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3521⟩,⟨⟨Z686,(R (R Z5107 u84 84) u109 109),Z686,Z686⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6476 u104 104),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7185,Z2629,Z2629⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4130 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z5404 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨Z1848,Z6770,Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z7535,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4400,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5775 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u122 122),Z6868,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3323,(R (R Z7760 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4893 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),(R Z6196 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,Z7024,Z2425,Z2425⟩,Z3591⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5195 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1678 1),(R Z6560 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2662 u116 116),Z7227,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4192 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5447,Z1046,Z1046⟩,⟨(R u38 Z1928 38),Z6806,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7589 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4646 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),Z5918,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2244 43),(R Z6891 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3384,(R Z7808 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z561,Z4953,Z561,Z561⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨(R u80 Z2484 80),Z7092,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3645⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5314 u26 26) u90 90),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1746,(R Z6656 u104 104),Z1746,Z1746⟩,⟨Z2735,Z7266,Z2735,Z2735⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4264 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5525,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6829 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7625 u104 104) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨Z2308,Z6911,Z2308,Z2308⟩,⟨Z3447,(R (R Z7835 u104 104) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z631,(R (R (R Z5075 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨Z1590,Z6404,Z1590,Z1590⟩,⟨Z2576,(R (R Z7135 u28 28) u116 116),Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u65 Z845 65),(R (R Z5339 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6722,Z1797,Z1797⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4048 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R (R (R Z5378 u26 26) u90 90) u117 117),Z935,Z935⟩,⟨Z1831,Z6751,Z1831,Z1831⟩,⟨(R u57 Z2938 57),Z7508,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4310 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5665,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6855,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3254,(R Z7740 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z4825 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z6092,Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6976,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩,⟨⟨(R u80 Z691 80),(R Z5128 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u80 Z1638 80),Z6492,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2635,Z7209,Z2635,Z2635⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4140 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R (R (R Z5414 u26 26) u90 90) u117 117),Z977,Z977⟩,⟨(R Z1866 u104 104),Z6776,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2961 121),Z7554,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4420,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5822 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2196 43),(R Z6874 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3333,(R Z7767 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u43 Z500 43),(R Z4907 u84 84),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1487,(R Z6216 u104 104),Z1487,Z1487⟩,⟨(R (R Z2449 u107 107) u109 109),Z7039,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3609⟩,⟨⟨(R u71 Z745 71),(R (R Z5201 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6576,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z7244,Z2669,Z2669⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4232,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),Z5472,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1934 38),Z6811,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z3055 121),(R Z7593 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4670,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5942,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2251 43),Z6895,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3390,(R Z7815 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4994 u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1563,(R Z6288 u116 116),Z1563,Z1563⟩,⟨Z2507,Z7103,Z2507,Z2507⟩,Z3658⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5320 u26 26) u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1758,Z6672,Z1758,Z1758⟩,⟨Z2744,(R Z7276 u116 116),Z2744,Z2744⟩,Z3868⟩⟩,⟨⟨⟨Z158,(R (R Z4274 u26 26) u90 90),Z158,Z158⟩,⟨Z1107,(R Z5561 u109 109),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6835,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7643 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1361,(R Z6012 u104 104),Z1361,Z1361⟩,⟨Z2318,Z6918,Z2318,Z2318⟩,⟨Z3488,(R Z7849 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1597,Z6424,Z1597,Z1597⟩,⟨Z2586,(R Z7147 u104 104),Z2586,Z2586⟩,Z3718⟩,⟨⟨(R u65 Z853 65),(R (R Z5345 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),(R Z6726 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2849 u56 56),(R Z7359 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z3911 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4059 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R (R Z5392 u26 26) u90 90) u109 109),Z943,Z943⟩,⟨Z1835,Z6757,Z1835,Z1835⟩,⟨(R u57 Z2943 57),Z7516,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5686 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z6859,Z2162,Z2162⟩,⟨(R Z3260 u128 128),(R Z7745 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z453,(R (R Z4841 u76 76) u109 109),Z453,Z453⟩,⟨Z1393,Z6116,Z1393,Z1393⟩,⟨Z2404,Z6988,Z2404,Z2404⟩,Z3547⟩,⟨⟨Z705,(R (R (R Z5168 u84 84) u109 109) u117 117),Z705,Z705⟩,⟨(R u80 Z1646 80),Z6512,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2652,(R Z7217 u28 28),Z2652,Z2652⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5427 u117 117),Z986,Z986⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7564 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,(R (R Z5834 u109 109) u117 117),Z1193,Z1193⟩,⟨(R u43 Z2204 43),(R Z6879 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3353,(R Z7792 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4939 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1498,Z6232,Z1498,Z1498⟩,⟨Z2454,Z7047,Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u71 Z751 71),(R (R Z5207 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z6596 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2687 u56 56) u60 60),(R (R Z7252 u28 28) u104 104),(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z4254 u26 26) u90 90),Z88,Z88⟩,⟨Z1076,Z5493,Z1076,Z1076⟩,⟨(R u38 Z1949 38),Z6815,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7601,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4696 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,(R Z6899 u116 116),Z2260,Z2260⟩,⟨Z3427,(R Z7823 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z612,Z5001,Z612,Z612⟩,⟨Z1574,Z6360,Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z7114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R (R Z5326 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R Z6704 u116 116),Z1762,Z1762⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7284 u104 104),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3876⟩⟩,⟨⟨⟨Z164,(R (R (R Z4284 u26 26) u90 90) u109 109),Z164,Z164⟩,⟨Z1114,(R Z5577 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z6840 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),Z6028,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z6926,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3505⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1602,(R Z6444 u116 116),Z1602,Z1602⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7158 u104 104),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3735⟩,⟨⟨Z877,(R (R Z5351 u26 26) u90 90),Z877,Z877⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,⟨(R u120 Z2857 120),Z7384,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,Z6741,Z1824,Z1824⟩,⟨(R Z2877 u117 117),Z7492,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4292 u26 26) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R (R Z5628 u109 109) u117 117),Z1124,Z1124⟩,⟨(R Z2055 u56 56),(R (R Z6846 u28 28) u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3228,Z7727,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z418 65),(R Z4800 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z6040,Z1373,Z1373⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6953,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3515⟩,⟨⟨(R u80 Z680 80),(R Z5101 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6464,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2619,Z7179,Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1842,(R Z6762 u116 116),Z1842,Z1842⟩,⟨(R u57 Z2948 57),(R Z7523 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4356 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5704 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z6865,Z2180,Z2180⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,Z6184,Z1461,Z1461⟩,⟨(R u43 Z2412 43),Z7016,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3575⟩,⟨⟨(R u7 Z723 7),(R Z5186 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1669 1),(R Z6536 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2659,Z7223,Z2659,Z2659⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4188 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R Z5439 u117 117),Z1030,Z1030⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6802,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3031 57),Z7584,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4630 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z5878,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2212 43),Z6888,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3378,(R Z7801 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z548,(R (R Z4947 u26 26) u90 90),Z548,Z548⟩,⟨(R u126 Z1541 126),(R Z6256 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7087,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3620⟩,⟨⟨(R u80 Z799 80),Z5276,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1726,(R Z6636 u104 104),Z1726,Z1726⟩,⟨Z2729,Z7261,Z2729,Z2729⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4260 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5513 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6822,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7616 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4741 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5988,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u107 107),Z6906,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3443,(R Z7830 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z5067 u84 84),Z623,Z623⟩,⟨Z1586,Z6392,Z1586,Z1586⟩,⟨(R Z2556 u117 117),(R Z7130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3707⟩,⟨⟨(R u1 Z830 1),(R (R Z5333 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1788,Z6718,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7308,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4026 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5375 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,(R Z6746 u116 116),Z1828,Z1828⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7499 u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z5642,Z1128,Z1128⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6852,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3232 u64 64),(R (R Z7736 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4818 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z6076,Z1384,Z1384⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6965,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3524⟩,⟨⟨Z687,(R (R Z5111 u84 84) u117 117),Z687,Z687⟩,⟨Z1634,Z6480,Z1634,Z1634⟩,⟨Z2632,Z7202,Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4131 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R (R Z5407 u26 26) u90 90),Z973,Z973⟩,⟨Z1853,Z6771,Z1853,Z1853⟩,⟨(R u121 Z2957 121),(R Z7537 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4402,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5785 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2187 u122 122),(R Z6869 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3325,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4897 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z6200,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2435,(R Z7025 u116 116),Z2435,Z2435⟩,Z3593⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5196 u26 26) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),(R (R Z6564 u28 28) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),(R Z7228 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4200,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,Z5453,Z1047,Z1047⟩,⟨(R u38 Z1930 38),Z6807,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z7590 u28 28),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4647 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),Z5926,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2246 43),Z6892,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3385,(R Z7809 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4954,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1554,Z6272,Z1554,Z1554⟩,⟨(R u80 Z2487 80),(R Z7093 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3649⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5315 u26 26) u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1752,Z6661,Z1752,Z1752⟩,⟨Z2738,(R Z7267 u104 104),Z2738,Z2738⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R (R Z4266 u26 26) u90 90),Z141,Z141⟩,⟨Z1104,Z5527,Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7627,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,Z6000,Z1358,Z1358⟩,⟨Z2310,(R Z6912 u104 104),Z2310,Z2310⟩,⟨Z3451,(R (R Z7844 u104 104) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z646,(R (R (R Z5076 u26 26) u84 84) u90 90),Z646,Z646⟩,⟨Z1591,Z6408,Z1591,Z1591⟩,⟨Z2581,Z7141,Z2581,Z2581⟩,Z3713⟩,⟨⟨(R u65 Z847 65),(R (R Z5340 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,Z6723,Z1803,Z1803⟩,⟨Z2836,Z7349,Z2836,Z2836⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4052 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,(R (R Z5381 u26 26) u90 90),Z938,Z938⟩,⟨Z1832,Z6752,Z1832,Z1832⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5671,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6856,Z2136,Z2136⟩,⟨Z3257,(R Z7741 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z436,(R (R Z4834 u76 76) u117 117),Z436,Z436⟩,⟨Z1390,(R Z6096 u116 116),Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u109 109),Z6978,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3534⟩,⟨⟨(R u80 Z692 80),(R Z5132 u84 84),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1640 80),(R Z6496 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2637,Z7211,Z2637,Z2637⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4142 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z5418,Z980,Z980⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6777 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4448,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R Z5827 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2198 43),(R Z6875 u104 104),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3341,Z7772,Z3341,Z3341⟩⟩,⟨⟨(R u43 Z503 43),(R Z4909 u84 84),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1495,Z6220,Z1495,Z1495⟩,⟨(R (R Z2450 u107 107) u109 109),Z7040,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,Z3610⟩,⟨⟨(R u71 Z746 71),(R (R Z5202 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z6580,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z7246 u116 116),Z2670,Z2670⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),(R Z5481 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1936 38),Z6812,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z3057 121),(R Z7594 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4671,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5950,Z1235,Z1235⟩,⟨Z2253,(R Z6896 u104 104),Z2253,Z2253⟩,⟨Z3413,(R Z7818 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z599,Z4995,Z599,Z599⟩,⟨Z1564,Z6292,Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z7104,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5321 u26 26) u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1759 u102 102),(R Z6680 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2745,(R Z7278 u104 104),Z2745,Z2745⟩,Z3873⟩⟩,⟨⟨⟨Z161,(R (R Z4275 u26 26) u90 90),Z161,Z161⟩,⟨Z1109,(R (R Z5562 u109 109) u117 117),Z1109,Z1109⟩,⟨(R u71 Z2016 71),Z6836,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),(R Z7671 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1362 u28 28),Z6016,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2319,Z6920,Z2319,Z2319⟩,Z3498⟩,⟨⟨Z652,(R (R (R Z5082 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨Z1598,Z6428,Z1598,Z1598⟩,⟨Z2596,(R Z7150 u116 116),Z2596,Z2596⟩,Z3719⟩,⟨⟨(R u65 Z854 65),(R (R Z5346 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z6727,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2850 u56 56),Z7367,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4060 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z958,Z958⟩,⟨Z1836,Z6758,Z1836,Z1836⟩,⟨(R u57 Z2944 57),Z7518,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4340 u109 109),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),Z5688,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z6860,Z2164,Z2164⟩,⟨(R Z3261 u128 128),(R (R Z7746 u28 28) u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z455,(R Z4842 u76 76),Z455,Z455⟩,⟨(R u124 Z1427 124),Z6144,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u43 Z2406 43),(R Z6993 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R (R Z5171 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),(R Z6516 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2655,Z7218,Z2655,Z2655⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z5430,Z989,Z989⟩,⟨(R u38 Z1879 38),(R Z6796 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4558 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1194,Z5842,Z1194,Z1194⟩,⟨(R u43 Z2207 43),(R Z6881 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3357,(R Z7794 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4940 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1499,Z6240,Z1499,Z1499⟩,⟨Z2459,Z7049,Z2459,Z2459⟩,Z3615⟩,⟨⟨(R u80 Z787 80),Z5212,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1704 65),Z6600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u56 56),(R Z7254 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4255 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5495 u117 117),Z1077,Z1077⟩,⟨(R u38 Z1950 38),(R Z6816 u116 116),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z7602,(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨Z334,Z4708,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z6900,Z2279,Z2279⟩,⟨Z3428,(R Z7824 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z615,(R Z5035 u109 109),Z615,Z615⟩,⟨Z1578,(R Z6364 u28 28),Z1578,Z1578⟩,⟨(R u121 Z2541 121),Z7124,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u1 Z823 1),(R (R Z5327 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u102 102),Z6708,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2781 62),(R (R Z7285 u104 104) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩⟩,⟨⟨⟨Z166,(R (R Z4286 u26 26) u90 90),Z166,Z166⟩,⟨Z1118,(R Z5583 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2022 71),(R Z6841 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z7701,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),Z6029,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2354 62),Z6929,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5088 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1603,Z6448,Z1603,Z1603⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7165 u104 104) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3737⟩,⟨⟨(R Z885 u26 26),(R (R Z5353 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1820,Z6737,Z1820,Z1820⟩,⟨(R u120 Z2858 120),(R (R Z7390 u104 104) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4018 u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,(R Z6743 u104 104),Z1825,Z1825⟩,⟨(R u120 Z2908 120),Z7494,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4294 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R Z5631 u109 109),Z1125,Z1125⟩,⟨Z2083,Z6848,Z2083,Z2083⟩,⟨Z3229,(R Z7733 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4805 u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z6052,Z1375,Z1375⟩,⟨(R u62 Z2364 62),Z6955,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3517⟩,⟨⟨(R u80 Z682 80),(R Z5102 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6468,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7182,Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5402 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1844,Z6766,Z1844,Z1844⟩,⟨(R u121 Z2954 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4384,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5761 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u122 122),Z6866,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3321,(R (R Z7754 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4882 u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1464,Z6188,Z1464,Z1464⟩,⟨(R u43 Z2413 43),(R Z7020 u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3578⟩,⟨⟨(R u7 Z725 7),(R (R Z5193 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z6548 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z7224,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4190 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5442,Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z6803,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7586 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4634 u109 109) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1208 u56 56),Z5906,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,⟨Z3380,(R Z7803 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z550,(R (R (R Z4948 u26 26) u90 90) u117 117),Z550,Z550⟩,⟨(R u126 Z1542 126),Z6260,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7088,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3642⟩,⟨⟨(R u80 Z800 80),Z5297,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u38 Z1729 38),Z6644,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2731,Z7262,Z2731,Z2731⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4262 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),Z5520,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),Z6825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7622,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4743 u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,(R Z5992 u28 28),Z1352,Z1352⟩,⟨Z2299,(R Z6907 u28 28),Z2299,Z2299⟩,⟨Z3445,(R Z7833 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z625,(R (R (R Z5073 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨Z1588,(R Z6396 u116 116),Z1588,Z1588⟩,⟨Z2560,(R (R Z7132 u28 28) u104 104),Z2560,Z2560⟩,Z3708⟩,⟨⟨(R u65 Z840 65),(R (R Z5334 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,Z6719,Z1792,Z1792⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7309,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4030 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5376 u26 26) u90 90),Z917,Z917⟩,⟨Z1829,Z6748,Z1829,Z1829⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7501,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5649 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6853,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),(R Z7738 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4821 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,Z6080,Z1387,Z1387⟩,⟨(R u126 Z2386 126),(R Z6972 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3525⟩,⟨⟨(R u80 Z689 80),(R (R Z5119 u84 84) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1635 80),Z6484,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2633,Z7203,Z2633,Z2633⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4132 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R (R (R Z5408 u26 26) u90 90) u117 117),Z974,Z974⟩,⟨Z1859,Z6772,Z1859,Z1859⟩,⟨(R u121 Z2958 121),(R Z7544 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4404,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5817 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u122 122),Z6871,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z493,(R (R Z4900 u76 76) u117 117),Z493,Z493⟩,⟨Z1475,Z6208,Z1475,Z1475⟩,⟨Z2437,Z7026,Z2437,Z2437⟩,Z3594⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5198 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),(R Z6568 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),Z7234,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4216,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5467,Z1049,Z1049⟩,⟨(R u38 Z1931 38),(R Z6808 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7591 u28 28),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4648 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),Z5930,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2247 43),Z6893,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3386,(R (R Z7810 u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z570 u28 28),Z4965,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1557,(R Z6276 u104 104),Z1557,Z1557⟩,⟨(R u80 Z2493 80),Z7096,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3651⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5317 u26 26) u90 90),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1753,Z6664,Z1753,Z1753⟩,⟨Z2740,Z7268,Z2740,Z2740⟩,Z3861⟩⟩,⟨⟨⟨Z155,(R (R Z4267 u26 26) u90 90),Z155,Z155⟩,⟨Z1105,Z5531,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7637,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,Z6004,Z1359,Z1359⟩,⟨Z2313,Z6913,Z2313,Z2313⟩,⟨Z3454,(R (R Z7846 u104 104) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1592,(R Z6412 u28 28),Z1592,Z1592⟩,⟨Z2582,Z7145,Z2582,Z2582⟩,Z3715⟩,⟨⟨(R u65 Z849 65),(R (R Z5342 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z6724,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2839,(R Z7354 u28 28),Z2839,Z2839⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z5390 u26 26) u90 90) u109 109),Z940,Z940⟩,⟨Z1833,Z6753,Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z7513,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4312 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5680 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z6857,Z2157,Z2157⟩,⟨(R Z3258 u128 128),(R Z7742 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z440,(R Z4837 u76 76),Z440,Z440⟩,⟨Z1391,Z6100,Z1391,Z1391⟩,⟨Z2401,Z6979,Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u80 Z693 80),(R Z5151 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1643,Z6500,Z1643,Z1643⟩,⟨Z2639,(R Z7213 u116 116),Z2639,Z2639⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4144 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z5419,Z982,Z982⟩,⟨(R (R Z1869 u104 104) u116 116),Z6793,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2963 121),Z7561,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4452,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z5828 u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2200 43),(R (R Z6876 u104 104) u116 116),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3351,(R Z7777 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z514,(R (R Z4921 u26 26) u90 90),Z514,Z514⟩,⟨Z1496,Z6224,Z1496,Z1496⟩,⟨(R Z2452 u107 107),Z7042,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3611⟩,⟨⟨(R u71 Z748 71),(R (R Z5203 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z6584 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2676,(R Z7248 u28 28),Z2676,Z2676⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R (R Z5484 u109 109) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1937 38),(R Z6813 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3059 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4672,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5956,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6897,Z2255,Z2255⟩,⟨Z3422,Z7820,Z3422,Z3422⟩⟩,⟨⟨Z603,Z4997,Z603,Z603⟩,⟨Z1566,Z6352,Z1566,Z1566⟩,⟨(R u57 Z2512 57),(R Z7105 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨Z811,(R (R Z5322 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1760 u102 102),(R (R Z6684 u104 104) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2772,Z7279,Z2772,Z2772⟩,Z3874⟩⟩,⟨⟨⟨Z162,(R (R Z4276 u26 26) u90 90),Z162,Z162⟩,⟨Z1112,(R Z5565 u109 109),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R Z6837 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),(R Z7688 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z387,Z387⟩,⟨(R Z1363 u28 28),Z6020,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R Z6922 u28 28),Z2320,Z2320⟩,Z3500⟩,⟨⟨Z657,(R (R (R Z5083 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨Z1600,(R Z6432 u104 104),Z1600,Z1600⟩,⟨Z2605,(R Z7153 u104 104),Z2605,Z2605⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R (R Z5347 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z6728,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2851,(R Z7372 u104 104),Z2851,Z2851⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R (R (R Z5396 u26 26) u90 90) u109 109),Z961,Z961⟩,⟨Z1837,(R Z6759 u104 104),Z1837,Z1837⟩,⟨(R u57 Z2945 57),Z7519,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4342,Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5689 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,(R Z6861 u116 116),Z2173,Z2173⟩,⟨Z3263,(R (R Z7749 u28 28) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z462,(R Z4848 u76 76),Z462,Z462⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6168,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2407 43),(R (R Z6996 u28 28) u104 104),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3551⟩,⟨⟨(R u7 Z719 7),(R Z5172 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),Z6524,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2656,Z7219,Z2656,Z2656⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4170 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z994 u28 28),Z5431,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1888,Z6797,Z1888,Z1888⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R Z4560 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,Z5846,Z1203,Z1203⟩,⟨(R u43 Z2208 43),Z6884,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3359,(R Z7798 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4944 u26 26) u90 90) u109 109),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),Z6244,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2475 u64 64),Z7082,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3616⟩,⟨⟨(R u80 Z788 80),Z5223,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,Z6604,Z1712,Z1712⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z7255 u28 28) u116 116),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4256 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5499 u117 117),Z1079,Z1079⟩,⟨Z1977,Z6817,Z1977,Z1977⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z7612,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4720 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5976,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2280 124),Z6903,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3434,(R (R Z7825 u104 104) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z618,Z5041,Z618,Z618⟩,⟨Z1579,Z6368,Z1579,Z1579⟩,⟨(R u121 Z2542 121),(R Z7126 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u1 Z825 1),(R (R Z5328 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u102 102),Z6713,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7287,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4288 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,Z5597,Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z6842 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z7703 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1368,Z6031,Z1368,Z1368⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6931,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3508⟩,⟨⟨(R Z677 u30 30),(R Z5089 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1604,Z6452,Z1604,Z1604⟩,⟨(R Z2611 u122 122),(R Z7168 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3738⟩,⟨⟨Z897,(R (R (R Z5355 u26 26) u90 90) u109 109),Z897,Z897⟩,⟨Z1821,(R Z6738 u28 28),Z1821,Z1821⟩,⟨(R u120 Z2859 120),Z7489,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29764 ok29764)
