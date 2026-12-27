import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 900825484362317888) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436432397) (lf 134702523777060) (lf 5436432397) (lf 5436432397)) (node (lf 3326231) (lf 882786896194338836) (lf 3326231) (lf 3326231))) (node (node (lf 13490004101) (lf 1409064) (lf 13490004101) (lf 13490004101)) (node (lf 11611185293) (lf 136353669906516) (lf 11611185293) (lf 11611185293)) (node (lf 66526426865737) (lf 134703328395332) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424597) (lf 747685506053357600) (lf 3424597) (lf 3424597))) (node (node (lf 46732801122309) (lf 1409076) (lf 46732801122309) (lf 46732801122309)) (node (lf 105016045559963) (lf 137997836943368) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 747672310303211528) (lf 15369789603) (lf 15369789603)) (node (lf 10469212171) (lf 972886383511928902) (lf 10469212171) (lf 10469212171))) (node (node (lf 120409073901723) (lf 8264979114614571089974) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781943) (lf 6125039685380314759180) (lf 16577781943) (lf 16577781943)) (lf 900822184887795723))) (node (node (node (lf 1597573) (lf 85767678656540) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1116998268757917760) (lf 15235080355) (lf 15235080355)) (node (lf 1695943) (lf 134702523793446) (lf 1695943) (lf 1695943)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407))) (node (node (lf 702640716170477700) (lf 1035927976698888232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388643) (lf 9150593986731289870426) (lf 12282388643) (lf 12282388643)) (node (lf 190221619183642) (lf 138003609108554) (lf 190221619183642) (lf 190221619183642)) (node (lf 3318163) (lf 972865487422292000) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 14228488276) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592315) (lf 1103489670241091596) (lf 4362592315) (lf 4362592315)) (node (lf 16577781927) (lf 855758701360300040) (lf 16577781927) (lf 16577781927)) (node (lf 123154362794024) (lf 104460584615998) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 88521223397517) (lf 8265042165009354391606) (lf 88521223397517) (lf 88521223397517)) (node (lf 98530627489893313900199942) (lf 1103469879971020826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056381) (lf 882806691430170636) (lf 2056381) (lf 2056381)) (lf 1008911876090232843))) (node (node (node (lf 4630585349) (lf 7822239228152575868956) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 9150539933640156676168) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933972254741) (lf 1130512369530224682) (lf 48933972254741) (lf 48933972254741)) (node (lf 3506485) (lf 909809595080851478) (lf 3506485) (lf 3506485))) (node (node (lf 1695903) (lf 12885426216) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1103458883646619656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 6124949611188743929864) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619))) (node (node (lf 14563860617) (lf 1116994970222805044) (lf 14563860617) (lf 14563860617)) (node (lf 21475369022) (lf 1103469879568367636) (lf 21475369022) (lf 21475369022)) (node (lf 2023669) (lf 74773770665992) (lf 2023669) (lf 2023669)) (node (lf 1409163) (lf 122059079090246) (lf 1409163) (lf 1409163))) (node (node (lf 1302559) (lf 119858981978166) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 137999044706330) (lf 57729796874311) (lf 57729796874311)) (node (lf 3285391) (lf 972854492306014220) (lf 3285391) (lf 3285391)) (lf 1117002667811340360))) (node (node (node (lf 1105927) (lf 9150485866255372320796) (lf 1105927) (lf 1105927)) (node (lf 1333088032240467976) (lf 1008922871206690900) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9003002018649834291348) (lf 134704671424600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440961) (lf 7453250302382673575962) (lf 3440961) (lf 3440961))) (node (node (lf 1543675923) (lf 123151745466408) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 138001058430984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769360) (lf 5903651732698609958920) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539327) (lf 855785095679164458) (lf 3539327) (lf 3539327))) (node (node (lf 972878685320429704) (lf 1117009263874179124) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 6644342851) (lf 137998642053140) (lf 6644342851) (lf 6644342851)) (node (lf 2040053) (lf 7969660049559096819724) (lf 2040053) (lf 2040053)) (lf 837769595309211702)) (node (node (lf 14966841503) (lf 9150449853951027707962) (lf 14966841503) (lf 14966841503)) (node (lf 110514274869385) (lf 1103489671583268896) (lf 110514274869385) (lf 110514274869385)) (node (lf 3293453) (lf 6272613642368306118676) (lf 3293453) (lf 3293453)) (lf 15301926998)))) (node (node (node (node (lf 548869) (lf 1117015860944044043) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (node (lf 663621) (lf 1103490771363348516) (lf 663621) (lf 663621)) (node (lf 3277083) (lf 891794097059708948) (lf 3277083) (lf 3277083))) (node (node (lf 106507) (lf 116553870114856) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1117012562409111638) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 1130514570432561222) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359063) (lf 101165808025632) (lf 3359063) (lf 3359063))) (node (node (lf 14295408787) (lf 125356540788790) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 1130485979237498892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134155788370116) (lf 7453250292487068925960) (lf 134155788370116) (lf 134155788370116)) (node (lf 11543863336) (lf 972888582535184458) (lf 11543863336) (lf 11543863336))) (node (node (lf 8043618172539944263818) (lf 9150422830154240180278) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182341) (lf 1103489670912180246) (lf 125908377182341) (lf 125908377182341)) (node (lf 206716307161192) (lf 7305631306099873546252) (lf 206716307161192) (lf 206716307161192)) (lf 102260353220619))) (node (node (node (lf 1597575) (lf 900814493943660572) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 8486511185782886891584) (lf 29139809902627) (lf 29139809902627)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 999890386807996438) (lf 3309863) (lf 3309863))) (node (node (lf 385055) (lf 900822184887795752) (lf 385055) (lf 385055)) (node (lf 837769598262853778) (lf 9150621008329054142554) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350219) (lf 16443490384) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490145) (lf 999890387747520548) (lf 3490145) (lf 3490145))) (node (node (lf 12282159251) (lf 1008926174841929818) (lf 12282159251) (lf 12282159251)) (node (lf 4228341815) (lf 134699570298892) (lf 4228341815) (lf 4228341815)) (node (lf 66527500754985) (lf 882780299124572168) (lf 66527500754985) (lf 66527500754985)) (node (lf 136348502523944) (lf 7969885260326791331908) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 103914386186381) (lf 9150485880549023481910) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007083520195) (lf 1103473178505953306) (lf 127007083520195) (lf 127007083520195)) (node (lf 137455329837244) (lf 101164465848332) (lf 137455329837244) (lf 137455329837244)) (lf 12886040640))) (node (node (node (lf 4630814725) (lf 9150404801462079504412) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 13422477384) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1531272257522401300) (lf 1130522265135022122) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3424567) (lf 972859989864153110) (lf 3424567) (lf 3424567))) (node (node (lf 2214731789) (lf 981894675969933352) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 1130485978969063432) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 999876092217098248) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 101166210482214) (lf 3449251) (lf 3449251))) (node (node (lf 14563942549) (lf 12885426228) (lf 14563942549) (lf 14563942549)) (node (lf 12953575613) (lf 1103473178103300116) (lf 12953575613) (lf 12953575613)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219)) (node (lf 109955995041803) (lf 118754235842640) (lf 109955995041803) (lf 109955995041803))) (node (node (lf 2080595991) (lf 9150593966940080570422) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 134700510019610) (lf 57729259986953) (lf 57729259986953)) (node (lf 3547567) (lf 675621313334919188) (lf 3547567) (lf 3547567)) (lf 981901273039798283))) (node (node (node (lf 581639) (lf 1008892084881113116) (lf 581639) (lf 581639)) (node (lf 1342104577880973322) (lf 1117009263874195540) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12618104419557713788998) (lf 16845832296) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162439) (lf 882790196339834906) (lf 3162439) (lf 3162439))) (node (node (lf 10403094675) (lf 136347495612456) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1130511267736879112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025212065) (lf 999883788798607368) (lf 123710025212065) (lf 123710025212065)) (node (lf 85770966990876) (lf 122057200042026) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 50031738740763) (lf 14630469684) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 134700107366420) (lf 13624713411) (lf 13624713411)) (node (lf 991351) (lf 675616915288408076) (lf 991351) (lf 991351)) (lf 900819990092513334)) (node (node (lf 10625612834976808796176) (lf 9150485882748046737466) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972888033719779464) (lf 1130514567882424352) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3260687) (lf 720657309608706068) (lf 3260687) (lf 3260687)) (lf 704523)))) (node (node (node (node (lf 286739) (lf 136354743648267) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 8265096213702441074752) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 134701180911652) (lf 1695823) (lf 1695823)) (node (lf 3490077) (lf 81370840432660) (lf 3490077) (lf 3490077))) (node (node (lf 1155211) (lf 136347495333928) (lf 1155211) (lf 1155211)) (node (lf 1581201) (lf 1117015860944044118) (lf 1581201) (lf 1581201)) (node (lf 16711885013) (lf 134705074192454) (lf 16711885013) (lf 16711885013)) (node (lf 3178841) (lf 882793494874718240) (lf 3178841) (lf 3178841))) (node (node (lf 14295408773) (lf 125356809224250) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 1130491476795719692) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455)) (node (lf 100064886702120) (lf 122060287705176) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 18143888236565) (lf 8043645207327418089526) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 134700241387542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905708437720) (lf 6125057699778824273932) (lf 136905708437720) (lf 136905708437720)) (lf 1035930177937129530))) (node (node (node (lf 1335443) (lf 1116987276057837596) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 15302393920) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839151123) (lf 1130522264866586662) (lf 5839151123) (lf 5839151123)) (node (lf 3195179) (lf 101165136936982) (lf 3195179) (lf 3195179))) (node (node (lf 1187979) (lf 12482723880) (lf 1187979) (lf 1187979)) (node (lf 169328347742228) (lf 1117018066946818144) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 134705074339928) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309929) (lf 101166076461092) (lf 3309929) (lf 3309929))) (node (node (lf 10805764245) (lf 1867948) (lf 10805764245) (lf 10805764245)) (node (lf 106115691372703) (lf 134705073717260) (lf 106115691372703) (lf 106115691372703)) (node (lf 1621361843598065704) (lf 891787498379329544) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 105564659515403) (lf 107759119499332) (lf 105564659515403) (lf 105564659515403))) (node (node (lf 103914386137229) (lf 116560447045686) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177416278150) (lf 134702523695130) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3129406) (lf 891789697402585100) (lf 3129406) (lf 3129406)) (lf 981894675969933323))) (node (node (node (lf 13221568645) (lf 9150422815860589019164) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 8486511190180933402696) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510599237829) (lf 134702926594110) (lf 121510599237829) (lf 121510599237829)) (node (lf 3506491) (lf 6272613645666841002010) (lf 3506491) (lf 3506491))) (node (node (lf 5436088337) (lf 13422362664) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 1130491476527284232) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373646) (lf 7305577260705321746440) (lf 123160269373646) (lf 123160269373646)) (node (lf 3187075) (lf 999903582021468198) (lf 3187075) (lf 3187075))) (node (node (lf 12416458889) (lf 981894675969933364) (lf 12416458889) (lf 12416458889)) (node (lf 12953559225) (lf 1103486372243030036) (lf 12953559225) (lf 12953559225)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603)) (lf 5771788299)) (node (node (lf 10805829783) (lf 7379562422871689527354) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745221) (lf 1103473178908606496) (lf 57730333745221) (lf 57730333745221)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913)) (lf 1035944471856726100))) (node (node (node (lf 1630343) (lf 9150566931048665137180) (lf 1630343) (lf 1630343)) (node (lf 102266125508746) (lf 1026943874570649684) (lf 102266125508746) (lf 102266125508746)) (node (lf 53332287348821) (lf 138001460625470) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293511) (lf 84669375315994) (lf 3293511) (lf 3293511))) (node (node (lf 12013723795) (lf 1117015860944044072) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1130514566271811592) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764448) (lf 999887087333539848) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 900805696441352220) (lf 972881985465417790) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 85232590957989897410068490) (lf 136354743648308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1103469879702585366) (lf 14161600707) (lf 14161600707)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951)) (lf 1008906378532012043)) (node (node (lf 123705863954589) (lf 119859250413626) (lf 123705863954589) (lf 123705863954589)) (node (lf 118760746287240) (lf 134705073881120) (lf 118760746287240) (lf 118760746287240)) (node (lf 3195157) (lf 738671709728833556) (lf 3195157) (lf 3195157)) (lf 1008926169741606923)))) (node (node (node (node (lf 1106053) (lf 16643981323) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1008911876090413120) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 138003608797220) (lf 13893198023) (lf 13893198023)) (node (lf 3277089) (lf 7010456384819777716246) (lf 3277089) (lf 3277089))) (node (node (lf 9887580933094851559428) (lf 954863182198259752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959857203) (lf 15435874390) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 134703731048522) (lf 16711885001) (lf 16711885001)) (node (lf 3391835) (lf 909815091028377632) (lf 3391835) (lf 3391835))) (node (node (lf 47832446984211) (lf 13423181896) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 1130496974353940492) (lf 12684992669) (lf 12684992669)) (node (lf 13208400238713586335782) (lf 101164197412872) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 116557292929064) (lf 999907981678657598) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 1279039888305635348) (lf 105565330604086) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 47833655337027) (lf 134705073799190) (lf 47833655337027) (lf 47833655337027)) (node (lf 136905573990584) (lf 747674510937079820) (lf 136905573990584) (lf 136905573990584)) (lf 1116994971229945914))) (node (node (node (lf 1089541) (lf 10469408796) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 8265096218100487585864) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 134702523826218) (lf 14698569923) (lf 14698569923)) (node (lf 3375413) (lf 891795194960723990) (lf 3375413) (lf 3375413))) (node (node (lf 1302667) (lf 105558888153128) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 15436906598) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 5460866824533992112136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359091) (lf 972867686445547556) (lf 3359091) (lf 3359091))) (node (node (lf 10805764233) (lf 125356539822132) (lf 10805764233) (lf 10805764233)) (node (lf 105565935583390) (lf 1103464382010146836) (lf 105565935583390) (lf 105565935583390)) (node (lf 974899) (lf 909801896888844296) (lf 974899) (lf 974899)) (node (lf 123156845821963) (lf 122059078893638) (lf 123156845821963) (lf 123156845821963))) (node (node (lf 8117414157133615939732) (lf 12214517814) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964805) (lf 1103489671180615706) (lf 48933166964805) (lf 48933166964805)) (node (lf 3195139) (lf 909804097522712588) (lf 3195139) (lf 3195139)) (lf 125357748445256))) (node (node (node (lf 11074183301) (lf 8265042150715703230492) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1117018065336205384) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406084) (lf 134703731900490) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309887) (lf 720660608143589402) (lf 3309887) (lf 3309887))) (node (node (lf 10805715081) (lf 125358553333800) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 1130494775062216712) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 7305586267904576503816) (lf 123160269275294) (lf 123160269275294)) (node (lf 3383707) (lf 91266445082662) (lf 3383707) (lf 3383707))) (node (node (lf 828750302433935496) (lf 13422362676) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1597507) (lf 1130512368053829652) (lf 1597507) (lf 1597507)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795)) (lf 1105972)) (node (node (lf 12819095707) (lf 8265006138411358617658) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 134702523744288) (lf 48933703852041) (lf 48933703852041)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765)) (lf 1117009265149542484))) (node (node (node (lf 9740205138888510980100) (lf 1117018062383415324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992683) (lf 1035953272848695380) (lf 12684992683) (lf 12684992683)) (node (lf 66526963769431) (lf 134702925938750) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244369) (lf 738678306798600224) (lf 3244369) (lf 3244369))) (node (node (lf 7748434236364146507923) (lf 1117019159478976552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 1130522262853320712) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 738665111048454152) (lf 1859683) (lf 1859683)) (node (lf 85767678558219) (lf 909834889216999492) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 120407060603027) (lf 7379535399074901999670) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1103473178237517846) (lf 1613893) (lf 1613893)) (node (lf 7986798647) (lf 693631313797922828) (lf 7986798647) (lf 7986798647)) (lf 1116992772206690358)) (node (node (lf 10805813393) (lf 15302344762) (lf 10805813393) (lf 10805813393)) (node (lf 119860392116362) (lf 1103473179177041956) (lf 119860392116362) (lf 119860392116362)) (node (lf 3211543) (lf 855785094202769428) (lf 3211543) (lf 3211543)) (lf 14630871130))))) (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 8265042170506912530496) (lf 15100813457) (lf 15100813457)) (node (lf 614469) (lf 1103486373316771876) (lf 614469) (lf 614469)) (node (lf 3162395) (lf 999906879348441108) (lf 3162395) (lf 3162395))) (node (node (lf 13490069641) (lf 100059182432296) (lf 13490069641) (lf 13490069641)) (node (lf 12684992653) (lf 1008926169741606998) (lf 12684992653) (lf 12684992653)) (node (lf 66526963769417) (lf 1103500669115629636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473749) (lf 7305676353091263610912) (lf 3473749) (lf 3473749))) (node (node (lf 10182836931262867980292) (lf 136350985551924) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 1103463281961631756) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 999890385868472328) (lf 15504007363) (lf 15504007363)) (node (lf 10470121500) (lf 122059079745606) (lf 10470121500) (lf 10470121500))) (node (node (lf 120409073868947) (lf 1026922981836144694) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377215173) (lf 138001058545686) (lf 125908377215173) (lf 125908377215173)) (node (lf 136356019617974) (lf 6272613637970259607564) (lf 136356019617974) (lf 136356019617974)) (lf 900822189384204346))) (node (node (node (lf 1138823) (lf 1008892084880736284) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 8265123235300205346880) (lf 12013887651) (lf 12013887651)) (node (lf 1827023) (lf 138001058676774) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 720658409120333846) (lf 3211559) (lf 3211559))) (node (node (lf 774698310208405636) (lf 12214255656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 1035953273251348570) (lf 12282388627) (lf 12282388627)) (node (lf 190221619118106) (lf 134703731245130) (lf 190221619118106) (lf 190221619118106)) (node (lf 3375457) (lf 122056528953376) (lf 3375457) (lf 3375457))) (node (node (lf 10256777044239291965446) (lf 1117009267364134996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356211759) (lf 1103490769752735756) (lf 35738356211759) (lf 35738356211759)) (node (lf 15503777959) (lf 999903580008202248) (lf 15503777959) (lf 15503777959)) (node (lf 15301926952) (lf 999917877283455038) (lf 15301926952) (lf 15301926952))) (node (node (lf 121506840682651) (lf 1026930678417653814) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217785703672605851654) (lf 1130491477735243802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007261) (lf 909828289194442764) (lf 2007261) (lf 2007261)) (lf 1035933476472012864))) (node (node (node (lf 1409392645) (lf 8264961085922410414108) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1008916274136924232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531272257522516036) (lf 1130514568553513002) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522869) (lf 972859988790345750) (lf 3522869) (lf 3522869))) (node (node (lf 927828394321723526) (lf 1116998268757737512) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015777091763) (lf 1130480481410842632) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (node (lf 3375481) (lf 882806693175001126) (lf 3375481) (lf 3375481))) (node (node (lf 14564139159) (lf 900825483422728244) (lf 14564139159) (lf 14564139159)) (node (lf 175926223028256) (lf 1130491477332590612) (lf 175926223028256) (lf 175926223028256)) (node (lf 2056437) (lf 999917873659576328) (lf 2056437) (lf 2056437)) (node (lf 102263909990452) (lf 111057654382666) (lf 102263909990452) (lf 102263909990452))) (node (node (lf 2214846491) (lf 9150566945342316298294) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1103500666297057306) (lf 44535120453641) (lf 44535120453641)) (node (lf 3318163) (lf 122055186776076) (lf 3318163) (lf 3318163)) (lf 1117002668079775816))) (node (node (node (lf 73735) (lf 116558702215196) (lf 73735) (lf 73735)) (node (lf 1333122667058085924) (lf 125358553350228) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 48934106488855) (lf 16443490488) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506497) (lf 855785094605422618) (lf 3506497) (lf 3506497))) (node (node (lf 1812111379) (lf 15301525544) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1103486371437723656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556769312) (lf 7231817306008113594376) (lf 193520556769312) (lf 193520556769312)) (node (lf 102263909990407) (lf 101166479114282) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 972878685320413320) (lf 119852807929908) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033746499) (lf 1103500665894404116) (lf 5033746499) (lf 5033746499)) (node (lf 2007269) (lf 999880490532110348) (lf 2007269) (lf 2007269)) (lf 837769590141796363)) (node (node (lf 8191210140627843104918) (lf 1026930678686089274) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125705) (lf 1103490771094913056) (lf 119310502125705) (lf 119310502125705)) (node (lf 3162383) (lf 7010483405318030360596) (lf 3162383) (lf 3162383)) (lf 15301959766)))) (node (node (node (node (lf 155659) (lf 1117015862219309152) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 9150485886046581620800) (lf 2617548835) (lf 2617548835)) (node (lf 5436383245) (lf 1130512369127571492) (lf 5436383245) (lf 5436383245)) (node (lf 3375389) (lf 909808493958610964) (lf 3375389) (lf 3375389))) (node (node (lf 221195) (lf 123151745187880) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 125359358738518) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 134703462613062) (lf 15101272277) (lf 15101272277)) (node (lf 3408215) (lf 7305766425083811184672) (lf 3408215) (lf 3408215))) (node (node (lf 117108525670547) (lf 12215222326) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224218816401005428890) (lf 1103466580496564236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134155788370084) (lf 999892584891760648) (lf 134155788370084) (lf 134155788370084)) (node (lf 9060122664) (lf 111063023288394) (lf 9060122664) (lf 9060122664))) (node (node (lf 8043618171440365453450) (lf 7379562420672666271798) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276696404162) (lf 1103490770423824406) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 206716307161176) (lf 720652911562194956) (lf 206716307161176) (lf 206716307161176)) (lf 981886982408585274))) (node (node (node (lf 1204363) (lf 94568469676060) (lf 1204363) (lf 1204363)) (node (lf 1315073083908046852) (lf 123158187999296) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5839167571) (lf 1130514568285077542) (lf 5839167571) (lf 5839167571)) (node (lf 3424553) (lf 765694405394120726) (lf 3424553) (lf 3424553))) (node (node (lf 647199) (lf 102260353220648) (lf 647199) (lf 647199)) (node (lf 169328347856932) (lf 136354072559706) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610379350171) (lf 16846143568) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 855785095276511268) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 14631141466) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 137998105182220) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273269289) (lf 7969876220142187741192) (lf 57731273269289) (lf 57731273269289)) (node (lf 11543150603) (lf 891820485338775620) (lf 11543150603) (lf 11543150603))) (node (node (lf 121506572230797) (lf 8043735279319965663286) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 1130494776270176282) (lf 127007486189767) (lf 127007486189767)) (node (lf 3129462) (lf 855760900383555596) (lf 3129462) (lf 3129462)) (lf 1116998269764829248))) (node (node (node (lf 9463472261) (lf 7822257242551085383708) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1117002666804428872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311307530437) (lf 138003608846378) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522871) (lf 122055857864726) (lf 3522871) (lf 3522871))) (node (node (lf 5435957261) (lf 1008916274136809512) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 1103466580228128776) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008927827197329564) (lf 630578721601978376) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473785) (lf 972878685722574886) (lf 3473785) (lf 3473785))) (node (node (lf 12416360585) (lf 1116998268757737524) (lf 12416360585) (lf 12416360585)) (node (lf 12953575609) (lf 1130494775867523092) (lf 12953575609) (lf 12953575609)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439)) (node (lf 109960491499572) (lf 14899019856) (lf 109960491499572) (lf 109960491499572))) (node (node (lf 4228112411) (lf 15302311990) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 137999044902938) (lf 48933703852101) (lf 48933703852101)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707)) (lf 981901276328181844))) (node (node (node (lf 1122439) (lf 10469687324) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 1026940576035717204) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104419557713788950) (lf 1130511271360757822) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211591) (lf 891797393983979546) (lf 3211591) (lf 3211591))) (node (node (lf 12013707411) (lf 125359358738472) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 1103490769484300296) (lf 12953526455) (lf 12953526455)) (node (lf 123710025179297) (lf 6051252706886319079432) (lf 123710025179297) (lf 123710025179297)) (node (lf 85771235426332) (lf 891817192172601406) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 50031738707987) (lf 1117012562409111604) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 137998642249748) (lf 14161584323) (lf 14161584323)) (node (lf 8121147495) (lf 675616916899020812) (lf 8121147495) (lf 8121147495)) (lf 954863185621057590)) (node (node (lf 10625756950164884652048) (lf 116560715481146) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 110514207752328) (lf 134700912476192) (lf 110514207752328) (lf 110514207752328)) (node (lf 3293455) (lf 7969714097152671875092) (lf 3293455) (lf 3293455)) (lf 1138774)))) (node (node (node (node (lf 548883) (lf 136354743804024) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 116561118134336) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 137999715794980) (lf 5436465227) (lf 5436465227)) (node (lf 3178785) (lf 972858890352525332) (lf 3178785) (lf 3178785))) (node (node (lf 1269899) (lf 837769590141796392) (lf 1269899) (lf 1269899)) (node (lf 12886311056) (lf 126459138850902) (lf 12886311056) (lf 12886311056)) (node (lf 136904298930377) (lf 138003609075782) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227993) (lf 891800692518862880) (lf 3227993) (lf 3227993))) (node (node (lf 117108525670533) (lf 12483657786) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 1103472078054785036) (lf 12685107357) (lf 12685107357)) (node (lf 57731273482311) (lf 101164197216264) (lf 57731273482311) (lf 57731273482311)) (node (lf 102263909990440) (lf 118759604682840) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 18143888236557) (lf 8265006136212335362102) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 137998776270870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905708437688) (lf 738667311682322444) (lf 136905708437688) (lf 136905708437688)) (lf 12483354682))) (node (node (node (lf 1597587) (lf 864776894657495068) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 9150620994035402981440) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698586323) (lf 134705073930278) (lf 14698586323) (lf 14698586323)) (node (lf 3244331) (lf 855766397941694486) (lf 3244331) (lf 3244331))) (node (node (lf 1187975) (lf 1116994970222805032) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 134704670769240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342697) (lf 891802891542118436) (lf 3342697) (lf 3342697))) (node (node (lf 10134659209) (lf 15436447846) (lf 10134659209) (lf 10134659209)) (node (lf 105015911309471) (lf 138003608600588) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892559) (lf 7969885227341442498568) (lf 1892559) (lf 1892559)) (node (lf 116559775957003) (lf 972885278631592004) (lf 116559775957003) (lf 116559775957003))) (node (node (lf 121506572181645) (lf 9150539923744552026166) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 138001058578458) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 25636552766) (lf 891789699013197836) (lf 25636552766) (lf 25636552766)) (lf 1008916276754251848))) (node (node (node (lf 10000375941) (lf 7379562406379015110684) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 123158724870216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510599237781) (lf 138001461477438) (lf 121510599237781) (lf 121510599237781)) (node (lf 3522875) (lf 7010483408616565243930) (lf 3522875) (lf 3522875))) (node (node (lf 9731940489) (lf 1117002666804314152) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 1103472077786349576) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 666607517010395144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 891803991053746214) (lf 3219847) (lf 3219847))) (node (node (lf 14563942537) (lf 1008916274136809524) (lf 14563942537) (lf 14563942537)) (node (lf 12953559201) (lf 1130507970007253012) (lf 12953559201) (lf 12953559201)) (node (lf 2056419) (lf 6272559594774731063308) (lf 2056419) (lf 2056419)) (lf 119856096297012)) (node (node (lf 12819112095) (lf 7822284280641524072506) (lf 12819112095) (lf 12819112095)) (node (lf 48933166948361) (lf 1130494776672829472) (lf 48933166948361) (lf 48933166948361)) (node (lf 3260681) (lf 7231817312605183361044) (lf 3260681) (lf 3260681)) (lf 14227767307))) (node (node (node (lf 1122313) (lf 8486511165991677591580) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 8486511196778003169364) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48934106603593) (lf 1103500668712976446) (lf 48934106603593) (lf 48934106603593)) (node (lf 3342663) (lf 972862188887408666) (lf 3342663) (lf 3342663))) (node (node (lf 14161207443) (lf 1867816) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 134699301863432) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709958095008) (lf 720650714149552136) (lf 123709958095008) (lf 123709958095008)) (node (lf 900805692213133323) (lf 122058542874686) (lf 900805692213133323) (lf 900805692213133323))) (node (node (lf 87421711769747) (lf 15435874356) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 1130491477466808342) (lf 15235342531) (lf 15235342531)) (node (lf 974935) (lf 7010456379322219577356) (lf 974935) (lf 974935)) (lf 1035927978913873974)) (node (node (lf 12953329823) (lf 9150566947541339553850) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 138003608764448) (lf 1663051) (lf 1663051)) (node (lf 3227925) (lf 828753600833699860) (lf 3227925) (lf 3227925)) (lf 1008926172627337306)))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 125357211172928) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 134701181108260) (lf 14966972619) (lf 14966972619)) (node (lf 3326241) (lf 693636811356061718) (lf 3326241) (lf 3326241))) (node (node (lf 95118293082253) (lf 100061329932328) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1117019159478976598) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554312) (lf 138002265931850) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440987) (lf 909815092638990368) (lf 3440987) (lf 3440987))) (node (node (lf 47832447049751) (lf 116559775973460) (lf 47832447049751) (lf 47832447049751)) (node (lf 864795044787617948) (lf 134702523580428) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007367) (lf 7231979435594699227144) (lf 15504007367) (lf 15504007367)) (node (lf 116557561364520) (lf 891817186803892286) (lf 116557561364520) (lf 116557561364520))) (node (node (lf 1279039888305635340) (lf 9150449851752004452406) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 47834058006599) (lf 138003608682518) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056411) (lf 7453250294686092181516) (lf 2056411) (lf 2056411)) (lf 900825487650652224))) (node (node (node (lf 872488965) (lf 1116978477548339228) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 1026937276695478344) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698569875) (lf 138001058709546) (lf 14698569875) (lf 14698569875)) (node (lf 3391797) (lf 999907978994302998) (lf 3391797) (lf 3391797))) (node (node (lf 1695883) (lf 1008911876090232872) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1117019166726881382) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 5682227753418909384712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391859) (lf 122056797388836) (lf 3391859) (lf 3391859))) (node (node (lf 12416458903) (lf 12214255668) (lf 12416458903) (lf 12416458903)) (node (lf 105565935550622) (lf 1130485979774369812) (lf 105565935550622) (lf 105565935550622)) (node (lf 811091) (lf 999910177078067208) (lf 811091) (lf 811091)) (node (lf 15302230027) (lf 108858631127110) (lf 15302230027) (lf 15302230027))) (node (node (lf 8117414157133615939724) (lf 1116992771199778870) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 1130512368456482842) (lf 57729259987013) (lf 57729259987013)) (node (lf 3227907) (lf 972854491232206860) (lf 3227907) (lf 3227907)) (lf 1035937874518523976))) (node (node (node (lf 13221666949) (lf 1026930676672823324) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 126457259802696) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002018649834406036) (lf 138002266783818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 1035944469373550632) (lf 1187977) (lf 1187977)) (node (lf 105015642742935) (lf 1103475376321282056) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 675614716265152520) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408255) (lf 999917875672842278) (lf 3408255) (lf 3408255))) (node (node (lf 972865490509791368) (lf 1117002666804314164) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4765294659) (lf 1103492969312894996) (lf 4765294659) (lf 4765294659)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763)) (lf 1138740)) (node (node (lf 14966579355) (lf 1026926280639512634) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 138001058627616) (lf 57729796874249) (lf 57729796874249)) (node (lf 3195149) (lf 693635713455046676) (lf 3195149) (lf 3195149)) (lf 119852807929867))) (node (node (node (lf 79791760605864921497911300) (lf 126454307012636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 15302557780) (lf 11611234445) (lf 11611234445)) (node (lf 66526426882121) (lf 138001460822078) (lf 66526426882121) (lf 66526426882121)) (node (lf 3342673) (lf 828753601639006240) (lf 3342673) (lf 3342673))) (node (node (lf 1220629) (lf 16643981352) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 134705073684488) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 999889286356828168) (lf 6913024035) (lf 6913024035)) (node (lf 1008892084880637963) (lf 107764488208452) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 120409073885339) (lf 7822257256844736544822) (lf 120409073885339) (lf 120409073885339)) (node (lf 5704851525) (lf 1130494776001740822) (lf 5704851525) (lf 5704851525)) (node (lf 7986667575) (lf 7969687071156861091852) (lf 7986667575) (lf 7986667575)) (lf 864793387331960843)) (node (node (lf 12953329821) (lf 9150620990736868098106) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 1130494776941264932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227927) (lf 101165002522644) (lf 3227927) (lf 3227927)) (lf 1117012563415990362))))) (node (node (node (node (node (lf 155653) (lf 15033524320) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 1026930679088742464) (lf 15101075617) (lf 15101075617)) (node (lf 5033730061) (lf 1130507971080994852) (lf 5033730061) (lf 5033730061)) (node (lf 3195163) (lf 891794095449096212) (lf 3195163) (lf 3195163))) (node (node (lf 900799099506311300) (lf 105557411659816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 125358956036182) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12691792317210438565960) (lf 138003609059396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490133) (lf 855785095008075808) (lf 3490133) (lf 3490133))) (node (node (lf 10182981046450943836164) (lf 954863188104085558) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 1130484879725854732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007331) (lf 7231889363602151653384) (lf 15504007331) (lf 15504007331)) (node (lf 1116978478555529244) (lf 108864000032838) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 6862900449933387776138) (lf 8486340043499488362550) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853765) (lf 1103486372377247766) (lf 117111478853765) (lf 117111478853765)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929)) (lf 954865381221548043))) (node (node (node (lf 1204359) (lf 10469310492) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1026940574693539904) (lf 15235113123) (lf 15235113123)) (node (lf 6510223433) (lf 1130507971215212582) (lf 6510223433) (lf 6510223433)) (node (lf 3227943) (lf 999887088273063958) (lf 3227943) (lf 3227943))) (node (node (lf 253969) (lf 1116992771199516712) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 15302606938) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 138002266128458) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408225) (lf 828753601907441700) (lf 3408225) (lf 3408225))) (node (node (lf 84023517546408279781031942) (lf 15302230102) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592311) (lf 1130512367516958732) (lf 4362592311) (lf 4362592311)) (node (lf 1108012517094375590) (lf 855758702970912776) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 126452897726504) (lf 122058542219326) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 86322065875085) (lf 8486403093894271664182) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 1103472078994309146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007229) (lf 101164465651724) (lf 2007229) (lf 2007229)) (lf 1035933476740448320))) (node (node (node (lf 2483200005) (lf 1026920781068025884) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 125357748043848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531272257522515988) (lf 138000118448170) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3359031) (lf 82470352060438) (lf 3359031) (lf 3359031))) (node (node (lf 1187857) (lf 954873077803057192) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1103463281693196296) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 7010393326728413020168) (lf 15101305045) (lf 15101305045)) (node (lf 3408249) (lf 891813892429758502) (lf 3408249) (lf 3408249))) (node (node (lf 10805747849) (lf 954868679756480564) (lf 10805747849) (lf 10805747849)) (node (lf 175926223028256) (lf 1103472078591655956) (lf 175926223028256) (lf 175926223028256)) (node (lf 2007267) (lf 972852293282758664) (lf 2007267) (lf 2007267)) (node (lf 105557411659787) (lf 972888577166475338) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 2214846487) (lf 8486511180285328752694) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 1130522264061280282) (lf 57730333745223) (lf 57730333745223)) (node (lf 3449251) (lf 5682272796012252938260) (lf 3449251) (lf 3449251)) (lf 116557292945492))) (node (node (node (lf 188423) (lf 9150539909450900865052) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 1035944469373567060) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47834326425623) (lf 16846143672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522881) (lf 101165405175834) (lf 3522881) (lf 3522881))) (node (node (lf 1812127763) (lf 126450683002920) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1130507969201946632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401054597152) (lf 7305604282303086018568) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 109960223064075) (lf 891806190077001770) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 1269787) (lf 123151745466420) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 134705073782804) (lf 6644359235) (lf 6644359235)) (node (lf 2007253) (lf 666609717644263436) (lf 2007253) (lf 2007253)) (lf 837769595577647158)) (node (node (lf 1318945) (lf 8486403096093294919738) (lf 1318945) (lf 1318945)) (node (lf 119310502109321) (lf 1130512368859136032) (lf 119310502109321) (lf 119310502109321)) (node (lf 3211535) (lf 7231844334202947633172) (lf 3211535) (lf 3211535)) (lf 126452897726550)))) (node (node (node (node (lf 286731) (lf 1867787) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 954868679890862144) (lf 2885984291) (lf 2885984291)) (node (lf 663565) (lf 1103492970386636836) (lf 663565) (lf 663565)) (node (lf 3391773) (lf 909808495569223700) (lf 3391773) (lf 3391773))) (node (node (lf 352267) (lf 126450682724392) (lf 352267) (lf 352267)) (node (lf 1581229) (lf 1035951066443415638) (lf 1581229) (lf 1581229)) (node (lf 136903762026697) (lf 138001997496390) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424599) (lf 999903581618815008) (lf 3424599) (lf 3424599))) (node (node (lf 10537312389) (lf 1116992774689718326) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 1130488178260787212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099004218327990436) (lf 855785093397463048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9328558120) (lf 118759604551760) (lf 9328558120) (lf 9328558120))) (node (node (lf 8043618172539877081226) (lf 7822284278442500816950) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954873085387358340) (lf 1130512368188047382) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 206716307046488) (lf 7969714092754625363980) (lf 206716307046488) (lf 206716307046488)) (lf 981886982677020730))) (node (node (node (lf 1335435) (lf 125355869569052) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 9150593972437638709312) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 137999850012710) (lf 6107603027) (lf 6107603027)) (node (lf 3457321) (lf 855785094336987158) (lf 3457321) (lf 3457321))) (node (node (lf 647215) (lf 981886979388424232) (lf 647215) (lf 647215)) (node (lf 169328347856916) (lf 1035953273654001760) (lf 169328347856916) (lf 169328347856916)) (node (lf 121510733373595) (lf 16442523728) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457383) (lf 891813892295540772) (lf 3457383) (lf 3457383))) (node (node (lf 100615985488019) (lf 125359359361120) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691405495) (lf 1103500665357533196) (lf 106115691405495) (lf 106115691405495)) (node (lf 66527500509225) (lf 999906878543134728) (lf 66527500509225) (lf 66527500509225)) (node (lf 100067101294603) (lf 972885277557784644) (lf 100067101294603) (lf 100067101294603))) (node (node (lf 88521223348365) (lf 8265096208204882935862) (lf 88521223348365) (lf 88521223348365)) (node (lf 927851487757353094) (lf 1103475377529241626) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 25636552766) (lf 999906878811570188) (lf 25636552766) (lf 25636552766)) (lf 954873081225707592))) (node (node (node (lf 10000343173) (lf 837755298369716252) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 9150566955237920948296) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510330785989) (lf 134701583761450) (lf 121510330785989) (lf 121510330785989)) (node (lf 3359035) (lf 6051252716781923729434) (lf 3359035) (lf 3359035))) (node (node (lf 2214731785) (lf 125357747929128) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 1130488177992351752) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 5682263782215928414216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506553) (lf 122058140074022) (lf 3506553) (lf 3506553))) (node (node (lf 14563844233) (lf 954873077803057204) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389089) (lf 1103475377126588436) (lf 106115691389089) (lf 106115691389089)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651)) (node (lf 116553870114827) (lf 122060287049816) (lf 116553870114827) (lf 116553870114827))) (node (node (lf 4228112407) (lf 9150620988537844842550) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 1103472079396962336) (lf 57729796874309) (lf 57729796874309)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761)) (lf 1008922873824018516))) (node (node (node (lf 1237127) (lf 1116978477548617756) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511405016791359471638) (lf 1130512370872401982) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227975) (lf 891797395594592282) (lf 3227975) (lf 3227975))) (node (node (lf 14161191059) (lf 1035951066443415592) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1130512367248523272) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890961569) (lf 6125039683181291503624) (lf 123709890961569) (lf 123709890961569)) (node (lf 94568470110236) (lf 909831590682116158) (lf 94568470110236) (lf 94568470110236))) (node (node (lf 85231410240267290920763402) (lf 15033172020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1103466581167652886) (lf 15235326147) (lf 15235326147)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479)) (lf 100064618528822)) (node (node (lf 10625756967207516225552) (lf 9150539925943575281722) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 972888033719779464) (lf 137999447359520) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3326223) (lf 999887088138846228) (lf 3326223) (lf 3326223)) (lf 136348502523990)))) (node (node (node (node (lf 548899) (lf 15435874315) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 9150539929242110165056) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 1103500666968145956) (lf 5436465223) (lf 5436465223)) (node (lf 3211553) (lf 122055723646996) (lf 3211553) (lf 3211553))) (node (node (lf 1400971) (lf 864791188308672552) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 1867862) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 134703462809670) (lf 15101272265) (lf 15101272265)) (node (lf 3277145) (lf 999907979665391648) (lf 3277145) (lf 3277145))) (node (node (lf 954848892909928580) (lf 1116994973712973882) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 1103473177566429196) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 972878683709308936) (lf 57731273252903) (lf 57731273252903)) (node (lf 105562444922920) (lf 14899675240) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 15944730714125) (lf 1026926280371077174) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404100) (lf 1103500666028621846) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12482723851))) (node (node (node (lf 1597603) (lf 900805692213329948) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 136352327729216) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 138003608813606) (lf 14295916739) (lf 14295916739)) (node (lf 3260715) (lf 999903580947726358) (lf 3260715) (lf 3260715))) (node (node (lf 1302673) (lf 900825483422728232) (lf 1302673) (lf 1302673)) (node (lf 34638307680295) (lf 9150621011627589025888) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 138003205652568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 90166933454884) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 16644407416) (lf 12416376981) (lf 12416376981)) (node (lf 864796144299327646) (lf 134699570495500) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1884366) (lf 999907978054778888) (lf 1884366) (lf 1884366)) (node (lf 11543429131) (lf 909835983359918150) (lf 11543429131) (lf 11543429131))) (node (node (lf 6936696433977169445004) (lf 1008906378532274230) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646665) (lf 1103486372645683226) (lf 1646665) (lf 1646665)) (node (lf 3162371) (lf 909804095912099852) (lf 3162371) (lf 3162371)) (lf 1008916274136809483))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375686) (lf 9150593976835685220424) (lf 126456052375686) (lf 126456052375686)) (node (lf 119311307415701) (lf 134703329247300) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244351) (lf 7231844337501482516506) (lf 3244351) (lf 3244351))) (node (node (lf 10805715085) (lf 116554004594728) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 1130493675550572552) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373598) (lf 999880490263674888) (lf 123160269373598) (lf 123160269373598)) (node (lf 3416479) (lf 999907980068044838) (lf 3416479) (lf 3416479))) (node (node (lf 14564139169) (lf 125357747929140) (lf 14564139169) (lf 14564139169)) (node (lf 12953526433) (lf 1103489670777962516) (lf 12953526433) (lf 12953526433)) (node (lf 2056403) (lf 828743704692031500) (lf 2056403) (lf 2056403)) (lf 123154362794036)) (node (node (lf 14966595743) (lf 864793388808405050) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 1103475377931894816) (lf 57729259970569) (lf 57729259970569)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449)) (lf 14228217940))) (node (node (node (lf 40134926016521) (lf 123155772080156) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266058326154) (lf 123159530176596) (lf 102266058326154) (lf 102266058326154)) (node (lf 66526426882133) (lf 1130522266477199422) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178833) (lf 6125057710773940551712) (lf 3178833) (lf 3178833))) (node (node (lf 12013756563) (lf 136354743648296) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 137997836746760) (lf 1531963) (lf 1531963)) (node (lf 123709958062240) (lf 828752500516749320) (lf 123709958062240) (lf 123709958062240)) (node (lf 954848888546885643) (lf 104465953521726) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 102815008792731) (lf 16643981364) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 1103472078725873686) (lf 14161633475) (lf 14161633475)) (node (lf 974903) (lf 7231817308207136849932) (lf 974903) (lf 974903)) (lf 1035927979182309430)) (node (node (lf 15100813471) (lf 123157785346106) (lf 15100813471) (lf 15100813471)) (node (lf 113263322349706) (lf 134700912672800) (lf 113263322349706) (lf 113263322349706)) (node (lf 3293461) (lf 999890386673778708) (lf 3293461) (lf 3293461)) (lf 1035947770391609434)))) (node (node (node (node (lf 1204357) (lf 85765396955164) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1035933474257289280) (lf 11476983971) (lf 11476983971)) (node (lf 1695947) (lf 137999715991588) (lf 1695947) (lf 1695947)) (node (lf 3195173) (lf 6125039690877872898070) (lf 3195173) (lf 3195173))) (node (node (lf 95118293049477) (lf 1008906378532012072) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405347) (lf 16643981398) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1103500669518282826) (lf 1794139) (lf 1794139)) (node (lf 3490139) (lf 972865486348484640) (lf 3490139) (lf 3490139))) (node (node (lf 10256632915856606773254) (lf 1008922876307046484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1103486371706159116) (lf 1564735) (lf 1564735)) (node (lf 15504007335) (lf 7305766411889671651336) (lf 15504007335) (lf 15504007335)) (node (lf 9060401192) (lf 972881979022901310) (lf 9060401192) (lf 9060401192))) (node (node (lf 1279038238836817932) (lf 7822320307239519846454) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687899719) (lf 134700241584150) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056379) (lf 999892585160196108) (lf 2056379) (lf 2056379)) (lf 105562176667712))) (node (node (node (lf 1409359877) (lf 6863008536317934354460) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 8486457146985404858440) (lf 30239724216359) (lf 30239724216359)) (node (lf 981901281160872082) (lf 1130507971483648042) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3424565) (lf 891795196571336726) (lf 3424565) (lf 3424565))) (node (node (lf 1302663) (lf 125357210992680) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 16644866168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 5903588682303826657288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424627) (lf 828755801064947750) (lf 3424627) (lf 3424627))) (node (node (lf 14563942551) (lf 102260353220660) (lf 14563942551) (lf 14563942551)) (node (lf 105015844192414) (lf 1103466581033435156) (lf 105015844192414) (lf 105015844192414)) (node (lf 679987) (lf 972852292208951304) (lf 679987) (lf 679987)) (node (lf 15302230155) (lf 999917877820325958) (lf 15302230155) (lf 15302230155))) (node (node (lf 8117414155484147122316) (lf 8265123229802647207990) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1130514567479771162) (lf 40136939708425) (lf 40136939708425)) (node (lf 3252619) (lf 76972793921548) (lf 3252619) (lf 3252619)) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 8486403079600620503068) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 9150620998433449492552) (lf 57727112241161) (lf 57727112241161)) (node (lf 9002984002601856041108) (lf 16443179088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375425) (lf 828753601236353050) (lf 3375425) (lf 3375425))) (node (node (lf 1319057) (lf 14227767336) (lf 1319057) (lf 1319057)) (node (lf 135802505322647) (lf 1130496974085505032) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 999881589775319048) (lf 1843297) (lf 1843297)) (node (lf 3441023) (lf 972868785957175334) (lf 3441023) (lf 3441023))) (node (node (lf 972878685320429716) (lf 1008922871206674484) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5033730115) (lf 1130514567077117972) (lf 5033730115) (lf 5033730115)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691)) (lf 136348502523956)) (node (node (lf 12819095703) (lf 8486367067296275890234) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 1103486373048336416) (lf 57730333745161) (lf 57730333745161)) (node (lf 3244301) (lf 6051252713483388846100) (lf 3244301) (lf 3244301)) (lf 123154362794070))) (node (node (node (lf 9740205152082650513412) (lf 136349911810076) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 1117018066141511764) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 1103490773510832196) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375445) (lf 7305658338692754096160) (lf 3375445) (lf 3375445))) (node (node (lf 46732801122323) (lf 116559775957044) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814563866) (lf 138003608567816) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 1035913685262712860) (lf 107764488405060) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 102815008776339) (lf 837769592020877366) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111478853827) (lf 1103475377260806166) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712130791) (lf 999883789067042828) (lf 16712130791) (lf 16712130791)) (lf 864793392365174842)) (node (node (lf 15100813469) (lf 136351925076026) (lf 15100813469) (lf 15100813469)) (node (lf 5436432453) (lf 1103475378200330276) (lf 5436432453) (lf 5436432453)) (node (lf 3277079) (lf 122058139926548) (lf 3277079) (lf 3277079)) (lf 125359358738443))))) (node (node (node (node (node (lf 286725) (lf 1117015861950873696) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 8486403099391829803072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 614413) (lf 1103489671851704356) (lf 614413) (lf 614413)) (node (lf 3244315) (lf 999907978860085268) (lf 3244315) (lf 3244315))) (node (node (lf 1138699) (lf 109955995041832) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 14630469718) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493385) (lf 134703328591940) (lf 123709622493385) (lf 123709622493385)) (node (lf 3539285) (lf 891813892027105312) (lf 3539285) (lf 3539285))) (node (node (lf 10537312403) (lf 100067101556790) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 1103464381473275916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 125909316706469) (lf 7305676339897124077576) (lf 125909316706469) (lf 125909316706469)) (node (lf 1116978478823964700) (lf 111063023091786) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 8043492070650799079562) (lf 102266795671606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571875973) (lf 1130507970141470742) (lf 125907571875973) (lf 125907571875973)) (node (lf 1693419988264484952) (lf 7231844329804901122060) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 954865384912748602))) (node (node (node (lf 1335431) (lf 1116978477548240924) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9150566950839874437184) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 1103490771497566246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260711) (lf 828753600967917590) (lf 3260711) (lf 3260711))) (node (node (lf 647185) (lf 864793387331960872) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 1117018066544164954) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 134704670638160) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440993) (lf 747687703466000420) (lf 3440993) (lf 3440993))) (node (node (lf 10671546515) (lf 1409110) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148527) (lf 1103492968776024076) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755017) (lf 7305793433487435923464) (lf 66527500755017) (lf 66527500755017)) (node (lf 1138728) (lf 891820483728162884) (lf 1138728) (lf 1138728))) (node (node (lf 121506572230805) (lf 109963377180726) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848774) (lf 1130493676758532122) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1810621) (lf 972878683977744396) (lf 1810621) (lf 1810621)) (lf 12885426187))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1035937872303800392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1531270608053633044) (lf 1103500667370799146) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408183) (lf 999917874599100438) (lf 3408183) (lf 3408183))) (node (node (lf 1140957193) (lf 109956934729768) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 1103464381204840456) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 630578719991365640) (lf 15101304989) (lf 15101304989)) (node (lf 3424633) (lf 909828290939273254) (lf 3424633) (lf 3424633))) (node (node (lf 12416458901) (lf 105558888153140) (lf 12416458901) (lf 12416458901)) (node (lf 21475368992) (lf 1130493676355878932) (lf 21475368992) (lf 21475368992)) (node (lf 2007251) (lf 122054918340616) (lf 2007251) (lf 2007251)) (node (lf 109960223064116) (lf 122059347525706) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 4228128799) (lf 123157516910646) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 138003608715290) (lf 48933166964745) (lf 48933166964745)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795)) (lf 116554004594699))) (node (node (node (lf 319495) (lf 981870486714236956) (lf 319495) (lf 319495)) (node (lf 1342097980609806346) (lf 14227783764) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 65426780905495) (lf 16443179112) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 101165405372442) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 704552) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1103489669972656136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212121) (lf 7453178234893030866952) (lf 123710025212121) (lf 123710025212121)) (node (lf 136348502523915) (lf 891806191687614506) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 50031738724379) (lf 704564) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 138003608666132) (lf 13356277955) (lf 13356277955)) (node (lf 2023543) (lf 5682272791614206427148) (lf 2023543) (lf 2023543)) (lf 864791193073483830)) (node (node (lf 53330676293661) (lf 109963645616186) (lf 53330676293661) (lf 53330676293661)) (node (lf 118760746303684) (lf 1103492970118201376) (lf 118760746303684) (lf 118760746303684)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303)) (lf 126453166162006)))) (node (node (node (node (lf 548875) (lf 1867915) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8043735284817523802176) (lf 2886000675) (lf 2886000675)) (node (lf 565261) (lf 1130514568150859812) (lf 565261) (lf 565261)) (node (lf 3440925) (lf 972858889278717972) (lf 3440925) (lf 3440925))) (node (node (lf 614411) (lf 426024) (lf 614411) (lf 614411)) (node (lf 1417361) (lf 15033172054) (lf 1417361) (lf 1417361)) (node (lf 14564368585) (lf 1103500669249847366) (lf 14564368585) (lf 14564368585)) (node (lf 3490135) (lf 999906880153747488) (lf 3490135) (lf 3490135))) (node (node (lf 14295474325) (lf 102266124812346) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 1103469879031496716) (lf 12953559227) (lf 12953559227)) (node (lf 134155788124324) (lf 882806691161735176) (lf 134155788124324) (lf 134155788124324)) (node (lf 100064618266664) (lf 12348883024) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 1286173) (lf 864791189785149494) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 1130514567211335702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905775325369) (lf 720652913172807692) (lf 136905775325369) (lf 136905775325369)) (lf 125356808290311))) (node (node (node (lf 1597579) (lf 11544002588) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 1035953271506518080) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 1103500667102363686) (lf 6107619411) (lf 6107619411)) (node (lf 3162411) (lf 122058139942934) (lf 3162411) (lf 3162411))) (node (node (lf 81605370723245044590002182) (lf 125356808290344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 15302656096) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 16845176912) (lf 122610245066955) (lf 122610245066955)) (node (lf 3539303) (lf 122058140057636) (lf 3539303) (lf 3539303))) (node (node (lf 819742003734659206) (lf 15033794656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405471) (lf 1130522263121756172) (lf 106115691405471) (lf 106115691405471)) (node (lf 1621353597059530792) (lf 882780300735184904) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 102266124582923) (lf 122058944675908) (lf 102266124582923) (lf 102266124582923))) (node (node (lf 121506840682645) (lf 1026937275487518774) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035937878814244998) (lf 1130496975293464602) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 25636552766) (lf 882782499758440460) (lf 25636552766) (lf 25636552766)) (lf 109960223178824))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (node (lf 100066766635142) (lf 1026943873765343304) (lf 100066766635142) (lf 100066766635142)) (node (lf 117112149942421) (lf 138000118644778) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391803) (lf 6125039693076896153626) (lf 3391803) (lf 3391803))) (node (node (lf 5435957257) (lf 1035937872303685672) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1103469878763061256) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 5903624711100845686792) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539321) (lf 101166210678822) (lf 3539321) (lf 3539321))) (node (node (lf 14564139157) (lf 109956934729780) (lf 14564139157) (lf 14564139157)) (node (lf 12953575585) (lf 134702523645972) (lf 12953575585) (lf 12953575585)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (lf 9060401204)) (node (node (lf 10805829787) (lf 136351656640566) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 1130493677161185312) (lf 44535120437257) (lf 44535120437257)) (node (lf 3211529) (lf 6272586620770541846548) (lf 3211529) (lf 3211529)) (lf 1035944471588290644))) (node (node (node (lf 1368199) (lf 119857237147676) (lf 1368199) (lf 1368199)) (node (lf 94569476931722) (lf 9150566961834990714964) (lf 94569476931722) (lf 94569476931722)) (node (lf 1777753) (lf 1130514569895690302) (lf 1777753) (lf 1777753)) (node (lf 3260743) (lf 972862187813601306) (lf 3260743) (lf 3260743))) (node (node (lf 10403111059) (lf 15033172008) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 1103492968507588616) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095064) (lf 720650712538939400) (lf 123709958095064) (lf 123709958095064)) (node (lf 837755301926486044) (lf 104465953325118) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 85232590831888008332066826) (lf 1867828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1130488178931875862) (lf 13624729795) (lf 13624729795)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447)) (lf 1008906381149601846)) (node (node (lf 10805829789) (lf 12482953274) (lf 10805829789) (lf 10805829789)) (node (lf 118760746303624) (lf 1103500666699710496) (lf 118760746303624) (lf 118760746303624)) (node (lf 3178773) (lf 999889287162134548) (lf 3178773) (lf 3178773)) (lf 136348770959446)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436177510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 981890277923536960) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 134705073913892) (lf 5302214727) (lf 5302214727)) (node (lf 3244321) (lf 5903651740395191353366) (lf 3244321) (lf 3244321))) (node (node (lf 1663115) (lf 900819985864507432) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 136354743648342) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 138001997692998) (lf 16711950553) (lf 16711950553)) (node (lf 3359067) (lf 891800694129475616) (lf 3359067) (lf 3359067))) (node (node (lf 1237015) (lf 12886310976) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1130494775330652172) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238713586335814) (lf 122058139828232) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 109960223064104) (lf 891817185193279550) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 18143888187405) (lf 8486367065097252634678) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1130522263792844822) (lf 1630279) (lf 1630279)) (node (lf 1121531563521802424) (lf 999890386136907788) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12483387450))) (node (node (node (lf 7158066364012550996100) (lf 85767678754844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 954873077937373256) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 137999850209318) (lf 14295916691) (lf 14295916691)) (node (lf 3326251) (lf 999906879482658838) (lf 3326251) (lf 3326251))) (node (node (lf 1695889) (lf 954868679756480552) (lf 1695889) (lf 1695889)) (node (lf 34638307680279) (lf 136354475212896) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 16846143592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 999917875538624548) (lf 3482023) (lf 3482023))) (node (node (lf 14563860629) (lf 900819985864507444) (lf 14563860629) (lf 14563860629)) (node (lf 105565935583414) (lf 137998105378828) (lf 105565935583414) (lf 105565935583414)) (node (lf 974931) (lf 891787499989942280) (lf 974931) (lf 974931)) (node (lf 119858311290970) (lf 972886377069412422) (lf 119858311290970) (lf 119858311290970))) (node (node (lf 8117288054694580748428) (lf 1035927976699150390) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453701) (lf 1130507970409906202) (lf 44535120453701) (lf 44535120453701)) (node (lf 3187075) (lf 999910177346502668) (lf 3187075) (lf 3187075)) (lf 1008916277022687304))) (node (node (node (lf 13221601413) (lf 9150449837458353291292) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 15302459464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510330671253) (lf 134703463465030) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277119) (lf 7305631313796454940698) (lf 3277119) (lf 3277119))) (node (node (lf 1187981) (lf 1008922871206674472) (lf 1187981) (lf 1187981)) (node (lf 105015642841239) (lf 1103473177297993736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 666607518621007880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359103) (lf 891803992664358950) (lf 3359103) (lf 3359103))) (node (node (lf 14564139145) (lf 1035937872303685684) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305118368) (lf 1103490770289606676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2056371) (lf 7010429357724455305228) (lf 2056371) (lf 2056371)) (lf 126452897726516)) (node (node (lf 10671579287) (lf 8043645209526441345082) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 1130496975696117792) (lf 57730333810761) (lf 57730333810761)) (node (lf 3326217) (lf 693635711844433940) (lf 3326217) (lf 3326217)) (lf 1117009264881107028))) (node (node (node (lf 9740061023700435124228) (lf 15302098972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234469) (lf 9150593983432754987092) (lf 11611234469) (lf 11611234469)) (node (lf 53332287348809) (lf 138003609010238) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211601) (lf 7305649331493499338784) (lf 3211601) (lf 3211601))) (node (node (lf 14161240211) (lf 15435874344) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 1103500665089097736) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709823844512) (lf 7305649318299359805448) (lf 123709823844512) (lf 123709823844512)) (node (lf 85770967367708) (lf 891820490707484740) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 102814874558611) (lf 7084387493895012302902) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1130493676490096662) (lf 15235375299) (lf 15235375299)) (node (lf 7986798679) (lf 7305604284502109274124) (lf 7986798679) (lf 7986798679)) (lf 12214951990)) (node (node (lf 123708011454623) (lf 9150593969139103825978) (lf 123708011454623) (lf 123708011454623)) (node (lf 119860593516682) (lf 137999447556128) (lf 119860593516682) (lf 119860593516682)) (node (lf 3162391) (lf 747678908983590932) (lf 3162391) (lf 3162391)) (lf 14630469643)))) (node (node (node (node (lf 1335429) (lf 900805692213231644) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 12885606464) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 1130496976098770982) (lf 14966972615) (lf 14966972615)) (node (lf 3309861) (lf 7010483406417541988374) (lf 3309861) (lf 3309861))) (node (node (lf 6346382602072256233604) (lf 125356539822120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 1026943874973302874) (lf 12550856883) (lf 12550856883)) (node (lf 190221619183690) (lf 1130522267282505802) (lf 190221619183690) (lf 190221619183690)) (node (lf 3539291) (lf 87967910199328) (lf 3539291) (lf 3539291))) (node (node (lf 10256777031044682629126) (lf 125358554054740) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244535) (lf 1130507969470382092) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781959) (lf 7453340364479616499720) (lf 16577781959) (lf 16577781959)) (node (lf 119856096297000) (lf 122058542022718) (lf 119856096297000) (lf 119856096297000))) (node (node (lf 88521223397525) (lf 900819986804178998) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687883331) (lf 137998776467478) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056413) (lf 855785093665898508) (lf 2056413) (lf 2056413)) (lf 1008911878707740736))) (node (node (node (lf 2483101701) (lf 7084369465202851627036) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 116561655005256) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 1130511270018580522) (lf 1744981) (lf 1744981)) (node (lf 3473717) (lf 909809593470238742) (lf 3473717) (lf 3473717))) (node (node (lf 1695879) (lf 1035933474257109032) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 136354877866086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 6051162634893771505672) (lf 15101305051) (lf 15101305051)) (node (lf 3506547) (lf 999892586905026598) (lf 3506547) (lf 3506547))) (node (node (lf 12416376969) (lf 12482723892) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 1130488178797658132) (lf 1581121) (lf 1581121)) (node (lf 1666396739890462770) (lf 122054918144008) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126455381057638) (lf 972886378143219782) (lf 126455381057638) (lf 126455381057638))) (node (node (lf 8117414157133615890572) (lf 1026940574022451254) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933703852103) (lf 134700509823002) (lf 48933703852103) (lf 48933703852103)) (node (lf 3260675) (lf 999917873928011788) (lf 3260675) (lf 3260675)) (lf 13422911560))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002017000365523092) (lf 16845832272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408193) (lf 999890387076431898) (lf 3408193) (lf 3408193))) (node (node (lf 1204243) (lf 1117009263874179112) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 134702523547656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287299617) (lf 675614717875765256) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506559) (lf 122056931606566) (lf 3506559) (lf 3506559))) (node (node (lf 972878684649324680) (lf 14227767348) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5570601027) (lf 134700107169812) (lf 5570601027) (lf 5570601027)) (node (lf 9224480056518695862450) (lf 666609716033650700) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348770959412)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 1130507970812559392) (lf 119310502125765) (lf 119310502125765)) (node (lf 3260685) (lf 6125039689778361270292) (lf 3260685) (lf 3260685)) (lf 123151745466379))) (node (node (node (lf 9740205152083120300038) (lf 11543429160) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12684992677) (lf 126458065109076) (lf 12684992677) (lf 12684992677)) (node (lf 66526963769429) (lf 1103492972534120516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391829) (lf 999890387479085088) (lf 3391829) (lf 3391829))) (node (node (lf 46732801187861) (lf 11543429172) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 134699302060040) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (node (lf 1035913685531148316) (lf 108863999836230) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 120407194820755) (lf 8043618185729653817398) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571876035) (lf 1130496975025029142) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712130743) (lf 6051252709085342334988) (lf 16712130743) (lf 16712130743)) (lf 900822189115768890)) (node (node (lf 123705863938193) (lf 7822320312737077985344) (lf 123705863938193) (lf 123705863938193)) (node (lf 663627) (lf 1130496975964553252) (lf 663627) (lf 663627)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463)) (lf 1035951068658057312))))))
set_option maxRecDepth 524288 in
private def p28930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc4fe89e70a5a425a851c0e92143426c7e7434d8b3a22c449f8337214241ec1a650978b3a0bc47b189fc869b166c2ce85a10b3e150c2aa8bb3167e0d340dc884f01fe27ac22d848b212d42868368bb3213f16741a583368daf1b5c36148b1916224ec458829905f6194c33386e120fe26e284ec5690b11426e0ed8c76a11b024c2cd859d031a06242d0859f006200740748231050206fa7e4c6db0d331b5434c48b19f6e1b6c36a864f20e919362ce8fc911621934460832103ca0d0c846865e8c9b3f24326909b176e0d345d9509b9f92166c393859d1147073c0fd81888c9b193408b859d1162155c2a5831d0652228c17582e2a1331b24363464d8c9a223a833cbb7046e2e1a326cfc9212a04ec2ce88b10532193484a82ad01f63f24393859b16de073c0c4859d1162167c2a1855502aa07ec0fe8b9708b6230447788dd064211fc5c3906711f519363269094a12f13445e3464d8b3a22c414c86390db2193417d8321118241d417588a29f93167445885a11f920c7419083291182228c1758356a12b2e0c11b8bb2a1271a3c35586de9f93167445888e70ae616bc36d86d50c9e3f22848c6d50cfd423636a864f2119423e14c82aca11b16747e488b0a10b09d461e5081867e16748429080a1131674844508b8b3a244c1908916a11342144ef508797562edc2ab854b0b3a2dbc17482bb130e421619483211331420e17d85cb8682172c3265081864a261a83fc5730b5d41f614c82aaa0f7076419e5079839e03a40c6423783ae08da83bc0930b36167407481a5031541d614d832905f53f2617d8299111d1b5e36c86d71f9117c62f886d30b9d41ce1b18016a0e316740ee82cb067941be0698620a0db03a47f9506b842a08c2834d06920d62c140c88b0ca0d7065c0c98b3ea0d32d0c5d18195162141962ce9064a0cf167417882ef066d419619e82eb0671418e5f481c5171d088614c8220a0c3412c5b781c316e5417e08e80e501c22cfa82ec6d10c5d416e3608624a0b3185c82bc6c10ba10886155822105f54156060833ca0a7166c828c09707ed413e7e38588a09b0244051504b838a07245d150498c760aaa823c59d0aae152c0e98ff505ca0cf22edc6d30bb5411602a809ea0870234033820f2066099c311c62320831b4c3185025a04a189281fc0672065408e20f90308c430244025809e8b8704cc0dc45b78c4218a42db85c30b9a19c4811503d8bce02ba2dec0af0bc6179c2db85bd0b9a19b4811d02300f540ee05783a30bce40e6360866ca06f019c0348c28a06b082413a5033841e0912818c59b09b508de0498236a05f3e0c649502d80ee001408e502ba04e02ba2e0c5c1015d40a636085faa04f17ec812c6c10bcd17062e085e8a04700241d15021811602345d7501f80aa08c280ec6d10bed406e032803f019a406603b8fdf815e3f7c2e6501780de0b2412750158b3a087413a50138b3a0d2c1648336a023189c2e0c5c10bfa0472807c09101413fae7f58620a01b072408e4ffb83423fea805c6d10c4140263698604a00f1b4433450058c0a400e36985e4a003074c2ce8fff869e0ce27fec59d0672030c19f841103d202bc7ef86129ff716742cd8ff9812606227eec5570a9601b403782e51fb93fde05a82929feb16740e9834d06713fce0ec8fce9fe317f435a86269fdf047403b8fed8bee3fae36885cc9fd318547f3c6d30be13f962ce809504e13f862e186288bd718a405785c30bd508de2ce859b1fc108ce119801f046d3f8e10782429fc303bc0c64fdf8da2178a7eec59d017a0cf27edc0b506793f660378fd7842a093a7eac07106ce0eba7e9c0211fa300d41184fcf8b3a166c7e6c09303193d8e2b48f629f5b167429a864b81820ce22e4c5c90c9508867d6864c843f087c110855e9f97158417885928b2312442b082f10b2912362b0848d0b21171636385c50d4e3eaa7e4c5690b5d3f1e3628fc58daa18ea7e1c6c70b8a19841a04fc18afe3efe2b082ef0b253ef62bb839d08d13eee2bf856105de1652331c57f0ac20bb42ca45c78d52171c33183429f73086c01b45cb8b9619727dbc5750b5d3ed636c86449f6712647d04fb189c219fc36a86a48c7b18f41a185c50cc13ebe36b8fad8db218e27d5c42509c11af635e853e9f53183c340c6c90d013e9e34e86ab0ca13e9633e86978db21a5a7d1c0dd05253e862b085909f3f14fc34d86c90d793e76234867d0d131b643444f9b8d9218f27ccc29101853e5e2708f958d8e1b243534f938ac614227c8c575064a0af27c7c4731f1b10ac2214f8b803a00cc1c64f898432085c7bf4f879efe3e1604a821704dd3e0e04b841906de0fea7c0cf811a7a0f046994f819ef635041e28d3086171674188830a9eff16741854f7d883e077c2694f7b87ae0efc69b4f7980e20eb2000c009000a000420a83bf08c60e8408f8f778cde3dd635a85fc9ee702ec05f80368437086410d855e9ee301c420c83ac9edf108c0614f6d81da10f22cbc57d0b2d3dae01981148b33124c2cc4f698ac216627b3c06b01b6021226ac59f09ed134626a80c109a13d9618c85a89ec716247b0c5ad1ebf1b0c7aec6d90dad3d6e2ac854f049e14927acc56f0b153d5e21a8437006d0be614d831f05f13d56217849e9ea73d4c23c847b14053d4e500848314313d465108a2d08ee282a7a7c23f04c5) (ReplayFast.packedGroup 6 0x2c4483b908916862f5c07090111fc540968128248a14709740ed8cb692ff166c2ce832112fd307660e8b77189d426e5eb8b77179d425e84b8645846e191284bc2bb212b076484d507b8b3a41ea846c0e50392023417b82bb02da193c845d0290c0d400e00b80af200616e25bbc21716ed19ce32d8672a11302442ce827b04e1417e10b8230a00b0bdc057900502d9040e01e8063019a064403c85f10205405e2cd859d20be047404980df03153fee04a9014972f27c41a34b778b3a025413b8272968f41640f446cb842a405a363c2f702d919fe03180c7013201e482b85dc8c9f039408e464d85ee0992284c0dd0a1118ee2ce862d83b20ce2284c1cf1f9e009401882370126155c2a590010c5a0ba2131c08d04c906262ab854b056a099c11b8189214a2d1c13182e903b24232131c64d056a193c1338189214a2d1c851807321120bac84b82350a86154c2848569046e024c2ce823900de098c296863b0b1611bc0ad80e9006e0dfc4f38a09172e256231dc6c50d8e1b54364863b0cfe19845bb834106f21674190893f13ce0aac15883830a7a03ec84a89ea84c7427413188a30d952dde2ce89df20fa25225a3c2370126155c2a581cf1f9e009480082e901ba18b6061853304a106260c48267012618b40e78fcf1ff600c4855462d8c9e099c11b8b770312024c15a82b30c9a018c03985a10aae152c8519089179e15a406681c521660ba411c9015050a41dc0ad8b4708de00f4070858b023a1b2c2fb86b70da218b42e682630a5a01e20c4c64f04ce0ad403990af03124224175908b2167076483250b19f9e03a40df418984ce193c85780930b3616740e7818903f64004845d08b180942be13382b5212e08c4852c2370aae152c01882151fe60ba284bc0930b42167c2cd859d003a016402a818b031a073c0df464f8c9e429484b50ad86420d02852c2670126089c0e78ffb1f9e00c4855859d056a08dc852890112262e5c17589168c9f089c133823701260ad42ce90a303ca073c7e78ffb0062429432790ab122624d45cb82ed122d42ae2d0859d04ea0a12327c2b50b3a25d449f82ed12920d1c190865f0cca1b54333864f0dc20bec854c5390b5d42962ab854b20020b8a851c267056a01cc851908905de25d2851c2b504ce01cc84482ef05d6167451a8b9713f9425e326825f056a099c0399089213a1b1c3648661044e0bac2a185530b3a425c1a083210a1627e284bc5430aa6142c5185095888611bc0ad5089846e155c2a5815920da0b8a843c6db21071b543274f9580c603340e281e9023a40a430b4b3f8d6a18d2133cf95167e099c0a68145178e167c2cd904589ee1342133c26715992f1633683a284cf099c7ca8b3f029e2eca133cbc5208a099a834c3670759099e1338bcaa0971a842f05049974e18be06b82810525099e0318f95167e0ad4159864d04be09745d98ba71756016410a82cf059208c45b78bb7028e0a0413b904b17462c345d79021019a00ec14480790b9a1b442fb862f023a00441334f95856a0acc32680fb17660bac7ca813b02a205545b78acd178a019401e9001176e073482f85f70da2173406e8293208a01e40638b0d05022e9c12f8bcaa08b0f745e54f9597660ad45d18f95038e41841658bb69f2b16842cf80fb03722ecc15a82eb1f2a41a459d8ba701220acc8248bb721060b3c5b7901500ca417c5d790210bfa0a2410686b52089420e15a8bb305d619345d5908704b204fc56650498b42167c07d81b917660ad41758f9520d22cec5d380d705660b241658bab16de0a4c033820b20be09ec2fe8baf20421ad414390458c6a099a7cac59d107221544278b9785320c848414b3b8122035c140904493e34264330434d89ba134215ac34d056a0ca48409089051a242a051c2810145228e35b862c8f27007402581bf03150ad61a6908121120c743c982b516de228c2d0813502620d5a451c2b5069a4204844859b167e2f1c268859d0b3e150c2aa88a313d6122c22d48a38b42167c2ce82050372213c07f893e856b1e4c2ce8797069a4204844859b046e0ad44278189031602d40e7801d01d22dcc59d819716120a3404f42b5846e1e4c15a80e91f9e19160ed8b9a856b1e4c11b859d130e15d42cf85430aaa0ad422d8645212e27f2322c59b09120b062688b9a856b08dc3c9859d130e15d41a69081211219342cf89eb05820ad484a893f03f60bc44fe864508de11fc27b89f48c8b2e5c2c581570d8a2b2436a825920910b062ce89eb127e1e4c2ce89870aea0d348409089052e0b0484a864505e21b644fe86c32146162a3c9c59d130e15d43cb859b13e20d348409089063a1e4c45182f113fa425c4f5842d21463e542c550978b3616744f8859f0a86155422d846f13de41e62c5842f1f2b1b1434c84a0914716842cd859d1766228c1ab47938b3a0d343cb908121120c742d0859b0f2627f41788bb320f20d5a3c9c34d0b3a261c15d82b70aea1e4c3cb864d0b36425c85189eb021e04247ca818b0c862ecc5d5866702961b3c566909d1fae097c5d350a38b3a11d44f750978b161b1436a863b1f2b03ec2ce82ad127d22c67ca84e2869b1934458834d176e166c2ce87972146426c0c4859f0a86155484b8c7508b627ac85289f5214f07f427b50a58b3a11c44f750978b36314c84b84d118ed425e2ce8497092a)) (q (ReplayFast.packedGroup 6 0x74c5f949d78792030429a851100c6166c4eb81e10c8a31c45a183a316ce19a25a1c009002a41a24ebc0a318ee404c632426b85120bdc00a826a92ef414c64445bd80c616f2314c0c10172018c2cd8ca11f060fec649835906d218a232acf831941191663b81df170d17862f180ae8147178461a8645018214d428880a303a2178412b8063178e2fcc04580cd12ee19544c8c0c10a6a166c2a9854b0a4a32ac7c18413194125de2f08c048cab070405785e70d82189405c859d0bd640cc8524645814607742f08645051631da322c5e1186918d68178ca08c53425464240a38bc2028c5cd45eb8bd609122f0c0a303be2dec2f0825d173d178605181df16f618a40f08b870516030403185e116860912314c0b90b3a0824107827516fd17860ef80a304ae2dbc0458b7b03c22e1c14586290d42189436086330bc218d45ff8b7e8c6b095c0ef8b6f011607545b980cd2112307458440a38382018c2ab854b022e028c4c88635205a0c7414582bb05d219144eb8c37018e25dc0ea90351622189484486c117ae19540f649778576045c4bb4c3783820aec14586451fdd25de18e82570b3a078c63283550b7630dc4bb49d784ae275a322c25704ba2f2c12c82bb051607040608063208e426c10782f70656195436086250c89411e0ea8c04a05b045c051904b20593f961468fe48c6b028c31a9047209707540f08bdea08f045c051863520591aee36a86bb0a7d40b663b904717e518d64c880a3022e095c2ab854b063a0aec17489d70c6a30146184c3781160a2c05c80630b3a0bdc0b38c4b04ea42241048b330486031c01d8099209618a2618c59d11270c844494c0584ba32da31ac08b05760a2c0e0806303aa193c2fe86b50c4e18d481a825921362ffe107864c97f702bc2f18b678da2134433a8b4b89ba109a4ebcbc703aa2e8a4c8c0a317a6075461a497d864a25f24bfc32512fd16ee2cd859d13220ca44eb40a38146078461a8b6705660eb60f0909f18c90d360318259007e01da051c34d01462d9a1a6c0a304ae0d340e080631756309432783ad0bf62c5c36086552112307c14481ed85ee0caa051c1e5022e095c0f1834d019a070403180a31756309404580e518460eb458b85bb031e06445a59089183e0a2417b8b3b17f6053c01f820d1862099431986310d821b4c2e885fb0c2a01e408f847703d916ee1d68b1704ae2eac06681c1074a0bdc8448c1e875b095c5d5808b069a03340e0819303d2186435a85df007602621d2c0e5011641240b640a383ca095c06681c1018202f403185a10b3e0aec5db8c37011603941d2818f037206ec0f480530c2e186484486c10d6a30f42dd85d10bf617a4143811f015e028c03c8017076a0e6c1ac83ad18d9028e05a80b9007e028c60243a585762ffa1a6c59d067e0e941598337205a0aec1a68bfea0d3095c5db80e50116079408b81e3019a030405e80b900c6167c2cd80790b9a1b442da801706b20fec2688c6f09ee0d741b18c6b18da0f7c1d64bffa0d2095c0f2811703c6166c83b84d109ba2ffa83bc0b5017200e401d80a1163d2ffe12b8bb7019a070403180790ba21b0430b8bff03d530de05c859d0412083c8424bff816a02e40c8819316a630dc58f434d8b3a0acc19b82bb019a07040c7834d03d6185c36085d117fe41a663883b5018202f41e183cf18da41a4635434d83ca095c2ce82b3066e045c0f1859b06992ffe2d0859f03ca095c0dd818f0b3a0acc19b82bb176e03340318079007e2ffa824c59b0c0a1b4c30a834d03d540b619f859d074a0acc19b8325184930de02980a0874b033412b81c100c60e945b38bab0c9e17dc36885d90b9a40b45fd803f00ee097c61b502d84ae2eac04580cd16762c5c60ec03b21012d9e0668257038230745b38ba716ee2ebc1438fef04ba2f2a5b3c0cd038203040318259041640b4350862916cd307603181c10c9e17f435a86270bee1b442e680cd018241dc824825904ba3072840c193013141de03181c10c9e17f435a86270182083c14386459686092a1d2c33f074a16842cf81e504ae06ec03181c10c8a193c2fb86d10b9a17f435a862720ee09640c78bffa11218bc60c8bff03c242346025077819a0304031904980ee001c5b3c2471687144429a4645819a095c0e086451fde0a1c8448bae8c8b095c12c9048874b045c2ab854b186a078417490811849095e0ed8b43186a3fec12b8645039e076c0ec81c10172018c2cd859d18ee2fcc62580cd011a0a241d280af0bc6179c36886c10bb217ec08e80df000a03840c58b67031e41dc04c8b32874b076c2cd90b919423e0c64984151955095e3228b43039e076c0ec81c1018202f405c80630b360acc61a8c7717e63fec0668c4b011a0a248518c19007e0834857901b00ee173436886690b6a42e46508f8307f6324c01a835906d2095c00b8c850a2204641de83a4a173030485bc417216b324c859c5230a6942be0ed82b3168630d48518c1904be32da855c06300820f5403c50a3817a3f5a84bc5231816097c64b5095877a0e8a5a1c1db046e2d0c5cd5035817216747f18243206a2f5a7f7c063205a1a8431482430022001c7f74b43a12e076c0e080b900c61674851909505162d0c81686a10c523f8c12190a5a06a312a816c0630baa17fc8164b43a14642541459097039e070403180cd018e) (ReplayFast.packedGroup 6 0x166c2ce8c71165641a417b80910f1605c406145bb92fe16ea1fbc18f014105ae31a816b08220b6c1d282db0822105c8298c9a85b7104420a8413216625da0b5c635014605ac1fb81cb21020b6a1fbc3f702d618d41d2842119190fde0b5863507ee404c62f43f782d618d47fd808b07ee018c29a8c450a2231c48308caf05120f2481d43f782d605c62118caa82d718d4051859b02e205ac0e582db2002136c80a416b82d618d40b89013209631920b5c1710c6a3fec8258c7702d2166c2ce8c4b02d60bdc650878d07ed05c60b88635202630120b8c423084240540b88c92a02b072c63b417182e230162118c6482e3107421186351ff6022c0318171015e31dc32ac289189505c631a806f00c6179c36085fb02e2144412a82b3059e19520b8c5e70d8219b42f286d30c0a40cc81a817118dd18d66028635014640c480a4bdb8146167419c834b20022f6a7f1d025015d30a60e18bf2980b108c80a863497ff0a1c7f1463597fe32ac31a8bff8146166c7fa4b738cea109a59bc095018518d65b98635166e31da31ac59b082618d259bcbff0146166c5cf853500e23e0c2888c29186a072c0b4808b0146166c2ce828b180a0f6c6528c4f08020bdc59b878d01ae030a602cc0500c602bc2f186d10b9a01ec00385ea9853167404a902d04e12ffe5ff8c76963f100458f4bff96e6018c0e58411011610742108c8918520a2c05785e50da618c4145808b08022c948448bff18812dce1cb8b9f18ee10740e584150116018c83980af05120a2c5b98c1f21122c5e2008b16a0e7107420a85e50bce1b4c36086050cda05c481a8cb70a2a30d20b8c1cb02d2022c009836302e20bdc5b95027815e409c08f416982d2166c051907309b541861ac836320ee326a16dc1650b3a070c8308bdf05b60cf2840d00118e141de2cd83fb812e0fea839c42302d141c603780c2a0d32cac8448c44973f154c2a58b9e96cf018c5b3504b814640c2824c2bb1fdd40be8178c89208f104c646502f882e105464d4ff58846136a0b4c59b170e05a27cad0570c6505a66558169205e312c7ca81cb03863fd463b4f958a6a14446508413019e022c05180630b3a05ac63b833d1f2a40cc64990b3186a32dc143820f04ba17aa819c41300c60d8c819416b8a6a144420980cf0116018c14480af0bca179c36986c10c6219b4312826b206a324c8598c3502d632da81ac06320670f0c1d1502f8146009e2ce809504e209d4013902d851e030a0b4cca1195605a463b90158b3a028c19c834b18c93e561598ca10826033c04580630cda19bc36086b50bce17f40578287186a0b6c32ac64f173505a62108c93078602ec20980cf02d2022c03181cb0caa312c1448c85815e1794369863104d11956031859d202a09d461a82170516195460c45d18ba202ba0b5c25d206505a60b4816702d640b45cd80a30b3a321463b833d06720acc19f8f951feb2fcc7fa8c64a05b05ac0b48c8518ee41c4632501f995642242008b32990b022c2ce82f71896025480a8c3704ea30d46508209042e0a2c60c8259007e32ac03180cf082617ac05785110bca14d436984210b7241cc6494c378b3a025413a80350b3610741fd4b7380c616746218c9b012a40540678b72973f149429a4b87812e10741fb4b7384ea0f0c61582170516303c32ac0af04b200fc2e8c5e720ae01ea1d2d0b31919028e1d280a303aa033c65543a5814603340678bec84af0854140901e8147028c12b80c1074a17448598bba8ba30e9412b80a31ff640840e080c100c62e1c2e881d103a607545cf8655015e1794369860521662dca60ec2f718ed2dce5c68c4118da039417b817096cf002403c46c798da0bdc5b345d18182028c1d28b7303c22e7c7fd90b318821b1c63682f70ba12e1e05180c1074a2e1c0ea90b4970f028c0608b73170e42cc363c1df03c20e9412b80a31ff640840e08be520921b1a5cfcb9f0512302e8598c6c973f3fec8598c408d8f2e346208c6d01ca1b1a5c3c167170e02b42e8c18f074a095c0518ffb2042030403185352166325c5f28c41191a0f6c0c98b67164a18cc59d86c1212e17425c3cb7303be07845c34b67831e2f940c98b2516762d9c6054b87831e0e9412b80a31ff640840e080c10a6a42cc5f28b8d188231b40c98289164a2cec84b901b181517462e8807e8cab166c64990b90ca92dce1d280a3018242d25b3c20d04c92d0e031811e93af02d405c80a1166518a605a80b9014117b618f81e88b7b0acc12743a5818202e42cd83a5082e10541fb8c9a874b030429a85110146095c7fd9021038202e4031859b13ae0e946278caf05120f0c05785e70d8219b41fb83a306c632921d2c063017203040e080a31ff6095c81085350a22275c1e48b43074a075462585bd19550e961d28063017203040e080a31ff6095c81085350a22275c1e48b4317ae2fb42dec289084e02bc26e85ed0ce616f21d2c063017203040e080a31ff6095c81085350a22275c1e48b430b360e9421384dd0b7a19b436085e7015e0a242688c4a8b7b018c2cd83a306c6134431443a58792275c06085350a22095c0518ffb204207046558c451782077c17b8289172616f412f83a51826063c0c98b3b16552d0e2cd86790cf61b0432d866d0bda0e8c057835906c60a241fd8c4293af275c63d81e1196d275e4eb904b18ee))) (q (q (ReplayFast.packedGroup 6 0x17962ce827487ef028c57043a5804e08dc2ab854b05d207b2138c04d012616842cf859b0b3a1e4a0f6c1650569009e0f68bbd004e3fec2dd8bbb06c6105c5db8baf0512028c566902117822f2c1e082710bca2e8a138c069038e034405785e70d8219b41d185110f1a14d20f6c3a518a60e9413881ec874b07b401380a3074a179457843a5804e07b41d283f70bcb054406e806f0aae152c2f2801f0036093c12882e30a6618a60e880c28bcb154c2a185e50a1616ec06e806f0b3e155c2a58555027202141718153028a093c22d83e70c4300d41c945e580de155c2a58fd702720b8a1fbc5bb0bc6028c5768ac306c616ec0518aed15ea2c041e0806905123fec81083f70c5e2b54106864d0c661b0433683a30a2214d42118afc87ef028c1aa8ae0874b009c0f680a31ff62b740a88c3a84d7085411a4269825203e2133c0b5016e136a0f6c269004e01bc05184230b7614d428881ed15ca31bc5ef897718e22f6c6368c7b01b601a41b183c1074619a43688675084e137c1fe8c7504ce31aa0f6c02704d216ec7fd90210b36072c0f68c43193630146448ca5051201a420a83c117f507b60e5802704d2108c29a85110b763fec810860501b6178c0f6829304d60a2417b83f70c520e945f68be517ee032c1b183c116220e8c317866b179e1b4c10686310c990e9614485bb0bc6036c29a851100de034406485e5074a18840258363041a021432683b50c6e19cc1d1462985ee0a242f181cb19091886609828116550fde2dd84230b3a019403486e3171a077c838426b8bc63fec0378bd7188a313c62080d1078201a41b183a30cd21b4433a842709be0ff46248c3f04cf01441f2808483db009c2dd85e31ff6408413484230a6a14440e586050b42150c2a9833f06ae0a341fb850b0c420bdc13581ed04ce18962f28bed01962c422f2c0d101922caa133c0db0b42167c13345e3882e411a0f6c289039602bc0f685e717da2f945fb86c106c60f045e2426b8b3a1e3a0f6c28901b6072c03780af0bc617942f385e90da21b4c36086b50c2618c4336865704d607b4159824f003e02141da81e907461b1a310c5bb1ff62f5c622902f189e310406883c100d20d8c1d186690da219d421384df02ae3122302c0a315ba18d457a8aed16020a24209806906c60f0481d426998ee32840138ffb204216ec3128ffb0caa181480a8621015e179436986311ff6312c17b82688c4b104485b4621995603445f9460580d2324a2ddc42121650fde03782eb1fad09c6051815115c9099e5bf862082e301ac027808482d304fc1744027804e05a40b88bb684cb20fc586417197560a2c0338bbd011e070406080b90b3a14d45e58bc10a22104c1328b77211209d45d38b0d0412096c0b84265977a2f0420980c10a6a14440478bab01462b340e08265019603445868267174509965d7820f0516019c0518acd015e179c5d986c10c4a04fc12582bb16dd05c606585ea82d305a401380a315ca167c2cd817103aa303c629417182d205c4013826503c5099e0f7804b0c5109960518ae502a2314a0b8c1690c8a009a0b4c0270382030405c85570a9614d4288817118563294033828b162e0ba45c780e5057605a41079011049505a62ce8c4302d209c412d828d186222520b8c0270172028c2d0859f0b36155c2a5859d04ca0ba41338b77211209c414683f703aa06ec0b8883d15b2303c61141718b762f1c0b3817087ef030429a85110116070460c8b1f16662e7c4c88c35195632dc12d80650516032c7f142678aae152c13282e9004e022c0e080b50172028c1338b9b03aa25fc60582f715922dec56c8c2d17a60194072804b0826034405785e50da618141fb816c95930754051859f0b362f1c15d8ac91706303e0ab90449817075405a80bd0146167c2cd8add009613440428b19892a13da4bfcb1905ee2f1c58f82bb12fd2e6e2ab854b04ca0ba45cd8c4a978f16744c34b19988a100458c4b7f829606e2322c1170c892c5e0ef8ca084cb009c0ef826492ff2c5c616483f88022f0241ec2bb163d05c62ce883d064220fa013c171004e10840b8897f194225fc80f4b1f972610045844ac381462bd42008ac282e305c458f8bb70f1605aa58fd0150f17408c4bf4171814605c45668bc100d6036c58f84210f152c7e4bf8bc682e305c45bf8c0b00e210848118c1d01b6030c0488c0f18de2c7c6384c0f8b3a0bdc3cb4c0b8aae152c174897f18ee25fc5cdc2f70b3a2e6c61a82bb130d2e7e61a82bb17352dfe2ab854b05d2028c56e8c3d183e2dfc03580db05762e7c210877701852e7e4bf8c4a82e305c46078b9f2046302a60ec0a315f9303e21181711817028c09c8afc8f171e2c061417182e22e7c811826581462bf409f8c6482e3099c211826517e603440b84c05993603445f44bdb98e203445ef463581462b440688af48b87170c050426784ce0a241438c2484cf18d461e42658846408462582670822108481b80af0bca1b4c3188423183a09941078c3492ff108c5cf463b8c7641ec1a582e48b7b018c2de80ae92ef104420b8c0a8b7b018c2f386c10bf616f23c6c423178d1e2e0498091012e2c342008bbc8c6b0a2c60f45bd8b7a04720c4d0070b99028e051818882d707345cd8237178d05a66218b77181d028e051816b019a2f6a051c16b019e031c06281690146) (ReplayFast.packedGroup 6 0x3bc0c24b73892a13d25b7c099132207aa5aec1cd057604725acc0e9039e067c0c24b538b9a01ea5a3c05720992d0e01980eb01da0b0428fc51b0a3e157a59fc2590c112cce14185a8965713242d4437386e60dc42af4b1f811a0a248024b179fd6091216dc2bb05b63fc41214b0d86da0e321a9c3530b512c0606e834f05252bf6105834d1fd6090a57cc06d03ba030a1a8c3510b512bd61ec80790bae18dc2134af180a64132576c33906760c4c56c462980da18a2574c019201d2b96029900e95a3035c02a8ad095c30bdc0e5816c95bb0cec56cc29f1efd2b5618c828495a30a048264acd83c23dba564c35b07412b0e073812e93af01741c649918bb618521d2c03b03260e9216ec2dd05ae157a4bfc41f076125de7f38104907f41640f5483d86ce1e4e20f8f788f1f0aac7e2878d8cbe0d023c5c4df03d51bb67ba80168dc70d9c7bc46d986ce0e3236ac5610b511b4e22081048da33e2411846c980aa403a363c5bf0c711b060d6900e8d7f012c80746bd8842030a35cc4690caa14fa35bc0990bba415c03b46b586ce0e421b6c36d06d6157a359c0770d633fb430246ad9f6a18e2355c65909c11aa6216837b0885189e30486271eea1812173c13905bf0b7c2a882e68b7b01bc2de45eb80ce17aa350c0671fc51a7602d8f6a8b6f01a42db4695838a406a326c08d0c99040e07181028cff022433f46939ea63d42057c1c5015d1a3e0e28b428d1b105481a4685850e410a33dc059046119b61ec8f7a8b3315842cc407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa0b6c08b02d9090e033824282df022c0b743a380d20e8a04cc08901310e8603483a0874f01a41d3424780ce091a125c0670495091603382448493019c124412580ca049208fc065023d0486032812082470194091411d80ca0472334c6c90d79199e364868c8c931b24324462b8d9218aa306c6d50c19199636086928be71b042f945e18da217822dac6d10b69196e33386648ca7199c32946438cce190a32cc6ab0d51195e355869c8cab1aac347464f8d561a12308c6ab0c21191635b86ac8b7f1b642df463b8cb61aca31bc65b0cf518d635086b08c3f1a8430f46258d6a1a5230cc6b50c3116e636985b88c3b1b4c30e453f8d7e14fa2dfc6b90a7d005e2df80168b7316e400b45b58b6a005a1d2c0cd00c60e92304c06717fd1816072860380ca40320dbc1c3036d165e2b085968a17158c285424f80de093a1fac09707e90fe604b83f884a701bc129425180de094212ac06f04a909d604a827484df02541374273812a09ca183c59d060d116e2b2845a896f166c25b44b98b3612e225dc59b097512d62cd84b4825f01b4097409f8122027a287c5630a1d14362b1850c88c31594230445d8aca117222cc56508b1117e2b2845e810b01ac04245938ac2164a2cac5610b290c362ce830c8613167418443058b3a0c120c3c093030d061604981848317024c0c544bd8b3612f21d7c071075d0ec603883b081430fcc05045e5812a17922fec57d1f4117ee1b78f708bef013c7b345e981462be22f3c0a315e9178e0518af08b87028c576455581462ba22a1c0a315b914260518ad88767028c57243ad81462c021d2cb4700ed06de04580e3032205b20dac1b70b4e06d216dc1cb00ce0aec32742c180e20eca138c1d509b50996275823783aa13620f6cb3f0c1105ae35086588143009c2ab854b014208dc31d40a18142009c2ce83ad0679028601385570a96167405082e503ba0ce47f28271014205ac2a5855705ca009c06d8091009640042d0859f0b8505ae013854b0aae028417281dd0f16099401390010b3a152c2ab80a105ca077419c816b17e616842cf81bb03da2cca0b5c027200205ac01382710a96155c05082e503ba3f7406d90011852023c61a8c4b1666019c143819301923ff2138c0a107ed07b60c9828d0dd9028601390010b42167c2ce834b067202e40f080a1211217940dd801f04e102862ce802706960ce405a80b9200216842cf81ed0582012c0a581b901410b062ce802706960ce405a829303c240042d0859f03760a140278271880e275a0f6c0270b3a0d2c19c81e118390636368860282d72fb42008b10815f038408e4027874a01bc01380930b36167405781cf031a00c4284824e815f0e9401380af18de314c0b2906701462b94138806f01b6052c5a980e102ae31d404283b517be07146388bdb0826137c0b5824f006242820b5c065056604742fb86d116e502be1d2806f004e08dc2ab854b015e0b8c12780311f9e076c63240af804e07b41d28ffb004e08dc1598605029605ac8318c43171e2d74144806501c204742fe86b50bd208dc5c780651ff6310c0469063180a326c16d80ae82d718140138271074a01bc06d81570b3e13dc175814b010a0ed415981650b3616ec1f384d102d60b042cd83a509a23fec32a42c18b36167c27b82370aaa16ec26885e3011e150c22d85530c4a18bc2858635018214d428882c100ca0e4c1ac85fb0d82179c0578bf30b3613440688caa8bf7019433685fb074604740708b588c6b024c2cd859d031a18c601983928c4b08dc2d0859f037e189416080652056405a160c59b0b3e13dc1604605874a009c0518af101462b440e3808f1ff601bc049859b0b3a16ec30285110a6a094406080310319)) (q (ReplayFast.packedGroup 6 0xae42318ed50c921bc439180bd05de1d5c38782bb06763c623abc06f00e23b5412e8f408de301c4036806b1a8633742318d3485731c8c05e875705720bc4177833b0de21db215cc6490e461d5c15c82ed0e3a1db411f85fd0fc90ae60368723017a1e7415c82ef06761db41928e3485731e74391875705de1c743b6874f04b20aec15c878e8eaf02f403782f105de1e7419d876d0eab0c9476847238c921bf4036807100de3c447818e2f1d9a118c7d0857d0afe1f943b6823f0e391bf605f80bd09b11bc6036806b19ba0aec691464988de02f424c84910de20bc42c782ef0e460cec37e86490fba15d486846498af601ac868879f0eaa0c9432446fd8ede1db42b990d08de3124424c846f18ca4114378876b0ee51bc68228c65017a02fc26c849908de433c378833b1de61bf43ab8579073a434a3abc3250f351bf619287a28de302f405f84d9219e124424c846f0b26159c2be90cd1de6434c378839d0ffe1f3c194879109c20c3c3528357212207ec63a86fd01fe1d5a378c0bd017e13647798491093211bc3d687b306521dfc270830f0d4a0d5c84881fb18ea1bc407f8746a1a71f74868c4e1191a1a8a866c31d21a2434c1ce90cd0fb9434e86687fea1a343343d950cf80e23c0a866c5670d5716bc35586dea1970c9426c8ef28c930a5c2ba8fb70db61b747e2864905560af412c825b1a4943261928fb7218f0d04862c65b0dc1430e261817b037143062d484c9071942fe038806f0792097476950bd9cfe33c412e8ea2a17709dc14950b9898616a285bd027211d3a9e15d8b9e99f301bc03590b721723a9c12e8cf8a17301bc035825b04be340285bc06f00d6350476c82591d6942d611f87ba8f73089c28787b88ed71da43b7876d1b9e1daa859c07100de42ba391c07100de1c8438e87170e3210ac27086a70cce3ef43928723215f13f42924dcf88563ef427086890d452d9e2d28dce8b6f174c33783c316ce0e82122c5b70489429614f90a386220c1a850c021005200bc01a8f5708b9426e05b8534a12f0da41fd44b189623f3284ac21f049d42362598f82a1170a1c125508980b60e3c1c9845507dd42160698084a05f10741bb83f499370c3c64d45398b3a0c3c2d445378a6e14e48175081898e13ca578caf1037141ee27e8f92987f142c7c9805d187d41ce1bf8387006d18c600e8630a0d30c941a15067891630c2831c23f1d9d41862488594962f2c5c03d50539d92412e1fe8ec2a08f025c04984c309710e960e183a4a08b15f42c95043805a093a81dc0bb0172025c049854f09b212f26c2c4970b2914fe29f864f088535c614687409acf35c46c282f71acd40de2438458a06b0a5c15650318122024c264810f037937866ee81931a9d359e04880931ace36126c1c6c51f8a41f26b8c0951ae2360c0c981951bc1360e6b88091012a354c0c88d82a04b10b42224dc7812e024c26090249b8b37146a481931b8d40be222902b855a409e3218686a04b10cc25d4e51812202541424d679ca20aec6e28e17032e359a80fc0b9005604ba728c0910126393c6e681971add373e5c682849ae3024404a80931ae239440cb8dce974f105c5d3501b850a398e00d802d0469378e80d8e629b0b02440498d739ae6407c6f181951b0935ce6b98e52a0471f2c23f87f2a0431f5423f88049ba307ec1ab474381fe1d0a6bcc197032235e2334c6690db935ce6e881971ae5407e0c881931aad36360ca8d8c9bf3398c6cf81951bf1406e6cf81931d09405e10e82508447088c112855ea02b1a942715013842a0942808c067041616d2806c0dd06aa0a4a802c1d9060606127fec0dd1fe3074c0614fed81ba3f960ea80c29fc710841d84fdd88020ff46ac4b7b96f60e827e4cfc909413f5e06a8d5e9f2b0724072816c8da7011c36945f1898606f2220c3d3088217c403c4f7b81c203946a545f18be204127b8c5b90b9d3dae03290269ecf07240b6908b023d3d867ca82629ea7017401b4f51841a098a65bc503195716042af4ca583ae03bc0974ca183b20c0c19a4273860609ca330cf9b0cc1326e196829f0609324e1948f611eb132367ae85aa990b125c7b44bcb863a2f2a63dc205098a13da63bc1e509c531d62158471088931be2158c6e98e3138c32c86de98df11c483f84450d021b72636c4c50b5131ae262845898cb15fc2c94c4f81d20612624c60d0d4931162ac8f92988310cc22c43958ac23d921c5c38b00420e5261fc369071930f67d0854d0a1530ee32182aa986b0c941a04c31898210cc22d4c2d86420bf2615c38308c130a606e84ef03aa3dba612c5690b55307e14b8325057d30662ac850b1f2601741b5838c982711d45ff84449817130c6054c0f8d4a1382605c17b096d30161c18f9297ff193c366858a97f715a42c54bf78d8a162a5f9c50109fe00da5f2c43309692f7e18885a897b727c41a141f183fe07c40614bd7891613ba5e9c10f08b5067607f819c85ff0a6417f4bcf811602240cdc1e703352f2e0f28356978f10b42524bc580ce19c481c8fe1207a00341224bc1812203540614bbb803a08c25dbc36707be3de24c8c1e9132202625d9c057201d2eae02c8234974f0d8c1e48ba38746062403d4b9f808601940648b9b015e40742ec4b9b832e02625c6c56304692e0e26381be96ff01041de83a316f7062403c4b7783ae) (ReplayFast.packedGroup 6 0xf3c3e786f1019a00f41da8071005200645d180e1038a07ac30b85f3020a10fc1c68f2a974701c40368e3c92ef1f3c77b86f100da01c471c80e1019a00f41da802900323cec1ea90bf1e4e01dc1c685cf087e25da3cfc1c501c2033401e85cf0ba63f9c30c810503d610fc26e879e8f9f3bdc37880cd017a02cc038806f004a00640c7819703221f3c7698db11cd6027c0c282f5167609ec7598ee5069a082c1438f608f9f1bc40c78ef707b6065c03887cf1b6506a605e80b3004a00640d48ba3013d3d46059835105253bde03580711a623bdc3368d329def3bdc24583b5005200641c68e569e9f153c22d4ef780e201ac05f80bd09b234d272bc07100d6395c6938d31079a34da72bcd771a5e0edc6a04d77878235da41fc83f00ed2cce059835116660a4a723c313030d387632182b09a1f00a400c84510719337e2b6858a99a316247e382ac8e1f01c40358e071f021c3c1df8d408fff1ffc79483dd1e551ffe1e98e1c8f470ef41e483c71e651c3e038806b1f023512378c3b50e1e1e8c6688d0f07860ef41e386f10ffe3cb2378ccd11a1e0f1c1e1870f0de21e8c66f8f0c9c77083c2f54e29850e3d42703c3c707920f0c7a44d0f8e1e1bc43d18cd1076a01c470383d307b23c9c6878efe9c0f01c41da8f011e6e0f3c6878f289a2b0a1c81f4afd84b22bf2668c7a30de21c3c1da807100d6334468a8d331a620f2c6878d269a2b334403583b51a2a34f41db8d0f1a553456668806b076a0efc1dc8d291a1f1ffc66fc14709ed3346038806b1a2234541df8d1297470c440c24b7f866a3472451c029003215942b183908fff00a400c845707191e8e38786f10ffe228c5bf814f09160edc0358d0f076a1e8a2f1c0a10bc52dfe38787ff00d6337a451c7ff1c521c3a3ffc70f0ffe0f3c1bc8071029e228a3ffc6f10e1e0ed4038814f09162dfc3d1c02900320e3237ec83f06991bc63878cd10de21bf4114806b0f46053c68c83bb1a1d1e8e1da87fe8dfb08a41da8071029e1ffc5d146f199a21bc41e486fc8de31e8c05f80bd0fba13643784cd19c761c3c7038cd100e2053c5d14e3b8e1e381c714c07100d6053c6884e0780e201ac7148e071a6538a666880711c0e3ca470ec3cf1e6d33463d18229100e33443874e078f4608a4703880699a33344703c47b0fb933461da802900320e3422a807100d634cc667cccf07b20f6c79f4ccf9e6e0f7479d470f80e201ac3878cd11c0a0f6c704470f8e1e0f0c6674cd380520064574c48b0719084e25990968423084c10885be8e1f01ac3878cd28f4701ac26e842515d21e8c6694dfb8cde40e47ba903d0016047a3d1c4dd0f4535de1dd8d2899c313f428547a395d21094114806b19c21e8c69e4ce180d6109466fc14f1a2532f614590488dfb0f1c37e8f4c95d332f4574842500e2337c67083dd029e3cda670c2290f4601c40a78f3e99bf0f1c1e48cbd15d210940a78f48997b109465e8ccf87923842666cfc5056132f605f80bd00e213647034ae9884a37ec5748149084a3c3411487a295d301b40358161076a08a424d845515d12e8e5bf83d5077a3c125bfcef707923bf2574c071084a228e77f83bd1df51ffe22a849a8fcb041421f849a8f9f02cc57447b98f72395c0ca8d888f73065c0c88d768f67407408e47ad8ac616a23d1c48308ee1fb23cfc22909351e4605f802907e91e3e3628fc505551dce3b98ccf1972064c66647738ee632f40ca8ce08ee7065c0c88cba8edb01c40358d1107823462387c07100d6335c1e08cd08dcb00540038ba2857301c4036806b19be0f0466c4229857208a431fc6fd0ed908a63b9870f017e02f41148c65067618fc3c890cb0f3518fe24c870e873f07940ac42298ee61c3c23782b90b1e126424882ef0f361ecc3d687690f5e1d1c38b8297085608a43dc82ab0c82193c32c844309c618e40688747052e0aac31f88a30af61c5c372807100de01847da868908d211ac20a811b073e1eec29284f90b7d0e7e11f82bd064617847a782610b9a42aa114c7ad085615ec14b86e508de0184014801906f20e4422190b30cfa1a1c848878f1f6a1a2432186a5047e11a423582ab055a138c15e8415073e046c08c80450452034419190028f3b0c4c861477385e21c3c15c85930afa1bf43b6878f0ee6433a3c8c4990ed11dce03787731d991e3e24c87ba8eff10ac7de47738a2a3c523b7c57f05da164a3b6c07100d61dac7a083db1a691dae1e183c11a8d1c3e37e870f057201c4037806b1a863b6c79e83c30ed601c4035876c8e1f01c4035870f0e421c7423b876d87de1c5a387cfbb00e201ac1f7870e8e470a5c3c7470f8e1e0ae4038806b00520064391876d077e0f641e5838f1a4d1c8e038806b0cda1da411f87bb0afa42ca387c72300e201ac1f7870e8eaf0d6c5bf472380e201ac1f782b90e4602fc05e807100de1ecc3d684df0ede3b1476a87571cf91dbe05f80bd00de01b43d784631c4e38a470e875789a6051c618472380e201bc03583bf07b233fa387c70f0f6611cc3ee470f88e211f43d742b98dfa0ae2324c31d05d10ae639182f10c921d5c0378edb00da391c15c86f10e4602f4177876b0e1e0aec19d8f228ed709747a647578c920ae43ab876a8edb1da42fe90b48ed701b40388e3b00de38a43788e4b0a2a09742fe87248eaf1c8c178806f00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x158c5ed8bdf127612b456c50e5955e3ad455e8877146214dc4b7419b82ca15a40cd4445a1ca1112873c41d07e9439613b902f0a15405623f8e218ad2388229bc0ff08fe14dc80a50e381fe14dc666419b83ce162c36286cd0c1a19640cd840d09c943861b48f7307e9437e25f8bdea02b11fc0f38b96888b0a342224e079c0e111a222c44514f5304e237847921be29d2222c96f1d6a0c442ce8c130daa12fc2228a9508e22aba222ca31152a2abc43b842b03ce111480a50df897e13ba609c96f1d6a304a86ec46f09dd304e55e8a95182621da86dc59d053e32da86cc36f08320fd286bc47f20c51116848844501fe21da86ac3e700a20fba75ac4c302f63ad256ec18715b9434e0e781d3061143462b18bdea19f0a5c3c74ccd999a162a866c56517bf16745ef50cb81820cea861c0a30f811e6e051879aa17f079c5edc32517b542d60188274a0d703048354c0f8d32303a5cbcb970b1542ae23c8a62a13307bc0614fa79f4e2f1a845c3fb210b0ddc1b48f92844b089410b850aa0d709d401a83fa8c3f187c36e506588ea1204524506388ea2a3a363c2970d8e40d27d7cfaf0b5940fe1bc8f92a06f075c07781869fcf0c9449d4e218b161b147e290911c413f1e11383790a1939de73b84449f7712641f34a3788f2120c51b4ccd999a1b127c0c1e710f93d4607f8f508f9f110c23483b709c119b63e7866c9ec310b47b08bc69ecf39dc2234f619f4a110a7a8c1e71def40d4330c661068d27c61a389f10b11304e2158c129dcb15042d44ed988fe1122561cac302c11b5e36b858a8a2f0e7428b4ed381fe31d2609c0ff18253ad625b85470b362f7a609c56d1825190e343864320692f6e5ed8f589d6708bc2864e9f839e030a745c47115393a1e17582de84430c84110474781461d1a741c15d07ca056273ec0ff089239de81382b0833303fc0cc8fa9089106660f38198989303fc0f384e518920662735c21d04e9396e0748114949711f423f84711495395e0e7820697e332c426f8bf09c431114703c53d055936361798c60907f033441f4c938aea324a5b7c0c916dd2c7e0e58b1e8e1f033c38745b7819e16da6c4c52920c535de06681ea85b70a2c16d4b4388422d0a5f1c0dd17c51e4604887908fff0f246bb47a38f461ffa6bdc0e51ecd2e6e0218b9a894f10bc253464d8512193233fc03b0cfd34e6262903699a7130466942b983b60ae261bc3251f6d2ef60f0833a815f01940574baf8116023c5de808d186e2eba687c59b0b3a062c0198ff901820fec0ec80269a0302f4035859b017e136c60e44b183b612c267cc04b21090bfe045808d05fd33be20f8bb699b7043c22f4cd382f61bc2667c5730b55331e018801d04692f8e1aa82069747085412946e58dca091a599c55b0a492ba6027906a95872b0c0b142458dca091226bc42303c2135a4c8c20f211525de02c81148e431c846c68e5a92ab131422d48a381ba13d242dc3c304c51f3e3e78f808fcb3dfc13b8f868cdb1f3c6a0866d1a891f764aa8a3b01fe216a3e7ce07199d1f3607f8c6e865700ec19544b181ee12c23c8c06b01a63dba387c3d909be109a35fc0d30d7d1c2e25f86f1886612da35bc1db189d18fe2af836d0a0a00da1cdc33d06760c3c7bf4399843a09ba195c0c70d6d0ae620d84b309ad09062638f6482d705ac3e684790f8905ae23f84750fb9028e036806b014605ac1208cdb01460ae2120c06d07860f2472241a9885a110a082c5ab1ebe162a051c70f07320ed4014801915d21bc40b5832b0e1e028c1cc87910c7e055407083b500de01ac0308029003206a404480431a723404677841706c607140cb80c9071a10fc2458491020a0e6c2f7901d0b6a090405741a98e1601ac66383b500d634fc6698d0f114602fc05e84d30452126c22584bb035216a23cfc2310a191c2e05e9065004d0e6e07085e10bde1f921ccc0a31cad02ce0648990814705ac1e483c30de21c3c195815500de1c2c4bb83991db2028c1e483c3077a00f407083b51e6233e40598eb481470ed41de83c30f9e028c1408f5087330f0c1e48dbd07920f0c0378ed9032e0224066803d076a01843cf8077073217e42ed809887330714066803d01c202bc347823d04760e641cd90028f3f065c3cf497787860f2474f40b3841602ca385c70f076a343c3854719a122110a385c16b077a0f0c1e48f308dd31c6437480ff0e151f3e4518c808edb10f42af470f8e1e05aa390c197032235ea30fd099213917d62f485a88be70fdc2d4432b865601ac3b68d12816702cc2fa861f04550cae0b583c907863c3a0b5cef700e205ac78283db1dfd05ae0b5832b1ded02ce05980290032403c1c6818f0f9d0cae0388cce82d705540b5426384c60f3c1ea8f3a84c73c9c1ed8f2a82d73bdc378807100de17cc7438e7d02d6098c1408e7704b202cc00c900f00e22f8c03585c31666131c39084251d25098e0598019209905ae038803d1b12031c0b582630bba0262131c0711b12031c0378e7d007a25da0b5c0711b12031c0368e2101c201bc73e803d017a02cc012818f0f72061417a8ba31d16073414582bb16ba41242ff825902d639dc195833f052609dc1314ba3804a02f40c282f500e24014131ce8300de01c473e820f050e031c131863312ef415c03b825d1d2d1f3e21f81048be725dc2128ef707b6) (ReplayFast.packedGroup 6 0x430615090c0a29301bc8a4517585a60b1c2af517383be05828b8c12902b5430615180369f5b0a0486048a7864a0ca4453471781461c5a519cfad004d27ee2d585b10ae227ec1908a3293c315a4082499b93c20ca44cd516f9dde137c742516d884a13923ddc5290f7545361c684ff0a150bf619085af210e0bf2860c05721812a0e22181a908562a0a860c3190ac6142c2a984ff21813c360b9810703de06d2784c42f1f79285e50b8446945b45345164da79b4e3c242008f0ca2d707bc0f151698aba0b824bec32112f9459e23f897a93a7274c194898ca2cb0c94190898893ef27b44f989f70da227a28b1c9c3136626a436889c8a2c3131c36a515f81d603b42af515d8992116c0aa81be83f307e4042509983f242628adc1d3067145660dd81490379455e7858da908023c3a8aacfcd0369454e6a2867f1b81454626184b48ecf0a6414b89808ec301b477a8ecf1c620aec3b083210ecd3e4611f8f90a29f3d742d8514d944e28543688a0a9e070e74781514b91e208fc55a514980da02f419c82dea28f133c5b95145898e16a230fc61f1849450e24d815aa28305d4061513f803200a4035807107260fa289ec47b12cd41968328a3f08f6299a89dc9ff08f6283289cc17b097544de2a78bd2a26b15a436d85ac942f10b42158a16987730ec3435133892a0fc2898c573212616aa897d0c50b5944b62be8e8a9f9315cc2178fc90b5544ae3278f8ca1bb10b486e5093a12611aa36bc5690dad246e23c847f123541e623c907897ef15bc5fb5129a04e111a893c573085e3f242d749bd864a26f22c8c4c90b2131c663885ae8b2316442a791229ba30bc46e841a7834e24c2892c57d1f7d2f5e2648bd70896448e087849108b5146611f85188d7b01c435e511986e60b02889cf9321ff017411850798ada41e27e5c49912b13ec636d8cce9497106c82844e188fa13820d3c1a7120113867d88f8e834f43fc18984e12232069c0bd8fcb223e292a7e5c5511f951b461bd842508fa444a0d3d0ff09c244644979123062616740d386d0a2470c4c89181650da1448e490892b123212841bd847d0d361a040d451218d2e12820d3c76f194a1b540d381a309320bc40ae511f8932334a88cc4e10626167488c8f8789861b52525ca4b1e4e3e1c00f8035071a143288ed0731f25446e2858f931fa301747e8838ca233138487f8fc11256248448b890b085a0a5c2ba8c370db63f1435d901517b5445e19d8306a0c700c401a843c8da3292c831850b00ba1b4288ac2150a4943f605b84d889c3138426190fc9f8f106c1fa4cab86f63e3a270c901126a24ac88a892f08fe3f1c23f842d06260a7c655816509421a6c34c86810d4a110c20484e0a22b43fc49051139f6206a2887c56f221d44461bc907a9f8f15a4485842d052e162c3628fc521221aec15581a909f23f1a887cbff03513e5e7cb858aa21b007c01a838c9957292c7c3850a94d3158c27e8caa894310b425048db91b6149c29488c491b728f429688da9497156c2808f269487024c0119106946f290c5258a3714d1442e882830494874434521910aa21b298453b847b1471442e52a8473152129a653484771481442620d84d8a20f0c1c184809522093c7e049809506113a3678f84df1d19441615282a7006d440e1458afca2030da41fa4bd789922f5a607cc0f1ea943fe26490fd8626158c2ce85a8a1f71324087848f08c1112e2a7844b1f4143e686385aca0c73e4c831850ea1ef149487ac4211ef143ce10d823097af12445eb4c4989fa14325c3c36907f1027e029809e8337066c5c34bd7821e11820cdc19909822f5c0cc819b189243362488cd385e23da2624c1990aca13045ef8c491261066e0cc84c10aca14e40cc90cd157a130421984b719a62abc0cd84791529066e43b8aaf033628c2878c47909062922877c32520fd43b60428160a1d71604282855e9e4f09bc7bf49f183ce27c21e2c3d707a20f1479350e9898210cc22c8c3106d2016c1c74c4997be3122866d0cd1891439623d8a8aa19b1304866463f8b0218fa86fc5610b3a0a7c2bf855e9f873f0c2c44723864a1c8a86ec42f14d1433e2168a8988562a225fbc2970d762fda0ccc199170d2b760c38add061140ae81584488ce318d433850ab8afa3f2a3e7d0ab14e1195632c86550c9e15cc21587cea0c7156c7c3501589f2089c28546438c8631d2521c4750902290a77bd0cf1eb13ad62b08538989312b46244e8b89263e825edc297055506660cc8bdb033224c2624cad907e9304e23a847f15152f6e87384ad806a00842564ad9816e0a4a3cfc41d018512b61bb83690f3d111607f8e2083330c442ce8eb5088a066436a84ad06123dfc2ad82a5053e2b64146833a95b302d406083f500420da48078285139f3e4c11a419983323ad41468a8110c6284c2b48ad90b161b3c53d89cf0ac6437c53a4ad99826299a4e7c65b03ce0d1a0ccceb50332273c43a90df0ac621da4e7cad9097e437c2b1896f01fe273c55e4ad9956e25b407f90631c41273e86e8e2083333ad4222828d09ba43940cc887d10aa11fc2b4858b0d9e196c4e78c35108d273e43e847f0ad2162c3618f5d06220a7c182831d20fe21aa0ccc28d0332252451a853781fe40520ccc1e70a6e25d407f8ef7139e0a7c745830b02ca06642048c488a6f079c23f85370622)) (q (ReplayFast.packedGroup 6 0x1ea8a1cbfb0d8a45068488f8ca27316040eb855b05d1448e1bc83eaa1a30e0c83d480782d61f5c2388806a163148c128506d898644e2800c4c922451e460f08790973703245cd4c41898231027f9c59d230136162bf82ef1b09170603285c08dfb033437e4dfb80ca37ea5bdc1c523091a3e1e7804100f116de2db83c31eea1a3c009800516f53cf60278fb88cc319848474d33a12232aa66dc0ff211d2e0e02d838c968f122c4aa4a5d83ce138a521c093012e12ea3d1c7a31a5634cc6a24a2d9e9a3cf41e48d4293ef0b342af48cf8a9e154407c48958626024c04a80b915da290a3ddc0d320991da627f83811f251d1e8a6850e8cf7400401345f58ab6153417145f3a012173a059c1c701650cae290855e83f310b422341d78b0214920dec89503ae19ec18c832b0bea41ec1c48ce1045a40c43dd85f3070213f42648563021e06fc0fc83f7037a45242c08f57168d06f62fa907b0656132433d8319112a043c0df81f9037a075c1c48ce1045a40c43dd8227194a057c23788cf0e8e430c0518ef70ed1233e19584c90cf60c6444a810f037e40c42fa853321311eee179810f0b0241b48ae4717886610dc7e645f5912a075c33d831906561c5c3dd85f3234608b411784c9206217d48a48cda8f77132408781bf02aa11822fac1d70bea19ec44a83190be61c5c8d1822d065640c411784c919b51d861fc80268e2f17cc19584c90cf60c640eb88950e2e1d8401280bd2292463c0878fcd086645723b0c1d70cf60c641959031112a13241c0879b071217cc7ab8037021606f4077915d0c5a094416f471783ae19ec18c832b20621e6c2f982f3066e094c46790c301461c5c3dd8760919f19ec44a831909920e043cd8389006e042c0df81f907ee13242b18f650cf51e6e280822d0a1517d686180a30e2e1eec3cd45f3865613248d64225844a09d2195c5f509fa30fc83d867b19c208bc1c68367005200bc60c8f8b0632075c44a8563065643445c185f70be627dc51b8ff2865717d427e907b0cf63384117838d06ce00a40178c191f16075c44a818f0ac6167c26184c7119e17dc4fb832b1fb218fc16c85332132126c0b0432b8a4a16048bf832a93ef0bcc2c0863f058a1492467c029005e436c18c828f1fb214942a8853322821f9232ec515119d17d633d8319112a158c8a1865d13ee43445c185f70cf60c642fa49f78ac62f7c8d1465da162075c26184c722a2089c516918913ee0c841a0865f0cba3f147ae907d14ba25828c4c67b22a208b411791432162430c18c8f930ab613fc8ca91a8a2a3143c8a1d0b10cf60c642b19143202617dc861822d1f1608bc8c585e3228a0e341b3849b15690cae17983370655450e33d8319112a158c8a18bdf23410cae8a8832aa287131c2cf90b10ac6142c2ad854d09fe2c34028849b075e2ad63368a5e9553074c0da4a5d8b5e15c45548a5d0da22ad22fac563093628dc2fa50b18cf60c6444a8563231246bc8d88b8383fa45145c181bb2162166c0839143018246ce8288026a363225433d8319231246bc8d08563093628dc2fb85f4a35f46248d6d0d10cf5468614291a10a150cae1958ef4a357140428551a9a20a00dc0bb87e4a34f00dc0bb9106a34b0f2433f432b9b3e3b04686825d0655468e142850d2343140413a5197820e09a275cceb91a8a096476e5189898e45fa89bc443035210ac54350b384ea0a12836d0b31ead19ee33d907b23120e04670805d09fa465c8368231042a11bc89b90f69f5f0c847d7907ca33f14a4503513b8a52291a500d13b08ea1204500519d891613c28cdc299232146662ce83132289465e4f08934a32b024c04a8f7e80bf043402f519381f6464a8c5c097231545660f083069fe7168401385e91fe645628c9c1e50369464619082faa31f06ec0a381bca31b02c4149518983ae3f4429c50b18b5242c40dd515589b212e2256c4ad07e9246e48d892e9fa341ec7e88ce083f301440fc4f6380ba3e4a3cdc79b2186028c7b183250ed141b60eb84c920da14e47e8907aa0db338433dc1d70a73426c14941d7912a075c2638201051a14e20ebc89503ae0a3426481fb0a73158c18b85a90aa614e4680867b0a19075e18b88950ac641b40eb85390b520a340fd867b862e06ec0df91810cf5444e2ad82192225075e0fd828d03ad450e0ec8fcc83af41b40eb810d046200d4280838d1f25075e261918920da22540da8bbb1f9a02d40b881d722852eee0188bbaa0db0c5c44a856322aa14e42d485530a1a07ec680cd01037606fc049918101d241b402d802723170da401b515583f622548c48ce10986142c28784ff1f160e3429a80c100b645528c4c28d034d461e46b823f14e54616070811ea3070a341185181806a00c42cd8fcd1fe603048b1d077004d336e7ab8cda9ee73dcc1795151945a0c948b1463d8c7a0aaa86ec2e11ee7050c1744c1f85d20bca44acc1f00aa225406b904c86870c841a14895912a0a042874d33877634ca60fc8950a1d05e6261843b02f2307c7e384ba983f130c8a884b707ea05e47b94a89a1ba2a2453746ad97b61ab460f4fad8aa242cc88248959f5a22528bfca3713c145962c08b47a182157a4cdd1651335229e1908978912b035c5a34893914e224c44a517d85ca03cc2af517ba1820b828bccf410ed63d2a688c3c107b634428bbc48b09ed) (ReplayFast.packedGroup 6 0x188c2c988129977064c0f5420f841e204c892901f197633a466e4cbb998a02ec05c8b7f1b8e33c465d84d9012a025c6848091198600bc00d912d072210146824cbb96fe371c04b8091005e006c04982f71976339c67f912d072210146714cf196fe02ec05c84d91b8e025c017801b012a024c89684bf072212ec2ae87ff061a1e0a674d045198a07342888069012e02440438095012634ec6648ce91a16105c17b82891a0e19ac81c9009207a3e54064819519e2051c66a4d07812e34ec1b18417005e006c1d183b507760e3c6964cc59a46025c68f8091198a15f4017801b19fe44b45a98391080a346a67fc0bb0172136267bc09501260c441844ce5861e0c22107d131041e206a5bfc0bb0172136a311c0b9012a024c164839a841f15f42c982ef0a2235c4016824f19fe006c67b80951a0e096c10786231a29083e04a8d07041e024c67280b91c52193417a8b7ea26302ec29a4cf7846a33da887c0bb0bfa14d2879c31121e609b488550f3806e060c8834eb387123aca874c285218f035c80750c5864244bc1a150c387863022849c13d05c5307e2a085490ac23ff41aa9071183d41a60708120848f082c12c8246a09f15bc8278bdaa0b30bcc63346af8b4613da2e4c5c90d5d30a62b1856514e106260c4816a97e311bc5f88beb09be32a2347c0cf0d1d1ad62b185650d692a5e84c80c303b6361a531c42107dd1f8e2d187c48e9f1d3c2b18561152e1f8623785a30ac611fc54587e30fc21f1661484f68e9f158c2b28a6289a7168c2a380bb1486134a37bc5650f8a1bdc07f874e9923118c64850438b020ba228cc5790a313ffe84283f49f3b0c7c1a04f878aca0c64595437586ea12bc1fd4e95a2be00da746c2d5049d3a1e2118fec9cff076c8ac463fa18218fa15ec23f05793366031806500d2336272ac10901f138962b2859b098216a270cc573212616ba6f6c4bf098e061a3ddc04b0f7537ae8b18369004d377e23f910e9bb3016c22c4dd59f1a10ac7ce4dcd8992117a6c3c5a50b4606e26b7c197032235ba6baceeb0a2a3b02124c28b04912f162a7916893bb145400a499793ba0ca44cb4b7b88c62dea2e5c0c700f50be617c831f0b952d76862906896a712247d049cf939e06540c88d86939f35d40cb8e54900f273c6ad4787900e35423a1c7430f0d2aee6b08dd9032637aa53ccdd3032637924e7cde703263752403cdcd0326377a400c04f21e51fee82180c28fdb00fc03c47d784aa0944168821e8f83039408f47af81ca05ba3d5c3170375084e20d82128f33106c84b41e9838a07a23c5c1c71c311de687484ba8ebb118c242475586c6105c1d14729807601e217dc4c522ed0a6e14d82fa8e0b013c4e746f181a21e2a376ce8d1e451b9e10e824e8bd72ab453c847f1575106620c836f058100565e283a3001e00542f545f38be612ec25b850d0d5b0da47e346a7899a13ba351c6c319bd19a612682308be7156425b84bb06ee3f1a2e8c6690b5d11ae2cd8f8688a71a1c1a3c65b068d110602e918a886311d48a1436580da441c0778036847b15d43564049839e061200bc35d0092005a11dc1d31ffd08a603185d0842300f40718191019a05bc2f9807882d7105c1b183a0823300f4220410189821bc207ed08f204e31d205fc25916a501863768061017b11bc4f040618fda1bb405f80bd09b205ac400806f00da018407d814f04521d7407e877905be0b9418e855d053e41fc637879906721b6c3eb8e872106043c22984b720b21c140b387fa81fb053c07d846f08d631bc11d82bb2291018637680bf017a13640b58801086208a40aa846f00e201bc036806b00c21b9c3ae90c3091e1f5c07e81010f5643243d587790232046e863907e82331eac037831d06423dcc14f8798820308ec37380a300e201bc0358061067e0bac3bc87290236040415d8d030f8237d2080c119052e10ac3e68c6f0202084211dc42b2261084608d81e91a6a340c08d8573057608f411d907f0d561b6c06884150d760d9480140fd99e237b473f8e951c4a00f407e821088631bb423780bf017a1364400806d00d605640f282290eba10c4235d1810fad10c62b986e700de01b4030842b09c61a9435386a32122199c7ae8f8d18ea11ac234907f008e201c218831d0f56084416f87548ddb1bb44f086ed1002028c038806b08f20fbc3d746ed8452463c861421188ca15cc27186a50d4642447ae82111f1a41fc1ad86ed16b9463e038806b07dd46268628342a303123c8614755817a01bc3bc833b0ea91fb611487ec9e033c4c78085151d9510c6070843108d50fa6189830682d705ac1f485670b164604361416b87d2200423c816aa3033d748c04bd389922f4a8c2c31d0dad3a1e05e806d00d600941758e87065a06140fd810f02b13a1e037806d1d0d45365ef81a6a24703fc81a416b81461ebc038806b08de05ac1f680a30f5e0e0c3f0505985320bea15ec29b0579201e036806b01f603fc0ac81fb0e091f0607f810103d303340f4905900f10fa68a682290fda1f5c2158801100e448c215807100d6460436d86df2122195422187c106f20fa2891c49b00e201ac8c086db2122448c22151818ace16aa8bfc3bd1e614536114914ca2bb40d48a8c6391eba3eda8a6c0a30f8201c4035848f07dd45260378ecca0230a642df4b53807e40445a94f719ee2))) (q (q (ReplayFast.packedGroup 6 0x201426e84f709de3fb420f841b082202fc09d8817168a2d7c01f880e902f00f43a7880f1916118c5c8480f819e2bd205fc46f00e6158c66380df0062057c09480ef049e2ec462e8c0118ae3164610808b019e0f641b180be900b1d3c3fdc5630ac21fec614847515611fee2b185610aca11c423c8a7c8fd7137c54547cb851e00743e58085051a158c6638025005615142a085610aca1fac29980c3024e201440785250ff60f8c1798c0118c2308412d88d911ea11d4471480f824e009401580310a821524291824f101e1f8c40b82e3029605443cb87f919621f865f887e108c62e6240bc031049e00940158acd0592318a3f0c5610aca29843f08a90901f049c2a085490a8e055c0a682e303b203e2402c1c10a220ed406f8cad0f522e74159811d0c0219cc3fd8523192a10541d383a308c60d6c65983e5190d1fee2a085490a8e410c17281d9029603e23fccb8b191e32443a747f58ac20bcc62b851518411fae01987eb0fe7108416047eb851e1f2c3f58157029a1e5c63147eb851e00743e580850ac6159431883e68f971f2c57947d188ea29123e5c28f0fa21f2a3eac56105e62b7a3e8c107006600742b185650726403c573840b15811f2e2b1828f003a00cc012802b0aca2bec1c98ae707fa102c5778ac108362a5c80747bf824e03e23cbc025005615242a38f6f03be076c07c47758802065c5f34765a02e404c1424017802e1d941da85630aca0e2c6404017851a1dd4039806307a60ef41ea8cb3192a1ea415987bf0286053c0aa879716d22fd407080af173e3dd459a827b0502313460d90d9011a083400b8ca28f7f1dd41ea8c668eeb1d943ba8af28f53158482c47a5806a00845b34797958e0f545ce47758eca0ed4147808500a232043b28cad07a2329c0ab8c5c8ecb1d941e683cb079e32cc57f815718cd1ad602b86b48ecb0ed42b185650716321c1ed83d715ce320c0ab8c548ea7158c2b2838a8e7f2c8463e90d9080231fa39bcf6b1bf6004c1d047278e4e3ac476782591a311c9e393825d04b633d2393cea504be33f238fc30b03b20c1238dc1f509e91c360ed84ab1ff11c2688982328bdb17b473a825d19d517b612f825b19d9177619083251301176619288a682db03942ee85d90bbe40a40c686190c0a17b40b6470387860edc69746ff81b61bae02880848be30f3479b44a9892e13420d7c4a90f3100b669f83c91e71008e3938d71004600b43cb80b9100e0cec67b4023804614b46b885f1101e06bc04880930f521efc40b8ce120f61d6c113837907060a64110907d0faa0c840b38641085a18f4381864f2326111a016c01b005a08c438445f1804614a4393439b898e07f458c41af8be206bc375839b003600ac08a84c30126024437f81ba8737006c01585f10dd604540d780fb00461d4c1cd822705621904327870d1cc641ec3fa85290e3d1c363e580fb005e0de476c87f3098e2c645c1439b803600ac2f886eb022a1c3439b41af8be203ec011871b03fa06bc087839b0ea6408c71087ca8e3717c4015801b022a1bae6e387f88be31bac3fc871b0e8202e4058828d040e0c642f8471b8b3602ec04b8093097e12ec2a387410b5214d413f8ce1101d17c604880930be11bfe18c87408dd71fe4407875b0e7e008c0488093036a371c37586ff01fe388423a87ea8dff008c38d85290fa11bae01186eb0a521bfa39fc091012606d467082270046371c38187d50a6e438c402846f0e7b12fc27b47218e422aea243c48709ed1c4e1c18c451a711c46262848718551c2601187090a521cf4670873e8e1b024404a8ad48c772d7461b45cb805e00ac21e40238046206a1cdc0bb0172025c04991548047008c05d802f07360b02298c2890b810e6e05d802f00463de42be8fb2866b0244015801b012604540a381ba84c700ec29885cb0c76175a107c3c904c5008e107802310350bd66f08dca855b35fc72681951bb9008e7e08d7101721d941cd87150e221c3437580230e260ab419d832501220254049830d1ae615440aa8fa0804735c405c82f5066a407c1cd87150e221d9438686eb004602ec05887fb055a359c0f281551f42159c862470d8eea0ab607d87110e2a1c3414b82ad0c723d7461b47758e221c54048802f0036024c0da81e5112a15d48628712873702e40588d7106760e6c67b8292873735c405c80230176025c016809307362dfc66187751eb617f425d84e709b11dd63ba90c90f49330e2889130873735c401180b9017602c43fd825d01720cec04a80931d7e3b441cd8e5e8ecb008c05c80bb01621fec6b8809501260cec2c985510eca0c3426d8cc304ba3b32661c0b90176136c19d87150e221c4c18f8ef297572eac0da4813853e4652107c20f1f82206a403c09501260a7c18547b9832a3602107c20f226202ec05c802301621fec857857d10351df63dc8806841f083c3be881296671544599477d8162006c0428499221d1d9604b80930a9e40ec311c4bf0975083e107913087370bdc3be83250ec9083e05c80950126083c31185510b020e6a311c20f0172025404986230ab60e6c7df881a8c47083c01685251d1a1494107862319862dfc68b4cc3841e0c7404b80931b8e330c66284bd208e153c2ac855d0a4a188c2c987ef10161f6438387cd0ebd33161078cff1987025c04984bf0976153c2ac855d0a4a) (ReplayFast.packedGroup 6 0x1584179819905662c0c01d815502862c3c0578b068077168c596874f0ff613dc0fe856105e60acc09d803b160e181458541998ac20bcc15985a3029e04d40a38b2d160e13dc1c88b0e8243006400b80bf0cfe102c2008199051a0a3c00b867f031e00640678029007e01e420585cd203a16941138285017e168c2b0856505e60acc0dd8121022a053c09a814700b613dc5f08c8317120e463fd81c50245048600b867f031e0064200840b017e168c2b2854716aa04845ad41bb831e168c2b28547032e06540dd877502422f820ddc0950ac615940aa803b17722f0c1c5874f0ff644fc3f1403b812a40140e78e570076061a0ccc18f0b4615942a38c5518b204861b481208033005c2d28029044e0a1405f8565051e0a340cc801903760454010805b1652168c2b28547024212da0ddc03f0b4616942b0818f037619fc58780cd00f217342e9901d0c320e4458e81c703d62c6c26e82f3029e04d41598b2d160e1fec091439183b20c0c19c40198292051c09886210032063c33f8b288033159408a801900b60e42310c5410a920b8c3738b811636314461080c70576440a1c8c5a303a62cdc1038b2909de106c25b419996be005c2d28029044e0a1405f828f051a0254594867f031e065c0ca8beb177e40140e781871cae317401dc5a30a8215242b082f302aa04ec17486a720e100a6014839100760f3c310403b872200a401d82770f4a06642b185650e1e18c45904199872200a401d82770f4a02fc2d185650a8e1f2c200840b033231fa1c8c029007609dc3d285630aca1c3c00b8029165200a401d82770f4a02fc1c884b79932101464043918b4615942a381998242063c33f412187ea3f1c1fc80c10332061425b403b982200a4589803b002e031c14680790bae18dc33f818f0242158c2b2828f0802102c6068c0706d20e441c98c0900b610545a28427032a137472b8ba4872301c401485a5050a02543a98120805300a4140812100e202443a940298e7e0a040908073017e159460483c300520fac1c886b5168a1f7602981148d6b158c2b287dc87230a0460481210d6a1cfc20a827b17fa018c2a4818f034206b45d2830b168a038c58f839080530a0404885630aca015c1c980290ea73a1c60b473f8502304235ac281019e30421c8c23b180504861468121019a031c5e6862f161d04861c88121076a18841408c0718221ad48614621876a1d4c64083c30e7d04861c885630aca0a340908c11190218bc13b805d0f4a0e4a090c391017e1594090862111ea2f84590867f031e065c4bb8b5491eb09dc3d287cb8ac61594387c05d07251ac620881db01cd18862b28bcd180e2c4c33f818f032e2d1426bc05b022904861c885630aca0a04603805702420da41c9412187220a04603805704f62ff45e68063017e168c2b185650a8e3034209812100f2001401e8b45022a06940c78ba509762c7c1c58c031632135c60b4121882617342eb90070c6e1c3c60b8c1519de048460490331836144428a825117f10e461468041072218841408c11079e1ac41fe8c0c8d630a0460880bf182e106c828849d09662e940e1856500f208442e685d3168a063430c8053022a063c378816f182a039409b8b748c430a341c8862116522c4c13b87a50c632cc47e383fd164d188605f8621079e0ef464590d9080a3262310c62108163042310c5650cfe063c0cb897708162d7a1c8cbcd17d618bc2058b0e85b72ce45cd8b068243158c2b2801f0c41039e2b185a5051e40b459b8091203502fe2b18561051e0a3400e8cc70f9602fc07380e905b60bcc0a38107056604845ba8ba5179a18140668f750ba6005c394900f162504862b185650c621f2c01f828d0ac20b6c17982b3017e041c0a380e901ce007414786b102420e4412f8c868d630334063900f161d0486146856105b60bcc15980bf029e051c07387cb01be168c2b185650d620f4c3f685cd203a13dc3fd8121173a097c46c88f508fe23aa358c28d0ac20b6c17982b3017e053c07480e70f962f0c00b8b950d621fb2360cb9d0c0a2f221c8cbb90d662e2216dc0bf0f96007414782db019a031c5ec86c116350b6e05f80e70f960a341478563198e300401f82db004a00ac8168ae7082201cc019801d0ac215940b08c5d152e0e4462a8a8b079e2ac2573c411020e05241038c610f2f13744078c5c85b702fc07380e91762158c6638c010f9600c416d81e118c50b6e5c085410a920b8c628824f1842096410582da817f1f2c0398563198e037c2a485610a8e0a3405f81c1024e03e40e7815905e60acc3cb8b4516ea2f3401e811d15ab033455dcf750ba6291600b80788f2f02fc2a48547024e03e414685610f9601cc0e7815905e60acc0ed80df007e005c3cb85cd0fda01f4066825f17e91e5e0e0901d023a2e6205fc563198e0094015902d006600742b280bf1822305c20d8393181a0ff460340bf8f9602fc012802b205a291420885610aca00fc3cb8a97002e01e4558c5d70c6e2d2c24d4a978f9601cc019801d0ac61594210839307d51e5e147879719512a2e00b87ec948b033c0668beb02aa317205fc0bf0f9601cc2b18cc701be0a3460a803f114e0acc094815f172a260408e8f750ba6005c03e825f1965260615980a9014a073457e8c73059230ba453c5611b1902fe3e5846f0ac6331c012802b0b46)) (q (ReplayFast.packedGroup 6 0x7b201dc1e50b4613dc01d81e50032168c2b1812115ee13dc57987fb0fd504860a5812103422d8a090c14b0ac20a3400b82f305920b3c03781e5026a2e540908c73038a0384057827b050217e46238c15208208343268bc3194e03441ae86b1196101f62b1826a802f00642a085490ac20a3400b8ad718420bcc0a5813f05d22d245bc8b9f162a1e4461940178032005c03e81d103db050c56f41d18032079409a8af680fb079400b81410d5e04fc01dc80518c1005e00b81d1007601f40ab8b81173e05340ab8b4e80fb055c58d403b83a200ec00b80bf051a07b4114807d04562c8c5c58b9f16ad08ae06881ad0cf219dc81485db05b6048e0e28463024508a62b2814b009a04540c78b1b1702315c62e81c509be00045b741ed8a821524453812102960b920e8c03b002e00642a08549051a1f545638aeb15820b940e280c9173e2b140a78af708c6048c300863715e606b620a84df077e109a01dc0170032168c2a085490b4a15842b2828f051a01c401d82f305d206b45638ac1173e2b1419a81bb959a2bea0d6c0170076052c0ab81210343079409ac5a303dd04865968b95173e2d8a03ecb2916be2e7c5c8403b803215042a4828f051a0b943ea8b1b17022e7c5a7804d010a0f8462e80298816315200bc1e50032168c2a08549051a0a0400b802905ca1f543d48c0119f20f8c12d8b1918c2227426f8c5c805315242a08561051a0bcc174828f00320a04014807104f6108407381d900762b1c56d8aff1596096c313403b8296361c35f402980e202445668c16802f005c2a4828104f6079400c85a30a821584146803b05e60ba4014807d04b62b4c6048cf902ae1e4458c87e1182901f60f2807d158e2b6c5798aeb038a0a1c068841513b901f62d18cf902ae1e4458c87f9100a14543428c4680532bfc6268b9d195a32540a5808d050e0714068841500522da201dc5410a8a14942a482e50f521fd4600825b114100a607085c0803301f406681ad051a1584179803b05960b241598019005200fc05f80170fda17342e7901d0c3a048412c820b045504862b28b79015e18145a48ba9034a1f7203ec1ad051a1584179803b05920684159801904f600a401f8bd517a20964304900b0b9a048201dc1a1051a15840d682f3056600a401f803b0286053c09a8bdd16822dc40e680e1023a3dd42e9801717ea097c03e4135826a06b42b0828d0076050c0dd8b850512071c0668029041a02342a4854105e60ba4037803f002e2e743f6825f0b9a08a482e84110c9a039c5b681db173106ee0148135011a15242a0828d0ac206b4179803b02860ba4037814f03a22d440dd8289167a2da412f86950822039c0ed8b6483a30334014828d0ac206b417982b3007e2aec0574135851a15840d682f30076050c0a781a10566006413d8029007e2df45a68bd515aa02ba01dc1a1051a15840d682f30566006413d8029007e01cc05f856503da04d40ad87dd034a074401d825f1899074600c80730ac20a340d681a1005209ec17981ed026a056c2b280bf0fba0694159820d03a203341c841d197ba2dc40e88ba0872300640398561051a06b40d0802904f60bcc0f6813502b6159405f87dd034a0acc01f8391170a2ed4359825f18f10e46014820d003201cc2b0828d035a06840ad8565017e1f740d282f305660e445ca8bc303a3074430243918052083400c80730342056c2b280bf0fba069401f839116da1934319905714890e460e3801900e6158414681ad0342056c2b280bf0fba06940c782f3056600a401f83911aee20fc30b825f20521b021c8c1c700520a342b081ad05e60acc01f84dd0ff62aec0914135856604d41678b41169a2d445a480cd05122bf20f6c1a1051a15840d682f30566006413d802900e6168c07d815b059e07b40f7c4f7100907b65f78c47185e03341438afc83430a342b081ad05e60acc00c827b012200a405f85a30a821524147814702aa04ec0d084dd03ea07f40f681ef061608ec1749071082213bc20f8817172a26046398ca701c2033c623835d811a14c20f7c5a30a9216942b28049030e0c1435382c9183e01c437486f704b22de46138463185d07b62d185490b4a2d8c5a68b3903762cf40248187060a1a9c1648c1f169201c412c8b5708c61c720ddc20d056618142fc85ff20823f8432681ee834306b42b0828d027605540a382f30566006413d8029051e06ec5b18b4d16721fec10681ed031e068459e86051af617fc17b8fe103df2d441648b3f169107b65f18e570382074c59e812316a207462fc90410c9906ee0d68561051a04ec0aa82f30566006413d8029007e018c1478805188e2e54046820d01c2260408e85f9208216e40dd8be31cae074c5e1864d18e506ee1ac85630aca02741c98c8306b60d7464790d9193906b62b280bf003206ec0d6827b00520a3461c820d169e07440c781a103de2ec40718aed18a219340f68ae083a306ec00c8091005200fc147828d072204f431481d118c210443cb82068723159405f8019037606b4147828d00e6057c1c8820703aa318a1c8c4eb18c506b60d687dc837700a40dd825f18cd06ee5ec80cd0052006413d8c39041a00fc03b81998b9e18741154121802e01f201dcbad16fa2f5406686b2803300a401f8227017e1694147828d050a005c00c80cf00f2173480e81211636) (ReplayFast.packedGroup 6 0x3446b181e103b6355c6a58f7b05160aec1ba46e98cf2109a35acd6303be3522319c6331aad08ae00f8d5104ba358c00f8d510382077c0f08d49197a355a09acd4d03de32e200fc01f1a9204d4115401f803e1ad411546e58c0219cc1d3401f84aa148c127801f016a08ac04283b503de35343738d53011a095428881c11ab635540ab8d6108c6357c0688415074e1cdc33782891eea355c08f81d91ef51ad635a824d022e0e8a35ac1ef1a9a09541598d5502ae35842dd8d5b0d5e357a115cd651ac6077c0ea8d4904563532290c4151abd0dd604585c0845732e4066822b04be353c7ec90130d6a0acc2888d5b0792358c0ed8d4b0c0a18047ba86730ba601e4004868d1abd08ae65c80cd01822c14581822b05663f646a7803f04aa093c28885210a46087c6ad8ba71aba0dd46b1422b997203341158d4f007e1acc360422b9972033435a8d5b079201fc6b185cd03b6407411546c19a96076c6b146958d2a1b9c0468d528d6b148c80946a7a1b2357232ec41f1ac518ce0f08d628a8f148c3f943598a5e18ca0eec1dd025d0686159807300d2105406783590b9a415c803900b0342151c6a4865d1aa20b2480b8d570d4e354a32ec3c904ba1454372454780e60d642e6900703420f241cb82cf028635441f7825d0cb90d661e180cf00fe1fb412e8d4f1aa208547ec82cf0a8e35220d0ccb90a221a34819835903411ac63738d528a8f033c1e0802300de105415982c905a20b141288d570a2207343ab8d590a8e353c3f685cd200e407434680130239151e0e68b051606151c02e823101be09dc1ae8d528d4f07342d243a39a9207bc06d8d6500460acc12885110d4e02141da86b102ba3a0c1f18d591abe356c1ad8415074619bc7ba86051a96358c0ed84230c111ac615981571ac207bc6a68d5f0d5e42c46ad46af81a2048c0d686370c011a9e0f78d4d01b63594011806f009e01446248d591aaa0b241628d571abe0f34175815701020a4c6b08a0509be293c19084f513c63dbc1888e7e8d0b01bc16c855f06da03cc7ab843c8ce30d8c1d1452f816e02d4058852f0c6b182465c452f9aca097c29745d58a46356a297cd5f007e35941ed85310a22175431a8d6504be0f6c297464d9fd601ea319cd5f0c9a031406d8cb901ba35343198d510d0a356c33882508d0b036c65c8d5f018a02dc05a83c30fda358c2eb863716961362338c035016e0b02326c413082a357420c8d5a8c670714143825915fa32f41598d550c63355c313cd630c430d2c5de461d860639aa30dcd550d96353a304c06b01b6030a2d2c08d051240f2124c5a50bf2092409d8d548bf3050c6aa45a59abe04fc03684150826356c6ae809706de10642fd85a50b02148c040917a849332e40b182cf1aa209242efc25d1ac9092665c82b3014e10446b08b051606058c16982c70596355c6af841507b2356c03f91190b9a144480582488b4b104404b84151ab6358c1b78f7901062b322a3c36d1ea5150628a8d648a63033c03d439187220e8a269c3c3077e32e40a98d60896f0b3c6aa43918ce214ba19ac41b06e90b6e1648d54845718146a54229811a38ea106cd531942352a0f7c1511aa907b60ea8d6283a7008c6b2400d8006003458b41d1a09235220ddd0171aa506866ae8fc71ac505066aa813f028632e41e38d60826b04fc6aa409b8632026c0df41218242265419489da82430c94190898281cf265c1928321130902fe05f83210bba0c948b340bf93a611fc025c99306522762022c3110e3d00ee50a885701fe252a014cfdd1c01006600c8e0b080a357a00cc40b07fa357200bc019002e00ec567804502aa04ec57b8ac70e9e118c5758afb00e200a2022c01915be00ee00b8561051a00ec1798bd9008a054c4534045851a158401d82f3002e2f6409c8b8100d61d3c2318c5718c600a60ea80288077005c01d815102ae04d45f7403b802e2f6401d815318c100ee00b8bd900d61d3c09c801717b215042a48b8105c6118c0e98c5718c600a620f80e6802f006405f85610aca0a3c146801705660bcc3ea8029009a04cc0428115029a2e041da818f114e071462e80d109be1bc430d8637035a109c62b841321b23162014c28d0ac2005c15982f3169e00ec58d80190faa07942d18c5d00522e040a081ef114d00a65cd85df0c32065c021856105e615940e28b6f0de21374453849b07ca00a201dc28d0ac2005c15982f3169e00643ea806b03ca168c147827b050233e40258c3918022c64046820d100a0114453814107c60f945c081d118ba315c62a8065038a038462880d1082a0d6c1449002802f079400c828d002e01bc09081a10faa2bcc56380d1038a00ec0ac8ac505922e7c07080af15c62b042fc827b0502410456d8ad3041a0d7432684111596039c0ed8afa807715042a48121051a00640d087d50076053c171801700de169414781bb0eca09340f68059171907b600b828d003206843ea85a50eca093403781ec837702440dd41a18076053400b81a10076055c09085a504521b9c1278b8118022d3c1428c390412019407080af008a33e404685f907c60f942dc8c5706b63152114c017034200ec0ab812100de15042a485a5051e0b8c0e8801f009609440f6c2850a6609d419980e683a3055c0f285a3010a2c646318acd03c2134a0d0c04f00f9048601d80190282))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc85b8448804b0e0c622845c802b0c4c605906d1cfe4422008c1e109b10036189859d0aca2caa005c55b0a9a0b82004c1d91551001e10a9013046643fc83d400380060acc0538d51001a35240038fd91a9e0d643584003814e35440068d49000e00246ab80031aa60d6430d40038012355c0538d51004a00346a481d1197201ec00380c50006004410e809b1a961acc01c803f1a9e09dc1184009800e357c0538d51004a00346a481d11972005405680a9018a002403b85cd00161eca04dc303200a09cc7e684c30135029e0e88cb9000e03140538d4f069a175c31b80151abe02b405b80111aca0f6c0e98426814f00541438d5304ee3e12012c007016e02c431a81d11972357c012819880f703740034015814e0054055800d1a92001c06280b70162074465c8d5f00f6358c6a88d550c42355c3198cbc814f0054055800d1a92001c06280b70162074465c82b3014e05046a840a79abe01ee2908d5b1ac6148c053401580f604d46a8801505b6066200ac07b026a354400a808d0116354c30e8d4a826b068403d800d1a92001c06281d1197203746a681c51fde3554159834b002a0234045820c802b00346a4800701ba35340e28d5f018a02dc0e88cb900c6178480c85cd008201fc00a81351ab1068600380b7016218ca09ac3c31ac22edc6ad407b801a352400380c503a232e46ab81cd026a01ec6a84135801a35240e88cb9000e03746a681351fb2353c34a819983a232e47ec8d4f04be359209ac1351aa2357c0e88025197104d60068d491aae073400380c503a232e403dc5df197900561ec807e801b000c008812f001a151c6ab400d802a356c0018011025e0924159807b1aa2150400380c503a232e414580dd1a9a071c6af83c3001901ee0018011096e04ba00ac5f91abe35840018011025e09241598007018a02dc0e88cb9160a2c0c1ec80dd1a9a058c00a82cb05a60b1c6a88d5722320a2c0e38511001b00346b2406d88f211fc5064007800e3592032c259041600fc0cc8530800f074465c80070a2201ec00380230022145435e8d5a800f074465c806500de354412e872500ca01b40034071848e00fc326406d8b0201c40378b3300da0b946ad81d1197206846af40079aaa019431381d1197201bc6a8825d00da04d46ab828b000d01ee03d8d5083db087c1284065804601920e9c4dd09b2358a032c01100c907466b2802300d6004406d806580ca030a00fc04f20bd003e20a81c5077e118c00f800f0e6d007e1df801e83771074304401f838a118c00f40a7883e0b041b3836f0ded01ee12a8d5f004b355400ac2b3059e0b246a481bb1aad001e6a481cd03a1000e01980031ab6001c6a580150822105c0e98d62802b358c012802b002a3a1c6a64015814e04d403d80151a9207b406f81c51ed501ee09a80031ab600546a484631ac2358c03d81c50486353203dc1ef1aaa0acc31880151a9201ec6a882bb03df00546a481ed01be029c2e041d383a6357203dc135000e352c07b80f5002a35240f680df00622c14581807b197207bc6a681c50656029c12982b30b8101ee00a8d49026a07b406f8031014e16f40e68d57006201ea121c42304c908ae20d81d389660fea053c0071a9600cc018808d011e354c6ae841d04ea060c1fd4007800e354400a8d490392022c0018d5b03da037c09a8d5f082a35542e08d6305660aec3108d56800f00c4003825080f70b6c12740078a3a00cc00e8025005600c40088b051606358c21184db08764594127400380060acc00a8d491ac60e8c6a882bb1aae18846aa40038cba00cc7bc800307463542001c1d3197208ac7ba85d30bfe3f8400380a70005001e1da81ed0bbe01ec0038242845708ac0558002845700546a480df0239003612e800d0d41000e00a8d4903da037c012802b0022030c30480c501ba357c65c8d4d038a04742e08f750006174c11541419aca14bc7f7401580ca03cc0788033160a2c0c29a85110a3e356c2ea868d005600940088065018603141cc8d5101de352c0f68417002a070c6a681ef1fae134c1228cb8802b050400a468d805601941cc86359aa218ce2978d648bab0fd46ae454785963552297c01104ba18d209ac1351abd0e6625b8398874700cc2a343998062093a092c399024907b603281ec87333ddc0b541ed83da009401580310022030c1cc82751aa60a246ab82510a5e186a1ccc02b004a07b4019801d00622c14581910507320944195c51d06550e66008843b09b6358a125d0a307320c320f6c025005600c40088d51050e354c032902d04dd01962118d628017073482b8065026a16946a985cd200e045c00580130bc20a2c6a8824b197207b480b424b843a0e8c37341bb839a019409a80090496173482b9007203a047400985bb1ab6105434685a50a2206ea125c135045701e41ed8d64801307340048005007e04746a78601202619cc0f6c5110d1a17520e9c4210022074c3044067819a01e200fcdfb074100466af801103da356c20986a6802318cc6af813504561ad400f8d5100ce357c09a86c103820a2c81e905b0576092c00885c08d83022c3604135819e034409a422b8a2207b46ad822b19721c3c1f08d5903da356c20c80188e1f07b46ad80c107611bde7ee8d5c845708ac6b241ed83da1ad21bac3b7159107b66af8415003e35440e081ed1a9a) (ReplayFast.packedGroup 6 0x110620a87a881a73f641da83e11e760f947a48463010e38445bd86010ce605ac7a18caf03ca045c027806b015b08548c582a300fa08d40ae850705a2157c21d8b86810f021c0a58f0e810f021c07480df0f161e5c0e28fd905660f941f083b5023a40a430b80ad1e7e39b426f86f109a6063c6d980d315c902b606f81c50566047430086730546013c10a841504a214441d38463196a03b2043c06b042a11043cb8fd905661e2c1f283e1076a013c3ba8093202614440438f3b1e86105c3d94087815a021c049814b0f2e3f64159878b07ca0f84068879f1e0902b680985110122024c3cb8fd905661e2c1f283e1076a02b43d987a51e751ece3d4866f1eea048c3028e728f530e9c33884631e891e966d984011e691e7e0e28415001e17040728e7281db03b453482348f2f04cc0a58e308f1705140a58e888eeb41cc11a412588c60492135c04f04d51d662278f6c8ea725dc26b850c8e9f0bbc2bf90608e7f0e743be430d861a07240e281cd1ca50c3618681c30396387a186c78b1c2d02ae055830c80df01bc01b8251049e10ec5344737883a094484b843b06551ca60c18725887603e238fc0951edd1c764d089c5073a26d238bcd830b0d1c3e18783048e1b3d647af8c368e1701ac0268e94836b041c0da439380a20e4a35bd0c113ed1a36346879b20e512c625886b70e1a116a381c1db08363f3c01990768def09fc67046e78b4e12543e246c1844e41f235ec2a304d11ad618c887c8d67059c14d46b181b205c2354c2f302b919864a0866110a1195634f86570ca61b7c32a46a78d42056a346c68d1f251a86019802102291a5645e852d14091a365f9822f0a1d1a2e3cd911c8cc303fc4f6465d9f16135a32ad0a923210a6e18f829a8687079c1a1434d8ab60d32326c55b05464472319c0ff0c6518fe14582891d7918d60c88342855f409c157463383ce1982207c4030812103c6da463181e20772111c5510aae15741118274848f091c25d462786523eda310c109022200da30ec1290c7d134e0e184d28b2b11cc32a421183860842007c0d1001d06b606881ac82f30f043814031806205e22a2c59d0b291166247845883df15140f7419985de06621bac41506e906ee04b81ba8c37031c3944531805e14c22ffc4c117c917e60358f3c8bab30944fd45c98626469a2dbc2a322f916862458c7a82f300740bc45958b423402298c01b11290a8615090ea81ab03545d9452180b23ee2269c0c91975124e0e487c086930d242d441ef8a9a156c2a981ee81bb124c4ba80dd12da14c4290849381ba25b4249842512b2126424989670b92257c2db85611f42134c41c82db0baa25a2249c5950b6e03744b6849312923e842b3857f1fce1aaa2cac5c912be17e441c85951f9517e62e4895f01ba25b42b085d512d2126436889588bbf130c8a645d58986166c7b289008b2b03744b685b7092625240f384e50d4a42442ca45c997ae20e426985bd89223e82269c493129203744b6857f09a516de4b3846f01ba25b4238895f08ee25642498949091a3f042a7893b17a612dc41c42bd8af20af22a3c251202646aa2a0c8b119bd14662be90af1fb23382269c93b096f079c31d445982220e1422e42e78ae60c8489790ac83ef0df422c414789021aa206ec0dd028e25d4173846f03ee06f44b742e7828e25d428c80dd12b212dc27881fd227a07da0a3c14712be125c2fe89731b0a24ec06e895912ce223c239823f0a56095476e4147896e125c26284f105ce2d4c0a38f4e83ef240441c81f70926252425b84d3127e0c842a3895f0b6e15044b445b78e16313c83345478a8e03744ac85959956259a2a3c4931292134c49f8321212244d22a0c167224e259a28cc0dd12b2131425f895f12d212041bd81a90c9e1b345fd4493851a240206ec495092612dc27784c512be13d406e89750eb21d6c38d80c308420f9c1bc8518892712dc74584930b3215fc27a893b06aa43244a4453188f2259a269c59d0622134c4af852f8aca31b2269c3110b3a15a400b85a9228a162c25f88390d8a25a426990910d3206a4812819108062f1a269c28d09a507de297895f098a159425b919d0ad207940fb89490b1624043678bdf0cb60d0c49f452f818214641bc896f20f614d228cc43112cd12de25b89750a5e02f428c452f896e25d4262895f12ce11d4290c9e112e914663ad87591d0e13da269cb97129112de4b384b70912124c4af895909a6145433e8f8f222225ba28ac5731919134e4b384b70912257c215849312b211bc4b98fbd1a661a2a25bc5fd07fd127e295823f1dad0ffe2118534874703fc2244399862611aa1bbc0f105510dce8b78ef086b32eec4bb434d83da0b92173c4891ed10b6e21783ff0812127c7d28f8c85a70ca448a4273864241fa0dfc4c9037e06d4189871684cb10542db41eb838a07aa124c55b05460a8488e4247830a062c0ed84b4848b0dcc7bc424391b20dec466422985d60c3c19682e706ad007e13b801e843f1bc47f486d2843b02c405c8206841b0af42e48518841703a40c341ef86e60eba0e9c97d131d07461bb83f8834306840dcc1b91d52097467d41b984be096c68141a19d76351c12c8ede833312640a0c57f0b2904d618c81b8818b080c5b940ab9c8e0c12054c09700de1e7a053c09708363f9204dc30f06ad01ee143822880ef)) (q (ReplayFast.packedGroup 6 0x2fca326c061221518ae03087e28c03018474345c980c217222f8c061213117b603090c08bb7018488245c780c2441a2d8c06120e516ae0308ffc8b470184816454580c22f020f8c06103e115060308acc89cb01847cc448780c23dba061c061018500de030803688c301847ab444180c23d6a21dc497214d10e606e885f088a297a1fdc0611d6643ca1ddc5c709c90e9e102835687233adc6a182591db50d7676f82bb1c950cd6120904c85eb17b473c8cf304b23a02168cfb51f210abe0378e34837f11e42a040a3891e06fc5e9406180c2028c24a918f0147028c3de42ad898a13ba140c4c5090d09ae0bc8d4122fe3cea130c55b0aa2155c2ae90950a4905e642d81791a6d036606c81530dd6118212bc54d180908562488c3c804b123c01241cf8a02085428541b585323f1483e90150d7501360268084827f04fc17a4199833206540c98de88333000c0c88d8a82db024c74f413f855a065c0c88d6c824b12fc262843c8247168c27740f59c963a8c6e18b9f1c29034e75184df1e9502be6d68e371d1e2e7c70140ad877617c2054cf331e7e0edc7a440a7874603fc157401f803e17da04cc2d9009e1a12043c3110609007e10a801f04a101f60468089011e366a039cf5708bd01be78c84631e4501ae310845c809f166c2af803b887600ea021c1fd098e04d201dc439006d007e00f8215009e08d427e8704803f08541288215009e08c4140821500d6021c011826b20e6037c0278fd907c20dfc037851d0b020acc288809907ca0ed403e803b014e05440a586cb00e6007c18680430152383a053c03b014e08540358087004609ac0278fd906fe430428e858101320f9403e82e318be048c38580ad02b902a67028e0b082e02a201dcfd904d601ac0438023010602642c0804f06fe430401d815105c614cc7f840ad8fca08ea01dc04f042a01ac7ec826b0a3a01f401d80738246167c2a28d0e807701ac02782151fb20f84043802304d60dfc03790c120e60acc04c83e500760574076807308022fa45c78c9f0d5e3222039cb0916222cbc3578b24807708540358087004609ac83981b51fb206641c183e50132013c1f0837f218208c406f82b30a220de41da8227047201cc0a586cb05d61c94851803b015a212c426843110a102b605685b10b5630941908573144102b636d86e11f8a196c83e90ad106500ee18687210efa35cc20a80a91b8a02b4190803b184a1b6c36e8fc50c5641f41308884815b198461286db0dba1a643158261072222b445583631ea902a6372811c814f0854027827f0461007e04c801f1b9102660438023042a013c0358fd9046a04a4839401f81f6029c043802307c20ed410a804f00d6404c7ec801f000e095c28882350c9a0dfc839806f0616037c0948e3f1c3638e47158d69082e0654338866b2012176c5708b9b1c6608ec7114043808601ac027821507c2021c01180a707ca0ed40708fd9056608d4326837f00de0b8c0a8830d1d3a3a4c0928e98808701ac02783e1014e0f940f2830d0086095c04c80e1076a08547ec82b3046a0dfc5cf806f1b6204946da4099814e35e40f283e507c2013c0358e1b172638e46b48e331fb2007c0718069019202b47158b1f082e38fa021c1e5061a3c747218e6f0086095c6dd404383220324021816d0131029e053901316c2013c03e821500d63f6411a85070245029e10a806b010e008c027823520e603d407b8507015e029c1f2807d0106034c7ec8251039e048c054867a81a72fb40ae855f05a23f62057cae903ca029c043802307ca013c0358fd9015e0c7403e8215046a0574283864d20e60b4407b855f0b362e1c01340af9fb20acc0f280a7015e38cc5cf82811b5502be3658e82814f021c0118215009e01ac0694087814e021c0578e4481a703bc3ba40af827e3c3a043c215009e01ac7ec823506fe021c037c78b00dd021e0538087000e0a0405781391ad6100472040af9b1e100474d40879fb2021c0278215046a0dfc00390130a220a041da83e107ca029c057841501a214cc1fa80d3035a109c7248f4d09ba04ac26c40d3876a19e433b90390bb619c47068b9b1b7102be71e813f1e09029e7ec808707ca0f841da804f00fa085403582b3014e38447a48f3b195e118c83482350c0219cc0b58f43012e462c3268736814f085412880af07ca0ed4035851101a6105419a86010ce611041d384631d423d3406c80a6866b1474159808707ca013c03e821500d6181411a833520d2118c65a81231ce50cd65b581231bb5034e28e8511056602bc04383e507c20ed4027807d042a01ac64b8e971c1203640a8823506fe034c0918e6d00de072430286010ce60cd2037c097083a0fec326806e866b03840358f351e82108c19a81d517820d740658db2866b1e442008db282470dfc049907301ee4592069c581022e025432682e3159a3d02057c08707ca0f841da804f00fa01ac0e280d31fb20acc3cb8ffb202e144428e8123015e180481486730c2e0cd479f86f1031e065c6d9827d20dd0cd62888095082a11041d3836908c6459419a8f4c8247384c704841502461b9623186e48f2f0ed41f083e501a63f6415981e5022e021c10a804f2026144411a815d06fe1b2c29983f50f2e384c3578e088f2f03440e280e1015e3ddc1ae478b883a41da1aec4411dce3c6c79a841306b9) (ReplayFast.packedGroup 6 0x4a4330406d851a0a4401182490ac63e4c28785590aa61534280872110021cf457c842107d50046030808321a213f483d858119c20d1c2998023017a0d2403685f101da19cc48d808300c241ec2c08ce1068e008c12485e9002229a2076c10722e10046030808320f60dfc1c3853319c243441188bbb039e10f426183f5034e00442b48bfb0dae1b0c344846d143e0c844874011802218b425c406d810601841a480bd20f616046708347070e13f401182490ac60b2c4f086730f36013c17284d101da01b21a3c3e1003e42ba036c08321a201b427e80230ce645c40f28c25068e1b82036c06d143211d450840ed81da052c60e42e582521604172801f02be0fdc0764429a2be057a165c08300c202f48688ce120f60dfc1c383790a661604011824904620d640e790af07c217e435782cb22c629a4214891b0e332fec362871912411abe2c082e11602058a2fcd043063a246c36b4349a0f60e1c2998ce100460924146824b04620cc409581cf208509a6155890082033e4c4eb850a80c301842c28083037a040413485690b160d2436685f90cb21abc2948a5114ba2172357c81f14ba232a134c2690f3e14a4357479f918e11e44654269890609a21a4c56904d20d247cb47979f8e066a2fcd19f11690d262128268820301842c28083037a0bac05e8349025217e43c88547020230c42fb87968203161404181bd00c202f41a481290bf21e44175828d00d6017482f8c9b16ee151c09581330b0a06f401184e502021e5e268879711a23b3412e8d1680d71da40118f930ab2140403545f98252306414687a51fa60d6488985f913ae3e4a2fcc2eb0ac6008c2a9854d0a0217e43cf47a585d6143c2858747235619742ad854d00a21e7e39e834f02c50d26175828d0ac61e7c3908f930a161a74889854708ae19ac16f854b06911c862ad87208f3f0bac146879f0a1e1d1c32e805102bd1e7e1ac869c8f2f14b429388f68f23008c287850b0eeb0e24330473d84a20b82390c54d0cd51a760af86b102b919ae2a382e48c3b140431042698a5a149c47640618b0a020c0de907b19c2017427e8581004601843b490f70bda0934382803708c21884687826880c3017427e85810ac6008c886838d1832126c51b8367215e007c2f48a690d3a0184162815e873f02dc0608206822f10ac70c8c6f18e203ec08b839e807700ec25e45ff945211e450e45eb897e16a2041c0830b7723cc2948ab8897711fc25d85ea8a3b28bc29488bc84530cb4187802305d608a41ab82df052204f453186288a370814125842316e512ee29488d8889b11344754459818214d2140c8e30a522a4a080c10108360a02226c5291559020e041828d12610c6e57887aa850310cc260824701d212ea125c02309c9085e05a90fc83ff11ec47140ab8aca166c219855e810707fc01180830eea07fc0418533018a15a418e85ad0dc2196c1a08a1b0e4228aa051c15b0596058a041c1ff0496123c01180830a661cf40ef81d508b20a0489c879109a2093428e84610b3619aa041c1ff0496123c0118533010604ac22c90d507ce44e41be8deb049a1474382408383fe092c29980c5091e159401180c301060fbc1f883a90b76146c22c83851bd60fd4094861d0e0a17b42ff8bc5089a02ac05185a90b460c6a051c13b01ae028a055c0230186020c055821704da24b439081a111cd1e462478081070a0fb222cc3a90b76410c2ae84590bd91de601185a28cd7159401183e721aa0df433547058aca1184335424b8e0a07fc011824b0eeb0784299873c84971dd4126870503fe160401185330b761cf41258435016a008c33b849507360f9c1f78bb3003e42cc7fb47758e0a07fc01185330eea078439e477583fe14cc38280230e7a077c0ea904305462ccc1d485ed010210d424a839b2266135c0ad473d89b2136c061849504061cf2385d1410db51c160ff84b10869140e4348a61088a2592258c533018905a60b482e0886b27841c7cc130f9d03160118495018a1c6c061432b8b3e0ea428f80f3024909c62dd904283ff07fc4f0877514ad07fe290848b0a420e3c21a8533055a131401182710aba0a7c15182c505b21de463585ed06d207fc05a81d521d907fe26d80c309ee07fc12342718656131404c84b10e1609c427b432b8aca16042ce832b0866099c26d8541049510d62c090f703ae10d41b38c6a871f13142ac85030ef20e3c635452193c21484382478b918e11d446247799bb2116a290c52d0902236222fc52108bd07c626381f109ed1dd624190e48e6f078406140a3821e028a04dc32d013511b62c084290ab215740eb82e9072e045c2364725849a075a039c10b00e51c8623c89e0837f079c0df471f81f640d406e470b88661de2278c48b098a13c2382c7d1147517662ec898b0bb20ca44e8424b853e077c0ed824b05d11b9e81b82e88dcb3e1c0d346dd9b523c3c2058efc832b065433f4405880a1b2e365840107fa3682365cef90816368a202cda51e0e101477d46b792a6253c83c89508d5f294423c8a468133132424590a680c3018404c407380c201ca346c0610e3d05b6030816c809f0184027403b80c200ea035c06100d5148603085208c430184310468b80c21a32342c0610d6d19de03086e68c3b018430e467380c21a2a124c061049119c603090f28cd701848b2466180c2))) (q (q (ReplayFast.packedGroup 6 0x1b447b40a781fe40aa036c105045213f4053879b00463acc230876903c60414114800703fe01b405384fd0f36008c3b4850b05c2161417984fd1d6600dc1138311134e0b2c18e83fb0b8e0d940b280e90d6e3bdc237869c85c301b40ff8007045213f42858227134e1764165c0dd0b0a2f6c77b8fc50f1a1a4a114c06d14ad07fe1468105923201b605380230596041426281ff0f361da4036822883ff029c16581050aca13145ef852d05c222bc0ff8c92820b0b2c053802305ca13f4670879b0ed23acc17183311f5a001c2b483110b0a0bcc011803708c218841559117194a1a742378104868b1b0c7ae8c2486630b2c17282e30f36029c27e8eb300461da401b846119c241ec2998007066e37ac2c282f30ed21e6c29680230c420cc43d684510d3a049c3bc43318b4e116c237834485cb0b8c172420f841e1ffc69383cd1a610cae6888d1307923bfa172c52d05c21a5447584830e190b8e14682cb8a5a278423d887e855705f43df40a78a42001c67082270662029c15582cb13fe2674391894c859714b417242ab800e10f45fd852d0d8a3f1419540a78a420cc46708227000e029c24084751402267c391894e814f0cc429082e319c2089c83d83790b0a06f42b182ab014e14b421c40a7800e15a42c586c31eba1b14848840f17be12fc05342ab800e117c296856917f60b2c362853d1f8a0aac4a18937106a42fc4a9445f800e15a45fd82cb0d8a14f47e282ab103a221444190bf1115110e4c689ad14ba210221ec8891dee2262207c8930b590d261a4853d0e310d265fd878f12010d1644986d686630a34171432b933a2f6c4a642e588f62352171cfd10a410b86003889f0a5a268a0f9c35703e61392126c4fd00461da47c990f7049a002a16cc3190f5904b607982e2820313f4857836721ed002e1c0800a810713e481f4011858a0b640af400b89fa0e2438240078202020c008800b0046001c345856900661fcc2a3828d04921c4c24a812907de14d4211812d16e613bc0f2814502a212fc33582df119e0c740b282718b5a1b8432d8345049604ac8938a0e849711d450f412d892a0fbc2118b7302a23c42080c0830022002c00380230d16092483d858119c214cc1a38779025a12c424a81e101b709c41f740078106004400580230492001c1498fa315b2036c84d907b0b0233841c3837f177608c425681cf0bc642bc53483df024a13da003c0830022002c00385350182146a05ec4bf0201001e01182490ac641ec2c08ce10a66092c1bf833122c6001c857904305c20cac1a8400b8022020c011800b098a1da403680bd0f3608a623081e38c422d1a05ec011001613142d08fa3017a13da083c35309e5040626784f280db00741c487910ed2158c0118f930ab2154c2a6845e8017161404181bd002201b43cd810111b615a4146800b044e08bc13f810706f23e2c8708a330f5a12fc0f140a7814e110a083c06d01060044005822f0b0a06f4080879b04a2008c7c9855b0a9a198408386d702521922005c011010601b42c281bd02021e6c128850b0ab6153429a8423020e1b5c18e800b05d204ec0a184f483c710f4083c8db06921e2c23a913a8203020c60c907b09fa3e2c32e8101187e020c83d83670a6633842c090af003e158c86d8023051e09fc2d1810705aa16ac2a08cb70b3e13ca083c581215e009c53487ad058a0b6425f818b02be139c27681e280db020c08380830b0a06f4114837920ca1c640368901124210ac07f882a8453020c2c281bd1fa2040417283af0a1e089c2fb9065081e050c114440f81063f4408090650a0209448c2800a869314b4293847b11c908a63d182291202248407f882885cb1404128854d0ab619ac174834b0a71041e01a802104621d1a036c1070d8a2fea030c0230b6219847c9401180da0184041801104d30e0c87d4011802202bc4f042298ad233344804107a1221124490406d80c2020c036806b8706123c035406d802201b4057c0af025611e411440af88fe11d4546852911c101b6041806100da004401182490ac60b941138569020e02bc1bc838706fe141c134868b06920c442ce82770fca021c07b8684869315a42c586c31eba089c2818ccf025502be0368011010601841a482e5020e404c05b86c90182081c011824905663e4c2a684ff02962b64345812905d20ce43cb872909a2103c05741078022020c030806d06920b942b48227018202dc1038023020e11b434581291d0603ec25c446d86f211b2083cf93020e08bc56c42e586920304041806100da004401182490a1e142c8d58379070e1534330825102520ba418e83390ad2162c36286c321223d7417285f88a07162c367865b0d8a42447e282cb1f1a14f428182ab106e251c1a1893c8bf341fc09544b9999a03720a5c14f02960fc2236c22704d3162c3628fc50e3214f413442e5835211247c680fb0e52258c2228866845329cc29488d68257299429488d480db0044030808305d601b41c1828d123604aa050c0a118b504ae041806100220bac0368387020e142c2a38229051a2eec0958185044e0de4011856905220b942a78349090e107425e8921087b0b2c053c42d0856029c4b1412b85d60cc409582de8693004429a40a78a7a10b421580a710cd0b96008806101060bac2a380230492461417042cb97fe110a083c0230e42) (ReplayFast.packedGroup 6 0xe0c286855908b901ce00780430ade00342c486cd0cb221dc5578a9503ce11e42714043808628c400788550ade00342c280dd052e334407d80ff01b2284a021c00f01ba15bc00685890d9a196451588550a6e284c5188a1f08f204447d58a08801f07dc2b7800d0b121b14841800f1f8a1c7c021816505360ad484883190b0a057c4fc852f073605ec53d8a57028e2a92007c1ff00e615bc0fb800d0b121b140078a8f08ea020c06e400f8ade00342c486c51f8a1c7c367865b0d9a1964848847f01ba413c1138f9d03c607044f7800f150d070621581c11f1901ce2b781f7001a16243618f5d03fe01cc8778a6680e70c642c2903100e507fe0fb856f001a16243618f5d21de2a520fbc585143e07dc0af8a3083ef0034515856f08f2161c0f8c5150d85078e23f842d1bbe07065fb837909f214320afc39b0379052e34581bc8227033c03c40d98e220bcc06c4045821e0c448ca80450c41020e14b808281b31314245811301b213da089c48b12aa058c0af843703ea04ba088c48f070600948688065180a04440a5810917463c4c3308ecf0bfe08fc38a4045854a09b47bf80450415020e848842b1f1a020c35d406b801a01ac2b78fc28217044c085866080e713240de80650d160e0c3cd822f00e506063458f0b00661e5a0bed16d125d05d62ce86e482e715241114127819a0992090c4c7087504161b58758806300cc01840bf85ae18c2057c579041902860318f7080e3096403840819e3e0d9203dccf70ce101b678f864c80d70c7c489400f98ee1e72006c00f00da01ac00685ba80cb0e0c287400d84520a34007806d21a21594003858505e6019418c84c9001a048419b8c530b510036007800d00cb08a41468585000e0bcc007806d21a2020409083371dde0194299827f0c5e38946cf9051014101960038229051a020419b800f00da4344090858505e63aac03282831b3e3bbc06582791dc214cc3bc81c10a2202bc760825b00f6100420a8eed21b23baa057c00704520a340408337001e01b486881210b0a0bcc03282831b3e3bbc299824f006a0fd4050c4011dd90196299800704520a340408337001e01b486881210b0a0bcc777828f1c4a41447768065201e049a040c00f045201b48688023010214cc06282a500ca08d2040c229051e0c442ce800f0aca01b401185330b52168c040900f050a09b4011848f0142115c17186208143123c230845d06fa176c1558036810301b40078065870a123c04083f0802f123c22d848f03ee1882007c00f045201b4003858500460a341798017020a158c345879b003a00cc129803107f202fc060833b0b92009c12080650c5e02841704065800e030419d850f015e02841da8ef11dde3b0475583e500ca3432093c4011b3d041600b8229051a003c036851d07360b9436b8325020902fe29a801784520a34007806d0046005c345853319c205f42d1405f82e6049c8b54017801e008c299801708de07c41c7401784520a3405f8533004608a42d1828d001e0c640ba80170c5e09dc7c490d31755005e114828d0b0a003c00b9199000e01b429980230b46177c828817505e6461418c800700460fa4184826104f60ea42ed8da707be0f8c02f417d8c5e3c32095c4d11e2102fe09086d6801f08a400780b5016e1de2007c007001e0304114828d06761614011853305e6121c05f80a11de502fe036800f04520a340038533004605f434580bf015e0304243846f09ea079427784bf0cee007401985690676171c0b2818104e20c9409541818496284a095c007025611d444d8529136d04ae003812b1f9226aa05fc06d0452008c0be868b003a403c003800f051a161417980bf083a12546d340bf845201b4007802302fa1a2c00e900f0a660604114828d062202fa0c0c007045201b41468585073e0bcc011868b00660074060833b030209dc32680be8303008c3458033003a1e6c28790b30ce2171c1b2820b1d0505f6036800f0a6605f4237842107ce0de4140843114f505f6114800f0a660a3428e870d03c504560c0803a818b168c13b8044801f003c29a40bf8ad2162c3618f5d0b5e028600380e70a52224a007c06d0452045414680230d1600cc3cd8563000e161483d8ce105e60fd41bc80bf0cee03142d1824f04ee07540ed81df177a133c0508e83061203ec5a18c2513c21b6c37090910cb605f47608e2d1dc23a147778eeb050e003a0bec17d12fa0c94856847512f505f650b89d2817f0454670806d0452008c345803307ea00748078007051a02fc7d683110b4605f43f240bf99c2089c83d8379066e161417981ff017e0b866cf84071dd907fe2b48bfb0a061b3436786590cb6110c77b8c3512890456114806d000e161401183fb05e610d424a862b018a168c0ea81df09aa1aa40b086a101020e4c08a8b4307cd078e0f181ff05c10fee14682288693152413043318f0e35bc3dc8e4e845308a4499852911010b962c284bb089908a6036822921a224c2171c3a907cd08a6114806d0736246c4988ce120f6089c1bc83488243001c09042e1800e2112165d115088108a6036893121a241ec6708379044e001c11482cb11fa10c447f42cb92420b2c218882a85970a5c0538475124d08a6482890708ea0d220ffc007088a24e20f1c007135d041600389ca80db041403688d10a52296a082c5270a5a)) (q (ReplayFast.packedGroup 6 0x10d2001c3b508420f840b680c30ef200ac4bb8195000636e46de8dc11996104c15a41958876384473881951a8110ee2008f4685ef13bc2638b3b09ea0f9c1f8842102a2081438d8fa30ef21b7215ac03d101d08e62ac855b01f106fe30a900901ca05bc24e84d0828f10046d440838956134201ac021006a06fc0a3824f0bc6166c0108033006a3e0c8708082828f00840df83f7004206fc2ce8035049e142411c8147087508e601081bf006a427c2f283b30a860bdc15a41478aa6152c11c81470a4910ee4bc88a9047e27920dfc59d010a02dc7ed81be85db1244462409b8afe0bb404d8662887313f42be8fd921ed10de8c48272801716042b1859d00160a7c586407b845e01ea110ca0b149a256c43089e902cf059c1104435907621447d78856886308bc1168036869b15342ad834d0be9103e6868ec104ba3bd2169c2d312190dde817841d22023e4a173c85110da0b9c42b421984320dda203c891118608844594403819a01fa1fdc8c3064222ca1fcc3f911f2234c413873f11d10fe609f883087eb0d1c83d43b180ba0dc602b90b2862b0c444c4831505e61ad418c85a707ea17ec1d88fd506e20ebc05b80c1138600847fc8167201e1b2c73243f5937627344d4839d114a14ac18a82f31e09086e831821a87830f6c1e08d1c837306e479243e99da2348c12e8f2484cb09940c38f2687871dcc0cc83c30ef90f76520802910c90f667418f9281db160483d8ce109fa0d1c076867287af1534171410b8706042c7c94199833239640cc8d791bad0f4e2ac8eb308c104b6096855e85570e7415543d19fee2b6426d437192fe10641d783710969009660280250ed218721e7c58120f63384080805d0cd100b60169178878b07bc7ea8f92877b165436f43b98eea042a1c2c321070a059c32a43a990fa03fc540439b88e211f4463432d88e60e6a04dc29f065a424c04d43a58e16333a1cdc42b0aee14fa1c9c42509c10cf619e8356871f152c772438582ce12821bed127032218ea12bc2570919045e2b98116849b43441264115817204521b2c5730d550d363eb82e8868b39fc26c432b9796138a0e9c31703a5010e18c8042865315b42b587e6863f435c533847914e90c6e2b4800d068a1622172c65d02b5042e2ac810b1b990b8e2ac85530699080610084c7062e0c6a170d15f0ea50b5e5d9850e859703fc894912285771b9c85142ab86f63752152c14507dd0a6e35f80d8850f0a1c4dd857713990a1e2bc857b15350a0e54e8ab708e22a02140c39d093d09e67c08ab684e3433c223420f841e2962136c9cf14f2000a135c425077509a61b6876c80971774025424b937a288a105cf7f0496082a132c26f04950986182833b04970c140ec8f7e845345cc56141d38b3642e2056c1d3065225f44ea402d805a0f6c3b58d34815302a41e282291e620efc79540a9815202b479683c11e5108a61e583b91e75088e6928f2107863c6a107c37b14f908364e98321064a25ea0ffd0e7097907de2cd85ea83c740843ec880b08e21fba0e0cfd50cd906fe2cd91b2827f04fc3b941818cda1b640bdc18102f60f741e883d71a5100a63be8773077a273c00181bf0326374a00cc019005237fa0dfcde5077a379a0c0c17b03020f4c1e58d40830334bc1ec8f3082f705ec0c083cd079e35120c0cd3d07aa3d2209fc13f04b20cc20beccfd1d8a0f0c764417b9e663cb41ed8d2a82bf3a447348daf074a34ba0a3c5fb0bc504467798e2f05763b3206cc20f04d502662ac854f0595020e2f38555076e170a039c32b1a323c3c1e18f0480d7078419e40438b36130c3d6400f80e6003c4cc8043108e0374006909d0d8a3f1484186cf0cb6020c4c3859d212201ac3bb858512160c4429782f3136203fc2228e070902100c0c089a68107466c31a908e80e7003c4cc8043108e271c0df89b880d7003c4e54043801e010c00689b9013226c423a858d0d8a4244655839b134d010e00789b90086269c4e3856d001a11e42e285868087003c02189b104d2272a021c00f138e11e42b6800d0b0e1b148488f8d06f2272c7c984f901ba00344e389cb0ac611e42b685870d8a42447c6842b0d8640442048403130e303c2ef89c0801f037414b800d0ade003c66880fb00d601cc0218585105e03fc06c892080d7003c041806b008601cc2b191988107003c48b407380e6003c035891680e7003c02180dd0ade00342c4829719a203ec3628fc517b6089c0d389170d9a1964497882f0a6e079c49080831232120c0be40439262003e2b7800d0b121b147e2800f0b0a03748278227008601cc08891232356338417988dd04a6362453f4111801e010c039800d01ba413c11385852356338441282f304a6362443d40738ade00342c486c51f8a037443b912314f5010e039856f008600342c486c51f8a037481a80fb001e16142b284c520ce03642b7800d0b121b14841887717be27e43598aa480e7010c00680dd0ade16243628fc5022201cc89189f114e901ce007856f001a162436280dd022201cc8278227212221d4431847f038221aa088c0730ade010c00685890d8a3f1406e903501f6413c113800f0106003406e904f044e0a5c2b785890d863ed4088814719c223bc7c88ab2828f15bc00685890d9a19648788a5c822300342b785890d9a1964435887510be11e47d54083891e) (ReplayFast.packedGroup 6 0x6ec5c38145228d001676480531b2a10040024053855e005c572404d80a63b240268ec308aa01347618017055e2ecc5c183551b29014e24a8000809b06c400bcc231842000400b8d95055e014c19a4017800213741388ec3002e33f40268e7b1d92016c0508ecc80b7131c27b908119de05f2026c01704e23b0c0c78001033e397410d8cfd09ba3b2476781c9018e0f6c30d84010b9a175c763818d0c6e1ebc24e90970822109a00bc3d71d9200041388ec3002e0534765818f09ba079427a803f1d8a0efc20a82b5038a07ac23180130c2500fe1f0883c802f03240fe8e7a800b43647634001807e3b2c002804d1d92000426f82a51cf500167648001007e3b2c26f8e7b002e3b32000cec9000a04c4713800108263b1c020c097075100067668005007e3b2c00084631d8a005e20f8236800300140208ec300b6005c04f8ec50002072472e819f1cb5027e76681d5055e107c76780230185000601f8ecb1d9201341da80010026173404f811319f9027e0a2800580823b0c01f8ecb1d9201341da8e7b000a0f840998ec51c4e118c20a81c5002619d40d64013a00e40741d08013023d00167648e7b1d9a0104761804d076a33f4002809f01423652002ccfd1d9239ec76680411d8600fc02683b50142365400281608143186c2e98619042500160c78cfd1d9a00fc7658ec9009a0ed40d28e5d03861bc430b861520ae4024033800502de12747be83ee80833b340208e7b028a00fc0c48ec880830de401f804d0082389c09983f080833b2402081b0813f0abc5724041838a3b2401f8ecb031e1bc42058d95034a06fc72e403f9d9201341da846f0292053409b8e7b19fa389c01f8ec507be3b0c7678ecd013e010472e409f85720702020c68f0b9e173480e802300823b140e2806301a20abc6108c230116039424986050af6027c2f08ecd08263b1c2a08b4306de3b0415b80a10b72082401b810d036102861af83610d71027e34785cd203a181402082af013e3b04766841f0e6d027e15783230c7e07a40c781931b2a09ec04f403f9d9200fc2068d94807f053467e81491cf604dc7138ec901a201340938ecd039e08a472e808b076a0394767837908ca119c1cb849908de005c0a084030b9a401c80e860515a23a9401f80a11d8e0da40d78799095e17cc84440a186c61d540508513053a14fc2df86a311bd01fe67e905700fd08a676781db0046083e1578486839f05341cb83eb009906c615783c680ff186c03f8d9502832b44393404d809a0abc0a08ae51d86073c764404d809a05047618ec9039e308c0d881b30da901360268017093501360a08ec3055e3b34764804d03130ff4763841b046e45cc26c41419d9a083c00b8ecb146e06247628ec9077e292417b84631c4e04c40a08228841f005c24d8ecd0846411429a4189802e016c36c401783123b1421d8367002e1e4c7664189887a3b2c76483bf002e29242318ecd1c4e077c087c42309b1032e30d85d30c32032c2318ecd1c4e04c473d84df09a63974200822b1d8d032e30d85d30c4a173480e8189090a3b1c26f8e7b1d9a04c4115842d1c4d005e08783b5087a3b2c764843f055e005c76283e707de10545d981450266365473d8e270196137c3ae86650dd1005e087843d002e0fc462086bf1f06101200bc10f1d9e10f476482af089e115c5d983e11b2a005c20c820e802f008c00b8c2118460eac1508ecd046e08a221ec45508773b0c76482af021e0f1e57281ce83130f1c0c4442d892639720c4c1890c350f5e0a28e7a87531804766435588020da476342ad855a3b3217bc463056b04cc71342af9d9a035c6ca82ad9d921004763840b0d5a3b0a109c4d3080239741098ec684e3102c76442358802365210dc1311c4d083e2008ec6839f102c6ca41c187fa3b1a0cac1cf049d05ee6f88cd704b237da0b6c4730efd048e21680ff0d8d042e08581bc81ab0c9444b4019928627fc00c885280070c6c00184f501aa05b4358817b09ea048c1aa8f6882f717f409dc1c102f5048e2fe84ef0b4e13d44518fa11ed204ec2a8857f1fc6292485d871b04c20cec0914181909203fc4d9416d81aa000c15684f502da25c44ad8181120505b615680d5044e000c27784bf098e05b406a8003055a13d4107800314be0dec06a84ef097e131c156821b14de21c407f81950d0e09c210dc2ad01aa000c27784f50436131c1d4421b832a1a1c0fc820f9482248c0c0c22f0d6206020cac2271c3905b61078879154e29f421680ff1ecd035606a8abd00060ab41c584f51ed205440bd8a568247176415740d5987a000c670850f0dfe3f5455a400389ea13bc263812301aa080c38d820500060c6c2d382931ca205b42d183970a660fbc3b28151190a23ec78a8ecd04b63aba0b6c4f509de131c09180d50e36000c18d85a71ca2168c210853307de1d940a88c8511f63c14762825b1d59048e27a871b09de000c2d383e70842048c72885a28247080c1028292803303fc00c400389de12fc17b8b870e360bdc45184ef098e2cec15684f509ba048c2cc8151201a000c1f741238e3613d410282f7114613bc26384bf0b4e167c156812309ba2cec7d190bb00060fbc00f8151028a04e48ab800d0ef214cc0b682df07ae0c7419c8add0b6e159c87c8a3482db0174113833b050e160c10d823506fe01b47fc899b1bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f407181ef023204742d383a701b214d40a1841119b20c34414826d03321dcc1988d730d1e033c1458fde823b014c03f84f2823307441a58404822700f4287822f09fa14e2083d037031605641328301061e3dca065c0e3037900f6001849701c606f4001849709fa017418d805709fe038c2458b83003a07bc280855b01ca01fc065828d04de041c01e818a8197000c24b84fd00ba0c6c02b84ff01c6122c5c181ef0a02039403f811302b240dc12880cb10f9044e02e831b00ae13fc071800309162e0c00e84fd1832125c072805300fe158c0a184f305e6154c3eb81ef069a21f406581d91bd9041e146825107f1040e7b1850a8007014c00140e581c6014c03f856301ca142c28785530ab6153402884f1161903962fb80e380a601fc5b940db84b63302069cd931b32096466540a1853e0aea029cb7f01a602840298b7f149601fc2b180b50182076c0f081df051a009c120853519c241ec37b8ad104ee0c2407285a90a5e160427380e3068e092406d40e5801e0bcc4cd8de305cd038e0b882e48143014c5bf8a4b01a603040f0802708b2158c670907b0bfa15f48969045014208bc0808489058a2c32029c3d104ce0c6c5bf84231fea15040ed84590402338483d8f8506f23394071805302e20fd4896867703e60bac2b38a891206039442889ed05962622072c1b50db60b4c2d940539fea076c22c8a4b16fe099c2a080270402038c670907b03be158c07284e70e122eec7e981250a3e014a072cce100fe158c1a8835902b1038e03f82fa81a7099c24340cd8ada1c5a03fc07f0ac6033427680e31f4609fc5ef85a922b6034a071c0cd09da13ac2b1834f020e034e1bb8026819b01fc2b1800309d2180404b867b06a616a413f918c80ff01fc24b8c3c80ff034c10281f5040607940668003092a054c0aa813d19c2158c18d91ab157e15c41498bdf04a20ce403f83f700020b7c3d6823f0629034e67091310c01032e09f80cb0ef903466df8a2d04c5033627684e90005032e55f88e9073a234a064c46f1f4228da063c22307823c5c1e48d2081870ef487740a5847e0002050c4fd1f262edc28c409f85b60d9203fc8c3218a22ca03ccdef1bea096466a405b863e0a0a026c05b0ede0132033c04d1f82016e53889ad00ce461c48e805b009a0bc4000879b04a5019e02d90ab0099018e83d8ce10a32017436c405b94e2018c113805b123a01343cd907b0afa3ecc127810080c701344d688d719c2142c2878a7304aa15347d98a391faa0a04530405b942229cc46b89ad12ba0a5c5ed82d10c71013618d8a76808f0c9487c40418396169201fc0d31e9900f6387832f030d004e6ba8ef4800b02e40ed8239006d000676480411d8e10046ca80011cf63b340ea84230a8900060208ec70002104c7644001800a3b34023804d1d82071c0028ecb1d9a0104763808f000237cc157803f19fa00f4066806700c6174c31f86190d1a004c26f8ec8807f013476080051d9a079400082af00b600fc03c863f0d1a077c0ae403f9d9a010476380691d8a3b2401f904a80f33b34211804d1d82001476580011be60abc1568d95012201e40c88e5d03b6030a03cc1c700823b1c04785e10c261bc4764406380c601e2023c0471d9101e67ef806680b70344764404d855e3b341568d9501221502023cecb076a0f2c1df8ec3107a3b12002cecd008e013400282ad02fa33e46ca4005800237cc766800519fa00f406680790b9a063480e80411d8e011c762841700d2023c1568d9500fe389c07081c5023a178402d81db03c239747608327036d01fe76682ad1b2a077c02dc091041d0016002804d055e1baa026c005076a010476380471d8a105c03480011be60abc1f28ec919fa3b3c068803d00f2008c03f85cd0c0e40742a08ec1038e169475e868d03b6077c72e8e2701c606440db81e905f20472002cec300820012023c0411d8e33bc829404180820ab46ca40418082106c76640419d9a3b240208e7b013e00046f980a1008e3b147c185fb211a12741f18e5d042233f2023cecd0082027c000804719fa1afc3dd804d09ce016c09a404d808e33f43dd86bf1d9a010400082b9026a130c82840479d9210540268ec306b601a40508ecd008239ec06880011be6011c1f9868f0eae1734803818d06ea15dc05284dd0572397404580e303860644081816f036e16d47aa842f053213ec7cf40a59d920134761868f0ba6186476680411cf6034404b82af0026030a050c04d1d860ed41db85fb1d89027e766809f00423f1a04fc6ad1d86106c0008df3013e397407182ad1b2a3b2c157900f031e1b4c2f7818d014239ec828849d02de02940e481191c4e04e467e40a1800237cc765809f1cba038c0e1821f1d91027e766805b8966292a029c05d07de0e32026c3691f8e3b3200bc5f70a15004e0008df303be07540ed8e271cf639740c881ea800b07047644001802e000476181b11d91000676480051d8a01347658017055e10541df80010cf219d482b8ae51b2a186c67e8133028a389c73d8463038a004a000c0050002014c026805b07de2e0a02dc0051d8a01347658145035a39ea029c017055e014a000c017055e0004029c3691d8e2ecc11a4001887e3b140008cfd009a3b2c1df805301963652000c43f1d8a013476583bf0002137417b8a49090a1a44803816b1d8e) (ReplayFast.packedGroup 6 0x295c03e88cb118a0e6c524842b110e01bc454829900da012c2b98083116a09cc0da86da810715cc215831705e207ec1ab831d0ba2045c27c801680fb01b4090804a80df01b4025812100de225c03e90c9116901f64658a4900de01f483f86db212215cc036804b0b2223141cd8f8d08121aaa03ec06d0626012c18e80d51ba222d2037cfc1009500d619b859b006a1d82036c04b00da3f0444b406d903e01bc465806d096e22d2037c06d116a207c0258d85112e0354443806f118a4544891406f910e01b445a804b1b0a035444b915d0096361444b806d116a035424b881f01f630c4464837d149101b6025806d092e2924465881f110e01bc46280ff0ae631d4646867c80df01b4025843f05d901b6669804b8636234a013ca5513d2218450581e7086d004e1468027002641ec670851906ce10e2013c9f501ba3ecc2a6857d0a16012c1138ab3138e41f431c8fb5057a23ba009c027051a037400982f31fc601b403e89c5151a28a40418491042a089c19b806f0479020e4e28a8d0af60a3451489f501ba019c21581b50db630da03ec28d01ba3f8c03680270106019c03e85770af226d203ec9f514a63f8c3b38099066e02a427c853b0a163e4c0da822706f2191c83e807d057a1904237912b11c102a605488e10a5602ba054c42b065a40441bc86390d82143a04cca53113a1c742958f40810703743b389f5004e0a3400982f3092208547d08227066e159c83e86391f6a271c03ec2bf057a01bc470406d94a60a3406e8013177a009c10b80c702ae1bac0544027851a009c2878f93045e13fc18e804b00bb09dc188806c804f009c1b387f2804f0a3406e801305e60c74009879b04a6158c025831117be01f42858c3d0ab6050c24c8157029e055404383070106026402e8325113a26842958e151a8e09ec0134099938a0c94514407d80960c441bc831d044e08bc13b808700da0a542a8837f0702019c0648e7d1876012c0d48f8d04960e64434405d9176264c50182811431004e3cd82530002003c02e8f690b2615442a6850b1f26089c03e807f0026012c04ac277010d01fe86585348027004c4e28723145101f61ef83c480bb452c4e440598aee14ac28b405586e21d1a014c5fd004341ec28c83df06ce10e4670400380fe000c25f8b190006014c01484bf00aa158c02c803300421da4123874717be3f4a02cc003097e014c01484b5099a01fc29a8ce120f6017417d838c8053421401440558ac6000c0fb8043062e015402c83cf0a71016603e805900aa000c2b181f7062e010c2cd824914d214e203ec003097e01fc58c805280b3000c25f807f1b8e290c58c8c1880ab000c25f807f09e613dc266853500aa338483d8a431fb233bc2a790ae80ab000c02184bf00fe13cc26684ad017a13dc2b1919903ee0c5c19b831b0a6a1824670907b032a089c67790af013215f431182f313360594207840680a710cc60c4029800612fc03f8fc709e5009e7518dc31c963aec0cb81c50dfa094476f401986f62922001c0e3000600642a5848b0a9a3e4c8868103004e01641bc850b044e154460c84970ac60bcc1188a69048200a4237805301ba21bc73e8a6c80a711bc006858d0d861a2436290910352299c51f8f0914fd00a62b180190a96153428580030916038c7c9910d020608c4120849706f2089c23780dd10fa39f454040278006125c0718019004e06f42a5855109163064534854d0a163e4c7c58103071a00a4072807f0ac611640c3805312ee056416e90a500a9014e00180e30032122c01ec54d2235009e001848b092e038c00c854d0a163e4c7c58103071a00a4007910d0ace1544072807f037a089c118897702b240dc09781dd214602d421a899b176635ca00cc0e30006122c00c8f930206443402c802680530a347e940278006038c00c8029004e122c60c849701ca014c60e85630abe0b0c17940278006122c07180191f263e2c0148103071a142c61f802700a6125c0de8c190ac6157c1b380e50286053c113807f05e60acc14f818b218e00f400680f4807b08841e182e6805300647c980030916038c081838d06ce3e2c61f850b1832125c072807f0ac600a4013855f037a25dc0ac803d053e0156001849701c606f47c9848b02060e341b3850b044e30fc0728073218e455c0068220807b04bc1a48458805300647c980030916038c2858c19092e038c7c580e500fe158c065897707ee056405f855e8033000c24580e30aa6140401e87470032131c16c8230803313f4280825101c6000c2a9803d01ca015403f8029206e056402c848b0ac6156c58681ef03a2125c17990dd063a431c06c80190236292202cc48b23061d1a02ac0030916038c01e87470a02460c001814f026e158c01e84fd00aa0b8c0074055800603ec24580e30e8e089c24b846f1512037473b8a808053000c24580e3007a1d1c11385530ac6156c58684fd03de140427f84f91832125c23780e500fe015402c80370d7a003c55f828700fa256c14d802910f901f603e8a41149a218409189a880fb0a6c01483dd109221b41bd82970659016627e81ef0ab6008c02c83290b1a1b147e2875b004602543a0871705620c2c3a186ee80b302443e180290e0d01563a38501230500f6089807f01ca000c24b855b0a02007401e850f045e016427e825100aa032c08381d104de)) (q (ReplayFast.packedGroup 6 0xc10390cb1f8213fc2ad831100de028c09d80450416012c51b82770721047e27e8534819f11bc03880dd1cfa033c410411d89361a9a08dca371492009c0f88cde823305c4103815881f32adc51a826b14bd035e06b8bb2805b04640b8822700061344146876921ea03e4403831b005a088207cc27f0ed2046487a8171045a08bc14680030ac611842f684310c4204a407c8d0f1cae16a48b8845108de03644f08a5e823300948689130822f158c2658bde800f045c003861e822f0a3411381170232215c428832120fa453c31c4119851a000c08c8a6f13e62a843198a268233089c14681191426059c4f64119851a089c07f82b10c7219047ae864f03f20de483d85d4822f25844a0896b10760e144a540a58bee000c05283c507fe00b2083c227117e2284391888c818701bc0638003020e012c4498175062609842a88fa100e2038c46088e7018623ba083c62f00de031c12a818f020e1764189839904c215447d089a7095208fc6cb867f1a05041e037852b075a041c0378fe30006130c268802c822701bc0638fe31f26154c2ad81070b4e0c1406c85d8818f3f8c08980c70095044e12a80030226130c26883e882270ecc083c2d90a7103f63cd82510a1e1d1c61e805109520684038404d8622167402686d481f714cc2d1408b85e6022a079c9c5059621ca071c0031136026444e40df85022822067c0030132208a052c9a510ba255c51e8a511ea2281a038c00300ce026446a406f8bee1bfc28740698ac60b82030cf8b221a0aa200cc0190b81010627e8f9300d20e1c0378ce1046216040208ce1068e0fdc011806906fe0e1c2f68a6900de018407b807106221f92038c37f0082008c1c385ed0b02158c27e806900de33841a383f714d20184079812d22be08ec74140698082008c2c0856309fa001c1ef859719c20d1c1fb837f070e17b45348069086224d2020c4fd0a1613f403881d7003e3c14037804107d501c686c8f0b1e1e31a42c084fd0ac6148c2db807101be19ca038d07b0a220f8468c83b50a4600041598f0f019e01c47588f851dc62b444c88da92016173430d406981e610a2020c01f1a323c3c02083771e150106067841500d20ed428887550cde40e47ba80a5053e09240b982d501263b8c77a80411ccd02966348a69014a16c406fc091028d029615980df01e603dc71886031ccd022e0458abe811f108c11b408d86264582045c9bb014a23a2044c0031579020e2688f4d001a297a026c0030995006618d808900321cac0718019009a1ce45e7860f0d022064041872d0e9e1ccc769873481070064071804d0e722f3c3078f9b10322f6c89182270e66085439d404d8032000c39d401981f6013438080190116023c0448bcf0c161a5c25187f680330064045808d0106038c3ca87a7185a19443088bcf01f7200c001880c81c70134380408381120c4440c804d01061c0436a84bf10062f3c30680fa811300643d3404d809a2062018c0310295013600c8121009a069c044407d82ee01f2054d075210e189a044c04d01160234398872f05fa15cc39a404d809a022404780a9020e36da054c0a90112013404681071b3902a605480e301fa041c026808b011235f2083c0e309a102a607184d10152023c0448db7009b0134083808b011e0234054827b1cc1041e18c846b009a2ebc7c381070fee022c04784a30d3e194c089877b05fe1d12089c08b011e128c32b86df0d3e194c0468c2d186e1e143b186d10afe3ecc3c041078116023c04687a10fe227d40338fa7185901360d5804d072903f683590b51f9901365d78ff30b3a09d45d7808f011a310c3818c4a8033006402680e5892e334a041cd0f175d013600c800310210066072804d1032006466984910f9212643d880830fb50066669849109320bc4237808b011e041c07e87c700323d8207ec2f119a6126424880fd0d3e194c17f8113061e1a64352846f01160cac893410781fa1a6c33387510e92041c3a6411381fa1a6c33387850f121e04083c16d208a205207ec08b011e2f1c7aa87c6809b039440487f10fbe10bc045808f094a037434f865305fe27d404d87710fbe15d4669846f0116023c21784a70d361a043338499092211a43da804d073a3e3c40a837920f61ff2072c08b011220642b08cd301ca037424c84910fbe1ed402681d30df606747d48caa81cb0394669856101fa3ad40e9810709321be404186f2820f130c26086f481fb0c3c71280fd0fa6334c237808b011203fc0ce860f0d02112463a8499003103f6669874d09321d44041874881cb1e5414680e481f73ec43f440e58e560bfc8418fb10e69038e261859b0729036e43089a9141612dc52a40d584ea43a2069c8c3104e079c47840af815e0372065c0d3019632fc12e8d908197097c06d40c9925a244407e891e817f0ebc7ea90a0817b0c5c6e840afa0fa27d2054c59d072a066c2618a4a8133124404c907b06f211bc7d890911f1a237204ccfc109220264057857308de3ec484880a9017a10ac7c683791f2613e42a684ff0d76164c7d983af052e055c02588a11b9e0f340bc40bd91320c9445b40a98ae616bc36f80bd0b2a02a205ed0f9116d02be44188850922222406180a98932012a04cc49905e212442c9828d0079020e1bd839280fb0a8c8cb406f8a0a1c92036c5810499012e036804b17ae) (ReplayFast.packedGroup 6 0x24424d84550021007601780bb0582000c287822701b2008c3c18a490f861d2c3db847901990066003802f01760b043cd825100060a3410e80b9001e0acc002800b00323e4c2ad854d003a0fb419c8168803b02e419c90dc8033008c04b809100560e0c0f184d71e9a00468ab814301e9001e007800500161e6c001856309fa41ec670831b0b02040c1bc82270022075c08083e107be14cc8688fff0032001c00e855d0492024c25e4019a1a20ed4001818f0032024401181e322a500662f880ec80230a343cd800b000a003c008858109fa41ec2b182c50592006429990d1003e00e48238030807337ac2af82690b96017c2d1401f8016003c18d800319c2089c83d837909fa040c2c0879b0ac60074003401980220b3c16482c519c2007c27e8275044e41ec1bc81030b020c6c15980030ac606f400e822100323074036849b146e01a40ad8a2d073e091200cc563075a157c0828f251dd2392c6a38e1507f60a240e680e100ea006420886e321163d0420b8f46803b013c05581e30039004627e81030b02338483d8003008204040de801f1e2a0fdc020858109fa158c011806d093628dc0348011009e04aa007c28d00160bcc0078005066e266c779401583fe421425e400580161e6c01c80c10172009400a800309a2166c01d86d5000a08bc29a856309fa15f4027403b8636000c2688039017200c4146800b0f3607840ea80b5002a158c01d84fd20f63384081804f044e159c2c0899b05e6093c74280d3081e16bc0b883e50db60dcc7e280ae8077116401cc003021d00160ef80b50f36142c28790b309fe0ec45d981b30009009613f8ce107fd005600a855b04fe142a00ec75f0fb239f43834015800633fc012800309a2085c2ad850b02063e4c2a8855700160a3400a801d0dd600e410c883d0bda31943b4803100e6046a01cc00302c2056422a806908d6126a00ec55b0d1603ac07883d8802b154414680151f66092417940158ab63e4c2a8800b0dd600541778fa10922018200ac55b02060a34001803105e60b1c2f687690239002e001801519fe007401c855b054e1a2c00540398622000c01c40258006023a00ec0030622005400e803b0a6a02ec012403b966600e62118344804b005400182170a6a0304243401d8622000c20f84d9068a02e42a8855b054e1a2c7c981010789005600a850b1f260094005801d0202154418891950a66031200ec015004a002c7c983790a16089c188828d00060f1401c800f007600743b4804504ee005c18283090c5e154465285931f42053c0aa8047009a030c0678edf047e03d2026c62f014a031c1ae80f4808f18bc0238107014a063c06390bd009a015c6cb91a51a05015e12e8cc919ba3a9c66a404d9daa097469a40478006003c02282270186033c2958a49134e037c2bb8046808b0bcc24d8a371e022afa01dc28d00fe00e601280151f26142c2ce80030ac60a7c01c803b0ed20dac1b690df05ba0b340de849b0d421a7201dc333053e201c081850b0b3a0a340018563086200ec185817701ee03bc0748685051e046201dc2770a1500e614f8015012a142a005c79b04a21e6c12781031f261e6c403800a804b00547c9837f0206142c0cd83110f360a340128533007201ec08a85a310260cea01cc039002a009428583111f260dfc081828d0a62176c34581771efe09f478680fa804b00547c9837f0206142c188828d004a14c434585db02ee09dc7bf4025802a0a34012807f002a040c0cd879b100e1a2c01c8183007500e600a8c050006045a012cf9306fe0076081805d0a1500562ad8025010e09dc2a68025002a16742b184fd0ab2156c00e81ed0636428c18891950d16060c05080e901de0a34032804d05e6037408881811bf900762ad84fd004a005400e828d0a9a13fc2ce85630ab2021c0f6831b008a3f042c98fa102ae09dc2878155029e12443a380d70072014417a80cb037201e40cb805880a3026407180dd00fa01c47a88820808b0a341d7879b00060114117850f00a20e2402b849b146e3d346a1839101a1011655f83af0622020417482f301163c0c06d401d89fe13f41d780150ab6009404383110a9a15642ce879b051a000c2b181ed003a0204174800f008a3e8413b84910e8d011655f8a5511e22a4414089c8803b000c117850f063601441c4801d1f422afc52a8a3711e214ac75c401d800608bc287838900ce007426b805106f2037424d8fc1008a2a6421580f2808b11bc00180dd008a03fc0538297134e038c295817a808b216441188690502210a00ac55b004a428c0b28311232a13f427f854d09f215642ce879b051a000c2b1818f002a17240bb8039045e027434583b90a1e07b40de83790daa01447e08fa1034611bc022805900ce2a0c12591210cf9016602c81a1064a038a02cc07d05ea02cc0654045800611bc2878379037a0a3402280fd00b206e403ec099117101661a0865f212244da022c06715061a0c34386450cb60d0451488bb1406016450c402d8006095c2654025851a047c86580b70622156c8ca84ff0ab2066c7e0802d004a12f40c1830308620b5c142402d8622156c8ca8559037a01f434540258ac62f7c188855b232a000c0168025099500b62b1811f051a432c7e08bdf016e000c022849b08a200b428740458a9a16742b184fd0ab207b4060828d016e))) (q (q (ReplayFast.packedGroup 5 0x3e66d80dc801b004c0008015144a43240068011002500360068d850025003600680170032004c007857308ee44943a78aa3055629aa00cc0130afe3ecc00240178002004a006c0131252003454f4015851a24aa009c31b1555004600089be801f00045424005800a295a003c59d011a069a002c0010636297a000c005219a000488f82f1007a164a002cfc1000200a429c4001801600042a98007001e0014287879b06323e1c02a400580021534007800500de001c3cd84fd04a23e84006828d09223f040d08050801f00042a68fb2800f000427e84ff0a0e001c3f98fba800f00040038507044a13f4146845906723f0408940078002154c2a6800704fe1eb47d080030922132a003c0010aa613f42ac828d0ac6010c008800b0026141c0028007002a024c0b28b77001e05fc2d1864b08420d347dd806f01b202a44d340138f36143c1d880d4802300042ac85a7004a12d400084fd083a14d2000c50b04fe3f0400b800300260044005828d1f260de4006879b00323ecc1bf83370afa09443f980050a6a0e7c00083e5003500067d983ef0b1e01440008d1704ba3c5200cc053187e3e2c03183ff097a11640c240178026004400184cb051a00447e08017001600d436a40179f6600b41c7401380260e3c2de40139f26095c00b8e2500161e6c146800308a2115c2fe8fa1017e0944268857f066e19b402585d907d1004600580031f2600447e0846b051a0de400684d1066e00642fe8f6900260dfc3f983ef02a2006e37680ad041a11c41d240138bfa004a00ccfc109320084009c017051a0cdc28582250186039c063401188964002007c4ff0f3610c401b83b10a1d003600580031f82004a003c0dd00160034003828d001e11bc7d0857f13be43244c3400f800627d414689df109e079c229800f081210941d189e704ae27aa007c00313ea079c1dd83251f82261a006c5850636001e005828d000628d44fe80dd0642003400782270a1e0194003846f04f203e2007c32105322adc7c0863c801b002c146800301ba27f451a8321156e2a7443e87cd1501001e003828f0dd5001e00383c5001e001400580030ac6003401984ff0ed242141b58a370022012433684bd0105004651b85e90d4204748ba8162801b001c00883c506f2002c3cd80030cda0a3c00683b107120c6c35a8a37148227a403b895a801b19b4524800f000a002c3cd828d000600dc2f6838d07a6006c1cf8019001a009a00dc01b021245c200cc03f0031006e3148e571ca9006618d8a548023001c00782b3000a002c1468003003600bc05880bb004608741608019010a0074008866d007e1eda008c023012e) (ReplayFast.packedGroup 3 0x33e40a68009000e0cf2006d11f0005002e8668002800b002c002800d1a59002e69f800b1e5d004e0ec8b590679003e0008002800b0f6c002400d879a0012005c3d50009000e00980030026005400b8023003e003401281e7003610dc0058018801b004c006801d0215003600a8027003e008400680130016005c011802500320d0c32f8fc5001d0036014800d003a00c4009402980260054013801f0042005c011800b00320c8400d805b013d009e18d8088804b0c6c43e4023863628d2010c31b1501007e18d8ab6803b0c6c40d401b86362a7200cc31b13f9005e1468015863624d2009c31b1579004648f80ff1059)) (q (ReplayFast.packedGroup 2 0xa3400180dd01ca002c4968925123e001c32180c901362422003c0dd00160042002c0030ede0a346b880e5017a0a440d3905515f2000c072800d0ede02f418b81fb051a0a440d38001208a095411980070e4e002c035824307160cfc0ac810d209a004c002815e800f000c18b81fb017a1dbc146800d19a6) (ReplayFast.packedGroup 1 0x1e000c00090c9139500060008a3080073f04001400180060bc40018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28930 : (runProg 6 (evenMask 217) (s28930,get4 s28930 0) p28930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s28930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4658 u53 53) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z800,(R Z5589 u107 107),Z800,Z800⟩,⟨(R u38 Z1928 38),(R Z6362 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3430,(R Z7147 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1114 88),(R (R Z5784 u53 53) u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2256,(R Z6610 u104 104),Z2256,Z2256⟩,⟨Z3710,(R Z7421 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z460,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z460,Z460⟩,⟨Z1476,(R Z6024 u116 116),Z1476,Z1476⟩,⟨(R u121 Z2542 121),(R Z6813 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7750 u28 28),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨Z641,Z5424,Z641,Z641⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,⟨(R u121 Z3059 121),Z6933,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4375⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4912 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5623 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6410 u28 28),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩,⟨⟨(R Z295 u102 102),(R Z5097 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1276 121),Z5821,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6664 u47 47),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3756,(R Z7484 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5273 u22 22) u53 53) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u63 Z1557 63),Z6070,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u119 Z2657 119),(R Z6851 u104 104),(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨(R Z4162 u84 84),(R (R Z7789 u104 104) u116 116),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z680,Z5447,Z680,Z680⟩,⟨Z1787,Z6234,Z1787,Z1787⟩,⟨(R u126 Z3199 126),(R Z6993 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4956,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z5670,Z928,Z928⟩,⟨Z2151,Z6468,Z2151,Z2151⟩,⟨Z3569,(R Z7281 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),Z5954,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z6718,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3854,(R Z7588 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u76 Z581 76),(R Z5338 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6110,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2949 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R Z7830 u47 47) u116 116),(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨Z705,(R (R Z5484 u53 53) u117 117),Z705,Z705⟩,⟨Z1824,(R Z6276 u104 104),Z1824,Z1824⟩,⟨Z3324,(R Z7032 u116 116),Z3324,Z3324⟩,Z4506⟩⟩,⟨⟨⟨Z88,Z5000,Z88,Z88⟩,⟨(R (R Z991 u24 24) u28 28),(R Z5754 u107 107),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2188,(R Z6554 u28 28),Z2188,Z2188⟩,⟨Z3616,Z7337,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5158 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R Z5992 u28 28),Z1389,Z1389⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6764,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3886,(R Z7643 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u76 Z597 76),(R Z5380 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1669 1),(R Z6152 u104 104),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6897,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4314⟩,⟨⟨(R u71 Z751 71),Z5519,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1848,Z6318,Z1848,Z1848⟩,⟨Z3378,Z7070,Z3378,Z3378⟩,(R (R Z4598 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4667,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z5594 u53 53) u117 117),Z811,Z811⟩,⟨(R u54 (R u38 Z1936 38) 54),Z6374,(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,⟨Z3446,(R Z7156 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5078 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5794 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,Z6632,Z2280,Z2280⟩,⟨Z3716,(R (R Z7451 u28 28) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5216 u22 22) u50 50),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1497,Z6036,Z1497,Z1497⟩,⟨(R (R Z2607 u116 116) u118 118),Z6823,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7755 u28 28),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨Z649,Z5429,Z649,Z649⟩,⟨Z1758,Z6202,Z1758,Z1758⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6939,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4925 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z5633,Z866,Z866⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,⟨Z3505,(R Z7224 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z314 7),(R Z5103 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u90 90),Z5830,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2323,(R (R Z6678 u47 47) u104 104),Z2323,Z2323⟩,⟨Z3762,(R Z7498 u47 47),Z3762,Z3762⟩⟩,⟨⟨(R u76 Z522 76),(R Z5285 u22 22),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1566 63),(R Z6082 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2675,(R Z6858 u104 104),Z2675,Z2675⟩,⟨(R Z4182 u84 84),Z7799,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨Z686,Z5452,Z686,Z686⟩,⟨Z1794,Z6242,Z1794,Z1794⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4964,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R (R (R Z5676 u53 53) u107 107) u117 117),Z942,Z942⟩,⟨(R (R Z2162 u46 46) u58 58),Z6480,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3575,(R Z7288 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z336 7),(R Z5130 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,Z5964,Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R Z6728 u47 47),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3861,(R (R Z7592 u28 28) u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u88 Z1634 88),Z6118,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2953 121),Z6884,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4267 u90 90),(R (R Z7844 u104 104) u116 116),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩,⟨⟨(R u7 Z716 7),Z5492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z6286 u116 116),Z1828,Z1828⟩,⟨Z3339,(R Z7048 u104 104),Z3339,Z3339⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5759 u107 107),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2210 u47 47),(R (R Z6564 u28 28) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3642,(R Z7375 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5163 u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z6000,Z1393,Z1393⟩,⟨Z2484,(R Z6776 u47 47),Z2484,Z2484⟩,⟨(R Z4050 u84 84),(R (R Z7685 u47 47) u116 116),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨Z615,(R (R (R Z5393 u53 53) u90 90) u117 117),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z6162 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6912 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4322⟩,⟨⟨(R Z779 u12 12),Z5530,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1866 u104 104),Z6328,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3386,(R Z7077 u104 104),Z3386,Z3386⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4687 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z5610,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,(R Z6382 u104 104),Z1977,Z1977⟩,⟨Z3456,(R (R Z7165 u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5086 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5800 u107 107),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u76 Z2284 76),(R Z6642 u47 47),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3725,(R Z7466 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5229 u22 22) u50 50),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1535 126),Z6044,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩,⟨(R Z4132 u84 84),(R (R Z7763 u28 28) u47 47),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨Z653,Z5435,Z653,Z653⟩,⟨Z1762,(R Z6214 u104 104),Z1762,Z1762⟩,⟨(R (R Z3118 u116 116) u128 128),Z6946,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4935 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5639 u50 50) u53 53) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),Z6436,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3519,(R (R Z7255 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5841 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z6690 u47 47),Z2334,Z2334⟩,⟨Z3799,(R (R Z7529 u28 28) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1585,(R Z6090 u47 47),Z1585,Z1585⟩,⟨(R (R Z2692 u50 50) u56 56),(R Z6864 u104 104),(R (R Z2692 u50 50) u56 56),(R (R Z2692 u50 50) u56 56)⟩,⟨(R Z4203 u22 22),(R (R Z7810 u104 104) u116 116),(R Z4203 u22 22),(R Z4203 u22 22)⟩⟩,⟨⟨Z695,(R (R Z5469 u53 53) u117 117),Z695,Z695⟩,⟨(R Z1816 u107 107),(R Z6254 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7017 u104 104),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,Z4483⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4977,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5688,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2173,(R Z6534 u28 28),Z2173,Z2173⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,Z5972,Z1376,Z1376⟩,⟨(R (R Z2448 u107 107) u127 127),Z6741,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3866,(R Z7602 u47 47),Z3866,Z3866⟩⟩,⟨⟨(R u76 Z589 76),(R Z5355 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u88 Z1643 88),Z6134,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u71 Z736 71),Z5509,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1832,Z6298,Z1832,Z1832⟩,⟨Z3353,Z7059,Z3353,Z3353⟩,Z4572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5768 u50 50),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2243,(R Z6584 u104 104),Z2243,Z2243⟩,⟨Z3649,(R (R Z7390 u104 104) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z427 65),(R Z5176 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),Z6008,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2503 u128 128),(R Z6790 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z4074,(R Z7737 u28 28),Z4074,Z4074⟩⟩,⟨⟨Z625,(R (R Z5406 u50 50) u90 90),Z625,Z625⟩,⟨(R u65 Z1700 65),Z6174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6920,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4343⟩,⟨⟨Z788,(R (R Z5562 u53 53) u117 117),Z788,Z788⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6338 u47 47),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3413,(R Z7093 u116 116),Z3413,Z3413⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4715 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5618 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R Z6392 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3472,Z7179,Z3472,Z3472⟩⟩,⟨⟨(R Z268 u22 22),(R Z5092 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u57 Z1242 57),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2288 76),(R Z6654 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3735,(R Z7474 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z509,(R (R (R Z5254 u22 22) u53 53) u117 117),Z509,Z509⟩,⟨(R u126 Z1546 126),Z6056,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2635 u55 55),(R (R Z6846 u28 28) u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨(R Z4150 u84 84),(R Z7779 u47 47),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5439 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1767,(R Z6222 u47 47),Z1767,Z1767⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6969 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4414⟩⟩,⟨⟨⟨Z35,(R (R (R Z4948 u53 53) u90 90) u117 117),Z35,Z35⟩,⟨Z917,Z5665,Z917,Z917⟩,⟨(R u121 Z2126 121),(R Z6454 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3563,(R Z7273 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5118 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1355,Z1355⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,⟨Z3833,(R Z7562 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5321 u50 50) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6102,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2941 57),(R Z6869 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4227 u22 22),(R (R Z7824 u47 47) u104 104),(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩,⟨⟨Z701,(R (R (R Z5477 u53 53) u107 107) u117 117),Z701,Z701⟩,⟨Z1820,Z6262,Z1820,Z1820⟩,⟨Z3319,(R Z7025 u116 116),Z3319,Z3319⟩,(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4995,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5696 u50 50),Z973,Z973⟩,⟨Z2183,(R Z6546 u28 28),Z2183,Z2183⟩,⟨Z3611,(R Z7302 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5151 u50 50) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,Z5980,Z1381,Z1381⟩,⟨(R (R Z2452 u107 107) u127 127),Z6757,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3881,(R (R Z7625 u104 104) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1659,Z6144,Z1659,Z1659⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u71 Z745 71),Z5514,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R Z6310 u28 28),Z1836,Z1836⟩,⟨Z3372,Z7064,Z3372,Z3372⟩,Z4584⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5045 u50 50),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1104 88),(R Z5774 u50 50),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2248,(R Z6594 u116 116),Z2248,Z2248⟩,⟨Z3691,(R Z7409 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z436,(R Z5185 u84 84),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),Z6016,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R Z6801 u104 104),Z2507,Z2507⟩,⟨(R Z4087 u107 107),(R Z7742 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z632,Z5419,Z632,Z632⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R u57 Z3033 57),(R Z6927 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4362⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6350,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3424,(R Z7128 u28 28),Z3424,Z3424⟩,(R (R Z4636 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4659 u53 53) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z5591,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u54 (R u38 Z1930 38) 54),Z6366,(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨Z3441,(R Z7149 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z5073 u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1116 88),(R Z5789 u107 107),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2259,Z6614,Z2259,Z2259⟩,⟨Z3712,Z7427,Z3712,Z3712⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5206 u22 22) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,Z6030,Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R Z6815 u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4108 u53 53) u117 117),(R (R Z7751 u28 28) u47 47),(R (R Z4108 u53 53) u117 117),(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨Z644,(R Z5425 u50 50),Z644,Z644⟩,⟨Z1752,(R Z6196 u28 28),Z1752,Z1752⟩,⟨(R (R Z3069 u107 107) u127 127),Z6934,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4914 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z5625,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6412 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3500,(R Z7197 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5098 u53 53) u84 84) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5823 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6666 u116 116),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3758,(R (R Z7486 u47 47) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R Z518 u12 12),(R Z5275 u22 22),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1558,Z6074,Z1558,Z1558⟩,⟨(R u119 Z2658 119),(R Z6853 u47 47),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨(R (R Z4166 u50 50) u84 84),(R Z7791 u47 47),(R (R Z4166 u50 50) u84 84),(R (R Z4166 u50 50) u84 84)⟩⟩,⟨⟨Z682,(R Z5448 u50 50),Z682,Z682⟩,⟨Z1788,Z6236,Z1788,Z1788⟩,⟨(R u126 Z3205 126),(R Z6995 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4959,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z5673 u107 107),Z938,Z938⟩,⟨(R (R Z2157 u46 46) u58 58),Z6472,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3570,(R Z7283 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5125 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1368,Z5956,Z1368,Z1368⟩,⟨(R u126 Z2384 126),Z6719,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3858,(R Z7589 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u76 Z582 76),(R Z5340 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6112,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2950 121),(R Z6878 u47 47),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4260 u90 90),(R (R Z7835 u104 104) u116 116),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩,⟨⟨(R u7 Z707 7),Z5486,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,Z6278,Z1825,Z1825⟩,⟨Z3326,(R (R Z7034 u47 47) u116 116),Z3326,Z3326⟩,Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5017 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5755 u50 50) u107 107),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2198,(R (R Z6558 u28 28) u47 47),Z2198,Z2198⟩,⟨Z3618,(R Z7353 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6771,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3918,(R (R Z7650 u28 28) u116 116),Z3918,Z3918⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5382 u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1672 1),Z6154,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6898 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4315⟩,⟨⟨Z754,(R Z5526 u50 50),Z754,Z754⟩,⟨Z1853,Z6322,Z1853,Z1853⟩,⟨Z3382,Z7073,Z3382,Z3382⟩,(R (R Z4600 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4668,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z5596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1937 38),Z6376,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3451,(R Z7158 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5081 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5796 u50 50) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),(R Z6634 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3718,Z7454,Z3718,Z3718⟩⟩,⟨⟨Z473,(R (R (R Z5218 u22 22) u53 53) u117 117),Z473,Z473⟩,⟨Z1498,Z6038,Z1498,Z1498⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6826 u47 47),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R Z7757 u28 28) u116 116),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨Z650,Z5431,Z650,Z650⟩,⟨(R Z1759 u102 102),Z6206,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6941 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4928 u22 22) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5634 u53 53) u117 117),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u57 Z2086 57),Z6428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3510,(R Z7233 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5106 u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5833 u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2325,(R (R Z6680 u47 47) u104 104),Z2325,Z2325⟩,⟨Z3763,(R Z7522 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1574,(R Z6084 u104 104),Z1574,Z1574⟩,⟨Z2676,Z6859,Z2676,Z2676⟩,⟨(R (R Z4191 u22 22) u90 90),(R Z7801 u116 116),(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨Z687,Z5465,Z687,Z687⟩,⟨Z1797,Z6244,Z1797,Z1797⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z7004 u104 104),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4969,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5678 u107 107),Z943,Z943⟩,⟨Z2164,(R Z6484 u47 47),Z2164,Z2164⟩,⟨Z3579,(R (R Z7290 u47 47) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z338 7),(R Z5131 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5966,Z1373,Z1373⟩,⟨(R Z2396 u102 102),(R Z6729 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3862,(R Z7593 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u76 Z586 76),(R Z5350 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u88 Z1637 88),Z6120,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2954 121),Z6885,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4268 u90 90),(R (R (R Z7846 u47 47) u104 104) u116 116),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R Z6288 u116 116),Z1829,Z1829⟩,⟨Z3341,Z7054,Z3341,Z3341⟩,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5762 u50 50),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2212 u47 47),Z6572,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3644,(R Z7378 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5172 u50 50) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),Z6002,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2487,Z6779,Z2487,Z2487⟩,⟨(R Z4052 u84 84),(R Z7734 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z618,(R Z5395 u90 90),Z618,Z618⟩,⟨(R u65 Z1694 65),(R Z6164 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3020 57),(R Z6915 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4330⟩,⟨⟨(R Z780 u12 12),(R (R Z5547 u53 53) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6330 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3388,Z7078,Z3388,Z3388⟩,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4688 u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R (R Z5613 u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),(R Z6384 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3469,(R Z7168 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5088 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R (R Z5802 u50 50) u107 107),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2285,(R Z6644 u47 47),Z2285,Z2285⟩,⟨Z3727,(R Z7469 u104 104),Z3727,Z3727⟩⟩,⟨⟨Z484,(R (R (R Z5231 u22 22) u53 53) u117 117),Z484,Z484⟩,⟨(R u126 Z1536 126),Z6046,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2616,(R (R Z6843 u28 28) u104 104),Z2616,Z2616⟩,⟨(R Z4136 u84 84),(R (R Z7764 u28 28) u116 116),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨Z654,Z5436,Z654,Z654⟩,⟨(R Z1763 u102 102),(R Z6216 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6957 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4406 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4939 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5645,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z6438 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3521,(R Z7260 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z319 71),(R Z5113 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z5843 u53 53) u117 117),Z1341,Z1341⟩,⟨Z2336,(R Z6694 u116 116),Z2336,Z2336⟩,⟨Z3800,(R Z7547 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1591,(R Z6092 u47 47),Z1591,Z1591⟩,⟨(R u120 (R u119 Z2857 119) 120),Z6865,(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,⟨(R Z4215 u22 22),(R Z7813 u116 116),(R Z4215 u22 22),(R Z4215 u22 22)⟩⟩,⟨⟨Z696,Z5471,Z696,Z696⟩,⟨(R Z1817 u107 107),(R Z6256 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7020 u116 116),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4979,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z5689 u53 53) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2175,(R Z6536 u28 28),Z2175,Z2175⟩,⟨Z3596,Z7298,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z361 71),(R Z5136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1377,Z5974,Z1377,Z1377⟩,⟨(R Z2449 u107 107),(R Z6743 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3868,(R Z7613 u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u76 Z590 76),(R Z5356 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u88 Z1646 88),Z6136,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u121 Z2958 121),Z6889,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u71 Z739 71),Z5511,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1833,Z6300,Z1833,Z1833⟩,⟨Z3355,Z7060,Z3355,Z3355⟩,(R (R Z4575 u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,Z5037,Z141,Z141⟩,⟨(R Z1074 u117 117),Z5769,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2244,Z6586,Z2244,Z2244⟩,⟨Z3651,(R Z7393 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6010 u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6791 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z4075,(R (R Z7738 u28 28) u47 47),Z4075,Z4075⟩⟩,⟨⟨Z626,(R (R (R Z5408 u53 53) u90 90) u117 117),Z626,Z626⟩,⟨(R u65 Z1701 65),Z6176,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6923,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4350⟩,⟨⟨(R u76 Z790 76),Z5564,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1871,(R Z6340 u47 47),Z1871,Z1871⟩,⟨Z3415,(R Z7097 u28 28),Z3415,Z3415⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4716 u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5619 u50 50) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),(R Z6394 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3475,(R Z7183 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z287,(R (R Z5093 u84 84) u107 107),Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z5809 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u107 107),(R Z6656 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3737,(R Z7477 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z512,(R (R Z5268 u22 22) u107 107),Z512,Z512⟩,⟨(R Z1547 u90 90),(R Z6062 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u119 Z2651 119),Z6848,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨(R Z4152 u84 84),(R Z7780 u116 116),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5441,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1770,(R Z6224 u47 47),Z1770,Z1770⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6976,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4950 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,(R Z5666 u50 50),Z919,Z919⟩,⟨(R u121 Z2128 121),(R Z6456 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3564,(R Z7275 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z326 71),(R Z5120 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5855 u50 50),Z1358,Z1358⟩,⟨Z2346,Z6715,Z2346,Z2346⟩,⟨Z3835,(R (R Z7564 u47 47) u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6104,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2945 57),(R Z6871 u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4231 u22 22) u50 50),(R (R Z7825 u104 104) u116 116),(R (R Z4231 u22 22) u50 50),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨Z702,(R Z5479 u107 107),Z702,Z702⟩,⟨Z1821,Z6268,Z1821,Z1821⟩,⟨Z3321,(R Z7027 u104 104),Z3321,Z3321⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4996 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R (R Z5698 u53 53) u117 117),Z974,Z974⟩,⟨Z2185,(R Z6548 u28 28),Z2185,Z2185⟩,⟨Z3613,Z7303,Z3613,Z3613⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5152 u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1384,Z5982,Z1384,Z1384⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6759 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3882,(R Z7627 u47 47),Z3882,Z3882⟩⟩,⟨⟨(R u76 Z594 76),(R Z5361 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1663 1),Z6146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5515 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,(R Z6312 u28 28),Z1837,Z1837⟩,⟨Z3373,(R Z7066 u116 116),Z3373,Z3373⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨Z164,(R (R Z5047 u53 53) u117 117),Z164,Z164⟩,⟨(R u88 Z1105 88),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2250,(R Z6596 u116 116),Z2250,Z2250⟩,⟨Z3696,(R Z7413 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z440,(R (R (R Z5188 u53 53) u84 84) u117 117),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6018 u47 47),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),(R Z6803 u47 47),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z4095,(R (R Z7743 u28 28) u104 104),Z4095,Z4095⟩⟩,⟨⟨Z635,Z5421,Z635,Z635⟩,⟨(R u38 Z1723 38),Z6184,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z3034 57),Z6928,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4371⟩,⟨⟨(R u76 Z796 76),Z5579,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1923 u117 117),Z6352,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3425,(R (R Z7132 u28 28) u104 104),Z3425,Z3425⟩,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4660 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R Z5592 u50 50),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1931 38),Z6368,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3443,(R Z7153 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z5075 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u118 118),(R (R Z5790 u50 50) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2264 u12 12),(R Z6620 u47 47),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3713,(R Z7444 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z462 u12 12),(R Z5212 u22 22),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1495,Z6032,Z1495,Z1495⟩,⟨(R u121 Z2548 121),Z6821,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4114,(R (R Z7752 u28 28) u116 116),Z4114,Z4114⟩⟩,⟨⟨Z646,Z5426,Z646,Z646⟩,⟨Z1753,Z6198,Z1753,Z1753⟩,⟨Z3071,Z6937,Z3071,Z3071⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5626 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z2041 38),Z6416,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3501,(R Z7199 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z304 7),(R Z5100 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6668 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3759,(R Z7491 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z519,(R (R (R Z5279 u22 22) u50 50) u107 107),Z519,Z519⟩,⟨(R u63 Z1560 63),Z6076,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2663 u116 116),(R Z6854 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4170 u84 84),(R (R Z7794 u47 47) u116 116),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨Z683,Z5449,Z683,Z683⟩,⟨Z1789,Z6238,Z1789,Z1789⟩,⟨(R u126 Z3206 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4960 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R (R Z5674 u50 50) u107 107),Z940,Z940⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6476 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3572,(R (R Z7285 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z334,(R Z5128 u84 84),Z334,Z334⟩,⟨Z1369,Z5958,Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z6722,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3859,(R Z7590 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u76 Z583 76),(R Z5342 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z6114,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u121 Z2951 121),(R Z6879 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4263 u90 90),(R Z7838 u116 116),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R u7 Z710 7),Z5489,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,Z6280,Z1826,Z1826⟩,⟨Z3333,Z7037,Z3333,Z3333⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5756 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2204,(R (R Z6560 u28 28) u47 47),Z2204,Z2204⟩,⟨Z3619,(R (R Z7357 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5160 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z5996,Z1391,Z1391⟩,⟨(R (R Z2480 u46 46) u64 64),Z6772,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3927,(R Z7668 u104 104),Z3927,Z3927⟩⟩,⟨⟨Z599,(R (R Z5383 u90 90) u107 107),Z599,Z599⟩,⟨(R u1 Z1675 1),(R Z6158 u47 47),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4316⟩,⟨⟨Z758,Z5527,Z758,Z758⟩,⟨Z1859,Z6324,Z1859,Z1859⟩,⟨Z3384,Z7074,Z3384,Z3384⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5608 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u54 (R u38 Z1940 38) 54),Z6378,(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨Z3452,(R Z7161 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5083 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5797 u107 107),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2282,(R Z6636 u104 104),Z2282,Z2282⟩,⟨Z3719,(R Z7458 u47 47),Z3719,Z3719⟩⟩,⟨⟨(R u76 Z477 76),(R Z5220 u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1499,Z6040,Z1499,Z1499⟩,⟨(R Z2611 u118 118),(R Z6839 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R (R Z4128 u84 84) u90 90),(R (R Z7759 u28 28) u104 104),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z651,Z5433,Z651,Z651⟩,⟨(R Z1760 u102 102),Z6208,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6942,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4931 u22 22) u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5636,Z897,Z897⟩,⟨(R u57 Z2089 57),(R Z6432 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3512,(R Z7248 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z316 7),(R Z5107 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5838 u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2330,(R (R Z6682 u104 104) u116 116),Z2330,Z2330⟩,⟨Z3789,(R Z7524 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z531,(R (R Z5292 u22 22) u50 50),Z531,Z531⟩,⟨Z1580,Z6086,Z1580,Z1580⟩,⟨Z2686,(R Z6860 u47 47),Z2686,Z2686⟩,⟨(R Z4195 u22 22),(R Z7808 u104 104),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩,⟨⟨Z689,Z5466,Z689,Z689⟩,⟨(R Z1813 u107 107),Z6246,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7013 u47 47),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4970 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5685,Z958,Z958⟩,⟨Z2167,(R Z6486 u116 116),Z2167,Z2167⟩,⟨Z3589,Z7293,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5132 u50 50) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,Z5968,Z1374,Z1374⟩,⟨Z2429,Z6732,Z2429,Z2429⟩,⟨Z3863,(R (R Z7594 u28 28) u47 47),Z3863,Z3863⟩⟩,⟨⟨(R u76 Z587 76),(R Z5353 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1638,Z6122,Z1638,Z1638⟩,⟨(R u121 Z2955 121),Z6886,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4275 u90 90),(R (R Z7849 u47 47) u116 116),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩,⟨⟨(R u7 Z722 7),Z5501,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z6294,Z1830,Z1830⟩,⟨Z3351,Z7055,Z3351,Z3351⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z5764 u53 53) u117 117),Z1054,Z1054⟩,⟨Z2213,Z6576,Z2213,Z2213⟩,⟨Z3645,(R Z7381 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z422 65),(R Z5173 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z6004,Z1427,Z1427⟩,⟨Z2493,Z6780,Z2493,Z2493⟩,⟨(R Z4056 u22 22),(R Z7735 u28 28),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩,⟨⟨Z620,(R (R (R Z5399 u53 53) u90 90) u117 117),Z620,Z620⟩,⟨(R u65 Z1695 65),Z6170,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4334 u107 107)⟩,⟨⟨(R Z783 u12 12),Z5549,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1868 u116 116),(R Z6332 u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3390,(R Z7079 u47 47),Z3390,Z3390⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4695 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5615,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z6386,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3470,(R (R Z7170 u47 47) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5089 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1235,Z1235⟩,⟨(R u76 Z2286 76),(R Z6646 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3729,(R Z7471 u47 47),Z3729,Z3729⟩⟩,⟨⟨(R Z491 u90 90),(R Z5233 u22 22),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),Z6050,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,(R Z6844 u28 28),Z2623,Z2623⟩,⟨(R Z4140 u84 84),(R (R (R Z7766 u28 28) u47 47) u116 116),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z657,(R Z5437 u50 50),Z657,Z657⟩,⟨(R Z1764 u102 102),Z6218,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4940 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5648 u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6440 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3522,(R Z7262 u47 47),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z320 71),(R Z5115 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1352,Z5845,Z1352,Z1352⟩,⟨Z2342,(R Z6696 u116 116),Z2342,Z2342⟩,⟨Z3823,(R (R Z7559 u104 104) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1600 u87 87),(R Z6094 u116 116),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127),(R Z6866 u47 47),(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127),(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127)⟩,⟨(R (R Z4219 u22 22) u107 107),(R Z7821 u116 116),(R (R Z4219 u22 22) u107 107),(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨Z699,(R Z5474 u107 107),Z699,Z699⟩,⟨Z1818,Z6258,Z1818,Z1818⟩,⟨Z3317,(R Z7022 u104 104),Z3317,Z3317⟩,Z4487⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4987 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5691,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2177,(R Z6538 u28 28),Z2177,Z2177⟩,⟨Z3609,Z7299,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5148 u84 84) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1378,Z5976,Z1378,Z1378⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6745 u47 47),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3875,(R Z7615 u47 47),Z3875,Z3875⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5357 u50 50) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u88 Z1649 88),Z6138,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2959 121),(R Z6891 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5512 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,Z6302,Z1834,Z1834⟩,⟨Z3357,Z7061,Z3357,Z3357⟩,(R (R Z4576 u53 53) u117 117)⟩⟩,⟨⟨⟨Z160,(R (R Z5038 u53 53) u117 117),Z160,Z160⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5770 u53 53) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2245,Z6588,Z2245,Z2245⟩,⟨Z3689,Z7398,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5181 u50 50) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z6012 u104 104),Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6796 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z4083,(R (R Z7739 u28 28) u116 116),Z4083,Z4083⟩⟩,⟨⟨Z628,(R (R (R Z5413 u53 53) u90 90) u117 117),Z628,Z628⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6924,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4352⟩,⟨⟨(R u76 Z791 76),(R (R Z5568 u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6342 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3418,(R Z7104 u47 47),Z3418,Z3418⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4905 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5620 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6396 u116 116),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3489,Z7189,Z3489,Z3489⟩⟩,⟨⟨Z290,(R Z5095 u84 84),Z290,Z290⟩,⟨(R u57 Z1250 57),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,Z6658,Z2295,Z2295⟩,⟨Z3739,(R Z7479 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R Z514 u12 12),(R Z5270 u22 22),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨(R u119 Z2652 119),Z6849,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7787 u104 104),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5444,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1773,(R Z6226 u116 116),Z1773,Z1773⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6979 u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5667,Z922,Z922⟩,⟨(R Z2131 u107 107),Z6460,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3566,(R Z7276 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5121 u50 50) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5858 u50 50) u53 53) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,Z6716,Z2347,Z2347⟩,⟨Z3837,(R Z7568 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5331 u90 90) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6106,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2947 57),(R Z6874 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4232 u22 22) u50 50),(R Z7827 u47 47),(R (R Z4232 u22 22) u50 50),(R (R Z4232 u22 22) u50 50)⟩⟩,⟨⟨Z703,Z5481,Z703,Z703⟩,⟨Z1822,Z6272,Z1822,Z1822⟩,⟨Z3322,(R (R Z7029 u104 104) u116 116),Z3322,Z3322⟩,(R (R Z4498 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4997,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5700,Z980,Z980⟩,⟨Z2186,(R (R Z6550 u28 28) u104 104),Z2186,Z2186⟩,⟨Z3614,(R Z7322 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z5153 u53 53) u84 84) u117 117),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1386,Z5984,Z1386,Z1386⟩,⟨Z2454,(R Z6761 u47 47),Z2454,Z2454⟩,⟨Z3883,(R Z7628 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u76 Z595 76),(R Z5375 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1666 1),Z6148,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5516,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,Z6314,Z1838,Z1838⟩,⟨Z3375,Z7068,Z3375,Z3375⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5052 u53 53) u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1108,(R Z5777 u50 50),Z1108,Z1108⟩,⟨Z2253,Z6602,Z2253,Z2253⟩,⟨Z3707,Z7416,Z3707,Z3707⟩⟩,⟨⟨Z450,(R (R Z5198 u22 22) u90 90),Z450,Z450⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6020 u47 47),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4102,(R (R Z7746 u28 28) u116 116),Z4102,Z4102⟩⟩,⟨⟨Z637,(R Z5422 u107 107),Z637,Z637⟩,⟨Z1740,Z6186,Z1740,Z1740⟩,⟨(R u121 Z3046 121),(R Z6929 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4372⟩,⟨⟨(R u76 Z797 76),(R (R Z5582 u53 53) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u38 Z1925 38),Z6354,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3427,(R (R Z7134 u28 28) u47 47),Z3427,Z3427⟩,(R Z4651 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,Z5593,Z808,Z808⟩,⟨(R u54 (R u38 Z1934 38) 54),Z6370,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨Z3445,(R Z7155 u47 47),Z3445,Z3445⟩⟩,⟨⟨Z194,(R (R Z5076 u84 84) u90 90),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R (R Z5792 u53 53) u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2279,(R Z6622 u116 116),Z2279,Z2279⟩,⟨Z3715,(R Z7446 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5213 u22 22) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1496,Z6034,Z1496,Z1496⟩,⟨Z2596,Z6822,Z2596,Z2596⟩,⟨Z4116,(R (R Z7754 u28 28) u104 104),Z4116,Z4116⟩⟩,⟨⟨Z647,(R (R Z5427 u53 53) u117 117),Z647,Z647⟩,⟨Z1754,Z6200,Z1754,Z1754⟩,⟨(R (R Z3092 u58 58) u64 64),Z6938,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4919 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5630,Z864,Z864⟩,⟨(R Z2055 u56 56),Z6422,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3503,(R Z7217 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z306 7),(R Z5102 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R Z5826 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6674 u104 104),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3760,(R Z7496 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1564,Z6078,Z1564,Z1564⟩,⟨Z2674,Z6856,Z2674,Z2674⟩,⟨(R (R (R Z4176 u53 53) u84 84) u117 117),(R Z7798 u104 104),(R (R (R Z4176 u53 53) u84 84) u117 117),(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩,⟨⟨Z685,(R (R Z5450 u53 53) u117 117),Z685,Z685⟩,⟨Z1790,Z6240,Z1790,Z1790⟩,⟨(R u126 Z3209 126),(R Z6997 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4962 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R Z5675 u107 107),Z941,Z941⟩,⟨(R (R Z2161 u46 46) u58 58),Z6478,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3574,(R Z7287 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5129 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨(R u126 Z2390 126),(R Z6726 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3860,(R Z7591 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5343 u90 90) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6116,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2952 121),(R (R Z6881 u47 47) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4266 u90 90),(R (R Z7840 u47 47) u116 116),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5490 u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R Z6284 u47 47),Z1827,Z1827⟩,⟨Z3337,Z7038,Z3337,Z3337⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5757 u53 53) u107 107) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2209,(R (R Z6562 u28 28) u116 116),Z2209,Z2209⟩,⟨Z3620,(R (R Z7360 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z5998,Z1392,Z1392⟩,⟨Z2481,Z6773,Z2481,Z2481⟩,⟨Z3967,(R Z7671 u116 116),Z3967,Z3967⟩⟩,⟨⟨Z609,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z6160 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3018,Z6901,Z3018,Z3018⟩,Z4318⟩,⟨⟨Z774,(R (R Z5528 u53 53) u117 117),Z774,Z774⟩,⟨(R (R Z1865 u104 104) u116 116),Z6326,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩,(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5609,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 (R u38 Z1943 38) 54),Z6380,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨Z3454,(R Z7163 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u76 Z2283 76),Z6638,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3722,(R Z7465 u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5226 u22 22) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1530 126),Z6042,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6840 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨(R Z4130 u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨Z652,(R Z5434 u107 107),Z652,Z652⟩,⟨(R Z1761 u102 102),Z6212,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z3107,(R Z6944 u116 116),Z3107,Z3107⟩,(R Z4397 u50 50)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z5638 u50 50),Z909,Z909⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3517,(R (R Z7254 u28 28) u47 47),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5109 u50 50) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5839 u50 50) u53 53) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,(R (R Z6684 u104 104) u116 116),Z2332,Z2332⟩,⟨Z3792,(R (R Z7528 u28 28) u47 47),Z3792,Z3792⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5294 u22 22) u53 53) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1582,Z6088,Z1582,Z1582⟩,⟨(R (R Z2689 u50 50) u56 56),(R Z6861 u116 116),(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,⟨(R Z4199 u22 22),(R (R Z7809 u47 47) u104 104),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩,⟨⟨Z691,(R Z5467 u50 50),Z691,Z691⟩,⟨(R Z1815 u107 107),Z6248,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7014 u116 116),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4975 u53 53) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5687 u50 50),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2171,(R Z6488 u116 116),Z2171,Z2171⟩,⟨Z3591,Z7294,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z341 7),(R Z5133 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5970,Z1375,Z1375⟩,⟨Z2431,Z6733,Z2431,Z2431⟩,⟨Z3864,(R (R Z7595 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5354 u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u88 Z1640 88),(R Z6130 u28 28),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5504 u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,Z6296,Z1831,Z1831⟩,⟨Z3352,Z7056,Z3352,Z3352⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5032 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5766,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2242,Z6580,Z2242,Z2242⟩,⟨Z3647,(R Z7388 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),Z6006,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6788 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z4068,(R (R Z7736 u28 28) u104 104),Z4068,Z4068⟩⟩,⟨⟨Z621,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z621,Z621⟩,⟨(R u65 Z1698 65),Z6172,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4342⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6334,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3412,(R Z7092 u47 47),Z3412,Z3412⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4696 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5617 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z6390 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3471,Z7173,Z3471,Z3471⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5805 u50 50) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2287 76),(R Z6648 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3733,(R Z7472 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z493,(R (R (R Z5243 u22 22) u53 53) u117 117),Z493,Z493⟩,⟨(R u126 Z1542 126),Z6052,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2634 u55 55),(R (R Z6845 u28 28) u47 47),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨(R Z4142 u84 84),(R Z7777 u104 104),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z663,Z5438,Z663,Z663⟩,⟨Z1765,Z6220,Z1765,Z1765⟩,⟨(R Z3121 u116 116),(R Z6968 u47 47),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4943 u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5663 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z6444 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3525,(R Z7269 u47 47),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z322 71),(R Z5117 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1353,(R (R Z5848 u53 53) u117 117),Z1353,Z1353⟩,⟨Z2344,(R (R Z6704 u47 47) u116 116),Z2344,Z2344⟩,⟨Z3830,(R Z7561 u47 47),Z3830,Z3830⟩⟩,⟨⟨(R u76 Z576 76),(R Z5315 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6096 u116 116),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2940 57),(R Z6867 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4224 u22 22),(R Z7823 u104 104),(R Z4224 u22 22),(R Z4224 u22 22)⟩⟩,⟨⟨Z700,(R Z5476 u107 107),Z700,Z700⟩,⟨Z1819,Z6260,Z1819,Z1819⟩,⟨Z3318,(R Z7024 u47 47),Z3318,Z3318⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4989,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5694 u50 50) u53 53) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2180,(R Z6542 u28 28),Z2180,Z2180⟩,⟨Z3610,Z7300,Z3610,Z3610⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5150 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1379,Z5978,Z1379,Z1379⟩,⟨(R Z2451 u127 127),(R Z6746 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3880,(R Z7616 u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u76 Z592 76),(R Z5358 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1655 u128 128),Z6142,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2960 121),Z6892,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u71 Z742 71),Z5513,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,Z6304,Z1835,Z1835⟩,⟨Z3359,(R Z7063 u104 104),Z3359,Z3359⟩,Z4582⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5043 u50 50) u53 53) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1103 88),Z5772,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2247,(R Z6592 u47 47),Z2247,Z2247⟩,⟨Z3690,Z7404,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5183 u53 53) u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z6014,Z1461,Z1461⟩,⟨(R (R Z2506 u104 104) u128 128),Z6799,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨(R Z4086 u107 107),(R Z7741 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z631,Z5418,Z631,Z631⟩,⟨(R u65 Z1704 65),Z6180,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3032 57),Z6925,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨Z794,Z5570,Z794,Z794⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6344 u116 116),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3422,(R Z7105 u116 116),Z3422,Z3422⟩,(R (R Z4635 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4909 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z6404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3495,Z7193,Z3495,Z3495⟩⟩,⟨⟨Z294,(R (R Z5096 u50 50) u84 84),Z294,Z294⟩,⟨(R u121 Z1274 121),(R Z5817 u50 50),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6660,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3741,(R (R Z7481 u104 104) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5271 u22 22) u50 50),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1554,Z6068,Z1554,Z1554⟩,⟨(R u119 Z2656 119),Z6850,(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨(R Z4160 u84 84),(R (R Z7788 u47 47) u104 104),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩,⟨⟨Z679,(R Z5445 u107 107),Z679,Z679⟩,⟨Z1779,(R Z6228 u116 116),Z1779,Z1779⟩,⟨(R u126 Z3198 126),(R Z6992 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5668 u53 53) u117 117),Z926,Z926⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨Z3568,(R Z7278 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z329 71),(R Z5122 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5864 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6717,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3840,(R Z7575 u47 47),Z3840,Z3840⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6875 u47 47) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4236 u22 22),(R Z7828 u116 116),(R Z4236 u22 22),(R Z4236 u22 22)⟩⟩,⟨⟨Z704,(R Z5482 u50 50),Z704,Z704⟩,⟨Z1823,(R Z6274 u104 104),Z1823,Z1823⟩,⟨Z3323,(R Z7031 u47 47),Z3323,Z3323⟩,(R (R Z4500 u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,(R (R Z4998 u53 53) u117 117),Z87,Z87⟩,⟨Z986,(R (R Z5703 u53 53) u117 117),Z986,Z986⟩,⟨Z2187,(R (R Z6552 u28 28) u104 104),Z2187,Z2187⟩,⟨Z3615,(R Z7329 u47 47),Z3615,Z3615⟩⟩,⟨⟨Z387,(R Z5155 u84 84),Z387,Z387⟩,⟨Z1388,(R Z5990 u28 28),Z1388,Z1388⟩,⟨Z2472,(R Z6762 u116 116),Z2472,Z2472⟩,⟨Z3885,(R (R Z7630 u47 47) u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5378 u53 53) u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1668 1),(R Z6150 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2964 121),(R Z6896 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u71 Z749 71),(R (R Z5517 u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,Z6316,Z1846,Z1846⟩,⟨Z3376,Z7069,Z3376,Z3376⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5064 u22 22) u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1113 88),(R (R Z5779 u53 53) u117 117),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2254,Z6606,Z2254,Z2254⟩,⟨Z3708,(R Z7420 u47 47),Z3708,Z3708⟩⟩,⟨⟨Z459,(R (R (R Z5199 u22 22) u90 90) u107 107),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6022 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4104,(R (R Z7749 u28 28) u104 104),Z4104,Z4104⟩⟩,⟨⟨Z638,Z5423,Z638,Z638⟩,⟨Z1741,Z6188,Z1741,Z1741⟩,⟨(R u121 Z3048 121),Z6932,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4374⟩,⟨⟨Z799,Z5588,Z799,Z799⟩,⟨(R u54 (R u38 Z1927 38) 54),Z6356,(R u54 (R u38 Z1927 38) 54),(R u54 (R u38 Z1927 38) 54)⟩,⟨Z3428,Z7146,Z3428,Z3428⟩,Z4654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28930 ok28930)
