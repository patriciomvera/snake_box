import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s21090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 134705744887830) (lf 125905692565667) (lf 125905692565667)) (node (lf 9224371956933029675210) (lf 101166075920420) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211601)) (node (node (lf 112710479126669) (lf 16644407416) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824083) (lf 16443441328) (lf 12550824083) (lf 12550824083)) (node (lf 135255501365474) (lf 15973810392) (lf 135255501365474) (lf 135255501365474)) (lf 981870486713761803)) (node (node (lf 10256777031044682629126) (lf 12885606464) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 21475368992) (lf 96767760924680) (lf 21475368992) (lf 21475368992)) (lf 9445854497302812360888) (lf 1116994970222805003)) (node (node (lf 8117414157133615939732) (lf 1144040757645852758) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 927853687049044106) (lf 118759604977676) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195157) (lf 15033171979))) (node (node (node (lf 1597575) (lf 13422362664) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 134702523744288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 69825364451407) (lf 104465953177638) (lf 69825364451407) (lf 69825364451407)) (lf 3318163)) (node (node (lf 1187975) (lf 1671220) (lf 1187975) (lf 1187975)) (node (lf 1581241) (lf 1130525565012131902) (lf 1581241) (lf 1581241)) (lf 139654017433774) (lf 139647037456424)) (node (node (lf 118757994446996) (lf 981894675970048072) (lf 118757994446996) (lf 118757994446996)) (node (lf 1597507) (lf 104465953177608) (lf 1597507) (lf 1597507)) (lf 1153058959936684220) (lf 981894678989979720)) (node (node (lf 10805829783) (lf 9372063008604333998182) (lf 10805829783) (lf 10805829783)) (node (lf 5302214727) (lf 127555161194516) (lf 5302214727) (lf 5302214727)) (lf 3522845) (lf 1144050653854679160))) (node (node (node (lf 2483200005) (lf 15302230068) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 137999715713060) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510338081) (lf 12349472838) (lf 6510338081) (lf 6510338081)) (lf 3408249)) (node (node (lf 2214731789) (lf 8043681238323460374586) (lf 2214731789) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 675616911396012040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056371) (lf 109960223064116)) (node (node (lf 120407060603027) (lf 1671252) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342661) (lf 122060286967816) (lf 112713432342661) (lf 112713432342661)) (lf 17249018049) (lf 123154362794068)) (node (node (lf 10625756967207516225552) (lf 138002265882632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6107619411) (lf 118759605059606) (lf 6107619411) (lf 6107619411)) (lf 3391797) (lf 918836589034422300))) (node (node (node (lf 9740205138888510980100) (lf 11543429204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 16846274598) (lf 16040583343) (lf 16040583343)) (node (lf 15369789635) (lf 111063023042630) (lf 15369789635) (lf 15369789635)) (lf 9060401163)) (node (node (lf 10403111059) (lf 9371927876426256826426) (lf 10403111059) (lf 10403111059)) (node (lf 12953575611) (lf 882786895388639240) (lf 12953575611) (lf 12953575611)) (lf 2040055) (lf 139647037456436)) (node (node (lf 1279038238836817932) (lf 139646433149012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4899528713) (lf 1044916486805815308) (lf 4899528713) (lf 4899528713)) (lf 3178761) (lf 136347495612427)) (node (node (lf 123708011454609) (lf 1130488178797658132) (lf 123708011454609) (lf 123708011454609)) (node (lf 16711885001) (lf 101165405093914) (lf 16711885001) (lf 16711885001)) (lf 3506497) (lf 13691486236)))) (node (node (node (node (lf 286739) (lf 13691617320) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 137999044362266) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9224371956382669815962) (lf 118759068303396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391829)) (node (node (lf 112711552835717) (lf 12482723892) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 16846274736) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 136904835915977) (lf 10469212171)) (node (node (lf 1302679) (lf 123158187999296) (lf 1302679) (lf 1302679)) (node (lf 106115691323553) (lf 118757993480200) (lf 106115691323553) (lf 106115691323553)) (lf 2089211) (lf 105562176651328)) (node (node (lf 1302559) (lf 8486511200076538052698) (lf 1302559) (lf 1302559)) (node (lf 121509793849541) (lf 6051225691885624573972) (lf 121509793849541) (lf 121509793849541)) (lf 3277079) (lf 1144037459110920203))) (node (node (node (lf 1335443) (lf 688168) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1130514567882424352) (lf 102815948431523) (lf 102815948431523)) (node (lf 123710025195727) (lf 14497021990) (lf 123710025195727) (lf 123710025195727)) (lf 3440993)) (node (node (lf 1302667) (lf 125358956036148) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 134705745264708) (lf 1531963) (lf 1531963)) (lf 974899) (lf 11543830612)) (node (node (lf 1269787) (lf 8265123239698251857992) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 14497021960) (lf 5033746499) (lf 5033746499)) (lf 1720444884563509310) (lf 1035937874786959432)) (node (node (lf 12819095707) (lf 137998775795720) (lf 12819095707) (lf 12819095707)) (node (lf 16040714443) (lf 909808493555925012) (lf 16040714443) (lf 16040714443)) (lf 3277089) (lf 125354794876956))) (node (node (node (lf 13221601413) (lf 112162669690938) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123788) (lf 138000118136870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 141302345490649) (lf 104465416372286) (lf 141302345490649) (lf 141302345490649)) (lf 3506553)) (node (node (lf 270353) (lf 112162668970042) (lf 270353) (lf 270353)) (node (lf 12953559213) (lf 96766418583560) (lf 12953559213) (lf 12953559213)) (lf 9224480056518695862450) (lf 9060401204)) (node (node (lf 6862900449933387776138) (lf 1008926176989413466) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 918844288368394372) (lf 5903624713299868942348) (lf 918844288368394372) (lf 918844288368394372)) (lf 3187075) (lf 136348502523988)) (node (node (lf 12953329823) (lf 16846274568) (lf 12953329823) (lf 12953329823)) (node (lf 186922681647172) (lf 130857454190614) (lf 186922681647172) (lf 186922681647172)) (lf 3359035) (lf 8043645193033766928412))) (node (node (node (lf 221195) (lf 123156845822038) (lf 221195) (lf 221195)) (node (lf 105564995961004) (lf 1130511270018580522) (lf 105564995961004) (lf 105564995961004)) (node (lf 128108474425541) (lf 15973417030) (lf 128108474425541) (lf 128108474425541)) (lf 94568470110236)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117039) (lf 127553281097736) (lf 140200686117039) (lf 140200686117039)) (lf 2039929) (lf 900822184887795723)) (node (node (lf 121506840682651) (lf 1117012562409111636) (lf 121506840682651) (lf 121506840682651)) (node (lf 14497161412) (lf 693631310979350540) (lf 14497161412) (lf 14497161412)) (lf 3293449) (lf 1008926169741606923)) (node (node (lf 2886000675) (lf 134705744871444) (lf 2886000675) (lf 2886000675)) (node (lf 1558297154224275530) (lf 738678304516898848) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195205) (lf 1008892084881113116)))) (node (node (node (node (lf 1106053) (lf 1409064) (lf 1106053) (lf 1106053)) (node (lf 10846892702916925472774) (lf 1130507970409906202) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15101305037) (lf 130854233079844) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 7527046280383705464964) (lf 112163608395828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819259543) (lf 138002266783818) (lf 12819259543) (lf 12819259543)) (lf 1117020816129425608) (lf 9060122664)) (node (node (lf 12416458903) (lf 112163608494152) (lf 12416458903) (lf 12416458903)) (node (lf 141300197695665) (lf 11811471368) (lf 141300197695665) (lf 141300197695665)) (lf 2056413) (lf 1035933476472012864)) (node (node (lf 6375612447) (lf 136354072559706) (lf 6375612447) (lf 6375612447)) (node (lf 120960038027460) (lf 720657306790133780) (lf 120960038027460) (lf 120960038027460)) (lf 3195163) (lf 139653278654590))) (node (node (node (lf 1089541) (lf 125359358738472) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 137999715450916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 140202699612319) (lf 999903577189629990) (lf 140202699612319) (lf 140202699612319)) (lf 3309923)) (node (node (lf 1433735) (lf 1867828) (lf 1433735) (lf 1433735)) (node (lf 1414162721943142426) (lf 16443572294) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2056437) (lf 15302230027)) (node (node (lf 50031738740763) (lf 8486511190180933402696) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 107756837699592) (lf 14161633475) (lf 14161633475)) (lf 140203773386943) (lf 1144024264971190283)) (node (node (lf 14966841503) (lf 138000118136840) (lf 14966841503) (lf 14966841503)) (node (lf 647241) (lf 130857454174228) (lf 647241) (lf 647241)) (lf 3227943) (lf 94568469659676))) (node (node (node (lf 882795696851353733) (lf 105564659679296) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154468903) (lf 16845832230) (lf 3154468903) (lf 3154468903)) (node (lf 9445746397716005191840) (lf 15570698310) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3416479)) (node (node (lf 1204243) (lf 12482936890) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 675621309442588680) (lf 1564735) (lf 1564735)) (lf 8523817079) (lf 15301246987)) (node (node (lf 8043618172539877081226) (lf 15034056800) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687899719) (lf 792714907673067532) (lf 56630687899719) (lf 56630687899719)) (lf 3252619) (lf 119855827861590)) (node (node (lf 12953329821) (lf 1130491476795719692) (lf 12953329821) (lf 12953329821)) (node (lf 47834326425623) (lf 828750302701420570) (lf 47834326425623) (lf 47834326425623)) (lf 3522875) (lf 900805693018800156))) (node (node (node (lf 1269899) (lf 125358956707930) (lf 1269899) (lf 1269899)) (node (lf 105564995944592) (lf 1130525563669954602) (lf 105564995944592) (lf 105564995944592)) (node (lf 1099005867797004452) (lf 127558248497246) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 900805696441352220)) (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866543) (lf 101165136265224) (lf 140200551866543) (lf 140200551866543)) (lf 3080313) (lf 102263641784378)) (node (node (lf 121506572230797) (lf 16643981396) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175256455500754599946) (lf 6051252709085342334988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244301) (lf 14630469643)) (node (node (lf 12013838499) (lf 137998775926806) (lf 12013838499) (lf 12013838499)) (node (lf 12765570287405265141786) (lf 765699902281170976) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227975) (lf 1026940572277620764)))) (node (node (node (node (lf 1597573) (lf 12482723880) (lf 1597573) (lf 1597573)) (node (lf 162730472685604) (lf 138003206062106) (lf 162730472685604) (lf 162730472685604)) (node (lf 53332690034775) (lf 101166478606374) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 385031) (lf 1117002666804314164) (lf 385031) (lf 385031)) (node (lf 1107989974287270038) (lf 16443572408) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 140203773452463) (lf 15301926952)) (node (node (lf 14563942549) (lf 981894675970031688) (lf 14563942549) (lf 14563942549)) (node (lf 9445602264933595545760) (lf 107763951239176) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2105533) (lf 1144019867529101376)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 81368558387220) (lf 1695823) (lf 1695823)) (lf 3375389) (lf 16644104312))) (node (node (node (lf 4630585349) (lf 17046683688) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 134702523777060) (lf 97318390292621) (lf 97318390292621)) (node (lf 9371954918371161129118) (lf 15973810214) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391859)) (node (node (lf 1695919) (lf 7379562422871689527354) (lf 1695919) (lf 1695919)) (node (lf 9224227824150620029098) (lf 16443572440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2023651) (lf 139649520558206)) (node (node (lf 85232590957989897410068490) (lf 126457259802696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1459205866317692932) (lf 14496088072) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 17249067257) (lf 1671179)) (node (node (lf 53330676293661) (lf 16845832200) (lf 53330676293661) (lf 53330676293661)) (node (lf 1513262256589701136) (lf 96767090147350) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 3195179) (lf 900805692213329948))) (node (node (node (lf 319495) (lf 1035937877001551944) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 16844898342) (lf 12819243183) (lf 12819243183)) (node (lf 1859683) (lf 15973810352) (lf 1859683) (lf 1859683)) (lf 3441023)) (node (node (lf 5570224147) (lf 8265123232001670463546) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956063) (lf 81366410756104) (lf 69823350956063) (lf 69823350956063)) (lf 8523800663) (lf 425995)) (node (node (lf 15944730714125) (lf 15436709990) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 666609715362562060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3318163) (lf 15301926998)) (node (node (lf 123708011454621) (lf 138001058463756) (lf 123708011454621) (lf 123708011454621)) (node (lf 12618104422856248672278) (lf 972870988335497242) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3350935) (lf 109961632350236))) (node (node (node (lf 9887580933094851559428) (lf 15033794656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1532083) (lf 134703329181764) (lf 1532083) (lf 1532083)) (node (lf 56631493189671) (lf 127556502732868) (lf 56631493189671) (lf 56631493189671)) (lf 85767544340491)) (node (node (lf 10537312389) (lf 13691781184) (lf 10537312389) (lf 10537312389)) (node (lf 9371810785588751483038) (lf 720660604922314760) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141303956185273) (lf 125356808290315)) (node (node (lf 103914386137229) (lf 14630469718) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813212455107) (lf 101164465307660) (lf 113813212455107) (lf 113813212455107)) (lf 3211535) (lf 1144034160575987723)) (node (node (lf 1351717) (lf 134700241305622) (lf 1351717) (lf 1351717)) (node (lf 122610245066955) (lf 882793492593016864) (lf 122610245066955) (lf 122610245066955)) (lf 3162443) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 138004682424342) (lf 125905692565637) (lf 125905692565637)) (node (lf 9224371956933029675162) (lf 101166882258980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244369)) (node (node (lf 112711552868493) (lf 17047060606) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 16846094512) (lf 29140480991253) (lf 29140480991253)) (lf 135255904018658) (lf 1008892087498440732)) (node (node (lf 1252047977422446598) (lf 8265123235300205346880) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 106115691421873) (lf 101165807435784) (lf 106115691421873) (lf 106115691421873)) (lf 9445854497302812229816) (lf 1144016568994218042)) (node (node (lf 8117414157133615939724) (lf 16643981398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982156300426) (lf 882782497476739084) (lf 981897982156300426) (lf 981897982156300426)) (lf 3162391) (lf 1117015861950873696))) (node (node (node (lf 1204363) (lf 123158993305640) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 138001058627616) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 69825364418639) (lf 107764488110118) (lf 69825364418639) (lf 69825364418639)) (lf 3342687)) (node (node (lf 1302673) (lf 688180) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 138004682752062) (lf 16711688377) (lf 16711688377)) (lf 1144045712428351662) (lf 102266124582923)) (node (node (lf 118759605059732) (lf 1008916274136924232) (lf 118759605059732) (lf 118759605059732)) (node (lf 4765294659) (lf 107764488110088) (lf 4765294659) (lf 4765294659)) (lf 2089087) (lf 981894675969933323)) (node (node (lf 12819112095) (lf 139654620758136) (lf 12819112095) (lf 12819112095)) (node (lf 6375989323) (lf 101165002440724) (lf 6375989323) (lf 6375989323)) (lf 3178785) (lf 1144050653250650123))) (node (node (node (lf 4630683653) (lf 126455380754484) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 1130514568150859812) (lf 103915460010125) (lf 103915460010125)) (node (lf 193520556818464) (lf 14497022128) (lf 193520556818464) (lf 193520556818464)) (lf 3424633)) (node (node (lf 139277) (lf 8265042167208377647162) (lf 139277) (lf 139277)) (node (lf 12953559227) (lf 693631310173929480) (lf 12953559227) (lf 12953559227)) (lf 1859795) (lf 109955995041803)) (node (node (lf 120409073885339) (lf 136353133035604) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571875973) (lf 15973810184) (lf 125907571875973) (lf 125907571875973)) (lf 17248821441) (lf 688135)) (node (node (lf 10805829789) (lf 138003608223752) (lf 10805829789) (lf 10805829789)) (node (lf 14698569923) (lf 130854232965142) (lf 14698569923) (lf 14698569923)) (lf 3424565) (lf 8043618171436002656284))) (node (node (node (lf 79791760605864921497911300) (lf 15302230100) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 134701986955306) (lf 106114751783085) (lf 106114751783085)) (node (lf 15369789603) (lf 14497022022) (lf 15369789603) (lf 15369789603)) (lf 136348502523915)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 81368558239752) (lf 140200686117051) (lf 140200686117051)) (lf 17114783975) (lf 139646432870411)) (node (node (lf 88521223397525) (lf 125358956036180) (lf 88521223397525) (lf 88521223397525)) (node (lf 4899512329) (lf 1071938084570038284) (lf 4899512329) (lf 4899512329)) (lf 3211529) (lf 139647037456470)) (node (node (lf 8265006124671624773776) (lf 1130491477332590612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136354476007624) (lf 909828290133966874) (lf 136354476007624) (lf 136354476007624)) (lf 3522881) (lf 85767679016988)))) (node (node (node (node (lf 548883) (lf 11543429160) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 1130496975293464602) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101305051) (lf 127555161325604) (lf 15101305051) (lf 15101305051)) (lf 3424597)) (node (node (lf 112711552966797) (lf 900825483422728244) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347742228) (lf 134703329247300) (lf 169328347742228) (lf 169328347742228)) (lf 136904835899593) (lf 1116978478555529244)) (node (node (lf 10805764245) (lf 15302393920) (lf 10805764245) (lf 10805764245)) (node (lf 106115557171377) (lf 127554086502408) (lf 106115557171377) (lf 106115557171377)) (lf 2056411) (lf 105558753935371)) (node (node (lf 2214846491) (lf 123159932829786) (lf 2214846491) (lf 2214846491)) (node (lf 112713566560397) (lf 693635709025861652) (lf 112713566560397) (lf 112713566560397)) (lf 3293463) (lf 1867911))) (node (node (node (lf 1597587) (lf 15301525544) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 1130525562998865952) (lf 102816082649251) (lf 102816082649251)) (node (lf 140202833862875) (lf 122058139484198) (lf 140202833862875) (lf 140202833862875)) (lf 3490145)) (node (node (lf 1433739) (lf 14630469684) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 138004682801220) (lf 34638576050203) (lf 34638576050203)) (lf 679987) (lf 11543429131)) (node (node (lf 50029725442067) (lf 8486484168583169130568) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 122058139484168) (lf 13624713411) (lf 13624713411)) (lf 141304358953183) (lf 13422878792)) (node (node (lf 14966579355) (lf 137999044263944) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 118757188485140) (lf 16040845519) (lf 16040845519)) (lf 3326241) (lf 10469310492))) (node (node (node (lf 11074183301) (lf 12483657786) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 16443113510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123710025179297) (lf 107763951255620) (lf 123710025179297) (lf 123710025179297)) (lf 3539321)) (node (node (lf 10805715085) (lf 981896881435787322) (lf 10805715085) (lf 10805715085)) (node (lf 12953559197) (lf 101164465094664) (lf 12953559197) (lf 12953559197)) (lf 2040053) (lf 5771788299)) (node (node (lf 8043492070650799079562) (lf 125358956970074) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412634141899923931268) (lf 6051198665889813790732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3195139) (lf 136347495596043)) (node (node (lf 15100813471) (lf 1103463281961631756) (lf 15100813471) (lf 15100813471)) (node (lf 186922681647124) (lf 6051252716781923729434) (lf 186922681647124) (lf 186922681647124)) (lf 3391803) (lf 105563585773596))) (node (node (node (lf 352267) (lf 15302230102) (lf 352267) (lf 352267)) (node (lf 97318457409680) (lf 138000118366250) (lf 97318457409680) (lf 97318457409680)) (node (lf 128108474425509) (lf 122060287705182) (lf 128108474425509) (lf 128108474425509)) (lf 85770967089180)) (node (node (lf 7748434236364146507923) (lf 918844288031850560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325103) (lf 130851815981064) (lf 12819325103) (lf 12819325103)) (lf 25233924214) (lf 112162668757003)) (node (node (lf 86322065875085) (lf 15033172052) (lf 86322065875085) (lf 86322065875085)) (node (lf 15570903236) (lf 6272586616372495335436) (lf 15570903236) (lf 15570903236)) (lf 3326217) (lf 125358956036107)) (node (node (lf 3422871587) (lf 138004279754772) (lf 3422871587) (lf 3422871587)) (node (lf 1558297154224275482) (lf 101165807484960) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227973) (lf 10469687324)))) (node (node (node (node (lf 1138821) (lf 139649520484392) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 134700509741082) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15101304989) (lf 118758262226980) (lf 15101304989) (lf 15101304989)) (lf 3408215)) (node (node (lf 139275) (lf 981894675969933364) (lf 139275) (lf 139275)) (node (lf 16577454231) (lf 16443441336) (lf 16577454231) (lf 16577454231)) (lf 136355080093896) (lf 102263641554984)) (node (node (lf 14563942551) (lf 1035940077903855688) (lf 14563942551) (lf 14563942551)) (node (lf 141300197630113) (lf 12348342280) (lf 141300197630113) (lf 141300197630113)) (lf 2056381) (lf 12886007872)) (node (node (lf 2080595991) (lf 139652607492186) (lf 2080595991) (lf 2080595991)) (node (lf 120960038027404) (lf 828750302298767380) (lf 120960038027404) (lf 120960038027404)) (lf 3244315) (lf 15435874315))) (node (node (node (lf 872488965) (lf 15033172008) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 1130496975964553252) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1144037465621479630) (lf 107756837699622) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3285391)) (node (node (lf 1695879) (lf 15435874356) (lf 1695879) (lf 1695879)) (node (lf 105016045559979) (lf 16846274630) (lf 105016045559979) (lf 105016045559979)) (lf 2007267) (lf 1409031)) (node (node (lf 50031738707987) (lf 123158724870216) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 118760409694216) (lf 15235375299) (lf 15235375299)) (lf 9445881521099734106334) (lf 13690912779)) (node (node (lf 1318945) (lf 16443113480) (lf 1318945) (lf 1318945)) (node (lf 794703) (lf 720658408449245206) (lf 794703) (lf 794703)) (lf 3260711) (lf 94568469676060))) (node (node (node (lf 1105927) (lf 125357211877440) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 138001460477990) (lf 4228243499) (lf 4228243499)) (node (lf 1153045214564941984) (lf 122060287639646) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359103)) (node (node (lf 1543675923) (lf 981886979388653626) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 693635708220506120) (lf 35738356244527) (lf 35738356244527)) (lf 8121147495) (lf 126452897726516)) (node (node (lf 1286173) (lf 1117015866581385312) (lf 1286173) (lf 1286173)) (node (lf 56630687883331) (lf 828743704692031500) (lf 56630687883331) (lf 56630687883331)) (lf 3260675) (lf 119852807929867)) (node (node (lf 15100813469) (lf 137998104838156) (lf 15100813469) (lf 15100813469)) (node (lf 52232641372183) (lf 720660607472500762) (lf 52232641372183) (lf 52232641372183)) (lf 3244351) (lf 8043681221830785957916))) (node (node (node (lf 1400971) (lf 14631141466) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 138004682588202) (lf 1466419) (lf 1466419)) (node (lf 1099004218327990436) (lf 130856783380574) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 900805692213133323)) (node (node (lf 46732801122309) (lf 112163071623232) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551866527) (lf 882787994900283400) (lf 140200551866527) (lf 140200551866527)) (lf 141303956300009) (lf 102260353220619)) (node (node (lf 88521223348365) (lf 17046683732) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486230763019452426) (lf 720652908743622668) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3293453) (lf 1117012563415990362)) (node (node (lf 12013887651) (lf 138000521674774) (lf 12013887651) (lf 12013887651)) (node (lf 122610379350227) (lf 96767761236000) (lf 122610379350227) (lf 122610379350227)) (lf 3260743) (lf 119857237147676)))) (node (node (node (node (lf 1138823) (lf 1008911876090232872) (lf 1138823) (lf 1138823)) (node (lf 162730472685576) (lf 1130525562596212762) (lf 162730472685576) (lf 162730472685576)) (node (lf 69825498701915) (lf 12349472806) (lf 69825498701915) (lf 69825498701915)) (lf 3391835)) (node (node (lf 647215) (lf 13690912820) (lf 647215) (lf 647215)) (node (lf 135252279705750) (lf 16846274744) (lf 135252279705750) (lf 135252279705750)) (lf 139654017630414) (lf 126452897726504)) (node (node (lf 14564139157) (lf 1035937872303784008) (lf 14564139157) (lf 14564139157)) (node (lf 9445602264933595480224) (lf 11811733512) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2007261) (lf 1144019866924613643)) (node (node (lf 6375596055) (lf 9372063005305799114848) (lf 6375596055) (lf 6375596055)) (node (lf 647243) (lf 999880487445250068) (lf 647243) (lf 647243)) (lf 3391773) (lf 16643981323))) (node (node (node (lf 1409392645) (lf 109962706092084) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 138001058660388) (lf 95119232770189) (lf 95119232770189)) (node (lf 1144037465621381278) (lf 96768432324650) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424627)) (node (node (lf 7600842271574581133446) (lf 8043645209526441345082) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9224227824150620029082) (lf 16846274776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2023635) (lf 139649520484363)) (node (node (lf 87421711769747) (lf 136352864600136) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571876035) (lf 122052099489800) (lf 125907571876035) (lf 125907571876035)) (lf 17249067233) (lf 9060401236)) (node (node (lf 53330676293649) (lf 138001460477960) (lf 53330676293649) (lf 53330676293649)) (node (lf 1728595) (lf 118759068188694) (lf 1728595) (lf 1728595)) (lf 3260715) (lf 981870486713958428))) (node (node (node (lf 581639) (lf 13423181896) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 138002265882662) (lf 16040468655) (lf 16040468655)) (node (lf 6913024035) (lf 909831590682116158) (lf 6913024035) (lf 6913024035)) (lf 3506559)) (node (node (lf 10403094675) (lf 1026940574290886714) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893935505438) (lf 96766955520008) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 7986798679) (lf 1138740)) (node (node (lf 18143888187405) (lf 16644669560) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 7453151215494289850380) (lf 1646665) (lf 1646665)) (lf 3350935) (lf 126452897726550)) (node (node (lf 12953329809) (lf 134699570216972) (lf 12953329809) (lf 12953329809)) (node (lf 12618104419007622332438) (lf 8191120065332397817882) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375425) (lf 112160655720476))) (node (node (node (lf 9887580933094851559428) (lf 1867948) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466531) (lf 16443113542) (lf 1466531) (lf 1466531)) (node (lf 131407277777123) (lf 122060286967878) (lf 131407277777123) (lf 131407277777123)) (lf 85770967367708)) (node (node (lf 85771907383428) (lf 12885590080) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 101165404733448) (lf 1581121) (lf 1581121)) (lf 141303956054201) (lf 1035930177937129530)) (node (node (lf 121506572181645) (lf 1117012562409111638) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 828755799320117260) (lf 120410416455883) (lf 120410416455883)) (lf 3244303) (lf 125359359058016)) (node (node (lf 29139809902627) (lf 1130514567211335702) (lf 29139809902627) (lf 29139809902627)) (node (lf 122610245066907) (lf 118757993791520) (lf 122610245066907) (lf 122610245066907)) (lf 3195211) (lf 9371954881531346681884))))) (node (node (node (node (node (lf 548869) (lf 102266124582952) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 1130491477735243802) (lf 94569074278532) (lf 94569074278532)) (node (lf 9224371956933029609626) (lf 882802294994272292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342673)) (node (node (lf 95118293049477) (lf 900822184887795764) (lf 95118293049477) (lf 95118293049477)) (node (lf 169328347856932) (lf 138003608895582) (lf 169328347856932) (lf 169328347856932)) (lf 136904835916005) (lf 125354794778635)) (node (node (lf 10256777031044682629126) (lf 1026940574693539904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691389105) (lf 882793492458504200) (lf 106115691389105) (lf 106115691389105)) (lf 9187586568371679461560) (lf 1144016568389681163)) (node (node (lf 8117414155484147122316) (lf 1144050653250650198) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 981896882577490058) (lf 999917873928060940) (lf 981896882577490058) (lf 981896882577490058)) (lf 3211543) (lf 1117015860944044043))) (node (node (node (lf 1335435) (lf 1671208) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 1130507970812559392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 105784551419033653416149022) (lf 12348604454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375457)) (node (node (lf 1433745) (lf 119852807929908) (lf 1433745) (lf 1433745)) (node (lf 2039993) (lf 134703328313412) (lf 2039993) (lf 2039993)) (lf 1144045712428351662) (lf 105564659515403)) (node (node (lf 118759605141654) (lf 13422477384) (lf 118759605141654) (lf 118759605141654)) (node (lf 5033730115) (lf 12348604424) (lf 5033730115) (lf 5033730115)) (lf 210015244697694) (lf 1008916276754251848)) (node (node (lf 14966595743) (lf 137998104625160) (lf 14966595743) (lf 14966595743)) (node (lf 6375989319) (lf 855765297758978068) (lf 6375989319) (lf 6375989319)) (lf 3211553) (lf 112160655343644))) (node (node (node (lf 10000375941) (lf 1409076) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 1130525563267301412) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123710025212121) (lf 15570763952) (lf 123710025212121) (lf 123710025212121)) (lf 3449251)) (node (node (lf 2214731785) (lf 8486403096093294919738) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 720652908340805640) (lf 12685107373) (lf 12685107373)) (lf 1859763) (lf 9060384820)) (node (node (lf 102815008776339) (lf 123158993305686) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840311429) (lf 5534689831825006821388) (lf 125907840311429) (lf 125907840311429)) (lf 1157564758855778496) (lf 688139)) (node (node (lf 106113677910173) (lf 16443572232) (lf 106113677910173) (lf 106113677910173)) (node (lf 14698569875) (lf 882787995034877974) (lf 14698569875) (lf 14698569875)) (lf 3506485) (lf 102265050841116))) (node (node (node (lf 1138699) (lf 1409108) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 138000521838634) (lf 106114751766673) (lf 106114751766673)) (node (lf 15504007363) (lf 122058139484230) (lf 15504007363) (lf 15504007363)) (lf 139647037456395)) (node (node (lf 14161207443) (lf 15302344762) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 909808493555515400) (lf 12953575583) (lf 12953575583)) (lf 2089207) (lf 864793387331960843)) (node (node (lf 88521223397517) (lf 1035947767908483156) (lf 88521223397517) (lf 88521223397517)) (node (lf 128107668906181) (lf 675616914617319436) (lf 128107668906181) (lf 128107668906181)) (lf 3227913) (lf 139646433148939)) (node (node (lf 1335331) (lf 1130493676355878932) (lf 1335331) (lf 1335331)) (node (lf 1794139) (lf 882790194058133530) (lf 1794139) (lf 1794139)) (lf 3547567) (lf 10469670940)))) (node (node (node (node (lf 548899) (lf 123156845821992) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 138000521707546) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832853197) (lf 855785095276511268) (lf 14832853197) (lf 14832853197)) (lf 3490133)) (node (node (lf 6346382602072256233604) (lf 981890277923356724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819308695) (lf 16443179078) (lf 12819308695) (lf 12819308695)) (lf 136355080093924) (lf 1144000076319801372)) (node (node (lf 12416376981) (lf 136352327729216) (lf 12416376981) (lf 12416376981)) (node (lf 106115557105825) (lf 96768029392904) (lf 106115557105825) (lf 106115557105825)) (lf 2056379) (lf 105562176667712)) (node (node (lf 2214846487) (lf 9150593986731289870426) (lf 2214846487) (lf 2214846487)) (node (lf 121509793849485) (lf 828747003763834900) (lf 121509793849485) (lf 121509793849485)) (lf 3326231) (lf 1867787))) (node (node (node (lf 1597603) (lf 704552) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 134705744969760) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 140202833862863) (lf 15570763814) (lf 140202833862863) (lf 140202833862863)) (lf 3514795)) (node (node (lf 1695883) (lf 1117012562409111604) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629402) (lf 138002265882694) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1666396739890462770) (lf 123156845821963)) (node (node (lf 50031738724379) (lf 119860189937736) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 15570763784) (lf 14161584323) (lf 14161584323)) (lf 141304358953151) (lf 1117002667811340360)) (node (node (lf 12819095703) (lf 137999715434504) (lf 12819095703) (lf 12819095703)) (node (lf 130856783569098) (lf 127553281507348) (lf 130856783569098) (lf 130856783569098)) (lf 3195173) (lf 900814493943660572))) (node (node (node (lf 13221666949) (lf 900825490133680192) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 16845766694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1153045214564942040) (lf 111062486171718) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3187075)) (node (node (lf 11879456909) (lf 13691732026) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 882782497342062600) (lf 12684992669) (lf 12684992669)) (lf 2007269) (lf 119855827861556)) (node (node (lf 8043618172539944263818) (lf 14631403610) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026930679425286276) (lf 666609713215078412) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3219847) (lf 139647037456468)) (node (node (lf 123708011454623) (lf 1130484879725854732) (lf 123708011454623) (lf 123708011454623)) (node (lf 1531270608053633044) (lf 720660605325017114) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440955) (lf 9371810766343270563868))) (node (node (node (lf 614411) (lf 1409110) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 1130514568553513002) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 128108474179749) (lf 15571026104) (lf 128108474179749) (lf 128108474179749)) (lf 837755296490422283)) (node (node (lf 1220629) (lf 900825484228100160) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 720658405899026440) (lf 12819325087) (lf 12819325087)) (lf 25233924214) (lf 102263641767994)) (node (node (lf 121506572230805) (lf 1867860) (lf 121506572230805) (lf 121506572230805)) (node (lf 127557845983428) (lf 828747003226963980) (lf 127557845983428) (lf 127557845983428)) (lf 3178765) (lf 125358956437594)) (node (node (lf 6644097059) (lf 138004682407956) (lf 6644097059) (lf 6644097059)) (node (lf 1558297154224209946) (lf 87965628153888) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162439) (lf 1144000075715493916)))) (node (node (node (node (lf 1204357) (lf 15301247016) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 137999044624410) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738461) (lf 999917875538673700) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 253963) (lf 1035937872303685684) (lf 253963) (lf 253963)) (node (lf 104465954128022) (lf 134705074077790) (lf 104465954128022) (lf 104465954128022)) (lf 136355080077512) (lf 13691314216)) (node (node (lf 14564139159) (lf 13691846728) (lf 14564139159) (lf 14564139159)) (node (lf 7121298999747529801888) (lf 101166478606344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2105589) (lf 12885426187)) (node (node (lf 4228112411) (lf 9372063002007264231514) (lf 4228112411) (lf 4228112411)) (node (lf 990904631520952460) (lf 738671707447132180) (lf 990904631520952460) (lf 990904631520952460)) (lf 3277083) (lf 1117019160485757030))) (node (node (node (lf 1409359877) (lf 1867816) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 134701986906148) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008928926708908190) (lf 14496088102) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3482023)) (node (node (lf 1433759) (lf 16643981364) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 1130525565817438282) (lf 105015911211163) (lf 105015911211163)) (lf 2007219) (lf 1409035)) (node (node (lf 85231410240267290920763402) (lf 9371954905720602493000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 127556502716424) (lf 1613893) (lf 1613893)) (lf 9445881521099734106302) (lf 119860458373131)) (node (node (lf 53330676293663) (lf 16845766664) (lf 53330676293663) (lf 53330676293663)) (node (lf 794697) (lf 101165136396310) (lf 794697) (lf 794697)) (lf 3309863) (lf 1035922482765021212))) (node (node (node (lf 73735) (lf 12886310976) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 138001863180326) (lf 4228243495) (lf 4228243495)) (node (lf 1153045214564909216) (lf 15571026096) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3383707)) (node (node (lf 1812111379) (lf 1008908577555529786) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 720657306387382280) (lf 69823350956091) (lf 69823350956091)) (lf 8121147479) (lf 425991)) (node (node (lf 18143888236565) (lf 1867980) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 7010429357724455305228) (lf 56630687948871) (lf 56630687948871)) (lf 3285391) (lf 123154362794070)) (node (node (lf 106113677893777) (lf 134701986709516) (lf 106113677893777) (lf 106113677893777)) (node (lf 65426780905495) (lf 101165404831770) (lf 65426780905495) (lf 65426780905495)) (lf 3277119) (lf 8265042150715703230492))) (node (node (node (lf 1663115) (lf 1117012565899018330) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 16845832368) (lf 3959857203) (lf 3959857203)) (node (lf 1099005867796758692) (lf 15973810360) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 112160655245323)) (node (node (lf 10182836931262867980292) (lf 125358017347648) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 17114325167) (lf 82468069883912) (lf 17114325167) (lf 17114325167)) (lf 136905775456473) (lf 981886979388424203)) (node (node (lf 103914654638221) (lf 1008926169741606998) (lf 103914654638221) (lf 103914654638221)) (node (lf 1486237360290619402) (lf 828750301761896460) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3326221) (lf 1117012562409111563)) (node (node (lf 15235113123) (lf 134702523662358) (lf 15235113123) (lf 15235113123)) (node (lf 122610379350171) (lf 101165807747104) (lf 122610379350171) (lf 122610379350171)) (lf 3293511) (lf 9150566931048665137180)))) (node (node (node (node (lf 1204359) (lf 125357210992680) (lf 1204359) (lf 1204359)) (node (lf 162730472669192) (lf 138004682457114) (lf 162730472669192) (lf 162730472669192)) (node (lf 69825498701911) (lf 11811733542) (lf 69825498701911) (lf 69825498701911)) (lf 3440987)) (node (node (lf 81605370723245044590002182) (lf 119860458373172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135252682408086) (lf 138001460543550) (lf 135252682408086) (lf 135252682408086)) (lf 139654017630382) (lf 1138728)) (node (node (lf 14564139169) (lf 13422461000) (lf 14564139169) (lf 14564139169)) (node (lf 9445602264933327044768) (lf 14496956424) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2007229) (lf 109960223162440)) (node (node (lf 6375858207) (lf 16644866168) (lf 6375858207) (lf 6375858207)) (node (lf 647239) (lf 8191120062033862934548) (lf 647239) (lf 647239)) (lf 3440925) (lf 17046757502))) (node (node (node (lf 2483134469) (lf 11543429172) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 1130507971080994852) (lf 103915728511141) (lf 103915728511141)) (node (lf 1144036915530023070) (lf 909828291207708714) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3252619)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 138004683014238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2023603) (lf 102263641554996)) (node (node (lf 102815008792731) (lf 139651399532616) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311491) (lf 15569829896) (lf 125907840311491) (lf 125907840311491)) (lf 17249067201) (lf 5772050443)) (node (node (lf 10625612834976808796176) (lf 16442245128) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5839167571) (lf 127555161210902) (lf 5839167571) (lf 5839167571)) (lf 3309867) (lf 10469408796))) (node (node (node (lf 1237127) (lf 119860459044954) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 16846094374) (lf 12819226795) (lf 12819226795)) (node (lf 1594330349826490402) (lf 107764488126532) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3539327)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719620923834398) (lf 101165002031112) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 17114800375) (lf 136348502523956)) (node (node (lf 1279039888305635348) (lf 17047322750) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4899528773) (lf 972858892767887372) (lf 4899528773) (lf 4899528773)) (lf 3449251) (lf 704523)) (node (node (lf 15100813457) (lf 137998105100300) (lf 15100813457) (lf 15100813457)) (node (lf 15101272265) (lf 96767358582810) (lf 15101272265) (lf 15101272265)) (lf 3408193) (lf 1008918477186793500))) (node (node (node (lf 1206973497100812292) (lf 136354744074360) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466515) (lf 16845766726) (lf 1466515) (lf 1466515)) (node (lf 135805726957799) (lf 15571025990) (lf 135805726957799) (lf 135805726957799)) (lf 85767678558219)) (node (node (lf 1237015) (lf 1144019866924777536) (lf 1237015) (lf 1237015)) (node (lf 21475369022) (lf 84667093172232) (lf 21475369022) (lf 21475369022)) (lf 136904835801273) (lf 12482723851)) (node (node (lf 6936696433977169445004) (lf 15033172054) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410282221763) (lf 96766419058700) (lf 120410282221763) (lf 120410282221763)) (lf 3260687) (lf 1035951068658057312)) (node (node (lf 29139809902597) (lf 138003206029334) (lf 29139809902597) (lf 29139809902597)) (node (lf 122610245001371) (lf 127554086813728) (lf 122610245001371) (lf 122610245001371)) (lf 3244363) (lf 15302098972))))) (node (node (node (node (node (lf 155659) (lf 105564659515432) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 1130493676758532122) (lf 125355869642914) (lf 125355869642914)) (node (lf 9224362949183415074970) (lf 96768029671460) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375445)) (node (node (lf 112710479093893) (lf 981886979388424244) (lf 112710479093893) (lf 112710479093893)) (node (lf 169328347856916) (lf 16443572400) (lf 169328347856916) (lf 169328347856916)) (lf 128108608659657) (lf 10470088732)) (node (node (lf 1237139) (lf 119859653066816) (lf 1237139) (lf 1237139)) (node (lf 106115691389089) (lf 87965628104712) (lf 106115691389089) (lf 106115691389089)) (lf 9445854496202495295672) (lf 900825487650652224)) (node (node (lf 8117414157133615890572) (lf 1026943874973302874) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 981897982089117834) (lf 675621312663830548) (lf 981897982089117834) (lf 981897982089117834)) (lf 3227927) (lf 1144037459715145824))) (node (node (node (lf 1597579) (lf 5772050472) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 134700912394272) (lf 102816082665643) (lf 102816082665643)) (node (lf 105785658228184424395685918) (lf 111063023042598) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408225)) (node (node (lf 1695889) (lf 704564) (lf 1695889) (lf 1695889)) (node (lf 16711688377) (lf 138001863196740) (lf 16711688377) (lf 16711688377)) (lf 974931) (lf 109962706608200)) (node (node (lf 118759605141652) (lf 1144024264971305032) (lf 118759605141652) (lf 118759605141652)) (node (lf 6644342851) (lf 111063023042568) (lf 6644342851) (lf 6644342851)) (lf 210015244697662) (lf 125357748445256)) (node (node (lf 10671579287) (lf 134700240912392) (lf 10671579287) (lf 10671579287)) (node (lf 14966972619) (lf 882786895523250196) (lf 14966972619) (lf 14966972619)) (lf 3244321) (lf 1008892084880736284))) (node (node (node (lf 11074117765) (lf 900822191598796858) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 138004682539044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123710025212065) (lf 15973417136) (lf 123710025212065) (lf 123710025212065)) (lf 3473785)) (node (node (lf 139273) (lf 109963645616186) (lf 139273) (lf 139273)) (node (lf 12685107357) (lf 76968364179464) (lf 12685107357) (lf 12685107357)) (lf 1728691) (lf 5637570571)) (node (node (lf 120409073868947) (lf 1671254) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878649893058) (lf 5682263784414951669772) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 3162371) (lf 1138772)) (node (node (lf 123705863954589) (lf 16846225416) (lf 123705863954589) (lf 123705863954589)) (node (lf 119860928987282) (lf 999917874599149590) (lf 119860928987282) (lf 119860928987282)) (lf 3522869) (lf 7379562406379015110684))) (node (node (node (lf 106507) (lf 139649520484436) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 1130507971483648042) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504007331) (lf 15570763846) (lf 15504007331) (lf 15504007331)) (lf 94568469200907)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (node (lf 17114341567) (lf 118757188075528) (lf 17114341567) (lf 17114341567)) (lf 2023655) (lf 900822189115768890)) (node (node (lf 103914654638235) (lf 14630469716) (lf 103914654638235) (lf 103914654638235)) (node (lf 127557845983428) (lf 6051225687487578062860) (lf 127557845983428) (lf 127557845983428)) (lf 3260681) (lf 1008926172358901850)) (node (node (lf 2617548835) (lf 138000521658388) (lf 2617548835) (lf 2617548835)) (node (lf 52232909840411) (lf 792723705108398112) (lf 52232909840411) (lf 52232909840411)) (lf 3178821) (lf 981870486714236956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15302230056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 138001058578458) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832853149) (lf 101166076182564) (lf 14832853149) (lf 14832853149)) (lf 3539285)) (node (node (lf 7526974222789667537028) (lf 12885426228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577454265) (lf 16845832262) (lf 16577454265) (lf 16577454265)) (lf 128108541542600) (lf 1144000075715018763)) (node (node (lf 14563860629) (lf 139650862661696) (lf 14563860629) (lf 14563860629)) (node (lf 106115288670369) (lf 101166075904008) (lf 106115288670369) (lf 106115288670369)) (lf 2105595) (lf 981890277923356683)) (node (node (lf 4228128799) (lf 15302606938) (lf 4228128799) (lf 4228128799)) (node (lf 121509793800333) (lf 6051252713483388846100) (lf 121509793800333) (lf 121509793800333)) (lf 3162395) (lf 136354743771256))) (node (node (node (lf 7158066364012550996100) (lf 14630469672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 138004682506272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 140202833862815) (lf 15973416998) (lf 140202833862815) (lf 140202833862815)) (lf 3539297)) (node (node (lf 1302663) (lf 15033172020) (lf 1302663) (lf 1302663)) (node (lf 1414164371814563866) (lf 138003608223814) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 2023669) (lf 15302230023)) (node (node (lf 50029859659795) (lf 9371927884122838220872) (lf 50029859659795) (lf 50029859659795)) (node (lf 15235326147) (lf 15973416968) (lf 15235326147) (lf 15235326147)) (lf 141304358756543) (lf 1144024265575612488)) (node (node (lf 14966579351) (lf 16844636168) (lf 14966579351) (lf 14966579351)) (node (lf 6510207049) (lf 999917874464931860) (lf 6510207049) (lf 6510207049)) (lf 3162407) (lf 112161730035740))) (node (node (node (lf 13221798021) (lf 112163072344128) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 16443179046) (lf 1433647) (lf 1433647)) (node (lf 1013431976714764448) (lf 14496956486) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3219847)) (node (node (lf 11879587985) (lf 981886979388637242) (lf 11879587985) (lf 11879587985)) (node (lf 864795044787617948) (lf 76970511663112) (lf 864795044787617948) (lf 864795044787617948)) (lf 2023543) (lf 119852807651339)) (node (node (lf 8043618171440365453450) (lf 1117012568046501978) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878649892996) (lf 6272559594774731063308) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 3227907) (lf 139646433132555)) (node (node (lf 10805813393) (lf 1130488178260787212) (lf 10805813393) (lf 10805813393)) (node (lf 186922681532436) (lf 6272613645666841002010) (lf 186922681532436) (lf 186922681532436)) (lf 3506491) (lf 918844285615931420))) (node (node (node (lf 1155211) (lf 1008926174841929818) (lf 1155211) (lf 1155211)) (node (lf 105564995960976) (lf 138003206193194) (lf 105564995960976) (lf 105564995960976)) (node (lf 1099005867797004484) (lf 15973679288) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 864776894657298443)) (node (node (lf 46732801122323) (lf 8486403099391829803072) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325179) (lf 96767089754120) (lf 17114325179) (lf 17114325179)) (lf 25233924214) (lf 102260219002891)) (node (node (lf 103914386186381) (lf 15435874388) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 693631313126834188) (lf 1663051) (lf 1663051)) (lf 3195149) (lf 14630838362)) (node (node (lf 11476967587) (lf 1130491477466808342) (lf 11476967587) (lf 11476967587)) (node (lf 1558295504352788506) (lf 999887084515016736) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211591) (lf 8265123215508996046876)))) (node (node (node (node (lf 1335429) (lf 426024) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1130514567479771162) (lf 22542605918217) (lf 22542605918217)) (node (lf 1826911) (lf 130857454305316) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 385035) (lf 13422362676) (lf 385035) (lf 385035)) (node (lf 135252682408114) (lf 138003608961118) (lf 135252682408114) (lf 135252682408114)) (lf 140203773452495) (lf 123154362794024)) (node (node (lf 12416458901) (lf 1117004871196672072) (lf 12416458901) (lf 12416458901)) (node (lf 9445602264933595545776) (lf 12349472776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2105565) (lf 1116998269764829248)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (node (lf 120960037978252) (lf 101165002178580) (lf 120960037978252) (lf 120960037978252)) (lf 3293467) (lf 1144040758250029158))) (node (node (node (lf 2483101701) (lf 16643981352) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 138000521789476) (lf 103915728511147) (lf 103915728511147)) (node (lf 1144037465621479582) (lf 122060286967846) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3359091)) (node (node (lf 1695903) (lf 17046683700) (lf 1695903) (lf 1695903)) (node (lf 102816351084699) (lf 138004682850378) (lf 102816351084699) (lf 102816351084699)) (lf 2056439) (lf 1409163)) (node (node (lf 85232590831888008332066826) (lf 15302459464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734143692867) (lf 111055641034760) (lf 46734143692867) (lf 46734143692867)) (lf 9445881521099733975230) (lf 15302492171)) (node (node (lf 35736342732817) (lf 16443179016) (lf 35736342732817) (lf 35736342732817)) (node (lf 598033) (lf 999881586956877846) (lf 598033) (lf 598033)) (lf 3457321) (lf 11544002588))) (node (node (node (lf 188423) (lf 109962706190408) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 16442245158) (lf 11879702699) (lf 11879702699)) (node (lf 1153045214430691488) (lf 15973679280) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3408255)) (node (node (lf 1812127763) (lf 1144016568389910586) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 738671705165299720) (lf 69823350956079) (lf 69823350956079)) (lf 8523800679) (lf 1105972)) (node (node (lf 18143888236557) (lf 136354744336504) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 7231790286609372577804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3293443) (lf 123151745466379)) (node (node (lf 123705863938193) (lf 138000521592844) (lf 123705863938193) (lf 123705863938193)) (node (lf 12618104422856248672326) (lf 828755800259641370) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309887) (lf 8486403079600620503068))) (node (node (node (lf 1155085) (lf 125359359361120) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 138001461411902) (lf 3557187619) (lf 3557187619)) (node (lf 1892455) (lf 118760409710660) (lf 1892455) (lf 1892455)) (lf 85770967351324)) (node (node (lf 10537312403) (lf 1035940077366984768) (lf 10537312403) (lf 10537312403)) (node (lf 17114325151) (lf 118757322309640) (lf 17114325151) (lf 17114325151)) (lf 141303956185305) (lf 1008908580172857402)) (node (node (lf 121506840682637) (lf 125358956036182) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175256455500754599946) (lf 720652910891106316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3162383) (lf 1144034161180262490)) (node (node (lf 1017911383730454691) (lf 138001058545686) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 121510733439131) (lf 855771894828744736) (lf 121510733439131) (lf 121510733439131)) (lf 3342663) (lf 9371927859933582409756)))) (node (node (node (node (lf 1335431) (lf 12885426216) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 137999447015456) (lf 1400875) (lf 1400875)) (node (lf 69825364451415) (lf 15570698278) (lf 69825364451415) (lf 69825364451415)) (lf 3539291)) (node (node (lf 1187979) (lf 15302492212) (lf 1187979) (lf 1187979)) (node (lf 135252682358934) (lf 1130514569895690302) (lf 135252682358934) (lf 135252682358934)) (lf 131407076245678) (lf 136348502523944)) (node (node (lf 101165808402580) (lf 1117002666804412488) (lf 101165808402580) (lf 101165808402580)) (node (lf 9445602263833815416992) (lf 15570698248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1810621) (lf 109960223178824)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (node (lf 778319) (lf 96766955929620) (lf 778319) (lf 778319)) (lf 3490077) (lf 17046683659))) (node (node (node (lf 4630618117) (lf 119858310889524) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1130511269615927332) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843297) (lf 999900283755282474) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 1140957193) (lf 900822185693216826) (lf 1140957193) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 666609712007053320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056419) (lf 105557411659787)) (node (node (lf 102814874558611) (lf 15302492244) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840344261) (lf 999910174259494920) (lf 125907840344261) (lf 125907840344261)) (lf 17249018081) (lf 119852807913483)) (node (node (lf 10625756950164884652048) (lf 16844898312) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6107603027) (lf 101165136658454) (lf 6107603027) (lf 6107603027)) (lf 3375413) (lf 7379535384781250838556))) (node (node (node (lf 9740061023700435124228) (lf 1671340) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 138003608223782) (lf 16040452267) (lf 16040452267)) (node (lf 15504023779) (lf 127556503666756) (lf 15504023779) (lf 15504023779)) (lf 13691314187)) (node (node (lf 14161191059) (lf 9150566947541339553850) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070832476190) (lf 855765297221763080) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 16712130791) (lf 136347495333899)) (node (node (lf 1279039888305635340) (lf 704596) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 40136939708425) (lf 8191020978444014092300) (lf 40136939708425) (lf 40136939708425)) (lf 3383707) (lf 136348502523990)) (node (node (lf 15101075617) (lf 138004682342412) (lf 15101075617) (lf 15101075617)) (node (lf 16711950553) (lf 130853696127002) (lf 16711950553) (lf 16711950553)) (lf 3440961) (lf 125358017052700))) (node (node (node (lf 95118293082253) (lf 15436447846) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824099) (lf 138002266718282) (lf 12550824099) (lf 12550824099)) (node (lf 1108016365787996386) (lf 15973810246) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 85771235803164)) (node (node (lf 1252017190627065862) (lf 981890277923536960) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 175926223028256) (lf 909811792090447880) (lf 175926223028256) (lf 175926223028256)) (lf 9445854497302812360920) (lf 1116994971229945914)) (node (node (lf 8117288054694580748428) (lf 1867862) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8043708269824413548682) (lf 101164465569804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326223) (lf 15033491552)) (node (node (lf 1315073083908046852) (lf 1130525562327777302) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120410684874907) (lf 999917875270238240) (lf 120410684874907) (lf 120410684874907)) (lf 3178833) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p21090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x357e1df83c89abb0b440d485bf1a82085c12c8a4c9ab733fc26084b7023e274414c4d59894228ba6aac19b033233bc1568d398cae286632885ca940f0154062818d037a03fc68985a693fb028c13749e1819e09ba2bac5d90ae91f1650c87c513c2046c50749f7940e273e066823f04cd1f1650787c5023a28623e2ca0d0a2614440768181141e0a843e289cf106e281c1838a09042e26aa3e2c5090a1a1ef43e588030f8a172613a82d50b9120de03780cd047e34e2417ca410bbd18d621f84328b6f18d42db482d8942280a40fc7c501e22342276c4d109d9206632b861b8ca2186a34ec50b1156107c45343078a1a20b440c8307103e142441c82d503660bfc6aa85dc860f20b441b869d14220c1c507469d906e20b40d9850b105e142441c869d0a1a067c0a681d91066106c221841b0c4e18ac328862d0c36196c1f584a70a5120de4fb80fd105a130425b82d105320a8c187883713fa205a664c443199213ba520c6450c8527f6286881904ea142441c84d10a2613bc32086510b82172c14282b103f2087c52049f7905a27dc08889f7105a04744fe4d299a3634a2416c50d1032142441c85130a1e20b416882d5103e0a8418c49f793ee33fc5074d478c2e18b432d482d8a1a2064285882f0a1220e441684d9083e14a432b86510b96351a304c6510c11355632885cb1aa9355e13a82869aab14346a388189aa71424286884b11060b5442a4d51898212dc14f45c9855a0bf42afc55f0b91353e26c841d0a51353613a82849a9701c42868231045e00a405a8cf699ff069c67f4d4980e2142c28680db02d6053a6a3c2ad04ea205a329c6550ca633ba2c0c5810c9e158a21bc4371355351606b81049a870ca400749e38a1212824e8c0db1a1d273e4e889e3139a05544e749e382b6055c4f049d193c628140ac89d09a83142428682a105f116fe13a85be8b7703fc2c486330b76088a69fc63d0b61159631e85649a13015c07f410580ae027468481048b7f0a142df82ac9a7b19542e44d3b898212dc688829a8adf193c2b74d39808e02322adc5f7013a156c2bf4d378af6027269ac63d0be134ce02c805b14b134c61468a969a5f142c284843c99ff01c467f4d2d81ae1552692c05f000203fa68bcd09013915562aa809c9a2718f42c34d098b0e18f42bd45558aaa15f2682c193032e27fa680c06900d6282a55dc64d0b0507f60fe88408b2b18cc2ca4a41848a204251fca3f135a0d7c52045499a2e291c5308549042e27222a4c5491a0a28bc68d8a888a93345c5238a6103ce01642a4806f1a4a2aec28685091512096411c8a7300d609446848d0105f20c1410885b10c7a344c2bd80bb07320272680cabb0a9208e4539825100d601640d88abd19fa154604e857b0aa216c46804d099512346c51780c5139115562aa858901fd16be68485ae9a2f152455d823f15112a6e0c980fe82cb059468b454d8c9a16ba2a4c9df157634a468d8a2f0182019c2898511153606c40d681a9157a280c50e818302ae035c02b8d050a1203fc2c185850a9215342d18591037e04dc20d880295372aec69482590a1a142454d82f89a57193c2c84d298a261434124824d00e60974693c1ef0465349655d850d0146142405282f904ca2a22555c50b0a120e2c5598aab06460d7468f8abd1a470e9c21e4d218c9a17b268fc39d00b6065c04e85770af615242a885ff0be20ee420c83569a3b193c2bc4d1b83461434284825906120be268cc5a3037d345e286850b1a2b01c40a64d13898212dc02e829a9a23143428481a3060e0be2687c1a919ed343607f805f1a17160c684c64d0ac12a6e1828a9a841b01cc1064cb380ea32ca2acc5590b69341e12c80cd04d533fe286850b19fd083612e822e840f081c00b820c9a0b0624286850b0316063450e8a031a0701c467f4d0183d2084267fc0e102a133f61d28ab2957733f428784b709622aec1528500957733f455d84fd153533f644082d1191e14244414c8d991a13aa67dc01919f300b41024cf78a1a142c67ac07102a133ce05b82f88b7f16fc2e44cf1825a0572677c4d10a5133b632885c08abb190c2ae8ceb8bbe0bf2674c3bd0795339e26d835107ad33960d882f9017210ea671c4e119c3132c2a082a30a05157e2af85da8c53110c1de862919bf182c1e545c38b860bfc2ae85de8b7f19542df4cdd8b3a182e322860a8c33186432a859899b7142426e853499b3181c66bc6550c3118ee256861d0c8a18ea66ac6070c2319543084cd38a1a0aec15e827f0459334632285c2999f105404081d7030533360fa825f0459332e16585209993190c3228628998f14e42804cc5877a0f22661c01500560d220f8c1f103de32fa660c2bb197e01cc0f7825d04590afe28682c5057d32fe28682be997b028c05384349977142429e8cb98592148265bc6330b1132d605680b3005d32ce1d383869963037c1e34caf88220e4a656c1a50869141e2a085069957137c2824ca9805603ea653c411072d329626584dd0a05328e05a81e29943142428688e8993f033c64ec30f04dd270612d84a2886f27041f389c2886710dc05b84329937105464cc2cd0a41325e20a8520992b097c1174c9388221482648c0df01d20602647c4d109da149c646c63f191719543294c8989aa13ba643c0e90295321620c8c8387820fa24a9c3b512a5) (ReplayFast.packedGroup 6 0x283e02a850d14da01cc12f80c7141d28f612f84a0946301d41d48383070e00b4190832b072e28c451dc0691467031c1b08d1e9463143412780bb046603345324a0f84660d8452d81ef04aa290c506c09d042e00dc2bd856500c5280e55e83d3140515fe2bf809c93f727fc1f389fa93b300341b949d79a0235a409c80d71405273e02a810091af028c05a826a905b142c284850d11c2235c1f383d313f51a761c38a6c844b1594301400d84a60aac00682248c732acc1d08ab68b6b15dc04e4003816e02d428484a1000515a615588d88007000c0d685690b67298412a8aa28ad3031c00181ad0ad216d40c480b5015201542868a61143a2a8c55e8cfd00d202742bd863d0b6216cc539823303ca07bc5238217042116ce2da8a1d00d2062402a8cfd013a15e432785b9055607a4110458980aa02742bc864f0b7208921bbc32906ed160e1b083b885bf0aac16f4003800602dc05a8509105915a626084b7036206bc14f40038006275a03cc6510c7212b2001c00301fa02dc05a85091a763562001c07913ae000c05b80b50a1215a2001c5b50b06283450783050005160e0c480c500aa035c34e8a070b0616240a981570c9a18cc00185610b6628544e7830513b1285602a8217006e017a4ecc9d9106e28ea4ebc0fd1aa1161e15582da80f30bec06285b5031201542c38003141201a434e85830b121934319856d0afa275c04e8a15146200dc5268a511ace01e44e94a158b6a282403480c5149a20dc4e9803300f1275e6b08a4c800716d405180b5000609bc50640038312000c06280550d3a160c2c4864d0c6615842d9830713ae273c019821700bd01e60ab807893ef29cc53a8a468007062405180b500aa27dc34e85830b12193431985610b66000c10b826f139f02dc05a8509146e07a4128821508ee1294544458785f606cc2da85130a22060c52a89f700d2144c28881b30b6a060c02a818913ee1a742c1864d0ac2162431985b30006085c2c3863d0b26035c0a980b5142a04dc09a83e7139e28dc542821f0362354a4e7c0b51ac6273c5228a330362349c51e4003818a062405b80b500aa1424004805f04a2000c01b8a370426358c23b84a514e527de06285b5031202d44fb800904a228346b18a0a93ef16d405a821713ed28560a980c50b6a062402a850b0a1228fc31985890b521a7408181bf087e10cc50a83d3143528fe0d980c50ace29a451f49f793ee2832534c57d0a2614440d985b5030603140c480b7016a02a402a850b0a1a00e467c83830716022c553822f073a29a4128809c99f300dc05a8cf8947f144c28885b50306060405a805500be018410b8a3f19f3290c4e78a7e947f011405b80a90a160e0c1c3838b147e022c67c4a558a2614440d985b50306054c06280fd031202dc05480550a16282403480d70d3a160c2c3864d0c7a15842c981371a4a296c1c1838b14b229541b0803900c1349626084b707ce297c0d8829e9a1b094c53b45b5825205322b4c4a114c1002602a85690c4216d41088009000634322b4c0550ad2162c6924d6b8c661752693c0d7032601ac15581350d3a344c2c94d1d801e027468e854a8b7b18842de4a378a1a28dc53280731a4d35a66b48a1c94eb07bc53a4d69855629ca2f5c63d0bd5359e12780cd1ac629241298a531acb0c141374d6380de143411c822e9ac314241cc8a611abb096c25045978bae18842cb4d5b808e08ec2c0c1ef040903d601a8055018a0554030858101e9354e53282ab14ed34a6417830094eb14340398235046123a602a80bf11d12796019803513ca273441b89e691d301e403088bd8aca15c234ec0d701fd17061e0841907d516ee12c82f8860f02d44fe422380d608820b2c2190b6e191a0a6c7c50b7605340b2830719fe130425b829f05a2323a0b2ccff098212dc0cf81651a520a7a0a6c2230f8a17040a68d5b05421a740d48d4104b228da321ccf701b6061a0a6c7c504461704038850b0a1a067c0a681d10c861a766a98a3c8c87346c51b45c18f8a054410285bf99fe130425b80291a1e0a7a0a8c0710a261444285850d002a012c023814f02a2067c0c345bb8a1222dc3e285090a1a23a41118cff098212dc4f785be84471f14038850903f2088c6ae819f19ee0594014869d1105088e2e087c50a1a13b432186450bbe16ec1118d5b0542222444785c985aa0bf22ddc7c500e207e40cf816519ee00a434e850d19fe16ec422884b0b920a8442a45c183f21f1467f80710a12143418381b3033e33dc0b280290b76170434e8883109622042e482a310a91a76289850d049a092c2e5c25704651706284850d116e22d4444869d0546223c18082d50bba178c32885e50b96197415684a90a5116ee26084b70532346c53a43078f8a0c1c6ad82a511690c1e6ae87c51ab60a94150850d121a172447342238f8a356c1508d5d19fe130425b850d09da088c32182750c8a22f42ef8d5484470c1c3e28d5b1aba13b432186450bbe190432885cb0b8207ec0fc82a100aa33fc26084b7050e03b409085bb018a088c6aac2fd13df0b4414f4223896212fc2868715117a242c15882ad08e211cc1298223031e0d942dc88f10c9e15e42d2809d075e07022ddc7c519fe14344f7830101a61c5445e82b1055a355412985ba9abb0c1c3e28d5b0a12143447488b719fe130425b8d5d053d)) (q (ReplayFast.packedGroup 6 0x15428489fb026602722a8c43d06e9152628585090a1a238446c841d11a50dd60ca8197154104ce110857b0c7a17c42bc864f0b2204bc0998635153d0036001800d07320e746978386801b0dd400680031a5e15d468d85110a1e114c2a485508aeb000c28482590a1a0be41828d1b14451526095850b0882262a1bac3750a9200321bac00d0a1a0964001850905f20c14547800d0752143412c80030a120be4182837515220ca4097812b00d217ba1bac509044100361ba800d0006142c2848a3b08790dd61ba8399073a15d21bac00d0006142c2848375087915a6039825701750e0e03a838286eb00341d585b300d2065402a809d0af2193c2fd83a7025615a41b08375155915a61d58069032a015404e85790c9e16442bb864d0ac204ac2b48069032a01544fb809c870f0e7c557400d801a0e1c2bac639156515a61558371946204e2006c387153a0e1c0958055156606541cc806907522ab452c8255013a15dc2bc864d0c9e15b42dc85fb06e200140068a6b064201f44ee43878aea18e44f185750c7216cc1ce812b00d204a400180550a16130425b8195013a15e432785910ad2033c4e98075070e008405d82570f4a275a4e9c39d0256274c2bc864f0bf601a41b88ab693a70ca455b45698c72143c28884530256142c2868abd145e27dc22085688aeb15d44f180b9073a04ac034850907522a7c19485ef1293088409745ef8bde193c2fd83708aeb0d841ce806900aa06542ba85b3013a15dc32685611292280c4e9810b00c200d44f649d3825201542898511098212dc14b810d00c2060401b89e4929315ec31e85f10aee19342b08361073a17de02a8a468aeb06541ce806900aa25242ba8a5b013a095452f83d313e2044c52e4575875206541b0839d00d2015450f809d04a609545078a4906520c841ab89d30bee15d44ef4a1f80aa15e42bd864f0c7a16442f8863506ad25261d48195073a04ac03480550a22142c287845314b60274129825514be292450f832108820e4c4a44a5b875202e41ce85090af215ec327863d0b2217c431a82210265295626084b7022a0a5a31ac195025601a4005832902720aac507412b8256142c28480030c6a10f2523c061000a0d5a522c50b147f01d41c346358c6a04ac51dc3ab13c518d6063850b025614240018d230c6927661b183b88c6b04ac001850b0a1218d41cc843c8c7314246ae46358c72094c0ca806900aa02742bc864f0b7217ec31a89d9155928ce0ca80691a89276603489d88c6b18e41298069032a015404e85770c9a17fc095850b0a120d8431a83b88c7304ac31c850b0a12000c69146398256162431c82d10b6606540348055013a2a244fbc57b0c7a16c453082d10b6601544fb821703ce0842506c39d07362ab24fdc25514991626285850900060eac21e432184ae358a095c12b06422af22a8c0030a12143412c855105f10c8609589e302560c840cb80690556031c53081e904a633f42c4432182560c844f1c5491545235604e85770c9a15b403e43218642235412b812b151123560958a728643031c09582d10b660c8467e819700d2015404e85770c9a15b446a49df806601f246ac07500d2000c285850d14e608cc01681ef070a291c555803700fa277a416c29f0f4b044414b469d814e09ba190c3e702562ada098ca91060a29fa095c13102560ea419089e2825704c4095832184b62a12095c50902561282097c39b00aa0ca4097413380aa04be1b08358825704c455a80ad155e0ca41b08133154204ac538812f1a623412097c50906c204c455a83290736015409783208aa30c1454b412f956a0e6c063806900aa17c431e857b013a094452f412b8a1a031c03480550466297c0f281ef148a085c01b80630ac219342a3800f025e04ac2a8413382622abc1b08329015a0e6c063806900aa14240ca813314e2094c04e857b0c7a17c4190c359044311dc24e413380aa14341198a5f03de09545068a44826304c412d824f017202ac1f3850b14fe0e1c1908a3b14f904c628484a1026204cc1f385110a1e14341d48aad153e29544fd882d07a6106c46a84531a3629fa099c5091a3e04cc12983e7032e04c40348055018e0e7c04e85790c9e16e4110413387ce065c034850b02661a7403a83a900420e1a110c7a5044128c600080608f4b07a452d469d87ce065c0348133148628c45354133873e283c5564131826204b409987a50d3a28cc1308cf9154128ce4ff80030a12143467c8aa105f20bec5038a2b1a222a5a34ec69d00d2142c51f807507520e1c1908a6d049e09845198a9c94db29b451fc69d07ce1e94099812d0006142428689fb153e098417c82fb140e28a46888a908d3b0f9c285850d055628fc00f801b004202c405982330d391e960998131154e33e46988aa08aa301a41cd87a514e209442a847a586de04a42898511150a358c68d839303061e9267cc0690a1a0aac538807304be290c1198a5f156a07940f78255148a00dc02a80c7073602742bc864f0a96350c5574aa780ba28fc67c8a9d04c22a9a68fc3a9094133e61f3805d147e142c52a807507520e1c1908aa7049e28ea553c3e714aa29b61d489e294d309842504a55953e0a345484a3f87ce0aac51f8a6b155a290e286807304be08cc016850b07520e1a51fc2ab026228c61d283e700d2000c288850b1462) (q (ReplayFast.packedGroup 6 0x29266a78a47888617c432d4a3b9a9e0f2c51bc60b0cb10d3e2a08520868f0d1c00c834e946701241c58a3186560d22517c41b08850fc620f83f094570ef4514c6090791289616a82ae9447130c238846f009e0cb41a445cd8b9a33446ab4a1f94120f2a50dc1d90631284616882ba941f103c0a18402941b118c01743ed88360fb2504c5ed0c9213ba503c06900da275c1df8cdf0c39281612e82f8940710344ffc4cd0a4127f62318461005d27ee1e48335072d27de162852093e7135427781d7905e0bfa0e3c1d7038e02ea4f8c0f102c127b616882fe93cf34f42cc42b184ea0ac24f2c1ef0459278e29b85350572097c1d5849e93bf01a403381b902bd27662e089d90c3927760d9831893b3290427749d7877e0fba4e9c0150409273e20684068b4b16940de49c98092023a4e3c383147e0cac65349c38096082a4dfc4cd041526ee2098186937300e41af8359026304c403049b5834e03840a443fb87f616ca4d8c0a7014a128222ac3dd089f115428b844e935f0664684403f818600fc03e49ad82923454074840093570f9421a431384821482186c63106910c0e189830d0a4109b6181826c93530b3412549a5877e0fa2108c1e7042228524a4c39f0b6918d602e81ad017517ee02586350bf50c2e1858520917b018445e807a91ab0be416388d491d3096c13548e1861209ba46cc2ab032a04d246ac279197d201e1918356900b06fc2d2c07b0ade1692149c293052213223e2c1bf0b4e344c07f47a5805a082a2a9ccb70aa519561e981008ca316d468c464f84c2128a0f8c1f1040919360a980fa8a9b159403142118ac21534108464586460d6231ec2cb030118e6236834c8c6f0bec5034635805203ea319cabb0bad18c6197832d099118b602f8d0b0bad0a7629c8ca4852b0a5425e829c8c570064654462380ce2352006c3a10019188606389d886ef01b41bb461784aa28ca07ac0d501e9185603388e88c1b143466040ff831a03fa302c18d139d10de03389de8007000c21b45fb80960812031c05500c5017e02a805e80c30154030413580d204d2108c059042101f6033807c826f01a409b413980d204e21acc05b06b10dce036837286af016c1ab421380b2084a10ac0590429040602b81008207015c081407b80ce01ea2fcc6450c29166e328859a8a9f18f42a745b58c9a16d22a3c64d0a8d179632685f88bc717942f145d18bca17422e3c5e50b8d16862f285a08be318b431545ef8c5a185a2f6c62d0c19167e316859e895b195425645d98bb2188a2f4c5d90c091176310845c8b5318cc2d4454b8c9e152a2d6c64f0bd1155e32785ac895b18dc256445d8c621172007c557001d154e2a9800e8a9f153c007454b8a96003a2a3c547001d175e06b8057153505fe0c5817e8bab01cc66645cb8996331a2dcc4cb1955141e265850686ff01d41bf409180de0242238c4cd08e10e0603a8380870b01d41c2423380e608ca116c073045908be039822e846301cc11845358a1214d215dc50d057514ce28485328a6f142429b44ff899613fa201c50b080510162858404880f142c20344018a161002047c06f011d0236037808c88df13342374475899a11d2239c4cd08e5140626585008a0b132c28245038996140a160c50d05810af628682bc8573143415c45b380e2321a0a5c071029505260388148829f01c40a744098a1610222d8c36f0aed12de03984b68b23000c4e1458f800626fa2c4c0031351161e00189c68afb14ec290417f80d203540aa813482fb05fc28f817c8af7112c2bcc1a508750c7631085d6862b0c7428c83148aef0dc4095850d04b2142418289fd05f1156e2b685518c9a163a07fc0d301fd1526066826e89830a8413744b78a1a172a1b8c003137104ae1b8812a86eb041c075432180e6325204ec57d013904ae09581e5800626d2099c3dd08ad04ae11080031356000c4dd8069025604cc1908a751a66283400189af135a269412a803d01862352099c133025607943e2412b86ea28442a8812a86eb15441ba4133898212dc14f81330443000c4e441338266033c12d84c1096e327414b41338266152450280c9044218e22a4c6390ab604cc1d582210aee15e42a480c9145515e60648a288a930aac287851108a60f9c2a44577819228922adc003136104ce099825304a2294a099c13314cd088669983991a0202742bd857d0c7a18cc2d885d50ab60884053857584b609ba110c2fb1a6615d42c38221141115d66998a530443096c28481e9044208522adca5514dd15461d58638870f074418f414d900e201416a88128007000c0a6437199fe3542099c255149104c66908560825706640ce89ff19fe286a006c05500da156c0974003818e000c1ce83870b122aca001c00d14fa003454481310a1229a409880030a1614242a88361026601a402a800d1a1a02742bc864f0b2215dc3268561043e04ac6a983708267003453b8a651486097c09941e5832a278a098c00d151200341d58131032e2a12098c3ab001a2a1400681e50262094452641318006142405c850d0aea0be41d4813100d2015404e857b0c7a17c4284894883cb143405c83a9015a0d840068a650466079405c800d00d201545268a7f146e0ca401b821700c6158432685ed0a8e0d5c00783d301aa27cc541810f13cd15d61d480b9001a29dc099c00d00d2) (ReplayFast.packedGroup 6 0x1d9c2208b02889f09b420b801f15ee2b9c22781170d2e2ce461a8c7d17f60d8c22089c318ed1a5e20b844f022e0d8434b444f822e113a573cae706c22eaa57bcb2906c2318a552c36315491a5e02e8b0915ee11042abc3d30ea909b66be83610aae1a5c1368d7d1b020d6c631836318ee35746bf4211842e08426c1c01d002203ea6c0c54306c2354c6274d7d84da1a5c2ab8b3916520d6c1ae8b331aba35f46bfc11708ad35f62a18d531639194e32984ec9abb00840088411069134be57e8c13858a052227fc4dd09fd168e0108011099a0d32136cc130aae09b408d8b2a84db155c34b8c131a5e0ed405880a108961114224811b06e22c4c4db8b030a42168c1288255162a2c8458b823704d9168e1ae8b230cbe032402e8af1031a0e7405880a100a616d42d181c105f635726bdc0b1014209aa6a1c14304f20aea697cc130aae046c5924c8789ca350a609c6970aae0ed4609844b190e046c6b9864d80220d6c062805d003a0d845df8c67184a063431c8c0f142a159c2d4864d037d2ade55b8d56990f046c1b08bf498270d8408d8c648d2f321c34b474186b60f8a34bc69718261d041ae8b328e830ed438387830e82304c02e8af70d2e0cd427886410c120f341e8875498270d8434bc697190e2b7e59c836318ed2b6e1ad84948d2f0ed42ab801f0d2e2b6c61a469786b6046c6128c670c7234bc34b4adb967231f44e1c9c315b6304a2abcadf15c62eb40638ae117320d6c31c8557172935e6570835b1acb0084008834895bf0d846bc4adb842e1a5a2abc03703ce085c50a81ff8ac6155c0ff41ed95b202c4050825515be359456d41eb83da07ac2564d7995ba02c405082a104de2b6a6bbc45f08e135be24a84931adb117c23949c388da270a31cc021002218e25e9c46d047e08225b7cb6f17a605645bb4b6f82b605545b74313871e0c4a081c2550205359e0458396990f0d6c638c70707c52be6057801d0296345c67a4ad3990e13c2561c72715aa2afc0ab8ad28e4f1c9c562815915f11c9e0ad81551585197e033806d0cbe2b2c1c58b268e0f35bc3938d6718e21c1a6aec26f162d31c627e80b1014209bc58b836118811c966b98b248e0f35bc1f0805d1ade359c27e84f5053609cc14a82d10e4e1c1c39286c10e3a1c7c6ae85c50bc201741438c7105fd359e1528d670b9713742e54d5d80ba17b42f88ce9088631c607681b3023d1dee1638d5c8e4f0a8c2a087270a0235b463847279ade35dc07683e10e4e1c9438e877b0e3d35d601c8cd580c20ce42d685628ef7017454e82950e5e0b4451d47278e4e12146bb80ed19aa1dec1da87408ef70ed43bd4cd586c635d23bec3bd19cd1dee3aa877d077a339c66a83cc8e4f35bc3bd83e1076a1c9a6bbcd6f07c235dc01080111af22b841a68485076a1d543be8351174535e66bb805d0e4a1c7408f871f036618a2338c71d01e219c26bbcd6f1af2017408f81d107c235dc6bd8c649aef02cc0578d769af70d846b4cd690e3935e605980af165635de54e843a9aeb0d745924ae195c20d841b18ba695c32b8c1ae8ae09ae70d841b18c5c995713841518caa9adf35cc1528d6e9ae70a946354d7184de2c6a4dcc323137135b605980af1ad935be05980af1ade14e421d4d6f816602bc2818d6d89ba10ea6b4c67101e21b026b3c0b1015e017414a84e1053632ac13c82f89ac70bf46b0c5e30cb9294e1668a529abb103c0a181809ab310541a44d53816202841374d51881e14826a2caa11aad350e02e82ef1a7709e414f4d33842e300a698c45f090134be5928217181d2a7602e82e7052917de28e8a9c8be7159c2f983610bed349e13c8d1b858a0aea2adc0c3032e05641f3807b0ab6346a692c40f030d15361dc854d0c05348e2f585fc9a3703540ac81369a33139429a4d17858e325a09cc3e70271344619984c89a1b028404f832b009a00ba682c25104293406025847283af075c2784a55858629520afc61902bd33f628682c30a4132e626984ea954f150c65c44a7894e12a45534a9f89ca0b9c54f4a6583462992654c45f195128c6238846f009e28c267cc2cd01160922666c33b068600ba663cb1318460d7c6124cc189be32ae2a085009953121c2374ca580ea01bc1c94c9d8aa603fa64ac1df063d2e4e20a8392971b2e4c5c6815716a52ab62058aac990f19046768d56957b0a1c55bc5c70c9613ba55ac06f002601cc012820b04952ace5c7815716952abe3208ced1a992ab603a807108561012555c3bf07952a9e1e58aa3850e2a862e3860e953f14f429b447b88f6132254ec9bf04952a6e055809f04dd2a5e009802504152a3e22e800e9513106c1f54a8583a20c62541c06f00e229fe20981d3030529f6055809f04d507ce0f981f5099129de28c85150a1e09fc26481f5197d0e8e03683a30b69067612a819d1a6d29d60d482b5029129ce26b852694e3033c537c1a3017529b60678a6b834a02ea534c25704d5194e329863e94cf00cc30a413182620d5a40cc81907d504d6019807a81af064c06b813494cb01cc12e80ba94c3034c06b8b4681cf039c67a4a5f809e00ba52ec53b0a65296e2328a5989ce1322138c0a7014a14c42504103831a345c0814091819a0242134c271014a09a22efccd10bbd295617082790571294e20a808b030d277616889dc94770ef451d4a4d883a)))) (q (q (ReplayFast.packedGroup 6 0x17621c4c0770ab6010411181c106b635742d1805d0b120c4610a8aee83830d842124103991a149203bc07d03da01041ad8021002204742ad83110b460e241db810300ee070428b8d5d0f8a0d2457c84150e4e1a0a0e0c3890622040c03b835b004200441c98348820701042ad831107120edc1ad85a302062b1c2b982151621040e020807d0ab60c441c483b7023a197c1ad83110042004403e85a5069207b411180410ab60e246ae839307be0e741db85a301a6040c1e981c107aa01b40348b3f15fe11242c6852087ab03240c6839d01a61d9a0e0c22303da034c03e831107120e742d283df06b6040c1e883d51aba168c19a825500820edc3cc84eb0c82192c30485e305fa0f243548aa70e11040e064818d087e014c330875f0202344c08185a703821574278465f86b6168c5628573042a2c022d2c22300fa0d6c1da875507a631c21c4c31106b60084008834906b60c4401080b3148a168c0208389042a01f42ad8041023a2c04188838b0ab61694564465587fa052a2d2c18d03da00ec06083b50bb1155e1028472876f02c40578d4102550c46111855b0622156c03e8041023a088c0f6835b0aae113c0c684fd1af6354c6b782fb047e0edc01d815b0182169231cc4cd154d18de1e384c880fb088c1b0807c8b7b0a943af458b81e21cea03ec1ed01da017409080410162327c58e4041844607b4008801f0ab60d745968b23162e01f401d804115962f4c587407d8c6e16f42ad835b03da017457880d304460d74591858b0b0a15bc5968b1300a618e458781e70a960ca4593838b1596030c03e46378ab60d6c111835d1aca2c8a2dec55b04460d7432f8b228b171a5c2ad822315ee07b402e8af101a626bc59082671656112c1da87070f06194c3c38531165d15ce0108011071e0d222adc36104450ec602e812284cf066c32a422384ce31041338223076202c405088e08763017414a437f85a20a52133c22304ce313c08e8222863b066c68442db86c631e2133c30f1aa505d60ba852084470dfc0f683b117ea2fb45f982231af6099c11f8be9042e1a52133ca270b1e08541c78266844700d45bb80bf04460b6c2b8807a85b72ddc05f8bed06b6159450a8be917fa18e4133c36317f1088e5bb80bf00ba2ecc0698bed016202bc050801d02a62dbc0a482a90ab62fdc0cc8255135e00242c58217063a2fa416d82fb04ce08d4111455b803a02bc0a482a914ea088e5f88bed03d2094405f82230b7a15cc21b43b180ba0ec431b855b031a2ee22adc37f03da031401a835b06c60ed40df85a70aca017c2ad8c4b0c72314231bc69706b607b41bf83b106c619dc31b858f00ba008400889f9178a356410a463781a618dc6a94677876207b4076805d02420dfc1b1868307be19dc33d868b0e830ef426a84eb145219021d8c1ed02b6054c1bf858f014201740088363076227e45df8b65178a023c1c7821517710ec600e8153015e07b41bf83630e82052c2c7835b0762295c6128c330f8a085460e43b183da02bc0a9801d06fe0d8c3a0814b02b6163c1ad83b116fe2e0c4ed87c5042a2df23e2c021002210341a443b1815e00740a5837f03da03b4050805d0022023c1d8811f081a163c1ad87c50b4608523e2c58f154a08521d8c3b10142004404783630716312a1d8c9bd13860ec43e249c380da31324dec01d04aa09446248a7518751f160c680d3018a1d9e02985548e8305540a9858f014200445098b6f17c22f94047838f042a2f72341c3b50d051a5e0f680ed0c47017408f458d815e028400e801102de304c046455b983a085c603444582b6030403d437f9672163459281ed06b602cc05780a100420074008811d0d2e188c222840b0822104c59d814b06920dfc0478afd16622cdc56780430ab51a5e2c68543016202846b8462383da163421f8b070192188c4de858f0a41188e02e8af5031a014c3e2815b159e02bc050801d0022054c0aa8d2f011917660ad88048b1b2c9415287411671155e582835d160d113e59e835d16690ede1ae8acc86230d7458c41ed862207b41db8b25084f0d74591442580ba0d7457943b783da113c08d8ae08747105c05980af00ba008400e850b0b12291467b83d300061d42188c36303da0d8462e844f02362e9a185c45f08dd09b621285d90b1907b61ad802100220d242ab844f023607b210acd5306220c2a0f6c26d07460e942ab844f00ba0d845688ae907a6188c0f68441023a2b520f6c21508da2b5c1db81ec842b019c0368abf07162b920f6cad903ce07b402e8ad10336014c69b857f1a7e176421382150a4602cc058847709462baa311c3a306c2155c574844f09fa2b6a1d1c55704da1a5c5d6835b1af201745c38ae30ece066c0638b9900a6188c5ac838b17520e8c2b08639142a2e52311c05d170e2b8c3b3819b073e031c02980330c451d9e5cc8255173e2e941828d528d2f155c08d844e8c9b0b1c0a5455784da19341d28697089e105c02e8361165a2b745898af10cbe04641e98b03019211042ab845309ee14ec02981030ebe323c3b1455780ba155c578464d889e09b45d1811917ea1104592864d17e91a5e1b8835b0b46113c13680210022145c1a48411081a0e2457c869706c22e8c6308be107ce04643b3844117e91a5e1b8802100220d2428b85a3081a2be41c4841115ba2c9c57d83e70232) (q (ReplayFast.packedGroup 6 0x2dda27fc48b09fd14b626a89d88a570eac21a4507874e0e0a27cc3e1054e141a0f6c41d1451073e0e78af3039e2c8c27c852b02860b1c13c81ec8a5713e443c81cf10be0b1c13c81ed02520a042ab8865110621cc20d852d0e0e1874295860b08de0cd46af44f990be073c1348b8309ee13e46214b2385de2c8a544c02d177d29de152850094b3029c21d49f985c629da4e7c3a707011f160f78ba68bcf151c2f383388c1b005c016834883db07b430684708a5f133422f8a58839f073c42f452d877e2a22295c46308c22eb2140c415010e1f120f6c4c508c62c1a0e7cb83082a0b1c0f68143039e14b429782bb057a131c262828100e6101c2958087068a34040c2452d858e07b40a181cf0a5a105421d80ad01660dec1d5822b139e0cf419f83450976130c26383c5005e32fc0fa8483092514b60548b8684570dec1c841cf839e17620f6cb83082a1334286822b067a0cfc1a289f9175632c4652872b04fe2eb4296802903ea07b42494bab84560cfc39582c7082a2eac4fc822b068a0cf45d684e5177d14b6163827f175a0ae42968bbe803701c400d8bb2977f00a41e38b98977309fc15c49f993f208ac19f8345067a0b1c13c8a550aae2bfc2738bb9092607d25dccbb9175927e62a28b828aaf01c40128b06845727e42ab8c87170610541638397177e01bc04384bd0a5a08ac15c4bbf882a0e5c5df806f010e2e645d649f98aae2e0c2a28415072e01bc0438a55045727e4058822b17592efe16384c3098e0f1c239813f0c19155e016801908c2155a5dcc0b104592ece15d82bd00e609fa5d6c2c704fe00bc09f8b0684ff09fc140802e975701c4037818494ef0af415d8073097a29da5d4c2e306312e9e12b822c94ef14f41718cd3057a26f612f85348a57050c1638b8306fa14ac2978a77137a334a2eac2b90baa13225d2c53d05c614da5cfc32b07012e66266850d04fe118c2644b9580ae34b20eac1d506352bfe1708afe970f02d40d88cd29707133457a4b7d82520fba591c4e1164529c6538828896ef050c5b7c27905de0aea5b2c27905de0ae259fc489054a0f842dc4b3d90ca2cee35487b696731ffc59c8a2883db138c0f64b39883a1faa1c2c32b07092cde2fc861c95df14e45774b35808a0232598cd4f12f12c8e1528572963b139c23384c89623130c25d8482960f32fc15d825d04592c1613c82eb05712846677812914212c06265850d04f2138426449f993f208b257fc2a10ae52bf61e0886095f315742754af784f20b024fcc46313f12bd62868d1695472a8c1e74af384f20b8427082a3052d299620e8524942f0ef453849ed836627b2506c47508e20d1450645a58bde17b426c83bd083a285a0e7c2c7081a0dec0a185a50806130c263860d057611cc12e838b045a060c0e7801f14c9073e04081cf03052bc60d9830095df137429945a5881e0b1c2d24aed866234421a7c2c3069d2bae161827905c20aea354c0f1094f129c354469785de139429b43cd8d2e0f32314c41d0c51296e286827914b5281e0788a0693ef14344fb4ae989be120a573c02b147d2b96164834e95c714e43844ae180821cb2395c0410e552b6e6b7847495b3095c1194ad7805200ac11980b9147d2b0605a80b715812b5612e81a905f12b4609482b0959f0cfc33b4acd899614fc2904ac99a5213ba4fdc4150c8218244fd4ac78752097c5604ac589c6120a0fac1f503de11c2560c233005a28fa553c33f19512a960d380e102951aa6277864119da18243544a7195420f2a52bcc85149333646744a1d890a117c50e430b890a0c2a521c4fd160528a626b8524944f0bb414c4a1d89be11fa50bc3c906ba0f5a50ac3bf13ae33641e44a0b9416265a509c5df0601282e20d8990934f0ef44d348e1877a23821a7c4cb069d27e60f7847293b7107416a81b91491270e0788ce8937b02c401749a781e223824d0c33f08e5238626a8a1e86830d041cb4805868a080c23947c5868a0e5a3c1c2a105291d9e02086c08eab095c137471d80821c72393c48309191c2626e85368d530f2c34bc4ab050d1a2e20e8102842b0e8c10a454d818e15322f9c0c110090b7e06385f2833b01640ce419784a60b7a006c0c7001904e60cb81388d07096453843f187820fc21bbc3a106ed176620785d88413013c10444458356195201dc03b088919de20a8d6681ff015c07f4437817e10da330c06900da285c0358a0b148628722c7c50b0a1a053c0158d15016e28fc0d4812a874702bc2c7850b016614241d1843d0b21156e29e855a89ff14e427f43fb83560fea32fc53919b517660a184048b4b050c20184c7197d168e034806b056116361d5825f017505860b080f10e8916264eb87448ae709e414b455b85ce346224ec4c70535126e685806088730eac0d88531087107a60f48d0487ab14ec29b4389809603ea188c4db09aa13644d042db86c20b6a111ccbf046a1832104c23508da07bc10441ed899218c40e0c467005d040e268810280fb126c05c849c80ef0124046404180fa017403b8041044607041b0811d15d90706111836100ee088c1ad8021002207b41a481c083db07b403b805d06222b040ad81b307aa0e240768683084b10540c3431180ee01744d385890082088c1ad81c10ae60c421eac22306c201dc02e804115de147c28e805d0b1208521dbc03b0182) (ReplayFast.packedGroup 6 0x100a10ac75103771c1c253875e81b3358462e40d789ca1a1c06b866b0e0e133c3d080d90e920ef41eb85ef0cb6149206cc6870cd61c1c06b86f7042a02cc057843b01b2139c3ca835500ba2edc35c87a10dba198c3bf874908f20b4416b82d9052a047408d8bef173606ec077805688f3293451d8c31036603b4147811e81b31a1c335870701ae1e8436e877f0e920ef433184cf00a6139c3ca835308f2149417986570cb6182403c85f119d2036413b844301e6327235cc7070f421dfc39687488d0f035c33587070ebd19ae27080d70efe13946a342b180ba318c1e98bc0842b1dfc38b870709ba1c6420e870c81af1bdc10a80d70efe1c3420e84e50e31085606b8215056112f66b78cc4856313943a842158562035c37b877f097a103c26784ef0c82286467682150d521cec20e84e50e99085620b82150cf512f63bf82b101ae105c37b84bb080604a425e81b90efe105c26784ef0c822864676866b042b107425d84e50d1a283c10a8c328cd712ec33587870a5919ae25d878305aa14b633d8a0f0de112f62678ac88563035c3bf84e51ace1b2206bc77f0dee133c05980af09de18fc6458a0909ce139421d80d70e2228a438c40d789ca133c277864b0bc612f434382fd09ca133c27786490be234143468d710c7e18443208a1919da01741688295042a1ddc1e0852d07b2064c2eb866b0b0a0b4c06b4215895e12ec507840f0e06100c6a6812903f21ae415882cd043e08541224687899e13bc6b886490be23414273863f1916194c16c82d505ae19ac3b786870976283c37d466b89de18fc30886410c360f042968c8507b201a41cd8b94897b133c27786490be2341425e84bb0dc219ac32982d505a21af41638a0f05762f743664d718c96178c6b2c1bb06012826081878389ca1d8a37bc4e50dee35c46b284cf05421e0c16886530ec628246ba4d7d80821c7a37dca290df535e650c87868f0701743c145c1825a170237bc4e50ded036606c80d307951e1e13a82ac8def35c46b28d790ec635f437b8275099e017455e80ed0b161e1c33d4d7d80ba0b843c14d798efe10746b28d71097232243208ced0c1235e43818d4d03f21d3466283351af711cc3c84d799aca1dfc64486410c1210743a884171ae212ec507868d1af233a43a64d7981e21d326bac05d0e9a33a407680f1023e07443464d7189ca1dfc36486e1083a040c6b24d67883a1b826b2c4e51ac91cb61de8d670cae196c30485a507921cb46b7c33506d1359e26785249acb1dfc27087a11a8e1d7c3a484cf1aca14923c3c1d10f0d359602e86570cb618242f88ce9088603b40d987878542047a3a8c77f0f0e107420d87509abb01046acc71f083a1cba6a3c7a1083a1d7a6a0c05d1a53131425c829a895b09d4256448180ba139c24084c5053d2fce1918d74832f06540cb4ba98a7a2ea2384c08b17e5181629c87088bb3103c2ec455589c214fc1528d2880af015c2aa42df86c600e4030413185be0d8465b8605001600040984a139426355a69cc26504c602ea685c53b0816342a699c04d061927e6171831b04ca27e2384c4dd0a6609843844d2f89c6126429a4d2d81e2355a694c3df0a05345e026834881af34ac06b4d11862e343e12d8a6c9a1710ac2294ba985862ea22efc5df18b934160dc84429a0309341258263046533de0378075072933be0388075080d2356083829a80370b1c0388073015202ac46a801a99b711d423884610691221616a888493770b2c0ec89ba8903139c2404cd988c6080423841f583ea08ca590cc21042e2c82669c0b7070604aa4f7c9ef15f1155e09f837581ee0dd2188c3110aad32be13a8cae999f01c40398cbe996b14640c34c7d80ea31f2658c1b1057532be16a82ac8bb305042ec422f84ae08ba321c5210c86060a646c43b080931de0d48cf493a700a44e949d18746060c0c3807118ee036c4e8804d025631f6195802e8203034c0804c7984ba08ca63bc02d0052142c67a8d0f016e2916522812a8b87170c1424c71852e236608a829e8b2f035446c8597032d04ee09d8181034203aa62ec2d505fd31461be8390989b103c1e28141189a273c2034c4d881e2fc42018381028232d2624c4bb090130ee2738c1d099130d614d80e50991049e1f18126983b09ec60e4c338162206260ec27d005d304e0a0840697fb0b542948d39055d1e1e3c3877708321d8a5fcc08b17252c5e263829681bf306c6998b1681bb037406f84c897ef068c17c4bf3882a0e525f8c40f08012fb6152829697d30b5437bc6f7083a1bc24e3caaf09d9260616a8a729033017405782f9052917661e284028aaf134c4c04379995e271c1bc8cb2838f113422b842d038d0bce26c8be90a490bae163814305760bac17682f28853136420f83c110321492179c2c70aae073c0a18b07199e007c05d837b0852176209ec2c705e604f415d4afd877e2bf24dec2f1137a0ae20e0c46503812fa66a383d897cb12ac1f54a11877e190431f861b191628441f54bdd825214b25e9c14315d507560ea80ba966f0f0459b83ea978b0b445dfc4d90782107c40c8528884b021c2124bad82520602523ca470a51073e0e7887a8bbf177c1434bab8a72197c1d58708974f04340888180966f2cdc1ec4b87874e10d25c1c3a915da28fa5bbc4190885175628685d489ff0f8427f49d9858e))) (q (ReplayFast.packedGroup 6 0x88e51f8381081a100a04ec1a101c22d1c0ca8b4d00b201a404b8a450139026e5a780998466346c1164097849e00ac00a801d004606245a6825504a22d8c5aa8b51169e025c34180bb16922afc04c827f056a0acc1118b4b04e200dc10b8b5f0882026c5ac83610a9902665a6824f04a22d3c0148232812f2d341288b4f049e00a41198b6307522d6c5ac832907562d7c00e8251169e2d4412a8b550132025c068802b002a008c154827f056a0acc5a381390b26088c5a581e70a9e00dc55f4a61891a2d82526c27b16222c72403c06106c22d6230bcb5503322d140c781111691002e00582668ba711dc5b183ab0b5f096c24f42dd84aa01745a281991aa60bec16e85d31ad6344c2d7809c8b0715640f4418983122d621acc5e9077106860638abe833f34dc2f5833883132d3402c8189073a067c5a281ad034e06bc0d08b55168e2d7c5a4825500d2110406485b50bfe160c55f400580c200141ac41a386ba201a0cfc39d169a06240cf8b490192068c1e98b5f036206ac5aa8b4714c2095452641a3833e2d241ce80c902622afa0cfc39d169a067c0d281a3157e2d1c5af8b55018e0f4c30b4a5f83e608ca526c06900ad13062608b528b5f001c68440638b5e018a522c39d16b10a361468b5294772d3c518c23504d1285e03582531a6d283e3188a5e94130c145a949cf818e018a4e0cb53022a2d7223ec5cd0f0d11ee23e847a935f0b3403f818691b30d741b08b328b17162c5c64819882a0e423d2c0d300ad1e860b9804501f5114602680fa8017002c1ab41cb839611423cbc4e114ed1e5651883468f23005c016834c8f0706e467847779702299c59442bd80ea01cc03882bd0582147c26384068edf104c2be40ad815a02a403a80711919177e13a85de8ec72acc5c4475196e22f2c0ac8b8e8e9b0f041f5472f84f2333a15fc07300e209e415f472d82b22dca38cc2a50b951c5e039807105de2bda388c07300e20b1415e424784de091a0eac2cd03a915f6284857c8e1b0b14386822917711c36017814717651c0e12580cd011d1bee15b84c88def044c14c46f187fa32b2109c1e7042e084a370c04f0f4a0d320eacd3903a90ede0c883b68d9b031c16f46bd83ba115a35cc2e317562b8c32f82c30a7a1ae22eac2b707f6175235ccd1117511a861d58d0e8d1b06ac6584687963e307c10b8c0a8cf700b4012801f002e0b1c5dc466b8816104c0a546658a3e0922192c32506e6348c19c45bd948a0cac095458b8cca162c2de466582b616f2331c15b02aa2da2324c4bb162d15fe0c780c90afd18f603e849f075614da312c25f046517be5a68b8b02ae2e422decb7502aa2db22c5c15917a1154e01b80608a5b00cc03044cf80d601a45b544bd82ae00f403d449b88be121423843d19ac629ca199c25b0d3a270217cc4c30806101c19989ce83930724158c2e50629086615081d1062908460278c7c841f089c0e74177833e05220bac17702e907ae1508a9c837735e42ee41b587c20a7208bca171aad014e3bf81bb03d6014c34586e080a7035c0dd81eb04221dfc644864b0bc60174029868b0f2e0a8438c811704f2355208bc0410e5e02c405782f90902121c3c8405381ae045c0dd81eb0efe1a2c108811d02361dfc64486410c1233b405880af00ba014c33286a105421c643a686a9198a1a3419a81b50ea21dec17c8703053e353426281f91af506d664486410c1233a407980ef077a18fc30886470b6e13546b88cc907b20f5c0da839d01fe0d4c02b8585041e152c0fd8218842b031407f80350935084610a877f191219043048d75191218fc645805d04210856058805d06aa20620f5c1bb01ae1b240f580ed042a1d8c2688ab715fe1bc20f5c0d703761b240f582158ec61c3405980af08761cec35482150562323c386805d05a234ec5f442b180ba194c16882d5053e131c29642158ec61d4408141eb81ae06ec364876302061d4439d84a70b1619ec0f5840f03a218f20f5c0af00ba00741508aff023e07440a441bb837607ac3af41bb822e1dfc02e82b101da046c0dd87070f420a5416882148377045c3bf81bb1a8d0ac608b80d70efe0ac402083d10e0e0f846ac43d18f420a8438b83d11ac6353a23cc39d00ad0f4638b82d105aa236413c86fe85631dfc02e811f036607ac6a382b086ab09e414d42b18f4201742218625191608461bf8d4e83d7045c3bf870703770f846ae4117822e0ec43bf81bb03d61a2c0f581bb022e02cc057843b0d92040c3a8873b00821c7c276864b0bc61904304805d024206cc253858b06d219ec19a81d107921c341dd8c5d0a5907ae0dd8117016602bc21d85bd0efe0174029841d0e0e2d0463d8c37178e2ebc331803501a604840d9874907a2136420e84430c4e18943048c8b03d633146a783230aa626ba0ddc0d70162028402e876303761e843838ce104de2eec1e98c4e8377010439787631912190430484bd0e99045e08b876301da1dfc02e874d19d217b430486490c4e06ec09281b30562110a0ddc76319120a943d0411781da02cc057843b0efe0074008801f01f6054c0dd841d16821c1c61b8c6b022e01045ff80c506aa09541088c53182a081411f8a6717090d5620e8653042b28ec3a441bb803a004407d877f01da02cc057843b01ae1b2439d82150376129c6a382a5081e01740928163093a) (q (ReplayFast.packedGroup 6 0x13e62068c5086231344188434b882204ca136c921125e1074494410184da0402065c0cb139106261fe818882db0124195838b0695026e0d580db02da026a24ec4bb09390fa646c8ade86cf104419f839084570fa41b78818842722c411588b3042622bc1da88a1154e225a115c213115e08ac4478367114206e43de88b1076a21145678896894b0ef44fd43678456223c1b388b509a62b221b3c4a50a7222dc10988af114e10741b344a59162084c457854d0f2d08ae10988af114e08ac45b841d0a9e229c11588b70ab213e444b422b9162084c457822b116a0ed427f889685d3169c68980fe8457156c10988af0a52229c26a82e90ad20e6424b88b319721904304861b11460ef450f8cc5008622841ad88a7042622bc45883250456321445542e985d2096c4508213115e14f445384a5082e106429b88ab095e103465d8844894b084c45788a709aa33240d984a48ad315a424f457b8a7a0b0c4fc42ad8a7a0ab2115c40d154e0cfc115849e8ad322c455388a086cf22dc1b3854f820622d227cc4f9091622c21b3c569112e229c2a786570c120d9a2a7c8b7042622bc0f68b3f11650d9e1f088a3198a0cd41b3854f116115a610983b5115d156610988af054e156432d81ed1166330424288b08ab3084c45785a51145153e10988af0a9b122c294c3b5112d084e10985551169149e26c82d50b92358429444578a86104c22b447b882215f2109c845042611ec45b842b1156229c1e084d50a76142420b84eb0c82186c1f588b11142133420889f71936222409687bc88f7084c20b810286630efc55583eb01da2eb2109c8a1108a22c423d853b116e14fc45a84d10a86223c28c85170a1e10fc36a86d90dae1b6c40b84eb191e040c32582d105aa0b5c1cf85e311120c0413c80c90afe346c15c85e904520ee41ad821308be14bc40280e9005e0cb41988390842701f42498c59046a084a282c335195111ee23d88a6894b0c6c164884488f711ec252888f03be114a252c4a5116e11ec26c8555116a141431f8c8b108a149c16a888913ee13344584527894a149c45b4505894a22dc260c4d909d5129623d84a509820f7c45a44c1953e1394447853705a2229c644864b0bc60bfc0d98452894b113423dc411114111e617a8d1886f3020c1bc43cf890a32aa1cac0f1079d0576078815c86fb10341be833d07290e1647e80f10f990dce026834c855b0ab429b435785aa353a098c39d02610b7e0c681be85bb138c21684970a650ace19f8474855b14f418c83170d4214d2155ca190c362f94156414f8292053c0d58400851b150c67e427f89c614da138c04b008e0612128c09f0152078a022c045011d08de505899a842730e460b8217168505960b284ea84130f84270850483ff042413c8a2683d30b340c041e7872e0e4c1958a3e834313544bc419d8c9a0ae20ccc075074e29aa0cbc2c3063106260d58b86827309e4073412f8a860b2c50d410581e235141e740e381ee294a070c1b10875026626284b9052d025e1308a6e80af0e2c1c240378a2e32d2006c0c9129100260008007819a08e45344001969a2d4c4e08b45157e026400680bd00122d2c01b800104aa2d545a8830504a22d3c0038097031209a411b862d168e0ad453a8d2519e90026000825516aa2d4418282511475001e0008abf169a0954128821716a22d545a78b4b16a60c145184001948a2d345a8800113822d1400680bd157e033c5a4818d001100064e08b45001a02f455f8055042e2d445b08b4b019e2d240c680070b6a1584070800100ad001e4e08b45001a033c5a4818d000d038600680bd100e2afa068c44b01c1001e00689c1168a02f455f806b000e2d3c6848209196e2d5c2b382de81370fd40a5400d96a204e45ac809b0312038c5ad812f169e15a45a6819d00ba2d1455f80d1001a095408240d1831a0664068412f96b2026c55f80e316b604bc2fa855903d22d32071c19701c506760c48d530ad1065e09c818900ea2d345ac839d0342026c55f805516c6096c05d801f032e2d3c51e82330a460b8c16e8b54832f0e7455f81a100aa2d4c1828b550c2e285c69f81e8827302e4260410594122d52072c5610bca0dca068c0d116a9026e04d80e38aea2d8a04dc09b11d22d8a04dcb59020a2d3423b85d316c62d7c04d80e514c1026e1ce835b03422d8455f80e3169611b411a8b5706d22d3c191806b14122d540ce8d3516a6026c1ab410588ee2d8424985d316c603965048ae300f9038e10b81e7006e07fc4e74063842600dc03140d186122d2204ec39d06ba191204dc3d3022a2d1204ccb5d023a2d4a04bc02b16b2026c5a3809707320e941d0810516bd025e0d08099168a2d7404e8b5f012e06340cc8b4916aa038c5b1409781322d1404b80d100ae02745af809b168e00ac0368b5b074e0392082cb5b01cb0ff451f40e3875614c42bd40e1874e1bc204ecb6316a202645a2819b16b20f4c04b80d104b60684082809b168e00ac014806b00da2d3c5ad83a90466051c51f409b81322d140c9806916b2025c06881a108f1026604c8b6304b62d4204cc099051a2d5204cc0e1168e038c068802905a22d8c04e859501320eac1d4809b16bd02665b180e501c627344e5809908f62d8204ccb6301c22d1c071809d1ad60b440148099094a2d3c291819681372d6c09c82ab0135) (ReplayFast.packedGroup 6 0x133419f847b0486329a0f0c2b303c20b2418d470d850a084a025c0470096061a383c2c90d05072e0e5842d08991bfe272829e8c8b041c07b86448de3104c2a18cca8ddb0ba420046e7814a2722311c37f08dd16c62d88a9083c711d419e81e2885f139417b842f0a6d0076311801c8dbb102c29046db838a0c6236cc0a314b11b5e02481868da728ac32b46c9823a044c14d46c5887606ac20346c18f7e06e4461462393da1dea0eeca9f0756156a04bc1dd012d072e1ee853b0396188a0cbc2e1032d1af613e88d482430f141ee81208c8b050432241d58756075235cc499092e02ea341c2e70d051a9e04483968d3f0ef40788a708d3709b420d841f12451a661668695811610540c146938a86325222bc1d908ad017620a805c846307cc1184691954a0a7a2eac2e30586139454f855b0baa29520e5c42f0395057e0af83ee8d07139415082ac8ce318f429a46238d7a02ea30bc0a519451636076852a878b0bd41e2452b95e2294a020c2cd0081134e171853d174a14ac29a412188260482008c0110b190f0e00883c285d3004417444a98022185a240c0110d710ab600882ac833300440cc41c180220702201c011141d08460088210812f004404b41d5802207521d8c0110e190e8e0088c3a86ff00444fe436d80222ee2159c0111a710a1e0088c7c84bb004460e41eb80222eca0f1c011141907260088ccc838f0044536412f80221a0a05dc011017500be008802e824b0b145b7412383720c02090c0110a76071a07dc0f1022d035e4d68404816708cc312825d0a690176166808b0e1206141b78b7c80a702d4051826b03910106045824a804310ac52e401f819e1d52008c01100420a8c00880210a82017400f8707082e035c02980410a062b8c17183e10ece1c7438f86e7022e03b433881d1023d02862a181df063100860508ae10166028400881df00821c7c644864119da00843118d8301da1d9c0978d5705c21b9a059c0a10022017407d83e30082322438e8641077a18241e580ed0166048207dc0a11af902ce0e88d6881632c0c2208b2a8143028400881eb00a5028609280218542004200fc3df01f500761638d428023008434c801f00220074010820b02460a9405880a104de12343434021804202cc272879c804302cc39580d707ba048c05880a104de0082059c0b3003a0a943cc40b38e56078c091871300ba0acc36980b306da190432585e306020bf40d982d1053e1314676828706fe03b41b2812086ff0a140fc847286db13ac26a875a8567084c3898cb90c96178c3208ced09a6078c395805d060202cc57c81b3050a0a1c16881f901da0a7c09084c506ca11ca0f1c72b03c60db40fc82b30d290db600e82a50d3e048c34d84d30e560dfc1ee836d067e1a521bfc69100a6321c2778aaf0d25078e00e82a50f3201740f182d1053e09cc262821308e207e414285c70c9632e409180b101421d6c26a84ef0c8233b4142826f03f21a1a0f1c7130246078c369855d1971078e38982fd0bba33b438980b1014209bc58f8c1f0166085c14241238e56139c09184871a61048e00e8123054a1c4c3c78af909aa1d62091c2d10e561204243878a8167017413984a913dd02be166808b0499008605980b10a46128c62b401d803a1c4c01081e30e76135402e80af023e03b43628053156e321c37640af8366048a010c6c1003b008400e80af0db9078e353812587ba03ea057c01d00ba02bc0d9811f0d9203b447040af80ba0a54168801d0e2627cc364401d8e26017400e80ed023e06cc057812380ba0a5416881d6815f1c4c01086a7003a048c3bf805d01da047c0d98125082e014c05780a103c61d7c20c8773081e0a5424e8c8705a2100c0dd86fe824b0174221837f0c5d048e07683dd076103ee02e83a2803b008435386d706b6017400e8125024603ec3d081530eed0e8e1d181248daf129c3af83dd00a6045c64386fe86ff178c1bf82fe8d8300843a446a78d4e188c076802115c21d9c253871c8d4f017414a82d103661c4c0108ae1008227cc38f43a383a603ea010c05d093a35045808c33053a0f8402e849d1a822c0461980410a72132c1d180b300421b0437385550efe1c1c38f871d0832045c20b87210ce21a9c5f88c9b0701113e57f89b485b70b6c22746d586a231fa1cac3950ec51a863f787e9083e1fea1cac75102b605545b34289872a03c4144464d858a0ae22d6c5850b5a0ce21e1c50b07850f1629d8d2e87871324174c3c5078600ba0dec2e90379113629d844c87130e24228847282030f4c080419d833a0b02322c3c501d51636039858c8c5b106c20c89268c2f14d4350853682fb05f40c3840f18ed017e01a80c500bd01de1c9807707210f56272842b07a9079e17a8d2e837704a40dd40838106147c0f345d3835634522e4c4871aed06ee0dd82fe8b6b0bfc41784ec81f7004400e80fb0245165e66184508b2b351455545938372317212ac81f0425094e12a8253183115fe0aa8c5c85132a84144414f829e101a2b4ca0b132912f626c8a648183030425e4529805214a22acc4c3189113fe28684fe84130a9410441a3873a068a296c0bf0a59072615081c88037009c00d431189d20c4216ec53b05b9133e03384ce834f069c681454f84fa30d22a6c2c91a0114a600a8c4c832b06542cb44ff8a26274200dc0130035))))) (q (q (q (ReplayFast.packedGroup 6 0x75429a42b19a3e2fe207cc0f90849099620e87e683d3007c3ef81e9113d0986320864b19da28642f1857e84bf119c1fb41e1813e0782124c5d515d5091e16482bf0d05089e161872f0d05083e00f895483d31aa449f41cd93ba28ba065c261063501fe0388075080900de16587c4803f007c22f885f08e60cd406585c9099a00dc03f82cd0cd6250203fc60d09ce1d6402486930e06091403f857509050726166878a82770b1c5b24051850e1bb200fc23310be032c01b813b003e11cc23184c5059a091c272805103920dfc07b81070d7a0a7c17a8c79048a0924137401f803e0d0c19d80cb006e217c11982cd0276091c12e84e5039a118c1bf8107053e0bd463c824b048a01fc13741cd803e0d0c19d80cb10be13c409d824704ba0cd427285090c82182426684c90776073209dc0370466217c09d80cb09d215140f48473048e12fc38f81c988e6118c25c84c509860b34028837f020e0dd414f817118f2092a01bc85f046607a423984c3057e09e4028855706fd007e2748adb0466217c0e4813b01961334274860d003e0b3424982b10e922b64125401f859a1394284827905de2d94318830d041e345c0428671049a007c01b4011997a00420e4c4e90276032c119854510be0b343c584f10c8218240e4833515b507264a08d5f129904ee11984130276142429d871f10bd04ee11984130196072442f81e9048e11cc23184b9098a130c166805106fe03dc083813b0b75014604280f900a107a619a826509e1072612f82330196006c42f841303a603ac0e4847306fe03e40f441c984f20d0c0e4837f044d03ae1638279027e03dc0838c9101d5097e2748adb0466104c274885f059a074c12f849319b5097e07c86d683d30b1c0f48187027e02141bf419d89ca09e41778d190dfe19c4083825f033915ce27282ef0ae519ae27886410c12331444d86a90fb512b61de84ac8b770a7c63c85bb04890e1e05c8cf286070b2c1508386834f11842394139834e04e2132c6410c12250466289468197032c2e4830304c9165e29e84b7953e077405a8434889f113c5754265819609942e4855b09ca14f4150863d0156026414b86bd08e609ec0e44265896e0a84065809904c912de06585c905420c4603e8c6e86070b9c168831109d618fc645895914e62572132c47306ca11c2119c9410426065e119814b81e21f82093c12b060a0dc2065c4e90196052c56d819704ca0a840e8812684cb03b4119c94103ff129c10941f58c1207361e48940832f0b2c26681d90de21a6c27f805780ae15da0a5c85f059207d422f8473019609944e4824b04c6139c26684e90b2e18346618233096e065c57582a103fe049c0a581cd0605065e1508196871303741c4444f954a0a520fac0cb09d2217c16482630562124c125847103ea131425c82e115d6113c14f40cb899a032c22f866b0596217c122824d08e60214349c4e70c1a0d241968a5b0c4b1894241466b8196117c266885f059209141268473009218341a486e7065a296a23ac2e703bd0fde13d81f68563124c56d804919b5032e15084e901960f8c3ad414f80a200ba065c0cb0ec611d2065c0cb05960a32065c543029e0a84065428d85421a4a0a7c335029e0a340ef82e71105053e66184cd09d21a6c20582c30926336c2388a230032053a0efc1df05420c52146c4ed0c82182440c41c5838a0ac20e6c27907ee2baa065c2c9049a032c18f41978a860a345758197039a19aa411c2e709ca0ab240fc36507c51a463488d1a8dcf15343738232903325046af885c8d37150c34d481796423032124c07f135e327c12447bf87fe2fe217cc37f0785091e039806f013e02ac12340b589ca02d417b8670829f0be40a78149016e0e02048c33d15b5011e023809083e714240f980b283370efc1de87e68203066c08047258f7e1c92403c63708e51fee00b808c8c0b181424f41cb87ba072a3eec3b50fb90836190820d0a6918de318863681af0ea406b4325876a0c923e6ca3715551f162858d508947029405384a28e071c0c12246dd92a6245a34dc50b0db915a64cb841d130508de50582370ad210644c245bd8a22142c09585bd0d350e561ca8ac28f7f0d8c1b08c4a8f7b00ac1a645ef876a208a1cac395042e17ba3dbcb1306c230923d0c3d302610fde1fb84c88d370e5c1c1462d846a1f12136c69b04da18b449a4001806a00cc000472596320d7458d4427884e1c923cec3d318d11e66596836118cd109e6b984268f1f2c2c5218b088f17142c20789fe80431394010477f828200ba2bfccaf0afe355a3bdc7b701e221923bbc45908e501765558d5f01da01723b9c07300de092a3b3c3dd067e0da23b1c4e9092513e619e84f88ebf02bc00f80408eb7124c636475984962b6412647558cee0a1c5fc472d86be2cb238ec07f017505160118144826303140984529805614a227fc51109fd10be29d842e8e23118438e44b78a26093425b824a801b06440064063842e018a1d8c7110761198e044804d072d017619a805c86db14641224091847e0242113c22903ed07ae09f802e835b06bc0d68536828b0b14015801506da07ac1138145017517be2f786630e5a2f323a4c2cd0e911d460788aa28e9302bc126808519b51cee266847a8e57046408d83188e4332cc299413982720a7a38fc2cd13fd1c7619e846e8e27) (q (ReplayFast.packedGroup 6 0x2fac0648075000a2e5c01d80330176093c04d8bd507fa0e0a04dc069031605543e24039808e2fac064803b18560644220807b037e054c01c407b800201ec611408f8002331a023cc25185203341ce8c29008e00046118b130d9a158455d8565018e015401d82671856112c0c4819917aa093c03481931a6d011e0028b9701a60332000cc29000a2e5c0238b79184a027c061815b02b22fac5ea8b130f6e00042b08113176a002c0688c2a808f30a404d8a328073023c00c8380806700145cb81af034a06ac5da8beb17aa055416f4005985200ec01c8033162610fc5288c25017e1edc1ce80c7008e308c0608005077211dc3018565185a14b42a98b7918022cd4208846d04862b3424840c1808e308c0638033007210fc01d89c905622de205fc3dd0071011e01c843f0d9a08943104033807210fc0a9803316f205cc0b58beb17aa062c0238c23019206fc03dc5a70aca1b34589404780662de40b98beb02d62f540c58153007210fc06481bf0b4e16ac2b285e916261edc2a9807b1802011c60d407b871601ec1dc403382a62c4c05f8beb0f6e00ca05fc15302c62f540858633162602fc2b68134807300e46144033819200cc45e40458192180c2b2852d0aa62de46008837183500e66128039008a026e1b28c2c808b043c5da811917d62c4c09883d3185600ec61186cd0ac2158c55d856f007e2de42eb8bd502d6026c0c48391008900e6614803902322faa01ccb13018a03046118039184a331c1918cd4818330a408c8beb021e2ed40c68b13184a1edc09883d3185624dc61280c507c630b4236848509ee13d460085530ac2158c2b285e50ade033c6138a3303122de40608bd4819f10941bb824f07ca30bc21c863c819b044c5da409f96261edc533407b8736309a01dc0cd184a033c05380a5013e00ec5f581c7183500ee5bc8b1300660e743db80bd04ae15c42fe8603077210fc65e83e5017a028c01d807b06ee036a067c157185611045f580cf1835055e61580cd02ae2de2158c3b90c0215bc21b410b82162ed20abc1571625095e3db85650a5903360668c1a82af0e7c3db80bd02ae0d642b541578f6e14b206dcb97184e054c0ab8bd501b61952002c39d018e0ee43018d350aca001210fc9eb13d214820e1ccfb13a60f1a05bc485016d06162668c968283061410f8ad081ef13c4569858d0c95039e1748c13005d038e2708bec8173080410182f8816f1384265850b0616117c2f985590991015e2c3851100ae02dc236823b072d02de28680570a26142c05b824d0aee2b1c11040b78472079202bc4bf0a26142c05b824b08e6015c12240b7815e02dc41b81e4816f11b42888396815f1334166808b0172294c34a80db015e2bd464d81c90c6231dc05b85bc815f02e452982cd0d2a036c0578041040603da057c1410a1e02e452982cd0d2a036c038808b099a02bc25e833d06fa1c2457682b71582039a057c0b914a60b3434a80db00e2038c057825705020dfc239833d005e08a40e14257815e095c16680b90d2a050428784cd02861efc52f41418a1e02e452982cd0d2a036c03884cd097612e4402814103c611cc279833f067a0e8c24941c3860e33d20a0c1410172294c166869501b601c404584bd067a0df438481c3158233d20e1c0b914a60b3434a80db0dda050625c88050172294c166869501b6010407bc2010ea902e6071808b082a0b340e182810cee2e4c652833d01ee06143af8201097a04fc0a082b115ae02e44f08cf881ef19dc19e8415194a03dc07184bd0ebd0ac618d837d0efd038e15880e308da19da158c0e30fa610542668cbb01160b3402080af04ae0ac40e88a530d2a036c233837f08e60cfc19e84ff005e2b94526849281c7038c3e9c07517f1038e0e880e28b1b178c2c641bb837603b46ab8ced0bba0bf20ddc41501160b345298185036606ea155c41b025a0aaa043c0870ea91f1606286508f3b31cc3ce8bc28f7b246444980f10fa51e2e1f284328097012c102409189d2024400f478393ce27c23b1c2cb099a142429e8c968ddb08a414087548bd7270c492435789be1bb206cc0d906ad0f1616e842f078a02ea2d6c5e30b8e17442bf4527910a222a25ec203040200ba18ec0d306390006000806088871074293442580b601b41d08d3686730d742b885eb06460ce21ebc04f00921d621a9cb2716560f9c57d42f3877a135c20e84bd084a0bcc32b86590cb618242fc85f119d20f5c221804301fe0d4c2d6475b8a861d262668c9280172aec69083d3074a002a34ec0b90d391cbe00a87bc8cbf096432f470380fa10cc11b8c7284db10cc03e826d18e51bb6242850084bf08a412f40e38e22038c36d46e7859a022c31846058c0a2bba132c41b04c91b6e66c802f0406078a36bc7dd0fa91b4e00b820301121532245c48b19551a4e285840d15c919ee26585090a72326a335c0f1155633743c1422b866a08aa104c48b041118c620a86428be70cf41a2825c8bab09a424a8c0a8b7720040788970889f0b8422745698592208a2abc1dd086a2a7a172c2cb05ca1b6a233c2cb03a203e2212c6d30979101613c82c5137a0bbc33843f78ad2268a1bac06f00e20b2c20a8184868708a433d43418026009c1a68cf6810f10540438340807b00f42f9433b823a046c529431b95ce33d20eac53d05960b8c09e89bd174a) (ReplayFast.packedGroup 6 0x2f5a0b7c16f02e601a40358171054a2f5a0b8c53909ba08320b7c53909ba05cc10681810a721424265816f02e214820c0c06700d60a945bd41738e7202bc3c641638b461b8a0adcac115ae33d2004c0090f3602561ef8ce28127163c330400980ca056c0b1800902e61c04161868302b6058c00487a30ec2058c0ad8009030201b403487750e96275c30d86270c3e168417d8093012a019c26c8a5716ee2cdc36f89f1037905ce036806902b6058c00487750e96275c30f85d102e506060ad816300121dd420c876082e7168c36f409b8b9a168a004c06500d2019c153809b0d9e1cfc00484810dea168c2e7859f13e21dac39a87630d010026671873f07c21c8c3a982a70a82132c033806b0ef210cc20e85a50e6a173c32d85a31a9e1bd416882c315ea0c5c395868101e200245ce409b99c60f841538541099601a4033816b0c3e16842e881730b46060404d873d13e21ccc57a867c81370194153854119c60f840b5861f0ba2168c0c084810586186c313806901361d3c0e68bbe813710641e08065054e150467183e102d6187c2e885a30302120416185a10c3a17e4034806d00ce28544f8833503121e4c67386730e622f1404d418989960c2c3428af50e6d05ce0b5861d0bf21b2c36186c708321df40b986d0830305ac30e85f90dde1bcc37484190efa1be40b9c3570f2505ae034806d13ae321439e416382b61e143b48757078201a403683ef0426187c2e885a315e6238a0adc79b15e6056c35186930dd5056e2a084cb0e8a00dc109806900ce168c2e7859f13e219d4349866682b333a4379403389d200ca0a2c1450425055e145821282ab085450041518686073a0a7c99d12b602bc44041418d4210740a040078452001c0a7412f825e12a2008c4e5058a2dbc1778b650d2e06ac0088534828b355c471414188321fda09ac0ab0ce104c612d865e80bf25ac02f87b082333534471410b821604644c7812d0851042e08c810b0d1626744ed890b0d2621ea08cc1190412042c08c8aa706b61a2c4cf82f30d1625c208cc3b5083a13640a2810b02320b543458ced0c3617040988d2d11da246448f869310ad04c630d85c10216046434582a90262149a08cc68b083a13646a786570cb633b450c82ab0be2341452383b50232222c098c89911261a4c41d41198f0e05546ab410b8232276c0854119826a0464098813787c2338a098c9db11e904661da8936821704d40a9811911f20f3c0854119826a04c408c848b13b623da08cc135028204dc6a7865d0bc604642c988f2826f0b5424588f2826b1a2c09a81370262267c4a18141883a13640a081458cae14920a0c6090a0a331209bc68b087e1b7209ac68b12ad04c61ad81ed0cb2290426082f312860d6c1798209127d0466245893e8217042c1da891303da195c67688911a5a2442085c3b50f9d03fe17a86fe80170eac00540f5865a0d3206bc54301ad0396286834e80c312c42c785130a22143c2df804b047e190c0d4850b02a2082c0308cd281b71334403407f899a0be2028c07f00a1035e05181e081ab0a8463640d187be115a04dc2a70135033e0578936819b0b1c66781eb160d0316354896a81870a8c2b440c1890a1e5a01cc6090c3600e205fc4850e31027e29c84dd0809026e2a08a84812f133465d408f87f61bea046c7110db500860108d0a81132714558835f155100861ea8021085614ec34b842f155a102c0e980d7012d01ee20889f680eb09e43484061847a015c4ff405f8372214202ec2c5049a0db40448229005d016e20682e1008f011c27c83b0808f0d143534045815e09e4175404185922ad4341403b92da25fc01d8212801f010c193854b001e179c22e858506a2010201dc87b134e00ec3fe4041863a0f6a01dc4d509d6022c2524039877e017201ac415059a022c0a08040806721f4103826909e2192c2f18853060200cc2468c4518aa046c08a8ba1177a2c7c07f8cb70ace1a1c02f403388ee00d443e84f10c82218c40781fd10821abc358886b0066129c0fd84d5077a0a0c0778079064e2a3a01ac20704d2300c2ea8c0b18120d6c08e836517ce2c346028c0701922fca019c87d0e8221aa002c2a50369000658987b7000a2e5c01a8001184e309419483a1018e0394030400b8d8a10ca000c00b16f2011c5f58005172e056c0008c2300862c4c6638614801730940238beb000a2e5c0008c23008a2f54034818b00b600cc01c800b00ea00ec12780bb036230841298c1b04721fec1164033800a2e5c0238beb008a2f540c580690072002c019838d0002308c03a803b0cee0604163805b049e02ec0d88c2104a60c84617405b86ba0e74191805b0192010c0cf4045807200cc1c68c29149e2944022816f0a4211240c44045801600ec03a8039035602ec1fe84450ba60054046814505e210f201cc00118460d741ce804717d60324615807b032211040df83b902a60114589400b80660004611835d073a011c5f580c9000a2e5c1d3837b185601ec0c88441037e0ee40a981550bfe2f540058aa5176900ce01983a9185d00ce6128b13073a0004611832300b6023c01c8417008e2fac0648005172e010c1b786cd1372158469085510346136c019843f03122f5403480d50316055407a813702fe151c64183c104ea116c31d40338002308c36685670b520e7402d8039008e))) (q (ReplayFast.packedGroup 6 0x696109819b010602bc0d284f10c8233b46a6845f03f211cc19a860910ca331443641a58106066c057884a8337084c278864119da007c0fc80919a9a2332041c21309e219046768083003e07e46a688c90d521f02041c21301221d1c0cd81a511a2020c43281a98822015c31c4083810613c447d864119da192c2f18a190afe25ca0d2c1a1012225ac0d283b5117d06962788091033625ac32585e30246024443280910e8e066c4b581a512e6042c4af41a58e0e23ea0cdc7e50123117c0d181f908e60d1419a81a10122084c27886410c121aa40cd408380420b7439d83c501060b3a0cdc45f099a0f2466283bb033619fc28583a28347084c278864119da353412a828a8343121c22f846f066a084c04d84f10c8233b40fc828509562a9c0fa419f8406201400f418b8192062a007c4cd07110026004800e833300243d2418d80121f120c5c0090ca10036004800c830f002468e40e1875614c4070418198be1cb46334175891a04dc2474087835206ac57140538aaa030c0298556806b258c35487f0800b264c4398005010e00d40ba8181058a007c0a884e505de2d9413c80110476145c2b98111853e04340888186830305d4057815082eb084c0ba80af02d505d6109801f03f205d4277864119da3534465417589aa251a0b5c7f30d52259a01ac213034205ac01a817303f206840ba417189d619046768d4d02e105d6275864119da353446e41738a761334284809b003e131425c846106ce2e0c3904035918209d42758abd0c8203b46768a19050a07e400f80350f7905ae26682c50ede054627282ef00e9021e4c98873000a05ac1098937010e05444a588db120a258c4bb80fb01ee1fc20a8c76d0a760b144a5847b082212d425789bd0395021e49b816b042624144a5897702e6322432585e302ea0bbc0928151010d05d64c381230fe105ce46d89630d521fc407b894a82d705ac164876d0d0505ae123821302e605ac3e180af119505ce1098247125a05cc0fc8d4d0b8e192c27841738a7a133416485c90136130c25c81f3048a098c173867082e31f0c0b5c6a9119d04fe01a855f0a5500164c980051321021e09f8086800b00144964163891a124c236836882bf12344d0849282b71034290409b9342007a047c53d0a6a1ae42494069974a134c161868c80cf022c4dd406580b2015410d4009801201943c6879f09da1904033873880cb026c3208a19011e1e34266809b0c82166c03286b5058a01a42be878113be1a24057873882b309e45b2813b058214641fd827e8127117c24c8ac480db33ec51f40658012019427840698c3601a43b8840d0e7101a6034806d0b11019e3a2806d00d2186c4eb87711432166c0338213011e27c4022868880cb019438a408f811e084a032c2130c821e34266861b1432168c032815905861ad40ad87810d36024a0adc61b00d201b41f6873900b61dc20acca19011f168c37e406599421bf42668065058609e452a8aeb05c21e7c29e855b09ca2a7c4de863d08be1ad40ea808e813713c4004c173030200240af86ad13be01ae2cf85e102450026109815b02be1e6c0358159001205840b180f1140e026c37a41638e7e25ac385816b0c32277a0adc06b02be1e6c0ac815b00d201b4340867913ae187c2e885a30cda058629c801082bf15543cd406b82b2056c034806d00ce01ac3bc868f0e9e275c30f85a1031501ae0af806b030205644b5876900d201b403389d70c3e16844f8821280d70564035809380d201b43b883f10eb901ae3c6861f0ba21e6c29f815b01260024034806b0e2a289437e82c50e921ce20afc15b0d1200240ac806900da019c0b087790e3606e40af83c10ec905860ac806900da05844ef859919ae0fb43b8416182b20024034806d00ce1afc38783ed0c3e16840b84159842605840ac80090e3606640b1878913be16743a7860b01e233a43b2416382c6058438282c50f36056c049817482b3058c3cd802102b22c8c47141598332058c004818d0dca1bbc4ef80f10b3a182c0ac418d8f3614e4265818c8333058c0b0879b0996056c347866d0a72063616289f703132dbc1fa869682c7058c0c0c15b0d11058e0c0806900ce058c0108213031225aa0b1c16100d2019c3a781630b9e167c0c5c9f10dc5058e0b08162830305840c0879b00d201ac4ef85991a7a168c15782d10dc6277c2d0862f15c6105c682418182b600240348067030219ba0c4c7830b45060635f85a30b9e167c0b8c9f10e150586004817102b601a4033806b0d121bf438a8a250b9e167c0b0821282e305c439c417588162b320b9c0090e2905c600487150f3610340ad8093058a2b340b881730d121e044ef8599191614920b9c4d70f261e6c03280b70f1905c6206879b02b6024c1628acd0f0210743ae415b8f3600242aa815a82df143426482bb15da03a41e3415b82b605cc0e7415b82e2056c0b7817302ea0a94034806d00d62f8c61e8ad518b60b5435d417582e61a8a0adc16f02b6105c0b9817482e305cc352415b80d6056c0b882a5187d05d6034806b0d4a1a8c35d8bfd09b21aaa0b8c16f02e61aec356841d0d55056e0b881730996352c0ad83ff09c208c20b8c17302e20c840b98171045e01a45ef417180d201ac5ed817502e22f620bac17309961ab4267866100d201ac2208175179d05c6034806b09f6) (q (ReplayFast.packedGroup 6 0x1f441d98117077a06641ec406d90b6245401c8477013e084c01c867b19da1f644638d2d1239002601c84dd08ee002416582a305ce00ec0654009807211dc004803b8a72137406182e702690026004851f0a4600ea004c83b0072039401c8009124a211c07d87ac80bb26042d6865c807700e415184e1127a0b9c06540399276216c1098937122a13c43208609015e1f642f5891c80430efc20d822b1abd002643287470185001e01d8009000e00663548212801313c432585e30012010447d8007024625aa003c02104261f940108b3d0042139426684f10c7e190401c806d05de09e438b8573024a0224326822900ea0a7c0a3810d017201fc0f48019068a001c02e4089858a278a036cced094e01b40fc815f08b209543ff80930fd501b66a68254807700843fe82130d520104278864b0bc600244b5812311f500e602581508067023c4d2402180660084057801f03f213c43208ced00722764048403980660084057801f03f213c43208ced01220bbc0198021015e007c16684e5027609e409e80110ae608ec0ce8517022100ce4aa8041004200cc4ec84f10c8225b401c898e8067255410988e501ee242a010c87b0012073c278864104260354676884b1a9a07e4025887f10ca18fc43680d308b2024a004c4e5007600241668a830066048403684b5085e104c29d802103960f740ce82f501fe2a4c09c8ba680db00ec0048509082614ec64c4033807600241668509082614ec38f84e9126e00cc24a876f0826142429d871f126e2ae419d8347011100ce209835b0a1214ec38f80331532326c1a3818080671424209853b0e3e1252004c03b0a76008427886410c36002434b82c716de105c0948509006621740c2887080672bf41f54009842600cc278863f0c2219043048ced007614ec01080d500da212c43286b31aae03bc1df81d30696012c436885b10fe046426a809319ce116c004406d804221ca019c041006500ee01d806d0a760104046850901761d241678697082e012c278863f0c2205bc0bf883b10861df441e406d8a761394020808d0a1202ec3a482cf05de0504010817300da0d9a0bfc6a90f6a1ecc3be87ac82df0234432403b807602ee046885e81230244109408d89ca13a40a88011046605bc2498411085e14ec652808d04fa041c07f80bb085a1134364845282df0084389817282a300ec4aa40bb8a76008424f80bb06f214ca06bc02102a1023e1d98324810717bc41040418082020c06b82c90a7a1394173855b0022023c33840418106035c0208097088e2a7a0afc4e9003e05660af84708083020c020853d009612da08cc8731abe219206bc08310be056406b80d381a611c206bc08308be0774173855b01ae04620acc1f9044e020c42f87630345050629b83ab0a6902a611f820e8107020c05481198082165a041c0a90105035e2d781de81530b9c43d80d701521c1a06bc4e30a7a14d443d82c9156a1ae4271853d0a6a125c13f804101ae10d2065c53d062e29f4156408f84b6032a041c55b03ba16bc23a40418106010443d808381060b0c17182bd0d05020e04182e700960354047809681ab13c43208ced003e07e44228d4d1091020e01084e901060f8c55382a105ce156c14a811303ba16bc18a408381060b9c278864119da0a842728099052e026c13981f90e19023e28f853d09ca19c405586828107035429e84cd006e13a404182e3057a33f4272853708620fd404781db0af5020e2748083092503a6274804b0925036e59e821281a713a4025815e818b006467d871119b5024e26d84ac80bf0464109404b80be024c20880110426139c0d2850d099a117c13c84c9018a2a2406982c703a6324402580da81a7084c0088b3b00222192062c0451679024e008821309ce069457f850d099a117c13c84c909e2192c2f1864119da007c0fc884f051603b44a086a919f6274c1e3801d0f5d017e008885f09ce06940088aff0342084c28684cd08be09e426483bb09e2192c2f186410c120314177809302b2073c4f28473066a0f24428805f0601031628684cd08be13241dd84e90a8a2bd467684e9018a0cd456d81f90ef60a2a062c609079221844b5868b10cd0046273845f033e069415f84cd04f203141e182c50a1a13241dd81a1042613c432585e30c8218240cb80af00221d6c23d80e902de01d416882ed028216cc0698cbf066a356c653416f90061aa44b940e9815e09e428684cd09920eec278864b0bc61904304847301b60cd40748d2705a2034c0a083c912e50506329841f12ce1aa417e87c881a70f240b787e2818b080412f401189d20f8c0578279058a13c400880d3028203140b787e30fce0994508416f8d52257a062c0c50fd105063f686a912c1034e219850d015e003c266827909920eec15484f10c7e1844320861b09aa05bc4c9814107b231ac5d783eb01a6064c09482a11a4e34241c282d10b0a075c695817e828310640a0416f815e040c20e8141818a0502008c2c50a1a133413c84c905de2dbc008816f01d2145c31b8390832f06840d789150426007c6ad84e708be067c0d284cd04f214340d0830d058a13a40cb81b118e20fa20d8c4e704f2143418682b514fe0f8c1f44197832e25020d7c4e708be069413c84cd0a1a067c0d0830d14aa06bc34e8725122906be1628b0516ca139c0d5c4a10905) (ReplayFast.packedGroup 6 0x78c0838d29054209a462c404582a210fc1f2800709d2012c249807d008a022e2fd808a81531574276408b8206320463a8c7f17620e9408a8101179101160fc80450115015602a818c8117084c4e3884a8037006c0038838803720a44128019106a006c05787aa808b103c0a180448037006c345880a8037006c3d580191051006e41a8833003600d4408401b803602bc4124075815e066a00dc01b10110116163827103e1006e41984f10c82186c003807500360b1c13c804501162a9c19f8367050202f44e980a90c4502f623981a708c60332054c36f000a09e42868cfb038607c4102858108d604a45cc82b913ae01f4147809319661e74413408b809620cc2748493018a00240038075008a09e4163801b0a1a104c0e980eb01f2078c1e3858106fe013c15c828f0f3101d6409814d191d00de01b800480c3100400240038a1e0c0c13180610a16001428482cb03a202f404580a900ea000c68f822081530b2c03081d1017a022c01a8cff1a92142c2848075023e164415380a9046d02f6288850d0eb216fc0c140618a220b2c0e880610a1e0c0a030c23f00c2060a03ac50b0a0e049a01ac1d90a86104c16580d1017a00d44ab82a1051a0b940548074817b104c31c82a106e102ee078847c8017002c18940b9801618c201bc00b006d02de005869a815b002c699409f80161bc204ec00b0491024e0058292811f002c57a408d8016100a044c00b193501fe005854e80f7002c18640758016190a036c00b01b9019e0058a5a80c7002c4fb405d80161482027c00b0991010630481188077103400240358016104c0ec8543059200d40338c9b01161a6433185bf04161d6201cc427001100c600582a30a820b940e886e6800b263c4398005015e2532002c005007215540188874807300c400280390a7e264201cc031000a00e401a803b129d00e6018803b11be00c445687f50072355c2e2897b0bda33a44b4403b8aaa0012018c7f30032259a002c0410062001444687c9117623ec078811711fd001601d8041009e1eec44388a502160012027c0410076013c3e1805d08861f9a02ec0050075013e00281b9009e017403688de80bb0b542ef85b50071013e0dc88dd01b209d416a805d0bbe170c07881f912ee126c4b2403b930e084c02088e30fde013c4c4827512ea25ac08283350075013e23b80311206084c3f7804111c6013c4c980bf00fe2632027c27500ba09844c484f1131a126c18581f9066a0a244b540418fe6018c4c58041009e264c439807b05a22644270807480f706e417f85db19162cc2027c4e505de013c03a886e80c700c448340418082262c027c523000b0ed400240419316264c34589788063018c018883e806b002c03d403180620a842274031806200d40d4889d009e264401881a903d207e4020899309a205c201ac035115100c6018898a80ff26240258986806b013c01a89908063018c018406d8d16234a031c04f02d62642018c04f132201040188992809f084c2aa8af3009e014c3f788e301f625d2029c13700a30ed4004404f826e00fe00483b512d500ee0788ce90d3e181c0fc8777012500e6078896880631a2c452400b8062002c266803b0996298c5258a87092a00fc01c8a78807f11dc0058a7b013a160c2fa4031801601440f78d5b137e00c402789d514f200fc19c8a7a80a3002c543800b146a292c4d980c7099600ec23b84cd092a0d6c031403b80161334265848d150d00e61b28a808017002c26684cb092a271400584cd099600e424a8ab08073002c012c3610011002e005801300e6009403785f714f9002e0058039007613340ba400b80fe11dc01c835b00a2028c05380bd001600044db806314710146028807f00a601b428e80390a2a0c6401d8477011218d41cc8a930996207c51089b715162a3406489b88113147428a8319096612bc24180e1144226dc54689f50f422a5203fc2a1007101b628d8515026500e60368007007101b602984cb00761334246869d096612bc0d5405384b612bc259803b099a132c393405180a2278412c84af096a20b2028c309061e12bc25a86f7152500ee1ad851b0a3a145454c8ab9023a046c08a8a2d138a055410f4039899613344ce400b899a2a5c1598206801300e42aa8937001200ec42c8039054a002c004803b123601441368039001224c449588950e52014c0b088ef118a19ac2ca89130fae03b409f405180720a940058009007624ac48d889512621ca402885cb00a6058423688ef118a19ac48986770fad014601d800b00720a94136403b807213842428d30801700e400589370a7203040058937007214e402881c9001224c444a891b0076027c3eb88ef118a03c40dc8a1280a300e400589370a720024152835710b1002e01c82a5007224dc036830b0936121422f8357009e145c05680b70c1a330c5118795143a002c028406d9272002648a8039126e01fc109806d0fb2216c16485410012132c02b81a902b624cc496891d083603c43e68a2880ff01b4004803904261f64478805d118e09e41e882d101c501b642d80cf1229002649e800900da2134004806d007211dc04f88b9111624dc47d8925022e03c43e380af11d501b601c8477122a01b42ee861310b6027c33d82fd06020b440c78ae3082e03242aa86c1124a0b4c26d807f037224ca03fc7b90faa)))) (q (q (ReplayFast.packedGroup 6 0x2c45658191007900c6003854105960c6418f8259006209ac46b8081017100de0038541006d00c6018800680b704dc003405795ba00945d1400580760012025c9b502ee047a00ec9ab02821e2a00bc3470682137c397804b00ae140c00b82cd08a200740248483098a34a436489b50b161ff202bc72f0096146400bc0170039012e26f850108fe146400b81c0803b0d34196834709c21e4423280670c4a00643708ae9003a2b94152805709ee0174025824100b3037c41a4057853a140c4d8857506d9007600e81e480ab0d4c0128c6517c20f9c630404b86560e4a023c2a50083319c0128b2c801300240208b24808b2bcc003404380de1c72004c35d001101061b18008806b0f941e3403387ca33d2002c407000900ae204800480470fe4002402187e6001200fc50b0009005e00b83d6803b096c2848d1f025614342508387060a16c200dc0f10c51006628f838f0dc2092a00acbf509fa2fea003c023003e001400a8043003a006401a80210056006c2a2840d000e018c16a8032806b006c010801f000a102c01a80330056001c1688046800f010400a8043003a006402c8cd10c16084c02583cd05160cd40fc8d6d07a2001a01ac213003a006400a8043008a010402585ad0c1e33a401a401f804601540198041004200ac10983bf003e015c66f8059802a33ac0214057803e0b1413c82d1057604a401a801d0032107c524874c80ab0154022801d0032005402182d5004206ec10940558082007400c801500860b5409680bb0425001e003899e8097001c2dd4045800e2002021c007121901060038970806b001c4c14033800e239a00cc007134500560038023002a00644cb4015800e006c00a4019800e00840d4899c802b200400c88e7003a00544d14021800e256a00cc00715d604a417082790032001401182c9003a268c15080a113060fdc38184d909ce0a6407e8b368033001c4ce80070032256a00fc007015e16ea00cc02300b6001c01182c9003a239c00d8801016e006200ec0070036007c486801d11ce0274003802b003e243404b801d11ce139416180210a7a09e40c48068803b001c00e402b800e267200fc0070426007c17782790046346c094801b100200844cb81b912e201ac0ae4023800e2202010c007003e006c06b8880803f001c473801d8426006c4b885bb022e260a00dc007029d006600389a3132e0056085898280230cf40d3400d82d20172003c1510096001c00a801114aa0b840a882a101320a54006862d062a044c621400d89d205640f440078032001c006896b12e61a2c4af401982a200442788641002a084c3548ced0fc2129c12a8d4d03f22cf416486d30ee6012c0af837f0542041c694401580220a84008800d02a2001c00c80150082006a00ac02b002a008c014840f0bb214a407383a7015e10ec46b81c480370064278864119da054400d8035000a001c00684f10c82186c304815110ca220c4e983bf09a2007c04d8459004201e4109827511c50066003800d09e21904304801102a200740028041006a01d443280191106357c0768043006607e400f809b05020dd41bf403389e219043048d5f0c3633b402f841b00650106008800d02a2073c52a82e1015e086411a801e806b002400684f10c8233b401a81f9076a017a01ac4e909e219040a8801f15b602bc19a8040803b0044003800d02a2012c00e888309e218fc645887910fe07b4436401d97a601d200dc0af003e07e4048401983fe2192008c007001a004448789090d162402008c4e904260064003800d0a8a13c432585e302a20bf4168801b003a015c00887f91332098447182c504f2346c5018129000a10a44be4011801a13c432585e30602001c0a88019003618fc64581b91006004459c401d8fc2048c4a8401b815e25744a8868b128d006600681510032217c109885500362a9c43f801d1096073c59e401d89e218fc6458980803721942748213001a129c07780f310aa13c432585e310f2359435b885f0032190430481510036002400e81f915b60cd42f981190792142c1dd852f0926036c32281e2803b21e41d784d10c1233b414284ab04ee0f24054833705ae0b640c3805902c900660038882801b001c0068883003a00340a88007015e25cc00c8802803b001c4ae800d801a217c0a884e9006a0074553833f06d60f740b1401d82a20074002800d09da190430484e90012012c24988651abe0cd416d4035801a054400e84ed0c821824274805515b60cd408c401d801a007401a804503d1015600e81510ece07a201ac00d02a200d4074876710bd00d61f2800d003a054421f8007009601f4045400d803a13b43208ced02a200340d48034801b054400e800709da004403e864b0bc610fc274805511f61f944b78743191e0c0408182d7036606dc0068417073e17fc22a895f0772124c36a4055803a084c02a86a90f950156109801d09da192c2f186470b6e10fc00d8c8f0602019416c82d70d521fac0818423031500d600f81f91282055c0a58212803b054400d80bd017e00d400f82cd03f2104c0a984ed0c96178c32385b70c82186c3048ced087e02440ab80ed11f2323c18082d7003a250410e82d9036601540028421066102fe42f80bd82a202bc02280050206107c436404582a21d9c0a884e9008a102c003804b092601f423884c319de) (q (ReplayFast.packedGroup 5 0x44c083809d00120034003816d009203d4008400780ca01e402380070066009459580b1076e2b2a019cc6516fe11041db4011805626d4019841500c100360328079008e02740018039021210ec004810706e200441a28469001a0a440498097006a07dc01d8ca5005d0036032807900720d1401f8c710c9209ec2f9828700e200aa004c06500f2020c00080df013e304410b8b2e8007019403c8371014a00f4001803900120134661811f014e15e4263800d173e00aa006c06500f2011c02983710096059c006404d80ca01e4109803f01da02b41398aa31281000e0018294807b019403c803900ca01e4023805306e200fc054811f001e105402e817900ca01e4023803f06e20294054811f001e10546528153009a02745c9832b04ba0a6404280030c9e00f40128c688153019403c80a7005a02ac2f9848e814f00fc14d40a5807e0d5204ec06500f2011c04e846d007100b601f8065022600b204ec06500f2123c023405580ca01e401c402b80aa00aa020c0df00a220ca01bc0650082020401b80388103114401c4069891e022a00dc1b90035019604e808100ca01a204ec09d062101a6594802518c500b614d829504f202a2014c01f1019008e0608068804300b401480350042008c1c940a380a21b5a003c0c3004a001a021c0a70146029402189a8802b037c041400f8c56003c1b94007802a001a061c78f000d011e0238006802f005c00340c18262001a043c087000d000e0018386817f000c54d40bd8006152205dc0030d3902e63028006816f0d5c00340af8006185a054c00317ed02860018250813f000c199409d853a001a04dcbab000d02665778006812f000c502409595c6001a048c00313c1022e2e58006810b000c67240818b72001a03cc3e1000d01d61ef800680db14e4003406b80062072034c00304dd019e242800680cb1224003405f800609a202dc0031035014e27b8006808b0a94003403f89c2001a01bc00709ea11a40364031800e15544b58051041225b200fc555000d000e00382a3000e000c09b8051000e084c579809512d6238c0a285950b8a007c2f683cb077a251401d8ae510d1000e0038031012a000c3fc8053000d00c60038137012a084c078803e801f11a4007400383a2001c018800300b6017c1a3846d1955000e003805b006200dc165854100060c64022808500ba05ec08f803906920cbc1968092808b016c0188037008a017c306854c806f001c2a082cb06320c7c683805f000e0b2c2a0831f11ae0c6412c826b000e016c0188cc30c1a13fc2a082cb06322bcc173817d1a1a027c01b86d90066015202fc05b007100f65958b0f1606) (ReplayFast.packedGroup 4 0x16001806d007e00440d6800d00721cbc3c883470016007c284808d0422131c1488005003a0252008c295002200e424e8013065600340154013801e0034111802a802300e40078003003e0bbc17b8069068e03844d5803b002e21ea007c03901761b8402c400d8072000c043872f001a15cc0a4400d80061424036800d0071002e005806f00e601c401c80030116007c284803f194a02fc20a8665001e02842c586688017009c00983490071000e001807500c9002601f807e80070194001800900f2011c033800b107200c440a882b0f5201ac00d88308017002400580af0059002e01f80110d7a000c0328079008e019c029800906e2020402a811f15ba1b841a3810901be02ec02f800b0876001a008c00300ca01e402380670003019403c8001042e0094032807900aa1b84607400d868e022443d40098006019403c804700ce00241a38054801301940018079008e019c02983710112014443b40038012000c1d580bb188d000e00480650006043c03c80570072044c0038a3300fa0eb2004c0650006043c03c80570072044c0848371007e10ec0048279001a01ec0248006801b019403c80390012000c084843b021e015c089804700a6023c0038a33071e018c02f807709462cbc0128c408013000c084843b00ca043c03c80570072))) (q (ReplayFast.packedGroup 3 0x2dc05a85730a1211a4004846d007e183404180b30086028c0a480370729001e001801f0072022c000846d008100160018573003e00e4045800108da01b405b8335000a001c04d82d101be0144109896b0052238c02d82750ea2020c0dd87a6800f000c0368001016e022c002803908da002c00f803f017214c414b85f30029001605d85ae8003002c01c800300da148c01f80650f2200340078011021e001403481e70ae6004c09780bd0b16001c02b80b3106a000440b8afb032a2c52003c0030016004c01c834700da01a40f380bd00be003c01f812f0f2200442b98065021e015c0598019002e14c4003401380b2) (q (ReplayFast.packedGroup 1 0x142401c84690012002c01f800508f2026400380bd001a17cc1a2833d009e0084017400d8006007c003808b000201b40028479012202f402f80390046) (ReplayFast.packedGroup 0 0x22806500f2000c03680010116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21090 : (runProg 6 (evenMask 217) (s21090,get4 s21090 0) p21090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h56 h64 h68 h76 h83 h84 h90 h91 h99 h106 h107 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u56 (R u54 (R u40 Z2881 40) 54) 56)
  have u52 := (R u56 (R u54 (R u40 Z2890 40) 54) 56)
  have u24 := (R u56 (R u54 (R u40 Z2894 40) 54) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s21090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5052 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z6226 u52 52),Z897,Z897⟩,⟨Z2342,(R (R Z7491 u28 28) u83 83),Z2342,Z2342⟩,Z3690⟩,⟨⟨Z288,(R (R (R Z5308 u22 22) u53 53) u117 117),Z288,Z288⟩,⟨(R u121 Z1280 121),(R (R Z6518 u24 24) u44 44),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2663 u83 83) u99 99),(R (R (R Z7851 u44 44) u52 52) u55 55),(R (R Z2663 u83 83) u99 99),(R (R Z2663 u83 83) u99 99)⟩,Z4091⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5621 u53 53) u107 107) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z6782 u24 24) u68 68),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z3119,Z4415⟩,⟨⟨Z701,(R Z5810 u107 107),Z701,Z701⟩,⟨(R Z1920 u117 117),(R (R Z6997 u28 28) u44 44),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3413,(R (R Z4659 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u22 22),(R Z6310 u28 28),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2415,(R (R Z7588 u28 28) u83 83),Z2415,Z2415⟩,Z3756⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6592,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,(R (R Z2875 u117 117) u120 120),(R Z4186 u84 84)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5672 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1659,(R (R Z6839 u28 28) u68 68),Z1659,Z1659⟩,(R u126 (R Z3210 u118 118) 126),Z4482⟩,⟨⟨(R u71 Z736 71),Z5868,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1990 7),(R (R Z7126 u24 24) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3458,Z4730⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R Z6376 u99 99),Z1116,Z1116⟩,⟨(R u40 Z2463 40),(R (R (R Z7690 u24 24) u28 28) u99 99),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3859⟩,⟨⟨(R u7 Z336 7),Z5524,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1499,(R Z6714 u68 68),Z1499,Z1499⟩,(R u121 Z2960 121),(R Z4266 u90 90)⟩,⟨⟨Z632,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z632,Z632⟩,⟨Z1751,(R (R Z6878 u44 44) u68 68),Z1751,Z1751⟩,(R u126 Z3303 126),(R Z4562 u106 106)⟩,⟨⟨(R Z783 u12 12),(R Z6008 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u57 Z2095 57),(R (R Z7253 u28 28) u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3564,(R Z4968 u38 38)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5268 u22 22) u106 106) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z6448 u55 55) u83 83),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2541 121),(R (R Z7748 u28 28) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z424 65),Z5565,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1580 91),(R Z6740 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4310 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5760 u106 106) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1825 40),(R Z6899 u52 52),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3351,(R Z4615 u107 107)⟩,⟨⟨Z804,Z6108,Z804,Z804⟩,⟨(R u76 Z2288 76),(R (R Z7355 u28 28) u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3618,(R (R (R Z5008 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z6244 u83 83),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2347,(R (R Z7518 u24 24) u44 44),Z2347,Z2347⟩,Z3708⟩,⟨⟨Z292,(R (R (R Z5336 u53 53) u90 90) u117 117),Z292,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6532 u24 24) u55 55),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2700,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5634 u53 53) u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1640,(R (R Z6789 u44 44) u68 68),Z1640,Z1640⟩,(R u126 (R u121 Z3151 121) 126),(R Z4430 u106 106)⟩,⟨⟨Z705,Z5818,Z705,Z705⟩,⟨Z1955,Z7054,Z1955,Z1955⟩,Z3427,Z4671⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z6328,Z1054,Z1054⟩,⟨Z2429,(R (R (R Z7593 u28 28) u44 44) u83 83),Z2429,Z2429⟩,Z3760⟩,⟨⟨(R u71 Z324 71),(R (R Z5391 u50 50) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,(R Z6622 u52 52),Z1447,Z1447⟩,(R u57 Z2941 57),(R (R Z4214 u22 22) u106 106)⟩,⟨⟨Z599,Z5680,Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z3234 u61 61) u64 64),Z4496⟩,⟨⟨(R u71 Z745 71),(R Z5964 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2019 71),(R Z7152 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3472,(R (R Z4915 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5224 u22 22) u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u118 118),(R Z6404 u83 83),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2486,(R (R Z7698 u24 24) u99 99),Z2486,Z2486⟩,Z3863⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5532 u38 38) u106 106),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u126 Z1541 126),(R (R Z6720 u24 24) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2964 121),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z646,(R Z5725 u38 38),Z646,Z646⟩,⟨(R Z1760 u106 106),Z6886,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3318,(R Z4582 u106 106)⟩,⟨⟨(R u76 Z790 76),(R (R Z6028 u55 55) u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7292 u52 52) u55 55),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3589,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5278 u22 22) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6464,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2589,(R (R (R Z7753 u28 28) u55 55) u99 99),Z2589,Z2589⟩,(R Z4056 u22 22)⟩,⟨⟨(R u65 Z431 65),(R (R Z5583 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1588,(R (R Z6746 u52 52) u68 68),Z1588,Z1588⟩,Z3071,Z4375⟩,⟨⟨Z682,(R Z5766 u106 106),Z682,Z682⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z6919 u83 83),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,Z3357,Z4623⟩,⟨⟨(R u1 Z823 1),(R Z6162 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7404 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3633,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u27 27),Z6260,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u126 Z2388 126),(R (R Z7530 u28 28) u55 55),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3716⟩,⟨⟨Z296,(R (R Z5352 u38 38) u90 90),Z296,Z296⟩,⟨(R u91 Z1379 91),(R Z6548 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2716 u84 84),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u76 Z578 76),(R (R Z5653 u38 38) u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1650,(R (R (R Z6807 u24 24) u68 68) u83 83),Z1650,Z1650⟩,(R u126 Z3198 126),Z4450⟩,⟨⟨(R u7 Z714 7),(R (R Z5833 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7069 u83 83),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3443,(R Z4690 u50 50)⟩⟩,⟨⟨⟨Z35,(R (R Z5172 u50 50) u84 84),Z35,Z35⟩,⟨(R Z1074 u117 117),(R Z6352 u83 83),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2443,(R Z7602 u83 83),Z2443,Z2443⟩,Z3773⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6646 u52 52) u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2950 121),(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z615,Z5688,Z615,Z615⟩,⟨(R u65 Z1703 65),(R (R Z6856 u68 68) u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3257,Z4511⟩,⟨⟨(R u71 Z751 71),(R Z5984 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z7172 u52 52) u55 55),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3501,(R (R Z4927 u22 22) u106 106)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5237 u22 22) u106 106),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1141 7),(R (R Z6412 u28 28) u83 83),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2503,(R (R (R Z7716 u24 24) u52 52) u99 99),Z2503,Z2503⟩,Z3875⟩,⟨⟨Z387,(R (R (R Z5547 u53 53) u106 106) u117 117),Z387,Z387⟩,⟨Z1553,(R Z6731 u68 68),Z1553,Z1553⟩,(R u57 Z3019 57),(R (R Z4291 u50 50) u90 90)⟩,⟨⟨Z651,(R (R (R Z5734 u38 38) u53 53) u117 117),Z651,Z651⟩,⟨Z1773,(R Z6890 u24 24),Z1773,Z1773⟩,Z3322,(R Z4590 u107 107)⟩,⟨⟨(R u76 Z796 76),Z6044,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2204,(R Z7297 u28 28),Z2204,Z2204⟩,Z3596,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5286 u22 22) u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6484,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2608 u118 118),(R (R Z7766 u28 28) u52 52),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z4074⟩,⟨⟨Z459,(R (R Z5594 u53 53) u117 117),Z459,Z459⟩,⟨Z1594,(R (R Z6754 u28 28) u68 68),Z1594,Z1594⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4386 u107 107)⟩,⟨⟨Z687,(R (R (R Z5784 u53 53) u106 106) u117 117),Z687,Z687⟩,⟨(R Z1893 u38 38),Z6932,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3375,(R (R Z4635 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z6184 u83 83),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2321 u61 61),(R Z7427 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3645,(R Z5030 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z6280 u44 44),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2402,(R (R Z7568 u28 28) u83 83),Z2402,Z2402⟩,Z3733⟩,⟨⟨(R u7 Z312 7),(R Z5361 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z1390 91),(R (R Z6562 u28 28) u52 52),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2869,(R (R Z4166 u50 50) u84 84)⟩,⟨⟨(R u76 Z585 76),(R Z5664 u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1655,(R (R Z6831 u24 24) u68 68),Z1655,Z1655⟩,(R u126 Z3203 126),Z4466⟩,⟨⟨(R u7 Z722 7),(R (R Z5849 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,(R (R Z7100 u83 83) u99 99),Z1977,Z1977⟩,Z3451,(R (R Z4714 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5189 u53 53) u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z6362 u28 28),Z1105,Z1105⟩,⟨Z2451,(R (R (R Z7632 u52 52) u55 55) u83 83),Z2451,Z2451⟩,Z3835⟩,⟨⟨(R u71 Z332 71),Z5509,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1495,(R (R Z6694 u44 44) u52 52),Z1495,Z1495⟩,(R u121 Z2955 121),(R Z4250 u22 22)⟩,⟨⟨Z625,(R (R Z5698 u53 53) u117 117),Z625,Z625⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R (R Z6865 u44 44) u68 68) u99 99),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u126 Z3291 126),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨Z774,(R (R Z5992 u28 28) u68 68),Z774,Z774⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z7241 u24 24) u99 99),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,Z3519,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5253 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z6424 u83 83) u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2507,(R (R (R Z7732 u24 24) u52 52) u55 55),Z2507,Z2507⟩,Z3883⟩,⟨⟨(R u1 Z402 1),Z5559,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1563,(R (R Z6735 u68 68) u83 83),Z1563,Z1563⟩,(R u57 Z3030 57),(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨Z657,(R (R (R Z5743 u38 38) u53 53) u117 117),Z657,Z657⟩,⟨Z1788,(R Z6894 u99 99),Z1788,Z1788⟩,Z3326,(R (R Z4598 u50 50) u107 107)⟩,⟨⟨Z800,(R Z6064 u28 28),Z800,Z800⟩,⟨(R Z2212 u44 44),(R Z7339 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3613,(R (R Z4998 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z5294 u22 22) u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6502 u24 24),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2629,(R (R Z7801 u52 52) u99 99),Z2629,Z2629⟩,(R Z4083 u106 106)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1603,(R Z6764 u68 68),Z1603,Z1603⟩,Z3115,(R Z4399 u50 50)⟩,⟨⟨Z695,(R (R (R Z5792 u53 53) u107 107) u117 117),Z695,Z695⟩,⟨Z1898,(R (R Z6961 u28 28) u83 83),Z1898,Z1898⟩,Z3384,Z4647⟩,⟨⟨Z864,(R Z6206 u99 99),Z864,Z864⟩,⟨Z2332,(R Z7461 u99 99),Z2332,Z2332⟩,Z3661,(R (R Z5038 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5053 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z6232 u55 55),Z909,Z909⟩,⟨Z2344,(R (R Z7512 u24 24) u28 28),Z2344,Z2344⟩,Z3691⟩,⟨⟨Z289,(R (R (R Z5309 u22 22) u53 53) u117 117),Z289,Z289⟩,⟨Z1296,(R (R Z6520 u24 24) u44 44),Z1296,Z1296⟩,(R (R Z2665 u83 83) u99 99),Z4094⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5625,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1634,(R (R Z6783 u28 28) u68 68),Z1634,Z1634⟩,Z3120,Z4418⟩,⟨⟨Z702,(R (R (R Z5812 u53 53) u107 107) u117 117),Z702,Z702⟩,⟨(R Z1921 u117 117),(R Z7009 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3422,Z4666⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5141 u38 38) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z6312 u28 28),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2418,(R (R Z7589 u28 28) u83 83),Z2418,Z2418⟩,Z3757⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1427 91),(R Z6600 u55 55),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2876 u120 120),(R Z4199 u22 22)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5673 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u1 Z1663 1),(R (R Z6840 u28 28) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3211,Z4483⟩,⟨⟨(R u71 Z739 71),(R (R Z5871 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1992 7),(R (R Z7130 u28 28) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3469,Z4731⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5203 u22 22) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z6380,Z1119,Z1119⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z7693 u24 24) u28 28) u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3860⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5525,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u126 Z1530 126),(R Z6715 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2961 121),(R Z4267 u90 90)⟩,⟨⟨Z635,(R (R Z5715 u38 38) u106 106),Z635,Z635⟩,⟨Z1754,(R (R (R Z6883 u52 52) u55 55) u68 68),Z1754,Z1754⟩,(R u126 Z3306 126),(R (R (R Z4573 u53 53) u106 106) u117 117)⟩,⟨⟨(R u76 Z785 76),(R Z6020 u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u121 Z2126 121),(R (R Z7256 u28 28) u55 55),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3566,Z4971⟩⟩,⟨⟨⟨Z164,(R (R (R Z5271 u22 22) u50 50) u106 106),Z164,Z164⟩,⟨Z1210,(R Z6450 u24 24),Z1210,Z1210⟩,⟨(R u121 Z2542 121),(R (R (R Z7750 u28 28) u44 44) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3967⟩,⟨⟨(R u65 Z427 65),(R (R Z5568 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R (R Z6741 u68 68) u99 99),Z1583,Z1583⟩,(R u121 Z3055 121),(R Z4311 u90 90)⟩,⟨⟨Z679,(R (R Z5762 u50 50) u106 106),Z679,Z679⟩,⟨(R u40 Z1831 40),(R Z6900 u55 55),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3352,(R Z4618 u107 107)⟩,⟨⟨Z808,Z6112,Z808,Z808⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7356 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3619,(R (R Z5012 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6248,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R (R Z7520 u24 24) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3710⟩,⟨⟨Z293,(R Z5340 u90 90),Z293,Z293⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6538 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2706,Z4114⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1643,(R (R Z6791 u52 52) u68 68),Z1643,Z1643⟩,(R u126 (R u121 Z3156 121) 126),(R Z4431 u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z5819 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1957,(R Z7055 u83 83),Z1957,Z1957⟩,Z3428,(R (R (R Z4678 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z6340,Z1060,Z1060⟩,⟨Z2430,(R (R Z7594 u28 28) u83 83),Z2430,Z2430⟩,Z3762⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,(R Z6628 u55 55),Z1461,Z1461⟩,(R u57 Z2947 57),(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z606,Z5682,Z606,Z606⟩,⟨(R u65 Z1692 65),(R (R Z6845 u28 28) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3243,(R (R Z4498 u53 53) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5968 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),(R (R Z7154 u44 44) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3475,(R (R (R Z4917 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),(R (R Z6406 u24 24) u83 83),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2487,(R (R Z7705 u24 24) u99 99),Z2487,Z2487⟩,Z3864⟩,⟨⟨(R u71 Z362 71),(R Z5534 u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1542 126),(R (R Z6721 u28 28) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z647,(R (R Z5726 u38 38) u50 50),Z647,Z647⟩,⟨Z1761,Z6887,Z1761,Z1761⟩,Z3319,(R Z4583 u106 106)⟩,⟨⟨(R u76 Z791 76),Z6030,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7293,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3591,(R (R Z4987 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6468 u99 99),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2590,(R (R Z7763 u28 28) u44 44),Z2590,Z2590⟩,(R Z4058 u90 90)⟩,⟨⟨Z436,(R Z5587 u38 38),Z436,Z436⟩,⟨(R u91 Z1590 91),(R (R Z6747 u55 55) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4379 u38 38)⟩,⟨⟨Z683,(R (R (R Z5770 u53 53) u106 106) u117 117),Z683,Z683⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),Z6920,(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,Z3359,(R Z4627 u50 50)⟩,⟨⟨(R u1 Z825 1),(R Z6164 u52 52),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7413 u28 28) u83 83),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3635,(R (R (R Z5025 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5072 u22 22) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z6266 u99 99),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u126 Z2390 126),(R (R Z7548 u44 44) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3718⟩,⟨⟨(R u7 Z302 7),(R Z5355 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u91 Z1386 91),(R (R Z6554 u28 28) u44 44),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R (R Z2717 u84 84) u120 120),(R Z4134 u84 84)⟩,⟨⟨(R u76 Z579 76),(R Z5658 u38 38),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1652,(R (R (R Z6808 u28 28) u68 68) u83 83),Z1652,Z1652⟩,(R u126 Z3199 126),(R (R Z4454 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5834 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7072 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3445,(R (R Z4695 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),Z6356,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2448 u107 107),(R (R Z7605 u83 83) u99 99),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3823⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1475,(R (R Z6652 u55 55) u99 99),Z1475,Z1475⟩,(R u121 Z2951 121),(R (R (R Z4237 u22 22) u53 53) u117 117)⟩,⟨⟨Z618,(R (R Z5689 u53 53) u117 117),Z618,Z618⟩,⟨(R u65 Z1704 65),(R (R Z6859 u44 44) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3258,(R (R Z4519 u38 38) u107 107)⟩,⟨⟨Z758,(R (R Z5986 u24 24) u68 68),Z758,Z758⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z7195 u99 99),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3503,(R (R Z4928 u22 22) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5241 u22 22) u50 50),Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z6416 u83 83),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2504 u104 104),(R (R Z7727 u24 24) u44 44),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3880⟩,⟨⟨(R u1 Z389 1),(R Z5551 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,(R Z6732 u68 68),Z1555,Z1555⟩,(R u57 Z3020 57),(R Z4294 u90 90)⟩,⟨⟨Z652,(R Z5736 u38 38),Z652,Z652⟩,⟨Z1779,(R Z6891 u28 28),Z1779,Z1779⟩,Z3323,(R Z4591 u107 107)⟩,⟨⟨(R u76 Z797 76),(R Z6052 u83 83),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2207,(R Z7300 u99 99),Z2207,Z2207⟩,Z3609,Z4994⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z6492 u55 55),Z1235,Z1235⟩,⟨(R Z2611 u118 118),(R (R Z7767 u28 28) u55 55),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4075⟩,⟨⟨Z460,(R (R Z5598 u38 38) u106 106),Z460,Z460⟩,⟨Z1595,(R Z6756 u68 68),Z1595,Z1595⟩,Z3102,(R Z4387 u107 107)⟩,⟨⟨Z689,(R (R (R Z5785 u53 53) u106 106) u117 117),Z689,Z689⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6933 u83 83),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3378,Z4642⟩,⟨⟨(R u65 Z854 65),(R Z6192 u24 24),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2322,(R (R Z7437 u24 24) u99 99),Z2322,Z2322⟩,Z3647,(R (R Z5032 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5120 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z6284,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2404,(R (R (R Z7578 u24 24) u28 28) u83 83),Z2404,Z2404⟩,Z3735⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5364 u38 38) u90 90) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 (R Z1391 u83 83) 91),(R (R Z6568 u28 28) u55 55),(R u91 (R Z1391 u83 83) 91),(R u91 (R Z1391 u83 83) 91)⟩,(R (R Z2872 u117 117) u120 120),(R Z4170 u84 84)⟩,⟨⟨(R u76 Z588 76),(R Z5667 u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1656,(R (R (R Z6832 u24 24) u68 68) u99 99),Z1656,Z1656⟩,(R u126 Z3205 126),Z4467⟩,⟨⟨(R u7 Z723 7),Z5852,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7104 u83 83),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3452,(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5196 u22 22) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z6364 u28 28),Z1108,Z1108⟩,⟨(R Z2452 u107 107),(R (R Z7636 u24 24) u99 99),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3837⟩,⟨⟨(R u71 Z333 71),Z5513,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1496,(R (R Z6700 u44 44) u55 55),Z1496,Z1496⟩,(R u121 Z2956 121),(R Z4251 u22 22)⟩,⟨⟨Z626,(R (R Z5703 u53 53) u117 117),Z626,Z626⟩,⟨Z1741,(R (R Z6866 u68 68) u99 99),Z1741,Z1741⟩,(R u126 Z3293 126),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z778,(R Z5996 u68 68),Z778,Z778⟩,⟨Z2083,(R (R Z7244 u24 24) u44 44),Z2083,Z2083⟩,Z3522,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6428 u83 83),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2522 57),(R Z7735 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3885⟩,⟨⟨(R u65 Z418 65),(R Z5560 u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u27 27),(R (R Z6737 u24 24) u68 68),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u57 Z3032 57),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨Z663,(R (R (R Z5748 u38 38) u53 53) u117 117),Z663,Z663⟩,⟨Z1818,Z6895,Z1818,Z1818⟩,Z3328,(R Z4602 u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z6074 u99 99),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z2213 u44 44),Z7340,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3614,(R (R Z5003 u38 38) u107 107)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6506 u24 24) u99 99),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2640,(R (R Z7827 u44 44) u99 99),Z2640,Z2640⟩,(R Z4086 u107 107)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5613 u53 53) u106 106) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1606,(R (R Z6769 u28 28) u68 68),Z1606,Z1606⟩,Z3116,Z4402⟩,⟨⟨Z696,(R Z5794 u107 107),Z696,Z696⟩,⟨Z1899,(R Z6972 u28 28),Z1899,Z1899⟩,Z3385,(R Z4650 u50 50)⟩,⟨⟨Z866,Z6212,Z866,Z866⟩,⟨Z2334,(R (R Z7470 u44 44) u99 99),Z2334,Z2334⟩,Z3663,Z5041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5059 u22 22) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6236,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2345,(R Z7514 u24 24),Z2345,Z2345⟩,Z3696⟩,⟨⟨Z290,(R Z5328 u90 90),Z290,Z290⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6524 u24 24),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2694,(R Z4099 u50 50)⟩,⟨⟨(R Z519 u27 27),(R Z5626 u50 50),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1637,(R Z6785 u68 68),Z1637,Z1637⟩,Z3121,Z4419⟩,⟨⟨Z703,(R Z5816 u107 107),Z703,Z703⟩,⟨(R Z1922 u117 117),(R Z7031 u44 44),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3424,Z4667⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),Z6316,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2423,(R (R (R Z7590 u28 28) u83 83) u99 99),Z2423,Z2423⟩,Z3758⟩,⟨⟨(R u71 Z321 71),(R (R Z5382 u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z6602 u99 99),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R Z2877 u117 117),(R Z4203 u22 22)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),Z4486⟩,⟨⟨(R u71 Z740 71),(R Z5956 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1995 7),(R Z7138 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3470,(R (R Z4910 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u118 118),Z6392,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2481,(R (R (R Z7695 u24 24) u28 28) u52 52),Z2481,Z2481⟩,Z3861⟩,⟨⟨(R u7 Z339 7),Z5527,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),(R Z6716 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2962 121),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z637,(R (R Z5718 u38 38) u107 107),Z637,Z637⟩,⟨Z1757,Z6884,Z1757,Z1757⟩,(R Z3315 u120 120),(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨Z787,(R (R Z6022 u52 52) u68 68),Z787,Z787⟩,⟨(R u121 Z2128 121),(R Z7265 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3569,(R (R Z4975 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),Z194,Z194⟩,⟨Z1222,(R Z6452 u24 24),Z1222,Z1222⟩,⟨(R u121 Z2547 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3971⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1585 91),(R Z6742 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 (R u91 Z3057 91) 121),Z4371⟩,⟨⟨Z680,(R Z5763 u106 106),Z680,Z680⟩,⟨Z1858,(R Z6910 u99 99),Z1858,Z1858⟩,Z3353,(R Z4619 u107 107)⟩,⟨⟨Z811,Z6116,Z811,Z811⟩,⟨Z2295,(R Z7370 u99 99),Z2295,Z2295⟩,Z3620,(R (R (R Z5017 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5066 u22 22) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6252 u24 24),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z7522 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3713⟩,⟨⟨Z294,(R Z5344 u90 90),Z294,Z294⟩,⟨(R u91 Z1373 91),(R (R Z6542 u28 28) u99 99),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2714 u84 84) u120 120),Z4118⟩,⟨⟨(R u76 Z575 76),(R (R Z5648 u53 53) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1646,(R (R Z6795 u24 24) u68 68),Z1646,Z1646⟩,(R u126 (R u121 Z3157 121) 126),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z710 7),Z5821,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1959,(R Z7058 u28 28),Z1959,Z1959⟩,Z3430,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z6342 u52 52),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2435,(R (R (R Z7595 u28 28) u52 52) u83 83),Z2435,Z2435⟩,Z3763⟩,⟨⟨(R u71 Z326 71),(R Z5395 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6632 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4227 u22 22)⟩,⟨⟨Z609,(R (R Z5683 u53 53) u117 117),Z609,Z609⟩,⟨(R u65 Z1694 65),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3244,Z4506⟩,⟨⟨(R u71 Z748 71),(R Z5976 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z7156 u52 52) u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3489,(R Z4925 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5235 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u118 118),(R (R Z6408 u24 24) u83 83),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2501 u104 104),(R (R Z7712 u24 24) u99 99),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3866⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1546 126),(R Z6723 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4282 u90 90)⟩,⟨⟨Z649,(R (R (R Z5728 u38 38) u53 53) u117 117),Z649,Z649⟩,⟨(R Z1762 u106 106),(R Z6888 u83 83),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3320,(R Z4586 u106 106)⟩,⟨⟨Z794,Z6032,Z794,Z794⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7294 u83 83),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3593,Z4990⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1232 u120 120),Z6472,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2602,(R (R (R Z7764 u28 28) u44 44) u52 52),Z2602,Z2602⟩,Z4067⟩,⟨⟨Z440,(R Z5588 u106 106),Z440,Z440⟩,⟨(R u91 Z1591 91),(R Z6749 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4382 u106 106)⟩,⟨⟨Z685,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z685,Z685⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z6922 u28 28),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,Z3372,(R Z4628 u50 50)⟩,⟨⟨(R u1 Z827 1),(R Z6168 u55 55),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7416 u83 83) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3642,(R Z5028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R Z6268 u99 99),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u126 Z2394 126),(R Z7561 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨(R u7 Z308 7),(R Z5358 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 (R Z1388 u83 83) 91),(R Z6558 u28 28),(R u91 (R Z1388 u83 83) 91),(R u91 (R Z1388 u83 83) 91)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4146 u38 38) u84 84)⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1653,(R (R Z6819 u28 28) u68 68),Z1653,Z1653⟩,(R u126 Z3200 126),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),Z5837,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1975 u118 118),(R Z7088 u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3446,Z4702⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R Z6358 u24 24),Z1103,Z1103⟩,⟨(R Z2449 u107 107),(R (R (R Z7614 u44 44) u83 83) u99 99),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3830⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,Z6664,Z1487,Z1487⟩,(R u121 Z2953 121),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨Z620,Z5692,Z620,Z620⟩,⟨Z1712,(R (R Z6861 u52 52) u68 68),Z1712,Z1712⟩,Z3259,(R Z4523 u38 38)⟩,⟨⟨Z768,(R (R Z5988 u24 24) u68 68),Z768,Z768⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z7217 u28 28) u83 83),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3505,(R Z4932 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6420 u83 83),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2505 u104 104),(R (R (R Z7728 u24 24) u44 44) u52 52),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3881⟩,⟨⟨(R u1 Z392 1),(R Z5552 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R Z6733 u68 68),Z1557,Z1557⟩,(R u57 Z3021 57),(R (R (R Z4297 u53 53) u90 90) u117 117)⟩,⟨⟨Z653,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z653,Z653⟩,⟨Z1782,Z6892,Z1782,Z1782⟩,Z3324,(R Z4594 u107 107)⟩,⟨⟨Z798,(R Z6058 u24 24),Z798,Z798⟩,⟨Z2209,(R (R Z7322 u28 28) u83 83),Z2209,Z2209⟩,Z3610,Z4995⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5290 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z6496 u24 24) u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2612 u118 118),(R (R (R Z7768 u28 28) u52 52) u55 55),(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z4079 u38 38)⟩,⟨⟨(R Z461 u12 12),(R (R Z5602 u38 38) u50 50),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1597 91),(R (R Z6757 u68 68) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3105,Z4391⟩,⟨⟨Z692,(R Z5789 u107 107),Z692,Z692⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6936 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3380,Z4643⟩,⟨⟨(R u65 Z856 65),(R Z6194 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2325,(R (R Z7446 u28 28) u99 99),Z2325,Z2325⟩,Z3649,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5121 u50 50) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z6292 u55 55),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2407,(R (R (R Z7581 u24 24) u83 83) u99 99),Z2407,Z2407⟩,Z3737⟩,⟨⟨(R u7 Z317 7),(R (R Z5365 u38 38) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 (R Z1392 u83 83) 91),(R Z6576 u99 99),(R u91 (R Z1392 u83 83) 91),(R u91 (R Z1392 u83 83) 91)⟩,(R (R Z2873 u117 117) u120 120),(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1657,(R (R (R Z6835 u24 24) u44 44) u68 68),Z1657,Z1657⟩,(R u126 Z3206 126),(R Z4474 u106 106)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7115,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3454,(R (R Z4718 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z6368,Z1113,Z1113⟩,⟨(R Z2453 u107 107),(R Z7646 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3854⟩,⟨⟨Z334,(R (R Z5517 u53 53) u117 117),Z334,Z334⟩,⟨Z1497,(R Z6708 u55 55),Z1497,Z1497⟩,(R u121 Z2957 121),(R Z4258 u90 90)⟩,⟨⟨Z628,(R (R Z5704 u53 53) u117 117),Z628,Z628⟩,⟨Z1744,(R (R (R Z6867 u52 52) u68 68) u99 99),Z1744,Z1744⟩,(R u126 Z3294 126),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R Z779 u12 12),(R (R Z6002 u68 68) u99 99),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u57 Z2086 57),(R (R Z7246 u24 24) u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3524,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5260 u22 22) u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z6436 u44 44) u83 83),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2530 u50 50) u53 53),(R (R Z7741 u28 28) u99 99),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3886⟩,⟨⟨(R u65 Z421 65),(R (R Z5562 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1578 u27 27),(R (R Z6738 u28 28) u68 68),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u121 Z3045 121),(R Z4306 u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5749 u38 38) u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u40 Z1819 40),(R Z6897 u44 44),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3333,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨(R u76 Z802 76),(R Z6076 u99 99),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u76 Z2286 76),(R (R Z7346 u24 24) u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3615,(R Z5005 u38 38)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5301 u22 22) u50 50),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6508 u24 24) u99 99),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2644,(R (R (R Z7828 u44 44) u52 52) u99 99),Z2644,Z2644⟩,(R Z4087 u107 107)⟩,⟨⟨Z493,(R Z5616 u106 106),Z493,Z493⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z6772 u68 68) u99 99),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z3117,(R (R Z4407 u53 53) u117 117)⟩,⟨⟨Z699,(R (R (R Z5798 u53 53) u107 107) u117 117),Z699,Z699⟩,⟨Z1902,(R (R Z6985 u24 24) u99 99),Z1902,Z1902⟩,Z3386,Z4654⟩,⟨⟨Z878,(R Z6220 u44 44),Z878,Z878⟩,⟨Z2336,(R (R Z7472 u52 52) u99 99),Z2336,Z2336⟩,Z3665,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5060 u22 22) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z6240,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2346,(R (R Z7515 u24 24) u99 99),Z2346,Z2346⟩,Z3707⟩,⟨⟨Z291,(R Z5332 u90 90),Z291,Z291⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6526 u24 24) u52 52),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2695,(R (R Z4106 u53 53) u117 117)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5628 u53 53) u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1638,(R (R Z6786 u68 68) u99 99),Z1638,Z1638⟩,Z3123,Z4422⟩,⟨⟨Z704,(R Z5817 u50 50),Z704,Z704⟩,⟨(R Z1923 u117 117),(R Z7046 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3425,Z4670⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z6322 u99 99),Z1051,Z1051⟩,⟨Z2426,(R (R Z7591 u28 28) u83 83),Z2426,Z2426⟩,Z3759⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1439 76),(R Z6604 u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u57 Z2940 57),(R Z4206 u22 22)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5679 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u1 Z1669 1),(R (R Z6842 u28 28) u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z4490 u50 50)⟩,⟨⟨(R u71 Z742 71),(R Z5962 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2018 71),(R Z7145 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5223 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u118 118),(R Z6400 u55 55),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2484,(R (R (R Z7696 u24 24) u28 28) u55 55),Z2484,Z2484⟩,Z3862⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5528 u53 53) u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u126 Z1536 126),(R (R Z6718 u68 68) u83 83),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2963 121),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z644,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z644,Z644⟩,⟨(R Z1759 u106 106),Z6885,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z3317,(R (R (R Z4576 u53 53) u106 106) u117 117)⟩,⟨⟨Z788,(R (R Z6024 u52 52) u68 68),Z788,Z788⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7287 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3570,Z4979⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5276 u22 22) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),Z6460,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2548 121),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u65 Z430 65),(R (R Z5582 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1586 91),(R (R Z6744 u44 44) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 (R u91 Z3059 91) 121),Z4374⟩,⟨⟨Z681,(R (R (R Z5764 u53 53) u106 106) u117 117),Z681,Z681⟩,⟨(R (R Z1865 u99 99) u104 104),Z6918,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z3355,Z4622⟩,⟨⟨(R u1 Z814 1),(R Z6128 u24 24),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2310,(R Z7400 u24 24),Z2310,Z2310⟩,Z3632,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R Z6256 u28 28),Z924,Z924⟩,⟨(R u126 Z2384 126),(R (R Z7524 u28 28) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3715⟩,⟨⟨Z295,(R (R (R Z5348 u53 53) u90 90) u117 117),Z295,Z295⟩,⟨(R u91 Z1374 91),(R (R Z6544 u28 28) u99 99),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R (R Z2715 u84 84) u120 120),Z4119⟩,⟨⟨(R u76 Z576 76),(R (R Z5649 u53 53) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1649,(R (R Z6796 u28 28) u68 68),Z1649,Z1649⟩,(R u126 Z3195 126),Z4439⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1968,Z7068,Z1968,Z1968⟩,Z3441,(R Z4686 u50 50)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R Z6348 u55 55),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2437,(R (R (R Z7596 u28 28) u55 55) u83 83),Z2437,Z2437⟩,Z3764⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6644 u99 99),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2949 121),(R (R Z4229 u22 22) u50 50)⟩,⟨⟨Z612,Z5686,Z612,Z612⟩,⟨(R u65 Z1695 65),(R (R (R Z6847 u28 28) u55 55) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3247,Z4510⟩,⟨⟨(R u71 Z749 71),(R (R Z5980 u68 68) u83 83),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z2035 40),(R Z7167 u44 44),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3498,(R (R Z4926 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5236 u22 22) u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z6410 u28 28) u83 83),Z1129,Z1129⟩,⟨(R Z2502 u104 104),(R (R (R Z7714 u24 24) u44 44) u99 99),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3868⟩,⟨⟨(R u71 Z368 71),(R Z5543 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1547 u90 90),(R (R Z6724 u68 68) u99 99),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z3018,(R Z4283 u90 90)⟩,⟨⟨Z650,(R Z5730 u38 38),Z650,Z650⟩,⟨(R Z1764 u106 106),Z6889,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z3321,(R Z4587 u106 106)⟩,⟨⟨(R u76 Z795 76),Z6040,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7295,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3595,(R Z4991 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5285 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6480 u44 44),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2607 u118 118),(R (R (R Z7765 u28 28) u44 44) u55 55),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z4071⟩,⟨⟨Z450,Z5593,Z450,Z450⟩,⟨(R u91 Z1592 91),(R (R Z6753 u24 24) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4383 u106 106)⟩,⟨⟨Z686,(R (R (R Z5779 u53 53) u106 106) u117 117),Z686,Z686⟩,⟨Z1871,(R Z6925 u99 99),Z1871,Z1871⟩,Z3373,(R (R Z4634 u53 53) u117 117)⟩,⟨⟨(R u65 Z843 65),Z6176,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7420 u83 83),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3644,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z6272,Z973,Z973⟩,⟨Z2401,(R (R Z7566 u52 52) u55 55),Z2401,Z2401⟩,Z3722⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 (R Z1389 u83 83) 91),(R Z6560 u28 28),(R u91 (R Z1389 u83 83) 91),(R u91 (R Z1389 u83 83) 91)⟩,Z2868,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z584 76),(R Z5661 u38 38),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1654,(R (R (R Z6829 u24 24) u28 28) u68 68),Z1654,Z1654⟩,(R u126 Z3202 126),Z4462⟩,⟨⟨(R u7 Z720 7),(R (R Z5848 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7097 u28 28) u83 83),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3447,Z4706⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R Z6360 u24 24),Z1104,Z1104⟩,⟨(R Z2450 u107 107),(R (R Z7627 u44 44) u83 83),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3833⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1490,(R Z6672 u55 55),Z1490,Z1490⟩,(R u121 Z2954 121),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨Z621,(R (R (R Z5694 u50 50) u53 53) u117 117),Z621,Z621⟩,⟨Z1714,(R (R Z6863 u68 68) u99 99),Z1714,Z1714⟩,Z3260,(R (R Z4531 u38 38) u50 50)⟩,⟨⟨Z772,(R (R Z5990 u28 28) u68 68),Z772,Z772⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z7224 u83 83),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3512,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5248 u22 22) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z6422 u83 83) u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2506 u104 104),(R (R (R Z7729 u24 24) u44 44) u55 55),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3882⟩,⟨⟨(R u1 Z398 1),(R Z5558 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,(R Z6734 u68 68),Z1562,Z1562⟩,(R u57 Z3029 57),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨Z654,(R (R Z5741 u38 38) u50 50),Z654,Z654⟩,⟨Z1787,Z6893,Z1787,Z1787⟩,Z3325,(R Z4595 u107 107)⟩,⟨⟨Z799,(R Z6060 u24 24),Z799,Z799⟩,⟨(R Z2210 u44 44),(R Z7333 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3611,Z4997⟩⟩,⟨⟨⟨Z247,(R (R Z5292 u22 22) u50 50),Z247,Z247⟩,⟨(R u57 Z1244 57),(R Z6500 u24 24),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2613,(R (R Z7799 u44 44) u99 99),Z2613,Z2613⟩,(R Z4082 u106 106)⟩,⟨⟨(R u76 Z467 76),(R Z5603 u38 38),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1598 91),(R (R Z6760 u44 44) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3114,Z4394⟩,⟨⟨Z693,(R (R Z5790 u50 50) u107 107),Z693,Z693⟩,⟨(R Z1897 u53 53),(R Z6939 u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3382,Z4646⟩,⟨⟨(R Z859 u83 83),(R Z6196 u28 28),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z2328,(R Z7454 u99 99),Z2328,Z2328⟩,Z3651,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z6300 u83 83),Z1023,Z1023⟩,⟨Z2413,(R (R (R Z7586 u24 24) u52 52) u83 83),Z2413,Z2413⟩,Z3741⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 (R Z1393 u83 83) 91),Z6580,(R u91 (R Z1393 u83 83) 91),(R u91 (R Z1393 u83 83) 91)⟩,(R (R Z2874 u117 117) u120 120),(R Z4182 u84 84)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5670 u106 106),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1658,(R (R (R Z6837 u24 24) u52 52) u68 68),Z1658,Z1658⟩,(R u126 Z3209 126),(R Z4478 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5864 u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z7121 u24 24) u99 99),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3456,(R (R Z4719 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5200 u22 22) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z6372,Z1114,Z1114⟩,⟨Z2454,(R Z7649 u28 28),Z2454,Z2454⟩,Z3858⟩,⟨⟨(R u7 Z335 7),(R Z5522 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1498,(R Z6713 u68 68),Z1498,Z1498⟩,(R u121 Z2958 121),(R Z4263 u90 90)⟩,⟨⟨Z631,(R (R (R Z5711 u38 38) u50 50) u106 106),Z631,Z631⟩,⟨Z1750,(R Z6871 u68 68),Z1750,Z1750⟩,(R u126 Z3302 126),(R Z4559 u106 106)⟩,⟨⟨(R Z780 u12 12),(R (R Z6004 u68 68) u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u57 Z2089 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3563,Z4967⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R Z6440 u83 83),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2535 121),(R (R Z7746 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3931 u38 38)⟩,⟨⟨(R u65 Z422 65),Z5564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u27 27),(R Z6739 u68 68),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u121 Z3046 121),(R Z4307 u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1822,Z6898,Z1822,Z1822⟩,Z3341,(R Z4614 u107 107)⟩,⟨⟨(R u76 Z803 76),(R Z6100 u55 55),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u76 Z2287 76),(R (R Z7352 u24 24) u55 55),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3616,(R (R Z5006 u38 38) u50 50)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5303 u22 22) u53 53) u117 117),Z287,Z287⟩,⟨(R u121 Z1279 121),(R Z6512 u24 24),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2660 u99 99),(R (R (R Z7832 u52 52) u55 55) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4088 u107 107)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5617 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6773 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3118,Z4414⟩,⟨⟨Z700,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z700,Z700⟩,⟨Z1919,(R (R Z6994 u28 28) u99 99),Z1919,Z1919⟩,Z3390,(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R (R Z887 u22 22) u50 50),Z6224,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z2339,(R Z7483 u44 44),Z2339,Z2339⟩,Z3689,(R (R Z5047 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21090 ok21090)
