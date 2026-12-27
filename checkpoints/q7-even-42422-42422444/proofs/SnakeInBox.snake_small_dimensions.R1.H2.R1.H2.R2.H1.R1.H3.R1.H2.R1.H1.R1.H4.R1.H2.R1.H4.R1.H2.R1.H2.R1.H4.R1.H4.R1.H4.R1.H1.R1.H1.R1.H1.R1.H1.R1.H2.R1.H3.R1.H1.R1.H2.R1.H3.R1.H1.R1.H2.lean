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
private def s29878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422477323) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 918834387998048310) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))) (node (node (lf 80999653353768227677749252) (lf 136349911056408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 136354744238144) (lf 4228259887) (lf 4228259887)) (node (lf 14497235092) (lf 972858889278226440) (lf 14497235092) (lf 14497235092)) (lf 3522875)) (node (node (lf 1237015) (lf 16644030488) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1008926171754922074) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589553824) (lf 7231790286609372577804) (lf 140752589553824) (lf 140752589553824)) (lf 3539325)) (node (node (lf 1302559) (lf 94566456573996) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1130512367516958732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 958547) (lf 6494019607249497178132) (lf 958547) (lf 958547)) (lf 3892740107))) (node (node (node (lf 1138823) (lf 15301525515) (lf 1138823) (lf 1138823)) (node (lf 401445) (lf 981890277923356730) (lf 401445) (lf 401445)) (node (lf 1062962225558880396) (lf 1130514568553513002) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293455) (lf 936849889374634032) (lf 3293455) (lf 3293455))) (node (node (lf 81605370723245044590002182) (lf 100064014286872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532529) (lf 13422805078) (lf 532529) (lf 532529)) (node (lf 15101272265) (lf 891797393312530440) (lf 15101272265) (lf 15101272265)) (lf 3227975)) (node (node (lf 13745439023113) (lf 136354743943196) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 16644882660) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941383) (lf 8781343810401557757964) (lf 135805726941383) (lf 135805726941383)) (lf 13422911512)) (node (node (lf 12819095703) (lf 15436677172) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 1130517865612050452) (lf 15369609413) (lf 15369609413)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691)) (lf 16644137012))) (node (node (node (lf 2483134469) (lf 136354072715354) (lf 2483134469) (lf 2483134469)) (node (lf 11476942986) (lf 7114244154) (lf 11476942986) (lf 11476942986)) (node (lf 13893198023) (lf 1130514569895690302) (lf 13893198023) (lf 13893198023)) (lf 3473693)) (node (node (lf 2214731785) (lf 13422477336) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 16644636798) (lf 34638307680295) (lf 34638307680295)) (node (lf 137453652033690) (lf 101166210138120) (lf 137453652033690) (lf 137453652033690)) (lf 3178841)) (node (node (lf 85232590831888008332066826) (lf 109962705977388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 138001460928574) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261609034) (lf 7453277316283856453644) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 864776894657298443)) (node (node (lf 123708011454621) (lf 123152416636980) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614661) (lf 1130491477735243802) (lf 114912455614661) (lf 114912455614661)) (node (lf 1040507) (lf 7969741122048971030554) (lf 1040507) (lf 1040507)) (lf 9060401210))) (node (node (node (lf 1630343) (lf 15301959806) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 8456585274) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 666609712007053320) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3440941)) (node (node (lf 5570256915) (lf 8456421400) (lf 5570256915) (lf 5570256915)) (node (lf 135802505322647) (lf 125359358738518) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153246644708950046) (lf 118759604551688) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3211631)) (node (node (lf 18143888187405) (lf 109962706370604) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 138001997414408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523735147) (lf 6125012668180596998164) (lf 8523735147) (lf 8523735147)) (lf 819749699509993516)) (node (node (lf 11476983971) (lf 136351656132662) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1130500274231050272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800639) (lf 7453232293481722200100) (lf 8523800639) (lf 8523800639)) (lf 8456192011)))) (node (node (node (node (lf 155659) (lf 13422878846) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1026940574022451254) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 138001058676774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 112711552868493) (lf 94565113888792) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 105561572851776) (lf 7449468971) (lf 7449468971)) (node (lf 5973401623) (lf 747680004065902600) (lf 5973401623) (lf 5973401623)) (lf 3309887)) (node (node (lf 47832447000599) (lf 7084369465202851627036) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 126458467795034) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (lf 3441023)) (node (node (lf 270367) (lf 100062672109620) (lf 270367) (lf 270367)) (node (lf 178125514752004) (lf 1130485979774369812) (lf 178125514752004) (lf 178125514752004)) (node (lf 811091) (lf 7674755343157132083220) (lf 811091) (lf 811091)) (lf 13422911540))) (node (node (node (lf 1204363) (lf 7114244107) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 112163608428602) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 138001058758704) (lf 5436465223) (lf 5436465223)) (node (lf 3162391) (lf 1071961177267748926) (lf 3162391) (lf 3162391))) (node (node (lf 1695889) (lf 119852807700504) (lf 1695889) (lf 1695889)) (node (lf 11879678096) (lf 119860190232666) (lf 11879678096) (lf 11879678096)) (node (lf 136354476007624) (lf 101165807435784) (lf 136354476007624) (lf 136354476007624)) (lf 3195211)) (node (node (lf 48929945346057) (lf 136349911695388) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 16644866174) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1108016365720846502) (lf 7969732107153134878732) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301926936)) (node (node (lf 53328528777241) (lf 136353132675124) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 1130493676490096662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523800631) (lf 936849887629803542) (lf 8523800631) (lf 8523800631)) (lf 109963377729590))) (node (node (node (lf 11074117765) (lf 126458870685792) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 126458467663930) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130534361105285182) (lf 1712209) (lf 1712209)) (lf 3211553)) (node (node (lf 5436088337) (lf 15436677144) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161687) (lf 1117015866581188684) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869901) (lf 972868784883023880) (lf 6241869901) (lf 6241869901)) (lf 3490139)) (node (node (lf 120407194837147) (lf 900825490133614636) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 138004682154094) (lf 106115691389089) (lf 106115691389089)) (node (lf 1941613) (lf 7969903243938975268876) (lf 1941613) (lf 1941613)) (lf 85771235803164)) (node (node (lf 1008911880453079196) (lf 15301853236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972891882211819716) (lf 1130496975293464602) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056411) (lf 8781415875692177211418) (lf 2056411) (lf 2056411)) (lf 119852807700491))) (node (node (node (lf 106507) (lf 15436144766) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 1008916280579457088) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 765688905285599240) (lf 6107586627) (lf 6107586627)) (lf 3391797)) (node (node (lf 14161191059) (lf 119853881704472) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 15301689430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321745) (lf 1071961172301299720) (lf 6510321745) (lf 6510321745)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 125355868995628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 138004682096648) (lf 5033730115) (lf 5033730115)) (node (lf 13503584176538449985582) (lf 828750302298767380) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 94563771711499)) (node (node (lf 15235113123) (lf 8043645207327418089526) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1130512368859136032) (lf 120410416439491) (lf 120410416439491)) (node (lf 17249018049) (lf 7453250307880231714852) (lf 17249018049) (lf 17249018049)) (lf 918839882200645643)))) (node (node (node (node (lf 548883) (lf 112157300195339) (lf 548883) (lf 548883)) (node (lf 126456052375686) (lf 1008906379203444790) (lf 126456052375686) (lf 126456052375686)) (node (lf 130305886871693) (lf 1130514568285077542) (lf 130305886871693) (lf 130305886871693)) (node (lf 3244301) (lf 7010555475006696325162) (lf 3244301) (lf 3244301))) (node (node (lf 6346382602072256233604) (lf 7113965592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 136353133690956) (lf 1450033) (lf 1450033)) (node (lf 7986667591) (lf 882787994900283400) (lf 7986667591) (lf 7986667591)) (lf 3440961)) (node (node (lf 84023517546408279781031942) (lf 136352864895004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 119855224012890) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307497435301) (lf 6272568601973985820684) (lf 130307497435301) (lf 130307497435301)) (lf 94560952975371)) (node (node (lf 4228112407) (lf 16643473460) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1130494775867523092) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023651) (lf 6493974572352735019030) (lf 2023651) (lf 2023651)) (lf 9328836660))) (node (node (node (lf 1597587) (lf 9060728918) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 15302459450) (lf 58827831861283) (lf 58827831861283)) (node (lf 647243) (lf 1130517867491098672) (lf 647243) (lf 647243)) (lf 3326231)) (node (node (lf 1695879) (lf 16643473432) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 136354475868256) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 792723697592205320) (lf 51133398212635) (lf 51133398212635)) (lf 3375437)) (node (node (lf 48930482233353) (lf 94561892728876) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565935550622) (lf 16644030570) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870067985174806694) (lf 7453232280287582666764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16644104216)) (node (node (lf 87046200935750735069642768) (lf 7114244148) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468220762757849094) (lf 138001058545686) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781943) (lf 6125039693076896153626) (lf 16577781943) (lf 16577781943)) (lf 126456052146230))) (node (node (node (lf 13221798021) (lf 136354475368544) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 125359358738490) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 1130514570432561222) (lf 123709085573325) (lf 123709085573325)) (lf 3326241)) (node (node (lf 11879587985) (lf 981896874993221656) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 112158642618444) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 891806189405683720) (lf 6241755165) (lf 6241755165)) (lf 3277151)) (node (node (lf 981871590655615114) (lf 1116998272247398444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115557105825) (lf 137999044263944) (lf 106115557105825) (lf 106115557105825)) (node (lf 893005) (lf 6051207677487115059220) (lf 893005) (lf 893005)) (lf 125354795687964)) (node (node (lf 2885984291) (lf 8456585268) (lf 2885984291) (lf 2885984291)) (node (lf 118761216090308) (lf 1130512368456482842) (lf 118761216090308) (lf 118761216090308)) (node (lf 2056429) (lf 6494001599448057430048) (lf 2056429) (lf 2056429)) (lf 15301959738))) (node (node (node (lf 1155211) (lf 16644137066) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 981890277923536960) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 675621309442588680) (lf 1728659) (lf 1728659)) (lf 3522869)) (node (node (lf 12013756563) (lf 136354475016216) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 15436070998) (lf 12886417590) (lf 12886417590)) (node (lf 6510223393) (lf 5682263784414951669772) (lf 6510223393) (lf 6510223393)) (lf 3187075)) (node (node (lf 86322065875085) (lf 981879283881033772) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 1130491476795719692) (lf 6644392003) (lf 6644392003)) (node (lf 16040902862) (lf 6272631656766815633428) (lf 16040902862) (lf 16040902862)) (lf 1008900883859898412)) (node (node (lf 3557138469) (lf 864791192469504054) (lf 3557138469) (lf 3557138469)) (node (lf 981896882577490058) (lf 1130534359092019232) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3195139) (lf 7305703376888051138596) (lf 3195139) (lf 3195139)) (lf 125357211607104)))) (node (node (node (node (lf 1138821) (lf 119855827861590) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 136354878373942) (lf 3288653833) (lf 3288653833)) (node (lf 130305886822541) (lf 138001058709546) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162383) (lf 7969786166841337839658) (lf 3162383) (lf 3162383))) (node (node (lf 253969) (lf 109963377033240) (lf 253969) (lf 253969)) (node (lf 3288702993) (lf 15302459478) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348761) (lf 720660604922314760) (lf 53332287348761) (lf 53332287348761)) (lf 3195205)) (node (node (lf 100065692762246) (lf 8265123215508996046876) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356211759) (lf 136354878718048) (lf 35738356211759) (lf 35738356211759)) (node (lf 1062975421309026468) (lf 6125012663782550487052) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 9328607256)) (node (node (lf 10805829783) (lf 112163608428596) (lf 10805829783) (lf 10805829783)) (node (lf 13758963909) (lf 1130507970007253012) (lf 13758963909) (lf 13758963909)) (node (lf 2056403) (lf 6272631657866327261206) (lf 2056403) (lf 2056403)) (lf 15435464715))) (node (node (node (lf 1409359877) (lf 125358956437594) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 136353132675130) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 909391) (lf 138002266783818) (lf 909391) (lf 909391)) (lf 3277083)) (node (node (lf 1140957193) (lf 105560230330392) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 15436677226) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 972867685371379720) (lf 50033349713947) (lf 50033349713947)) (lf 3211601)) (node (node (lf 50029725442067) (lf 900819992575393836) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819284126) (lf 137999447662624) (lf 12819284126) (lf 12819284126)) (node (lf 61030076801099) (lf 7453250294686092181516) (lf 61030076801099) (lf 61030076801099)) (lf 819740903148535836)) (node (node (lf 123705863954589) (lf 125358956036148) (lf 123705863954589) (lf 123705863954589)) (node (lf 927851487757353094) (lf 1130514567211335702) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1153058410315055288) (lf 6272640667264605274138) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 105557411708939))) (node (node (node (lf 319495) (lf 15301689355) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 15435907130) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 1130522267282505802) (lf 123709085524113) (lf 123709085524113)) (lf 3260715)) (node (node (lf 1543675923) (lf 123151745466392) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 126458467663958) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620439) (lf 936845484885409800) (lf 8523620439) (lf 8523620439)) (lf 3359083)) (node (node (lf 18143888236565) (lf 981894681473007660) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 138000118136840) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676909) (lf 828744804740546580) (lf 15906676909) (lf 15906676909)) (lf 85770362912779)) (node (node (lf 11208532131) (lf 100061329965110) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1130534358689366042) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941693) (lf 6272640672762163413028) (lf 1941693) (lf 1941693)) (lf 9329000506))) (node (node (node (lf 1155085) (lf 16644030471) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1026940574693539904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 747678904554258440) (lf 14564352149) (lf 14564352149)) (lf 3359035)) (node (node (lf 10182728842672787832836) (lf 16644882456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576115739) (lf 1026943874973302874) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345375905) (lf 6272559594774731063308) (lf 141302345375905) (lf 141302345375905)) (lf 3416479)) (node (node (lf 846764701413228692) (lf 136354744074284) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235326147) (lf 1130500272888872972) (lf 15235326147) (lf 15235326147)) (node (lf 663601) (lf 6494001592850987663380) (lf 663601) (lf 663601)) (lf 136350985707564)) (node (node (lf 125355869642914) (lf 125357748830262) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132727140427) (lf 138001058660388) (lf 51132727140427) (lf 51132727140427)) (node (lf 3285391) (lf 828755801064947750) (lf 3285391) (lf 3285391)) (lf 136352327884864))))) (node (node (node (node (node (lf 155653) (lf 15436677259) (lf 155653) (lf 155653)) (node (lf 3691307043) (lf 100062672371766) (lf 3691307043) (lf 3691307043)) (node (lf 51132727140365) (lf 1130534359360454692) (lf 51132727140365) (lf 51132727140365)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 81000833945388945089052676) (lf 94561892663320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 136354878455872) (lf 7449485359) (lf 7449485359)) (node (lf 14094467220) (lf 693636807732150280) (lf 14094467220) (lf 14094467220)) (lf 3211583)) (node (node (lf 17044108140563) (lf 900814493943431196) (lf 17044108140563) (lf 17044108140563)) (node (lf 11585104751532957843482) (lf 125358956167258) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214162190496) (lf 7305577262904345001996) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359103)) (node (node (lf 2214846491) (lf 136350985601068) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1130514566540247052) (lf 1613893) (lf 1613893)) (node (lf 958515) (lf 936849887495585812) (lf 958515) (lf 958515)) (lf 9328607284))) (node (node (node (lf 1204359) (lf 15301959766) (lf 1204359) (lf 1204359)) (node (lf 303113) (lf 126456722620474) (lf 303113) (lf 303113)) (node (lf 1062963875027648652) (lf 1130517867088445482) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223))) (node (node (lf 1187979) (lf 105557411708952) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 1008926176720978010) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 738678302235164680) (lf 16711950553) (lf 16711950553)) (lf 3260743)) (node (node (lf 48929945346069) (lf 126454307045404) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705583) (lf 15436906622) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805726941351) (lf 6051252709085342334988) (lf 135805726941351) (lf 135805726941351)) (lf 9060401176)) (node (node (lf 855771900802187414) (lf 13422641204) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13758931077) (lf 1130534358286712852) (lf 13758931077) (lf 13758931077)) (node (lf 1126035161941164210) (lf 6494019608349008805910) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 9060728884))) (node (node (node (lf 4630618117) (lf 119855828156506) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 16643702842) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1130517868430622782) (lf 16040714443) (lf 16040714443)) (lf 3490077)) (node (node (lf 3288473609) (lf 119860189937688) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 125358016479308) (lf 34638307680279) (lf 34638307680279)) (node (lf 137453651968154) (lf 855775192826560520) (lf 137453651968154) (lf 137453651968154)) (lf 3277145)) (node (node (lf 85232590957989897477251082) (lf 981879282807029804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 138001997799494) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609002) (lf 7969786150348663422988) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 864776899690758172)) (node (node (lf 123708011454609) (lf 136354475016244) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502125765) (lf 1130493676758532122) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007723) (lf 828755800259641370) (lf 1007723) (lf 1007723)) (lf 5771837451))) (node (node (node (lf 1677860873) (lf 15435907083) (lf 1677860873) (lf 1677860873)) (node (lf 103915728511141) (lf 16644030522) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322158224) (lf 675616911396012040) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3457325)) (node (node (lf 10134659219) (lf 1008926169741606936) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 126458870366294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932333383710) (lf 891817184522125320) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3285391)) (node (node (lf 10477894764999764770828) (lf 136352865026092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602263833815416992) (lf 138002265882632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960527) (lf 6051252713483388846100) (lf 7449960527) (lf 7449960527)) (lf 94561892663307)) (node (node (lf 12013854883) (lf 100064014319670) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 138001058627616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735103) (lf 7969741127546529169444) (lf 8523735103) (lf 8523735103)) (lf 9329164346)))) (node (node (node (node (lf 286731) (lf 112159246434380) (lf 286731) (lf 286731)) (node (lf 100066766635142) (lf 981884781439172662) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724082885) (lf 1130507971215212582) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326217) (lf 972878685722574886) (lf 3326217) (lf 3326217))) (node (node (lf 112710479093893) (lf 136350984929304) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 981896882375311436) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 792716001010696200) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 900819991501651996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 136354878668890) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 8781316788803793485836) (lf 15504007363) (lf 15504007363)) (lf 3539327)) (node (node (lf 2080595991) (lf 136351656099892) (lf 2080595991) (lf 2080595991)) (node (lf 178125984538628) (lf 1130488178797658132) (lf 178125984538628) (lf 178125984538628)) (node (lf 811059) (lf 6125012669280108625942) (lf 811059) (lf 811059)) (lf 112159514787892))) (node (node (node (lf 1335435) (lf 9329000534) (lf 1335435) (lf 1335435)) (node (lf 58826892337187) (lf 13422477370) (lf 58826892337187) (lf 58826892337187)) (node (lf 663631) (lf 1130507971886301232) (lf 663631) (lf 663631)) (node (lf 3211543) (lf 972891881070067792) (lf 3211543) (lf 3211543))) (node (node (lf 1302667) (lf 123151745237016) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 125359359590496) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 972865486348091400) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 18143619751945) (lf 85770363551772) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 16644882538) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1071983720075411622) (lf 6272640659568023879692) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15436144664)) (node (node (lf 53330676293661) (lf 119852807929908) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 7986667575) (lf 972878684648833046) (lf 7986667575) (lf 7986667575)) (lf 100064886964278))) (node (node (node (lf 13221601413) (lf 126458870718560) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 119853881704506) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223437) (lf 1130512371275055172) (lf 6510223437) (lf 6510223437)) (lf 3244321)) (node (node (lf 10805715085) (lf 13422641176) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 136354744336460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 1071947978161569800) (lf 6241869853) (lf 6241869853)) (lf 3162463)) (node (node (lf 120407060603027) (lf 864785692227010604) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 137998104625160) (lf 106115691323553) (lf 106115691323553)) (node (lf 893035) (lf 8781559983183671934988) (lf 893035) (lf 893035)) (lf 981870486713761803)) (node (node (lf 1008911880453079184) (lf 15435907124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972891882211819716) (lf 1130500273828397082) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 893021) (lf 8781505947684724785178) (lf 893021) (lf 893021)) (lf 119856096297018))) (node (node (node (lf 221195) (lf 15436070923) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 126457260539968) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 792710503452475400) (lf 6107586579) (lf 6107586579)) (lf 3424565)) (node (node (lf 10403111059) (lf 136354072313880) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 16644866134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321697) (lf 909835981346619400) (lf 6510321697) (lf 6510321697)) (lf 3359091)) (node (node (lf 88521223397525) (lf 136350985273388) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1130484879725854732) (lf 5033746499) (lf 5033746499)) (node (lf 1958118) (lf 7010483405318030360596) (lf 1958118) (lf 1958118)) (lf 981879282806915083)) (node (node (lf 8338730055520019054755) (lf 8265006136212335362102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 1130514567882424352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248821441) (lf 7969759141945038684196) (lf 17248821441) (lf 17248821441)) (lf 105558888153099)))) (node (node (node (node (lf 548899) (lf 136353133191244) (lf 548899) (lf 548899)) (node (lf 3288653861) (lf 1117015865104793654) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323589) (lf 1130517866820010022) (lf 130306155323589) (lf 130306155323589)) (node (lf 3260685) (lf 7305703380186586021930) (lf 3260685) (lf 3260685))) (node (node (lf 7526974222789667537028) (lf 16643424280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 112163608838220) (lf 3288719405) (lf 3288719405)) (node (lf 5839052823) (lf 909809593067159560) (lf 5839052823) (lf 5839052823)) (lf 3522881)) (node (node (lf 100615985488019) (lf 1117004868243521564) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244527) (lf 136354072608858) (lf 35738356244527) (lf 35738356244527)) (node (lf 129757741859012) (lf 6493929530858903093260) (lf 129757741859012) (lf 129757741859012)) (lf 9328558104)) (node (node (lf 253975) (lf 109964048203828) (lf 253975) (lf 253975)) (node (lf 13758931139) (lf 1130496974890811412) (lf 13758931139) (lf 13758931139)) (node (lf 2023635) (lf 828750302432985110) (lf 2023635) (lf 2023635)) (lf 119856096297012))) (node (node (node (lf 1597603) (lf 8456421387) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 15436677178) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1130534360165761072) (lf 7449731147) (lf 7449731147)) (lf 3162395)) (node (node (lf 1695903) (lf 8456192024) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 123158725116000) (lf 3959873587) (lf 3959873587)) (node (lf 6107586635) (lf 101166075904008) (lf 6107586635) (lf 6107586635)) (lf 3457357)) (node (node (lf 1269787) (lf 109962705928236) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 16845283336) (lf 12886466742) (lf 12886466742)) (node (lf 61030211084363) (lf 6494019602851450667020) (lf 61030211084363) (lf 61030211084363)) (lf 9060728856)) (node (node (lf 87046201075363972919820304) (lf 16643702836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027664488512300269574) (lf 1130507970141470742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141303956054201) (lf 6493974574551758274586) (lf 141303956054201) (lf 141303956054201)) (lf 100064618692662))) (node (node (node (lf 882795696851353733) (lf 123154363039840) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11068532859376786292748) (lf 136354475016250) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085573321) (lf 1130517868967493702) (lf 123709085573321) (lf 123709085573321)) (lf 3227943)) (node (node (lf 14027071633) (lf 1008918473160097816) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 136353133084748) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510305367) (lf 101166881308680) (lf 6510305367) (lf 6510305367)) (lf 3318163)) (node (node (lf 981870491076804746) (lf 864785694911365164) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288670369) (lf 137999446966280) (lf 106115288670369) (lf 106115288670369)) (node (lf 892973) (lf 6124994653782087483412) (lf 892973) (lf 892973)) (lf 85769020735499)) (node (node (lf 2886000675) (lf 16644030516) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130514567479771162) (lf 1663051) (lf 1663051)) (node (lf 2056381) (lf 828753601639006240) (lf 2056381) (lf 2056381)) (lf 15435513867))) (node (node (node (lf 1269899) (lf 9060728938) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 125357211172928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 693635708220506120) (lf 14698569923) (lf 14698569923)) (lf 3359031)) (node (node (lf 14161240211) (lf 123153758814232) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 16643866710) (lf 16644513974) (lf 16644513974)) (node (lf 141302345441489) (lf 5903624713299868942348) (lf 141302345441489) (lf 141302345441489)) (lf 3219847)) (node (node (lf 103914386186389) (lf 1117012565898772524) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 1130493675819008012) (lf 13356277955) (lf 13356277955)) (node (lf 909393) (lf 6493992585651732906004) (lf 909393) (lf 909393)) (lf 125355869429804)) (node (node (lf 125905692565667) (lf 918844287360794678) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 1130494776941264932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3219847) (lf 7453277329477995986980) (lf 3219847) (lf 3219847)) (lf 126456723202112)))) (node (node (node (node (lf 1204357) (lf 119856096297046) (lf 1204357) (lf 1204357)) (node (lf 401447) (lf 126456052039734) (lf 401447) (lf 401447)) (node (lf 1062963875027697860) (lf 1130507971483648042) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3211535) (lf 855785095679164458) (lf 3211535) (lf 3211535))) (node (node (lf 385041) (lf 981884780365135896) (lf 385041) (lf 385041)) (node (lf 401453) (lf 15436677206) (lf 401453) (lf 401453)) (node (lf 1549291054346977304) (lf 747682203089190920) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3342661)) (node (node (lf 100066162565254) (lf 1117012564825030684) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956087) (lf 126458870612064) (lf 69823350956087) (lf 69823350956087)) (node (lf 129757741613220) (lf 6272586616372495335436) (lf 129757741613220) (lf 129757741613220)) (lf 105562444922904)) (node (node (lf 12819112095) (lf 13422477364) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1130511268542185492) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056371) (lf 6493992586751244533782) (lf 2056371) (lf 2056371)) (lf 15436177460))) (node (node (node (lf 2483101701) (lf 126458468065370) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 112158642372666) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 138002669437008) (lf 14027448523) (lf 14027448523)) (lf 3326235)) (node (node (lf 2214731789) (lf 136352327270424) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 15436677246) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584816600607743361050) (lf 1071946878649925640) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244369)) (node (node (lf 50031738724379) (lf 1026920782141767724) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 137999850315814) (lf 1581121) (lf 1581121)) (node (lf 61030076801067) (lf 7969759128750899150860) (lf 61030076801067) (lf 61030076801067)) (lf 819740903416971292)) (node (node (lf 123708011454623) (lf 136354072313908) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035937878814244998) (lf 1130517865746268182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905708208312) (lf 828753601236353050) (lf 136905708208312) (lf 136905708208312)) (lf 105562444922938))) (node (node (node (lf 581639) (lf 15301959786) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 16644882490) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322191048) (lf 1130534361910591562) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3309867)) (node (node (lf 1812111379) (lf 15301525528) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 119853881704534) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107619407) (lf 972874282441244680) (lf 6107619407) (lf 6107619407)) (lf 3457387)) (node (node (lf 18143888236557) (lf 1008916279237279788) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 138000520839176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906480301) (lf 7010438369321756573716) (lf 15906480301) (lf 15906480301)) (lf 85771236130844)) (node (node (lf 11476967587) (lf 981884780365168694) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1130493677161185312) (lf 58829979607107) (lf 58829979607107)) (node (lf 140754267504828) (lf 6494001601647080685604) (lf 140754267504828) (lf 140754267504828)) (lf 16643473419))) (node (node (node (lf 42333143965709) (lf 16644104318) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 1117012567240949824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161584277) (lf 792714901499052040) (lf 14161584277) (lf 14161584277)) (lf 3391803)) (node (node (lf 10537312403) (lf 15436070936) (lf 10537312403) (lf 10537312403)) (node (lf 34638576050203) (lf 1035951074228043866) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589619408) (lf 6493920523659648335884) (lf 140752589619408) (lf 140752589619408)) (lf 3441021)) (node (node (lf 846764701413228684) (lf 125355869323308) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624729795) (lf 138001058463756) (lf 13624729795) (lf 13624729795)) (node (lf 1657385143260282928) (lf 828753600833699860) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 94566456066059)) (node (node (lf 125355399856260) (lf 126457260458038) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162635) (lf 1130507971080994852) (lf 59928820162635) (lf 59928820162635)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935)) (lf 105561572507659))))) (node (node (node (node (node (lf 548869) (lf 16644636807) (lf 548869) (lf 548869)) (node (lf 3691372583) (lf 136351656362038) (lf 3691372583) (lf 3691372583)) (node (lf 51132458639373) (lf 1130496976098770982) (lf 51132458639373) (lf 51132458639373)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017446539126980612) (lf 109962705862680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 126456723128384) (lf 3154468903) (lf 3154468903)) (node (lf 14497120404) (lf 720658405899026440) (lf 14497120404) (lf 14497120404)) (lf 3244351)) (node (node (lf 30238247673875) (lf 8043555121041219354652) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104749883086422042) (lf 136354744451162) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779)) (lf 3383707)) (node (node (lf 2214846487) (lf 109963377033268) (lf 2214846487) (lf 2214846487)) (node (lf 1459208065340948484) (lf 1130517865075179532) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 974947) (lf 972878684514615316) (lf 974947) (lf 974947)) (lf 105557411659787))) (node (node (node (lf 1335431) (lf 15435743243) (lf 1335431) (lf 1335431)) (node (lf 401417) (lf 105560230330426) (lf 401417) (lf 401417)) (node (lf 1695823) (lf 1130522265135022122) (lf 1695823) (lf 1695823)) (node (lf 3178773) (lf 936853188446388286) (lf 3178773) (lf 3178773))) (node (node (lf 1187975) (lf 13422247960) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 125358956937306) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885001) (lf 747685501624123400) (lf 16711885001) (lf 16711885001)) (lf 3342663)) (node (node (lf 18143619768329) (lf 136354878160924) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672815) (lf 16644866154) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 6493974566855176880140) (lf 131407143297191) (lf 131407143297191)) (lf 9328836632)) (node (node (lf 1318945) (lf 16644636724) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1130488178931875862) (lf 125907840311429) (lf 125907840311429)) (node (lf 958517) (lf 7969786155846221561878) (lf 958517) (lf 958517)) (lf 8456142859))) (node (node (node (lf 4630683653) (lf 119855223881739) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8456421434) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1130522266477199422) (lf 16040714439) (lf 16040714439)) (lf 3522845)) (node (node (lf 5435957257) (lf 123158724870168) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 136353132757068) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 891803990382395400) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342681)) (node (node (lf 85232590957989897410068490) (lf 94565114003500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421857) (lf 138002266234954) (lf 106115691421857) (lf 106115691421857)) (node (lf 109412288176133265261412394) (lf 7453340366678639755276) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 109961632899100)) (node (node (lf 864779649745649808) (lf 123153758814260) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119311039013063) (lf 1130494776270176282) (lf 119311039013063) (lf 119311039013063)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707)) (lf 9328836666))) (node (node (node (lf 9739988966106397196292) (lf 15436177514) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 918844288031883328) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 693631310173929480) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3522861)) (node (node (lf 10403094675) (lf 125358956036120) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 136354475016278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288354633530064926) (lf 909831583300042760) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3309935)) (node (node (lf 10478164982626875818004) (lf 109962706534444) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 138002668584968) (lf 1597507) (lf 1597507)) (node (lf 8523735087) (lf 6125039689778361270292) (lf 8523735087) (lf 8523735087)) (lf 94567328596012)) (node (node (lf 15235080355) (lf 900825490804703286) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1130507970812559392) (lf 120410416455883) (lf 120410416455883)) (node (lf 14093884496544902529086) (lf 8781397866791225835556) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 109964048785472)))) (node (node (node (node (lf 548875) (lf 981896878281670732) (lf 548875) (lf 548875)) (node (lf 126455045701766) (lf 1117012566569861174) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082829) (lf 1130511269750145062) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 112711552835717) (lf 13422198808) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 1008918480139583564) (lf 7449468967) (lf 7449468967)) (node (lf 5839151175) (lf 101165136265224) (lf 5839151175) (lf 5839151175)) (lf 3375425)) (node (node (lf 84023517438318590189256710) (lf 819740902544556060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565801250972) (lf 126458467958874) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007331) (lf 6051207673089068548108) (lf 15504007331) (lf 15504007331)) (lf 16644136967)) (node (node (lf 4228112411) (lf 13422247988) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 1130491477332590612) (lf 112713432342723) (lf 112713432342723)) (node (lf 111830139851395718072385586) (lf 6272586621870053474326) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060401204))) (node (node (node (lf 1597579) (lf 16644104278) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 119860189937722) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1130512369932877872) (lf 7449747535) (lf 7449747535)) (node (lf 3227927) (lf 1071975470918910040) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 15301296152) (lf 1695883) (lf 1695883)) (node (lf 12886352016) (lf 126458871218272) (lf 12886352016) (lf 12886352016)) (node (lf 6241869899) (lf 747687700647411720) (lf 6241869899) (lf 6241869899)) (lf 3260747)) (node (node (lf 48930482233365) (lf 136349911859228) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 15436071018) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108012517094375590) (lf 828753600296828940) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15436177432)) (node (node (lf 53330676293657) (lf 123151745466420) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027664488512300269574) (lf 1130496975025029142) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712130791) (lf 7969849206241004863510) (lf 16712130791) (lf 16712130791)) (lf 981884783653765174))) (node (node (node (lf 11074183301) (lf 123152416636939) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 136354072313914) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 1130517868833275972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277089)) (node (node (lf 11879456909) (lf 16644636696) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 136354878554188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 792726996127137800) (lf 6510321741) (lf 6510321741)) (lf 3211615)) (node (node (lf 711654513434574986) (lf 8043645201829859950636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744801) (lf 137998641561608) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315742797) (lf 5682272796012252938260) (lf 7315742797) (lf 7315742797)) (lf 981870490002604060)) (node (node (lf 1008911880453062800) (lf 16644882484) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114362699792580) (lf 138001058578458) (lf 114362699792580) (lf 114362699792580)) (node (lf 1711434936395595868) (lf 6125057710773940551712) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 123154631229498))) (node (node (node (lf 352267) (lf 15436177534) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 109964048547904) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 855760899175186440) (lf 1794259) (lf 1794259)) (lf 3473717)) (node (node (lf 12013723795) (lf 119855223881752) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 15301853270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288977) (lf 1071965570347876360) (lf 6510288977) (lf 6510288977)) (lf 3252619)) (node (node (lf 88521223397517) (lf 94566456410156) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 1130485979237498892) (lf 6644359235) (lf 6644359235)) (node (lf 1958094) (lf 7969714097152671875092) (lf 1958094) (lf 1958094)) (lf 981879286095626284)) (node (node (lf 1351717) (lf 1035933479625818166) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1130517866417356832) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303889002688) (lf 828759099465662500) (lf 141303889002688) (lf 141303889002688)) (lf 981890277923356683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246762060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 1008906380545622070) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 1130534359494672422) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293453) (lf 7453277332776530870314) (lf 3293453) (lf 3293453))) (node (node (lf 7527046280383705464964) (lf 100059450884120) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 119860189937750) (lf 4362477615) (lf 4362477615)) (node (lf 7986667543) (lf 936831191234035720) (lf 7986667543) (lf 7986667543)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 981870486714236956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244511) (lf 136354744500320) (lf 35738356244511) (lf 35738356244511)) (node (lf 129757741858980) (lf 7453160222693544607756) (lf 129757741858980) (lf 129757741858980)) (lf 100064618266648)) (node (node (lf 516127) (lf 105560230330420) (lf 516127) (lf 516127)) (node (lf 125907840311491) (lf 1130500273425743892) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603)) (lf 123154631229492))) (node (node (node (lf 7158066364012550996100) (lf 9329164374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 16644636730) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647239) (lf 138001461477438) (lf 647239) (lf 647239)) (lf 3195163)) (node (node (lf 927828394321723526) (lf 109964048203800) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12282388643) (lf 16644866248) (lf 12282388643) (lf 12282388643)) (node (lf 6107586587) (lf 855774093314916360) (lf 6107586587) (lf 6107586587)) (lf 3490125)) (node (node (lf 32437673631771) (lf 136350984994860) (lf 32437673631771) (lf 32437673631771)) (node (lf 12886466718) (lf 137998776573974) (lf 12886466718) (lf 12886466718)) (node (lf 61030211084331) (lf 7010528436916257636364) (lf 61030211084331) (lf 61030211084331)) (lf 8455913483)) (node (node (lf 87046201075363972919787536) (lf 8456421428) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007083520195) (lf 1130511268676403222) (lf 127007083520195) (lf 127007083520195)) (node (lf 140754200477912) (lf 6272631660065350516762) (lf 140754200477912) (lf 140754200477912)) (lf 100064887128118))) (node (node (node (lf 73735) (lf 123153758814219) (lf 73735) (lf 73735)) (node (lf 11068532857727317475340) (lf 123153758814266) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556937) (lf 1130534361642156102) (lf 123709085556937) (lf 123709085556937)) (lf 3260711)) (node (node (lf 14027202705) (lf 136353132675096) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1008926169741606998) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510305359) (lf 855780690384781320) (lf 6510305359) (lf 6510305359)) (lf 3342687)) (node (node (lf 981871590588432522) (lf 918844286689706028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695665) (lf 137999715434504) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315497005) (lf 6272568606372032331796) (lf 7315497005) (lf 7315497005)) (lf 85771235967004)) (node (node (lf 3422904355) (lf 109963377066038) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 1130517866014703642) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105581) (lf 936849888300892192) (lf 2105581) (lf 2105581)) (lf 15436177466))) (node (node (node (lf 1400971) (lf 8456585227) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 136352327450688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 720657306387382280) (lf 14698569875) (lf 14698569875)) (lf 3408183)) (node (node (lf 1220629) (lf 16644866072) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 8456585302) (lf 16644571321) (lf 16644571321)) (node (lf 123709622460577) (lf 6051198665889813790732) (lf 123709622460577) (lf 123709622460577)) (lf 3375485)) (node (node (lf 88521223348365) (lf 1117015864433705004) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1130494775330652172) (lf 13624713411) (lf 13624713411)) (node (lf 909361) (lf 7969732111551181389844) (lf 909361) (lf 909361)) (lf 126455381057580)) (node (node (lf 125905692565637) (lf 109963377295414) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 1130496975964553252) (lf 1679437) (lf 1679437)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907)) (lf 126456723234880)))) (node (node (node (node (lf 1335429) (lf 123151745466379) (lf 1335429) (lf 1335429)) (node (lf 319497) (lf 100064014712886) (lf 319497) (lf 319497)) (node (lf 936861435992506508) (lf 1130511270018580522) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244303) (lf 855785096081817648) (lf 3244303) (lf 3244303))) (node (node (lf 385035) (lf 1008906378532012056) (lf 385035) (lf 385035)) (node (lf 4362477613) (lf 13422641238) (lf 4362477613) (lf 4362477613)) (node (lf 189121973370904) (lf 765696601867108360) (lf 189121973370904) (lf 189121973370904)) (lf 3162439)) (node (node (lf 819742003734659206) (lf 981870489130188828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 136354475098208) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407143526599) (lf 7010456379322219577356) (lf 131407143526599) (lf 131407143526599)) (lf 13422878744)) (node (node (lf 10671579287) (lf 123158724870196) (lf 10671579287) (lf 10671579287)) (node (lf 15369576645) (lf 1130512368053829652) (lf 15369576645) (lf 15369576645)) (node (lf 1859795) (lf 7969732112650693017622) (lf 1859795) (lf 1859795)) (lf 9329000500))) (node (node (node (lf 4630585349) (lf 119853881704459) (lf 4630585349) (lf 4630585349)) (node (lf 11544125578) (lf 119852807929914) (lf 11544125578) (lf 11544125578)) (node (lf 14027448519) (lf 138004682702958) (lf 14027448519) (lf 14027448519)) (lf 3375389)) (node (node (lf 3288473613) (lf 105561572507672) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 16644636778) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 765703198936973320) (lf 120410684874907) (lf 120410684874907)) (lf 3260753)) (node (node (lf 50031738707987) (lf 819749697295401004) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 138000118751274) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 8781415867995595816972) (lf 61030076604459) (lf 61030076604459)) (lf 85765799510027)) (node (node (lf 106113677893777) (lf 119855223881780) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177416278150) (lf 1130522263792844822) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140754200232120) (lf 7305658335394219212826) (lf 140754200232120) (lf 140754200232120)) (lf 13422247947))) (node (node (node (lf 1237127) (lf 16644866187) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 15436070970) (lf 130304007577771) (lf 130304007577771)) (node (lf 8265082710607389065360) (lf 1130534362313244752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3375405)) (node (node (lf 1812127763) (lf 7114244120) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 136354072313942) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523571287) (lf 104465953177608) (lf 8523571287) (lf 8523571287)) (lf 3506539)) (node (node (lf 51129505521691) (lf 125357748748332) (lf 51129505521691) (lf 51129505521691)) (node (lf 9445602264933595545760) (lf 16845832200) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307430383788) (lf 7969669061156398088212) (lf 130307430383788) (lf 130307430383788)) (lf 94561490010123)) (node (node (lf 12013838499) (lf 126456051482678) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1130494776672829472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800687) (lf 828753601907441700) (lf 8523800687) (lf 8523800687)) (lf 16644137018))) (node (node (node (lf 42333143932933) (lf 16644030475) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719403) (lf 981890280339488832) (lf 3288719403) (lf 3288719403)) (node (lf 14564237461) (lf 101165002031112) (lf 14564237461) (lf 14564237461)) (lf 3440955)) (node (node (lf 10537312389) (lf 16643866648) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 1008926170412744794) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709555343520) (lf 828743704692031500) (lf 123709555343520) (lf 123709555343520)) (lf 3473789)) (node (node (lf 846763051944411276) (lf 136354878292012) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 1130507969470382092) (lf 14161600707) (lf 14161600707)) (node (lf 974965) (lf 7305658332095684329492) (lf 974965) (lf 974965)) (lf 94567329153068)) (node (node (lf 1026915284114751620) (lf 109963377459254) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1130512369127571492) (lf 44535388921869) (lf 44535388921869)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251)) (lf 13422477319))))) (node (node (node (node (node (lf 548871) (lf 16644636811) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 100064014549046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947140) (lf 1130500274633703462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017453136398098442) (lf 981879282806915096) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 136352327614528) (lf 4228243499) (lf 4228243499)) (node (lf 5973401671) (lf 738672804676943880) (lf 5973401671) (lf 5973401671)) (lf 3277119)) (node (node (lf 30238650343447) (lf 136349911253020) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 125358956331098) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635)) (lf 3408255)) (node (node (lf 4228128799) (lf 125356539822132) (lf 4228128799) (lf 4228128799)) (node (lf 1459208065340948484) (lf 1130534357749841932) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 974899) (lf 7969849205141493235732) (lf 974899) (lf 974899)) (lf 105562444922932))) (node (node (node (lf 1597575) (lf 15436177494) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 136352327270458) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1130534359763107882) (lf 5436465227) (lf 5436465227)) (node (lf 3195157) (lf 972881985465417790) (lf 3195157) (lf 3195157))) (node (node (lf 1302673) (lf 112155286781976) (lf 1302673) (lf 1302673)) (node (lf 12886352044) (lf 136354073215066) (lf 12886352044) (lf 12886352044)) (node (lf 136904298930377) (lf 792721498568917000) (lf 136904298930377) (lf 136904298930377)) (lf 3162443)) (node (node (lf 48930482233367) (lf 126454307209244) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 15301853290) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846534) (lf 6493992581253686394892) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 119856096296984)) (node (node (lf 35736342732825) (lf 13422805044) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 1130491477466808342) (lf 15369543813) (lf 15369543813)) (node (lf 8523800663) (lf 855785094336987158) (lf 8523800663) (lf 8523800663)) (lf 100064886734902))) (node (node (node (lf 10000375941) (lf 119856096591962) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1008926169741606970) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416656582) (lf 1071961172771455038) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178785)) (node (node (lf 3288604689) (lf 15302459416) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 1117012568046256204) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321755) (lf 909818389160312840) (lf 6510321755) (lf 6510321755)) (lf 3359067)) (node (node (lf 87421711769747) (lf 136350985044012) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 138002668888144) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288167125515646877738) (lf 7453376395475658784780) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85767678558219)) (node (node (lf 1008894837821505680) (lf 16644866100) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119311039013061) (lf 765696606900404250) (lf 119311039013061) (lf 119311039013061)) (node (lf 1007675) (lf 7969759136447480545306) (lf 1007675) (lf 1007675)) (lf 119855827861562))) (node (node (node (lf 1138699) (lf 16644882571) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 109964048384064) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 738667307118723080) (lf 6107619411) (lf 6107619411)) (lf 3375413)) (node (node (lf 12013707411) (lf 126458467663896) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 15436906582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 972881979022753800) (lf 1843297) (lf 1843297)) (lf 3457393)) (node (node (lf 10478164982626875817996) (lf 1117004869317263404) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 138003205521416) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324271) (lf 6493974571253223391252) (lf 69826438324271) (lf 69826438324271)) (lf 864785690750451723)) (node (node (lf 12013887651) (lf 7527136373262611120182) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1130511269347491872) (lf 120410282221763) (lf 120410282221763)) (node (lf 17249018081) (lf 6494019616045590200356) (lf 17249018081) (lf 17249018081)) (lf 109964048818240)))) (node (node (node (node (lf 286739) (lf 126457528541260) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 981884782781349942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1130512369261789222) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 112711552966797) (lf 15301247000) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 112163608674380) (lf 7449600047) (lf 7449600047)) (node (lf 5839151127) (lf 855766396733407240) (lf 5839151127) (lf 5839151127)) (lf 3408193)) (node (node (lf 84023517546408279848181766) (lf 109961632235548) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 136354072445018) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 6124994649384040972300) (lf 125909316706469) (lf 125909316706469)) (lf 85771235328024)) (node (node (lf 253979) (lf 7114014772) (lf 253979) (lf 253979)) (node (lf 13490495683) (lf 1130493676355878932) (lf 13490495683) (lf 13490495683)) (node (lf 2056439) (lf 6051252714582900473878) (lf 2056439) (lf 2056439)) (lf 5771788299))) (node (node (node (lf 1335443) (lf 16644137046) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 123158724870202) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 8781560010671462629438) (lf 3277079) (lf 3277079))) (node (node (lf 1302663) (lf 7114014744) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 123158724952160) (lf 3691421747) (lf 3691421747)) (node (lf 6241869851) (lf 765702099425329160) (lf 6241869851) (lf 6241869851)) (lf 3342667)) (node (node (lf 48929945329673) (lf 819749693805723692) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 16644882558) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365720617126) (lf 7305658327697637818380) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 7113736203)) (node (node (lf 87045020344130017658339344) (lf 15301525556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1468216364241534982) (lf 1130500273559961622) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16712130743) (lf 6051252716781923729434) (lf 16712130743) (lf 16712130743)) (lf 1008906381418037302))) (node (node (node (lf 13221666949) (lf 123154631311456) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 119855223881786) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858317001) (lf 1130534361507938372) (lf 114912858317001) (lf 114912858317001)) (lf 3293473)) (node (node (lf 14026940557) (lf 13422805016) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 136353132920908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 855777391849848840) (lf 6510321693) (lf 6510321693)) (lf 3244383)) (node (node (lf 8043492070650799079562) (lf 864785693569187884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171361) (lf 137998775795720) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742765) (lf 5903633724897170210836) (lf 7315742765) (lf 7315742765)) (lf 1008892087766876188)) (node (node (lf 1335331) (lf 16643866676) (lf 1335331) (lf 1335331)) (node (lf 118761216090310) (lf 1130507970409906202) (lf 118761216090310) (lf 118761216090310)) (node (lf 2105595) (lf 7969732118148251156512) (lf 2105595) (lf 2105595)) (lf 15301296139))) (node (node (node (lf 614411) (lf 16643866635) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 136352865189952) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 972854491231649800) (lf 1728707) (lf 1728707)) (lf 3506485)) (node (node (lf 14161207443) (lf 125359358738456) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 16644882518) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288929) (lf 5534689831825006821388) (lf 6510288929) (lf 6510288929)) (lf 3449251)) (node (node (lf 103914654638235) (lf 1026940573351362604) (lf 103914654638235) (lf 103914654638235)) (node (lf 5570650179) (lf 1130488178260787212) (lf 5570650179) (lf 5570650179)) (node (lf 16040902862) (lf 6125057704176870785044) (lf 16040902862) (lf 16040902862)) (lf 1008900880973791243)) (node (node (lf 3557072931) (lf 864791191127326774) (lf 3557072931) (lf 3557072931)) (node (lf 981897982156300426) (lf 1130522264463933472) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3187075) (lf 7010555471708161441828) (lf 3187075) (lf 3187075)) (lf 1008911876090232843)))) (node (node (node (node (lf 1106053) (lf 112158642372619) (lf 1106053) (lf 1106053)) (node (lf 319525) (lf 136354744156214) (lf 319525) (lf 319525)) (node (lf 130306155323533) (lf 1130500274902138922) (lf 130306155323533) (lf 130306155323533)) (node (lf 3326221) (lf 7674638261661448142890) (lf 3326221) (lf 3326221))) (node (node (lf 7527046286980976582794) (lf 864791188308672536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 123158724870230) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 972859988789870600) (lf 1777753) (lf 1777753)) (lf 3178821)) (node (node (lf 86871553228934) (lf 136349911531548) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956091) (lf 125359358984288) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909249589412) (lf 6051225687487578062860) (lf 125909249589412) (lf 125909249589412)) (lf 100064886702104)) (node (node (lf 10805829787) (lf 136352327270452) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 138001058529300) (lf 15369543875) (lf 15369543875)) (node (lf 2056419) (lf 6125057705276382412822) (lf 2056419) (lf 2056419)) (lf 15301959732))) (node (node (node (lf 872488965) (lf 1008926172627337306) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 13422805050) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 138001998348358) (lf 7449731143) (lf 7449731143)) (lf 3244315)) (node (node (lf 1187857) (lf 1008911876090232856) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 15302459518) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 891802890870751240) (lf 6107521051) (lf 6107521051)) (lf 3178833)) (node (node (lf 32437539397651) (lf 94566456131628) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935550622) (lf 137999045009434) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930564976683) (lf 7305676342096147333132) (lf 59930564976683) (lf 59930564976683)) (lf 85771235524636)) (node (node (lf 106113677910173) (lf 1008926169741606964) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007486189767) (lf 1130512368188047382) (lf 127007486189767) (lf 127007486189767)) (node (lf 140754200477880) (lf 6493992588950267789338) (lf 140754200477880) (lf 140754200477880)) (lf 136351656796214))) (node (node (node (lf 188423) (lf 123154631475296) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 16644866106) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724066449) (lf 1130517869235929162) (lf 114912724066449) (lf 114912724066449)) (lf 3195179)) (node (node (lf 1204243) (lf 119852807929880) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 125358956036182) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620443) (lf 891809487940616200) (lf 8523620443) (lf 8523620443)) (lf 3514795)) (node (node (lf 1286173) (lf 109962706206764) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 137999849668616) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676941) (lf 6493929535256949604372) (lf 15906676941) (lf 15906676941)) (lf 136349911965724)) (node (node (lf 6644129827) (lf 918834384642457654) (lf 6644129827) (lf 6644129827)) (node (lf 58829040083011) (lf 1130522264061280282) (lf 58829040083011) (lf 58829040083011)) (node (lf 2105533) (lf 972878685319921696) (lf 2105533) (lf 2105533)) (lf 7114014731))) (node (node (node (lf 1663115) (lf 9329164394) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 8265123235300205346880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352197) (lf 738671705165299720) (lf 14564352197) (lf 14564352197)) (lf 3424567)) (node (node (lf 29139004497941) (lf 15301853208) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 16644030550) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345441441) (lf 6124985642184786214924) (lf 141302345441441) (lf 141302345441441)) (lf 3391869)) (node (node (lf 103914654638221) (lf 125355869159468) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 1130496974353940492) (lf 14161584323) (lf 14161584323)) (node (lf 7449747505) (lf 6272640663966070390804) (lf 7449747505) (lf 7449747505)) (lf 94567328989228)) (node (node (lf 94569074278532) (lf 1008916279908368438) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1130500274499485732) (lf 44535388921925) (lf 44535388921925)) (node (lf 3252619) (lf 936849888569327652) (lf 3252619) (lf 3252619)) (lf 105560230330379)))) (node (node (node (node (lf 1597573) (lf 123154631229526) (lf 1597573) (lf 1597573)) (node (lf 3288637449) (lf 109964048203834) (lf 3288637449) (lf 3288637449)) (node (lf 1062963875027697804) (lf 1130512369530224682) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3260687) (lf 882806693846089776) (lf 3260687) (lf 3260687))) (node (node (lf 385055) (lf 100062672109592) (lf 385055) (lf 385055)) (node (lf 4362477585) (lf 16644636758) (lf 4362477585) (lf 4362477585)) (node (lf 189122443157528) (lf 855768595756695560) (lf 189122443157528) (lf 189122443157528)) (lf 3211591)) (node (node (lf 18143619768341) (lf 1117015863359963164) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576148527) (lf 136354475262048) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 7453178237092054122508) (lf 127008828350631) (lf 127008828350631)) (lf 13421969419)) (node (node (lf 12819095707) (lf 15302459444) (lf 12819095707) (lf 12819095707)) (node (lf 13490495621) (lf 1130514567077117972) (lf 13490495621) (lf 13490495621)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763)) (lf 16643424267))) (node (node (node (lf 1409392645) (lf 119856096428122) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 123151745466426) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 1130512370872401982) (lf 16040730831) (lf 16040730831)) (lf 3440925)) (node (node (lf 5435957261) (lf 112163608428568) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 13422805098) (lf 1499191) (lf 1499191)) (node (lf 137453652033738) (lf 792724797103849480) (lf 137453652033738) (lf 137453652033738)) (lf 3342673)) (node (node (lf 85231410240267290920763402) (lf 864785690750566444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 138000521404464) (lf 175926223028272) (lf 175926223028272)) (node (lf 58830516477995) (lf 828759097855049740) (lf 58830516477995) (lf 58830516477995)) (lf 85771235573788)) (node (node (lf 123705863938193) (lf 125359358738484) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 1130534358420930582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056315) (lf 7453232287984164061210) (lf 2056315) (lf 2056315)) (lf 112155286781963))) (node (node (node (lf 1368199) (lf 15301853195) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 16643866682) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 1130534362850115672) (lf 941365585509941392) (lf 941365585509941392)) (lf 3391789)) (node (node (lf 3422773267) (lf 16643702808) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 119855223881814) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523538511) (lf 114361557975048) (lf 8523538511) (lf 8523538511)) (lf 3539307)) (node (node (lf 15944730714125) (lf 126457260376108) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 138001460477960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 6051225691885624573972) (lf 1957999) (lf 1957999)) (lf 94567328546860)) (node (node (lf 15235063971) (lf 100062672142390) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1130496975696117792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826975227967) (lf 7305658340891777351716) (lf 69826975227967) (lf 69826975227967)) (lf 9060728890))) (node (node (node (lf 42334217805837) (lf 16644137086) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1026943873228472384) (lf 3288719399) (lf 3288719399)) (node (lf 14497235140) (lf 855765297221763080) (lf 14497235140) (lf 14497235140)) (lf 3473723)) (node (node (lf 85771907383428) (lf 8456585240) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909034) (lf 1117015867520712794) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752589619360) (lf 7010429357724455305228) (lf 140752589619360) (lf 140752589619360)) (lf 3506557)) (node (node (lf 846764701413179532) (lf 136350985437228) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 1130511268005314572) (lf 14161633475) (lf 14161633475)) (node (lf 958563) (lf 7453232284685629177876) (lf 958563) (lf 958563)) (lf 100064886702132)) (node (node (lf 125355869642884) (lf 136352865108022) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1130514568150859812) (lf 42336231399437) (lf 42336231399437)) (node (lf 3482023) (lf 7969786164642314584102) (lf 3482023) (lf 3482023)) (lf 13422878806))))))
set_option maxRecDepth 524288 in
private def p29878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a340c081a1033e066c1b18333057e3bd277ecef701413bce77980a09df71bb43164ef580e23b8477a8c289df3124c5d84ef78c5a1bb430e4ef59dd23bb65d88b5d00ae0a0c0618be3179a3bb409280dd1de7187c72d810a9d1b3a342f781d900e2017c1c880b5041a30a42cb858f0a4e10f4112857716c93bc62bb8bd49dd301ac0368bc88bdf17bc7744ee580e205d474f496f8de218a22f7c5ef0ba617440388ee104e6017c1c880a7030206840cf819b12de01b41448ef104160b4c7724ef197ee2ea45e18bdb018e10e47788ebd024a2d52778c07102ae05640488047171d3af602b8ebc9d473a8c3014eef89260442776cbb100ae10e40504ee380be3b0e169820a92df017c10582d3183117be2e985d100e23b8413983910b92007401780331d663ba405380b30302066c04a809107e60fd40ab85ef034225ba2f7c02f1d66073c2e985d11dc209cc03682891dc6015c2f78971179630bc06e8439096e14f41f08ec302813bae371863892e3087c1228b630be70a2403685c9086614f44b882350cae17cc30d80a1018e12dc5e045ef97ee2f0c5ed8bff01ba031c2f74ee986720b4c773cbf91dcb30a410f8b5c9dc7174c2e88ee104e63b7c19c82d305be2ec276fc02f1d6600cc2e480b303420fcc5d78ba9174a2ee4122853d096e25c24b7c96f17593a362e985cf014e032c746496f97be305c5e48c21018e0a0c03580dd0bdf10e425b80068723174c2e883910bde01c44b78ed51dbe09cc770c1e104813b7e76a8edb18793b7619d81ae9db70d1c16983329dab25bc601821718293b1e19d82bf066525be2f7839104ca30cc4b78c1504322da24b7c05f03b225bc1054ea98316042a753c16d1d7117be2f780ab1d5117be5c383911da63b145f880bb00d2174c76a8c271d8e3aa405781a1033e2efc5ec817b02b617bc0928b688bdf037402b8e9d1d4e3aec0508285182a082c15f810b0c5218ac2f785f30c8e18d40d88141027e135c117892a9d530e447548ed29d8f0e447698ec71d533aa419a4ec7970e0e447698ec517e200bc7598bd902b63b5461385d30ba209e40ec8c15050a016401980bb1d4e01a42e480b303420fcc5df8c5b1d3a037425b8ec69db31bcc31a4ed5970e0e447698ec517e202ec75380690486172412c8241180600bc01980411d662f640ad80810c1a17bc3198ed5066a02cc0d083f3177e316c06e8ed7896e050276ac3911d523b4e2e985d104ee09ec767c0751d9d3b4613d8ecf83b60902766c3f50b9239ac207840d18aa313c62e83671d913b2e378869c9d9310a402d818f0142186430e85ef0bee1adc350844d09a60eb2763c14101421ab631a85f98de6186a003c1410c6a18e42f985f90c361ab4050800707b93b160cd834b06690e461c88c3c9d8718e437186ac9d77037402b8eba9d830cd405a833b084a06bc75fc0a11d46191a75cc5c900e60542750cea102b601c45c34e998b36163c02e805f05d23a621c8ce95072230cc1a383351d6f029c1524e9583360d2419a43919d4a309c1c882451806091c5c3804900e22fc45b48eb902ae024475b8e949d7301540638ea704fa01b475c81a1033e2efc5ec8e9d024a3af606e80a11d77186430d861d0bde17cc2fb86470c6a18b40d8814109a6043275cc3391d6f0b4c75ac21918293ace0cf8e889d63038c08a4eaf8c5e1b8c32a4ead8c521bc43014eab8de6189a754c34718793a9603a823c92d310341f741ff8b923a920fcc1f9003a07fa1c8c39112d13a9e0c085c9030606145ec8bbf1d2f01cc752439187223a6474b4ea581d60552751c6f10c313a860ab815902b62e8c5c38e9f808e024274ec5c9086a10c474dcc551cd6316a74cc0af06713a5e1c8833316d230f41a38c330432087c60a8e9118053a5605383389d27017c748c1d904150e465b483910b9e163c2db82d3043a3052373c05f03b208322ffc5ff0dcd3a361b183348723165c2e8851312c61de42e4897312fe0e6c1c88e8c877701841b983ba9d1f007c01981f68e0713744b546018bca1c0c30086f58dea1732746c96707e20f6462d4e8b873a11fa744c5c91cf301cc0aa496f85a630f24b4c5c912de25ec26e896883cb39e433c41e383c607942d14e87894a16d2742c13b02c919a637c86689d0711b4740c39908fd39fe23684809cfb16bc2f482ef0b7139ee0ee80348ce71804346466b8e0a19ca2fec66b068217f43484e798e0a199a73bc2bb03bf17340ef866a9ceb042416646c78d8e1c1431e4e738e0a1b1a738c1c10a0518fe31f8e6f8dde19aa736c5570742106a232c4a30bce16d222dc45b0152119211dc07503b608ea725c37b1c9539ae03b844106f60fca734c0e301fd399e2f385bc9ccb03fc01781fa9cc70c1c2ed4e61815202cc0e34e5f80c20ee272ec6a31cb71b8c3174e59815a02c401a41df8dde1bea0eec1dd03be168a72bc06108820ee2365c5ad0b75073637886ca8393073405381c89cab129c2de4e5381a239461a982ac9c9f113434e8e4d8de21ada725c07708820faa27cc4f90bb5392625b8b629c8f17ac2ed4e4580ee0dd4205843b07d5390e2e6833f0dee1be43474e418616176a71fc3090bb538f638286f49c77156c2ed4e398b42164c0ce819f05cd38de2e284c907b212ea71ac45308b202d2719c7050e0538c623784710069101e2a884cd080d) (ReplayFast.packedGroup 6 0x284408481991749284633c89891f161ecc08d8a0302122e9244fca11113d2bd60508ea300c928463da85c91416287449e8679129e289457a8a1117152bd633c89891f162bd43d9894f144a04845f78ba50332046a5f7c7b50b92282c5088a1c95eb19e450e87b50b92282c4a78a2516a228460cb81510382135c508489f927a2f045c681ff174e2d4c090889e927b19e44c487b30b923e3c03981ff1ebe03940a98e8902ae05ac0c08f8b17de24f40928af5143a282c2f184d71d7e2fc257ac32102122bd249ec5d30ba22d2c7c282c516ae3a447708b5516b209e4124893c9f0b172450e8a0b0bc6135c5b48ebf9f0a28425f7cb6d174e2d3c03480bb00aa2fbc501ca0306422bd25f7c94f0b922fbc50e84dd14152fbe2e4831f06422c4426984db1d7e06ca5decbbd174e04c45a74bbd8252049c5a94873977a2fbc0928b668f6721cc19087b29f1f262433c894f144a3e245d28f8b16a204945e68bc106a63e361128bca9f17227c19088fe9f13017407181189f0b173c7ab85009f0302cc2f18f7f8ada2efa33cc67913131724525898914c13df62e980a7032e3df41524f27868e0cca4c4c4dd148119e67bf89890b7e0acc33c81ed1f020ccc5a08f2713293e067c08f8518693e1e0cd8ec51d663a9c017801b1da607da7c2c339033e2f327c0cf8106723e041a4819f03422f045d288dd024a2d427c0c6791ef22f3c7c08c2b06a63e145f24f8380e617240aa8f8302a13e1646e812516bd3e0e2e9802f003603947be81f69f0301cc2e985c90b9e1744148835f032e0554753802f003607dc12082769efb09940bf4ae99e5e301a33cc6790b2e174428a85c9160613745744679856627442d285bf060219e438286670b2e17444e882b903da145459349898b7e26241598f7c91bb172447f88e909ba23727bfc5c91416287426e8a02931316fc4c482b11efb0c0433c87050d1a3dee150833e9ef32f3c0ff8bb29eef3b147694f75974a3d3c5c44f7397623dc60ff8bcc9edf169415882ba9edb0fcc62049ef8482306a4a7c33b13de3db45304945928a260418b894e944b27bc512493d927a2512544c347179924f64c08321127927be4f7831106422a224f7ca1d062e27ba339c6730cf13db618d89de9ed70ac415c4f6980e608f27b3c19f06713d9611383531d4e3c545bc824917ed3d8e0cb8ea683ff06740ff4f5f80e617247af4f6180e6172401b803916fa2e647afc0e502e2054a7aec2b306420c02772c0cb1dc93d6e0928121171a3a9c5b54f57887e15b277fcbc90a7a2f4a4a5c291129617bc7ab8efe92973d5c4a58eff981208645ae4e499c922d42746c44b07b2315a4a5c94b06723d5c16f856b0a4a2ec477f8e8d12d93bfe2c785cf0b6e1724381897292973d5c75282910ba6173c0598181033e06840cd85711dd20d8c77f852506660afc4a58c37086a0a5414f8bb1179a124c06e8f28929717244a9894d09ba252a7acc43f01693bbe13e827f1809241602b8c1f120a064c7774f5784363d5c169822516ad3d5e7978f4906713cae21a84311e553d560d082d506713d4e10f8bf29ea315b47974f4f81ca3aca74fc0a701563a7a7a6cf4d1e9e2dac0ac8b6e9e9f05840ad8b8a9e9b2e345e0815f16e13d162d28f449e9702a42b64f49816615b27a3c4250ad93d161588f269e373c6c5d28183174d3cd632a82069e2b3cd478a8b769e8717246108e6b183d3d062e483ef1e3e0fd401b80829e7f074c1034f3d975a2e4c5ac8f3b8242042a79cc0c3017a2d2a79bc21304322d5279ac24d048e2fd2799c64b0c0f1bb43034f3180ba046a773c06700d601b45e28c05033e3b9a797c57507213cb609281ae9e5730447358c0e9e53015c0508ef702213c8606b80dd1e413c9e15c81e506013c9638286789e47034c27a81ca9e433acc5e24f1f8b9201dc73583ef170210346294f1d818e030c5a94f1b830a062c5e04f1989122b6a78bc15702813c561228b729c7b166c2c7819b1d2a0ba419c46eb8de6183a2c6c58d0b9a38f43754f1380920242788c6f30cad3c3e0c1815b0142020c786c6190de2183252cca5d0ac229624b4c43b12d13c2e219843718a117ee35280a10bf6188a2fbc5f71e1318740504f0781420ebc30e8f058dda1a82781c05900b6303a4b4c0710b9225a2780c17503893bfe2e985cf0b36163c174836306653bd61b58eed89260eca773ce891dbf00bc1204ec39d4e2f82614c5c9086610dc3bbcc2f1cd630b22f9c53d06d612dc1f141ff80e607fa2f7c5ef1da63a941c885f30eee30624b8c62d0215241606b80dd1d662f223bbc3910bde17cc2e985cf00da24143bb836306660cd415f82df0302067c7764777920a0e442f785f31da6066c19c82bf05be2dec5d8805f12e2062c06e8057017a091c144806d0eee30a405a8425014218742fb862d022215dc61d843d1d1b124c61b4c2981a615dc61d477780ee1ddc29e8c3892e32f34744801b005e07dc7734905872217bc61485f39da63a9402f85d30b920b4c74a8339041602ac0598181033e00cc0e781d902f60fcc74685f317c22f2c5bc8bf7182e30bc0ad84b7049224122f9c0571d8625c42f98245048e2dca4b8c05712e22ffa761c5d302f617245bb8bf517922f7c610824d02b612dc4824e8d834202ac7528edf175917be02f85ef03b23b0c1c885d30b9e)) (q (ReplayFast.packedGroup 6 0xfcc00a8b8917720f5c0b080829dbb07fc7d4819f17660a2c0cb8ba70182060402a8fab0142186437886471ebe2e24095821517523b7449e4fab80da01a45d68f8f16d93ea62e48431086a2ee47358bb69f4f055c0a94fa5886202827becc2b058a2eba76ec157032e07fc0c08ba9174e3b747be4f358302029c2e985d104f22f6c76e82a49d9f0a140e98f34972f3bec31b45f9802a02842fc85f08233166c2c7812b024a2e5c5d880e300ba045c08c81a105c92fde5fb8ecf182d3e8e0e98685064e0cac17d85e30ada2f62342c6850dda194c1034f9f9f3e2f62771c1db1dc53e8602e81189f3f0bec6134f9d87e630ba7cbc05d01c63e5a7cdc1db04ed3e6602e8f978332045a7cac68b0d493e4e0668f8f180a0a1c6058f91868e0ab27c7c07104b608f2734c1751cd13e3678680a09f17012412f8f8583b607da7c1c61b01411ab617d80a10d5a04fa726c0a1089a393430c4f81818202e45ee8f6316e93dd606d80d9178a07fc5d54f65982e0bec6154f5b80ea3b82789c15702b624f45bd4ee380ea096411f4ad182422b425dec1d91dc521ce5de887297df015405c8bee9d7f04845cb4bef810201945c7c6070c212e2e06e810a91730bec119489f89a62c5a448c19f06691ece2b68c328c4b01b411941ef828e0b543d981ef03fe01cc2e9859b0b1e17440cb8ea71eee1894173415180e6174c2e482a5014e03340a888899d1203940bf47b38f66088c5fc82d503fe088c3d98ba903de01cc2e4819702a205ac5c7812105aa065c7b48bf5112222247b288b88f670b540a3864f03ee07fc2cd858f005e076475982ec8d130a5c1a1464f80e6174c2e4801b009a01240a98155032e05fa312c2ed1dc2394c13b4615862e0cfa26ac39d0a2507be02a82d503fe01cc0a382bf0b92166c2c7889f067607bc0598181033e0bb4770862500c61ecc58888750c2a04ac0928b891ef22eb4072828702a60cac0ab86890da6188432780a109aa06ca30ac05503fe01cc2e48ba717ca2f7c0908287171a0cac072868902a61b4c0ab86210c2a02842158431086a3d045f547b3833e02cc3d98be5131f178c46ec56d17e11ece0cf81250f663de2312c147113e237417788fc83df051c44f833b00aa0b5403982bf0b920544744815701ae039459381ef0e5e2e340c98625021522be383867b8df219ea312c0390c521bc431280f88e5f01540608185035e042c77d864a83df227c46e82d5164e224439788af11fe07fc2e985bf0b9e2e9c06081ef175e0d7c10f830f1e8907be16a81ff174e01cc2e4815102ae051c19d859b0b1e0d1c7c182ed1ef22ea40c3832303de07c477081af175a263c3264b278ba601cc2e481511d1203940bf807903fe2c9a46ec89f05aa07fc0a385d30b36163c2e7836305ce067c7c188dc964f3d6c5c48ad182562e9a46ec22317f1227e16a814711ba07fc03985d30b92166c2cb858f0ba22ef4439822515a204ac0928b891eea2ebc7af80e505da05540538ee1054a09e40ec804d113e07ea568c1ff00e617245f08ba702422e3407281551417029c156489f88fa144a16acb511f1a2d4444f8a89113e051c2cd858f05aa2e9417382ef06a62f0409288fc85ab227c16a8b8b01c6051c2e9859b0b1e282c1728bc506a608545e1804d01fe05ec4c4c0cd1255227e44f89891417051c16b8bcc913f282c44f8ba5024a2f04512c0d10559287635f8a118d16185a505c055028e0afc2e48ec517820cd450580c1030206845d2812500ca180c37886290d4e043c0858493001200445e88e6b17a610c41f184dd11fd227e44f8bce8773018421e83730771196e32d86d30c29282e01b803b16de280e5e18995819a0994152498f8dc6196411a493d80e203341328f128cf33b145e542d5979a2d4449e8679028e263c4e8899511220c5c0908bcf05aa2e9249ecbcd16a224f433c8147117204845d282d7131308745e248b98b7e23fc45788b9062e3d1249ec679028e2f345a8821f042a2f2c5e28edb05ae2f3c5d28121113f23fc4578317117119e65a88147179a0bbc47e812102562e945e082d706a60f565e282191795051e33c83d5028e24f45c589891f1604ac5a841478cf2262449e83d5028e17245058a1d09ba280a3d9c1ff1f011b862f18bbe828f07fc03987b30b920c7c1908875113e2b44059814717563b84748820b175a2ea401981cf13a207c41f982351772195c218856d0de61b845df414783fe227c56880a7064201cc2e785d3129e289418781a506be17240a3815302fe28442e785d3129e289418781a506be24ae13282a8828f029c0ff8b8900e6006c0a38a11125605845b6826501212b460ff889f0b9e174c4a78a25061e06941af87b31d1200bc1058bab1f06284610b8ba893030e8428c489f858a0c8444f8b91023e23fa44fc7b31d220c8459385970ba214521eac93d0cf226243d985d30b92227c18f8321162221dc43a8a11178207fc5d382c517ba3b84748820b17be2f6c0178033039e27440f8815302aa260411a817f0166023c32b83f30ada2b443798beb17e20f54370c6e10ad1284649e867913121ecc5088b8b03fe065c7448b89005e0b141058b909423262433c87b3129e289450881ff032e3a240178f8b17de0d4c5ae81211ee52fbe5f78b4f1d4708945d74bef82420b141058b569423262433c8f8b1406) (ReplayFast.packedGroup 6 0x49402a8b8b0c5e1b8c32a8a0b042a0caa46ec15b010118de6138ee318050cae5fb81d3050a081a087c33b034a0c642e9817b06560f5c03585d3034a0c640bd8055024a06041eb8b8b0c5a1bb431b80dd02ae3b5c08743d78632086410a88dc821f049418c818100aa17241eb86e30c5e2e2c0878bd31cd6124c5e843d7824a030430483d70c9d23765018bca87af187c2e981a5063205ec0608181016602ac02a85c9007a0f5c73583ef12d2103c0478c4b189a08f42148c1d050a02821ebc03b17fe08641eb464f80aa01921ebc995185d0cae2e981a5063205ec0ab81250182060405980ab00aa17245e2806b01ba2e2c314862d0de21bb43018637028212dc60883ef081e3ef46064319830202cc05585c90b36163c0ff819f032e0f5c19583190c9e0bb47c08c0b17ba3f047dd8c051ed20904121802f0066054c1f98157182201bc46e833d1f4e301c4c78f8f0dc62dd4309808091bb04947e08f81035e1cbc3268f750dc62e443098f5f01022dd2327c32b032e02cc7ad881d1f6e193a40ec5cf00da01a40378bdf16ee30847a189690926140461184f11039193e7ad83190656065c0cf818100aa193c60d8bdf0182049456880a10c3a2374376800312e12b467ad80b3051e15b461348dd8656065c7ad8bdf024a03040cf8c1b0632060405380ab00aa172430c861d0de21bb430686470c5a042c76e80d706760cf40a98c1702ae0a947e582430101193e1958197033e07fc0c080ab00aa172446e8efd15a204945f28fc7171a0a1c01b80e50142054c30c81570de2183404082430492193c5ed4efd91ba0c64195819f0302015479a80031ec2042c1438efc9e6b237418c832b033e060405980af015601542e48f3502a600bc01880d707e6042c31786e30c3e1a8c0508287051208346208c490a4a3bd461f48dd8172237279ac1971e6a3ed40cf8f351f9e055c18c832b026607bc0cb818100aa028430c861d0c3e3f2c37886ed0dc62fbc323862d0d0e091c116810f17c230ac0d884d906593f3e143827d18553cd60ab819f030202cc02a8f3511ba3f2c0508287051215b46244fcd89e2124c51f4fcb86320cac0cb818100aa172430c861d0c3e1bc437686e30c8e18b4085810f01b23f1c4c781b11f9313644764fc796e23d7c5c648dd826607bc0cb80b3018203145f68b7112d223745f54f3582ae3d6c09981ef032e060402a807901722fbc12182290492028430c86f10c8e3cd4327c1d90c9e07da495c5250ae10c6619583d7032e067c0c080b3015601542e4892b1f02302c5ee81251e563f047dd8c051ed20904121802f0066076c0a983f317e6055c608806f06321bcc307808116ea3e3c7e2c21f180d0c6630d864901420c640d74fbb87ae3cac0cf8c0b1f0204cc0f781810166015403682870142187437686a11f76304429e8fc38ada30527e0c03700722dd47af8b909f7f01547dec03d00c93eee1eb8f2b065602cc05580550b9239ac1f98eed181d3cae2e48f2a925702cc4958fb7887215b474e4ea3851e309a495c2231255237629e88dc925724ac35086ed0c3a0afc0cb819f030201547518fb717f62f6c036828701820282495c2bf065602bc49582231d223ee605980ab00aa17245ff8e6b07e63bb45fe4fb79eb63a8c5fa4fab816602ac2e48c411cd60fcc61f8eed86ca3bb2495cf5b057e04cc0f7892b0a7a3a8c1118bf49d4702bc748492b857e0cac0578055041608440ec8ef51256088c601492b8a4a088c5fe432b86560afc495432b83fe3a8c0ff8fa9033e2ecc1eb8bab1eb62eb41438197174e03040c0805500da028430f86e30d0e02cc7bf8181014e178c1958ecf86760ab2495c1ff07ae2eac0578e9104462ea21ebc197033e07fc0c0805507ae24ac5d38bb301820a2c7d48ecf1f56028430e86ed0ca608545d48ee31e7e2eb2767c1ff125608645d7492b832e24ac7678fb581823c745f04ecf92560f5c0ff819f0b36163c10082ed032e015410c821518562f845fb8ecf0dc618bc326898f1f4e3b727d8c4391d393e9e2e48a0f062e276a4c7c64d0c5e060405580550b920494085810f01ae134c0a98157036124ae05382ad032e085449583d7030202cc055805506763e9c145898f1f622fd412081cf0ada1a146018fb38bc60caa7d8cee3030202cc05382a90ada09946138b770872178c03480a106563ebe30f86e30d0d3eb65ef8ee317b524ae05380c101722f6c4958b70931f0a2c1eb8197030202cc02a8ecf0dc618bc32686870656263c76ec181015601542e481251db93e9e1eb8197033e060405580550b922f945fd80c1024a3b8c60d8ecf0dc618bc3268edd821606bc06b8fa687af04cc0f78197033e060405980ab00aa17241eb82c517ca086410a8205018230ac5fd8ee3183601b42b68c49087214f40508c410c3a39ac1f986ed187e0d943508eec87af067c0ff83d704323df21ebc1ff1f52067c5d9828b032e2e9c060813303de060405980ab00aa17247d580a10c321bc43068edd16da00dc1eb8ad1171203940a98157010602041fa824307de3da45dc8bad0a7a3dfa1ebc1ff1dba2db401b8fa9033e2ecc1458197174e03040c080551f56028430d86f30be2186437886470c1a04cc0f780a70156172410183d702a6055c0d780810676090c15243d783fe065c5d380b30156172401880d701ca))) (q (q (ReplayFast.packedGroup 6 0x17242e784390d0a0d7c0ae898f00d6028430e86ed0d420b1c4f88bdd1816304460385e313b127c610c89ef842a2fda4ecc33d096e29f24c7c31907a90576342831902ba0f52342c4390caa0c640c080b3015601542e4868503de2f144c78ee91dfe028473583f30c3a2f441b286ed0d420eba4c7c31912133b8c10a8bc28d0b043c0cc815d0d0a2f7410a8fac8d0b10e432a818100aa01ac050861d0dda1a840ae82c70c3e1b8c36886190de21834087819903420c640558685121227bc2f189d9096e308411e8f8f0486263c5c149ef80d602ac60d823d1f1e090c4c78b7c93b3043c0cc81810166029c27184e709de13c44f78c1f184a276461149ef8632174c2e48f8f1dc605ec48e815b13d708545b949098ba617246058c11180a178c25b8f8f02f62dd40ad891c8d0b10e432a818100aa01ac050861d0dda1a840ae82c7021e06842e485970b1e0eac298890918161a1460849098872060402a806b01421864378860d0156242411e8f8f1dc6090c10a898f16e524262e48c1b18421a162f184b716190b1e05980ab00aa17241e983f300660d9412083af1e85057621c86550302015403580a10c3e1b8c343861d0dda1a8430d86f30d52195c31a86190de218340878199034202cc05585c90b2e163c0ae8e6b07e614c41b282c7089225a4342869d1702056c7a0469d80aa0eba342c0550d090b1e05580b30b92043c0d081990872060402a806b0142186c37986350cae1aa430f86e30d0e05741f983651cd6187437686a1058e1a161d78be8858f043c0cc80ab0b9202cc0d084390302015403580a10c361bcc31a86570d52187c371868702ba0fbc1fa86190de21adc16385e305f62972163cc4309e211320aec06b087206042e485bf07ae0b1c60589ef1682310425b853d149608d458883e107c60bf42ee815c858f17242df85e305f6293c1968a61096e12d4257853b0a6a30445a282c1858e0b042c643d78b920f5c5f24655821e06640d083190b92030406180b9018a2f045f28bf117c22dc45f68f8f12d22f7c1ebcbeb04070bec29e84b71495043e08780ab1756080c5d6824103b608545d44203821e02cc7bf810f17560a147d4820306322e940358b35030201542e485bf07ae2ee425b853d1622292c2ee85e305fa2ecc71e8ba70182028430d86f30c6a195c354823507c20f8c0aec55500220dbc1b8858d02ba05021ebc0b3015601542e48e6b07de0fcc5db83f506ca0dd45da803d075e1a7437886970709080e05581cf03a609045d6410f8b36163c080810f04060f5c32a830f05da1a1246ecfaf01411a16162828b063206040598055043208543428bcb17863b8c7d18bc88d0b085410c82c50516060402a88dd17c23eb40e982fb0d0a0c9a46ec21504320b1446e82fb17ee27a41a9820513e204ec26b8909037227aa4f4cc191dc62fe246ec5c911ba276a32ac203021e19545f28219186a30ac1a989e8942b14f460d46558202043c1018e3d014e08645f18f9117c10f5e1eb833b0406043c08080a7043227a471e865493d3029c1568c2a87af080c080859b0b1e0c3c17683d6929f074c17d890d848608ca32ac2ad17c10f5e4a782c51f4e0c3c19d81010632068c48683d7062e19521ebc3190b92174450384890926134c5eb8bd1142a39ac27a8bd307b228041eb841e93c713d44ecc3c508c5243618781010632068c7d388dd062e04ec48681b9142a134c50348dd93c6195626e89d88407043c0808319016602ac2e4859b0b1e2f145ee8e3d05da302c101832b096e304473583f3181e00cc2498241180a0bec4ec831b14890cae2e48fa706220c6c52742038166080c7e142058b9227a453e83211441080e0878bdd020238f4605859b0b1e0bb418c8bc50bc6080c60282fb13c622cc0848a448407043c5ee81011c7a302c2f18319178a02cc05585c9048200cc0ed83f317e6304425b8a7d18120d4c7e2410f821e2374101820506560afc7938c088657081408788dd04063cac7908ee706322f1409280c1030202cc02a8b8b0e5e18bc0ad86e316ea187c7c780a1180a0a247e1420591ba043c10180b31ea2301a101c0c10632060405980ab00aa1724195865515a2192c32686ed0dc617d4316861f171a08641028203179601ac06e80a1002a10c41b28f9c971b04940608181016601540008003006e043410c82050142124c21584311e3e30ba568c655065604940608181036a2b4431786e30c3e030418c818100aa08641028bcb00d613c40508c3118523d5c6194ad18302030409281b50caa0c6402a85c904322f2c06e810d09a63f224b8c04d01fd195619582bf1e4e195410a8bf88cab0c645e6806b024a03040c080b3015601547718f13183206bc75d82850c9a0284371842b086210d43098f4118710cae18c821906562f2c5e6834712e10cae0c08219024a015406e8b8b0e5e18bc0ab815b0dc625c432a821506560d1c5bd893d17f1280e17d8326821f0cec08782bf066623724f7c0ab039e074c4f748dd834a040418c81a28c531054049410f8676049406083190302029c02a810f12e22f140358b8b0c5218bc37886e30c1a187c79580a114062fcc01d821f180e30241528f93048623745ba4a0386322f14035833b0182029c14a8c07127a0a945ba8243131f00dc46e49718632029c10c8971055a2f2a4b8c1810432) (ReplayFast.packedGroup 6 0x187430f86f30dda1b8c31a86570d421b4461484eb03320e1c19386e1027e3dfc00780db01ba08cc5c482431eea3b945d4824916d91b860cc810f1eb60c6405980ab00aa17247cf82fb1d462eb4610849307e60d941d643879dd217241c38a4f028a037437043879f3e0bec5d685e309261392193c1570632043c7ad8ee9086a060402a8f491d3a028461484eb03320c9c30f86e30d0e187437686a10c361bcc32b81d5015e04ec7bf8387121a2dfc5f38c4d048608cc11b81d11751313605980a7015617242e88091012e007c02583f308352f9e5c382c916d92dfe7ad8e9d127a3a445c382bf0bc60cb2486c15f17460b245c44387815e060408783191eb63ba40ea84351e923a7402a80a1185213ac0cc8f7f1e560c9c30e86ed0d42186c3798657061e02cc05585c90ba23dd47c08be7121a313411b82431d3e2dfc1c3841e846f0c640878f5b1dd208cc11b81d1180614f47dc4f81815e043c0ea8f49061e0c647ad8ee9086a060402a8e9d014230a427581991eea029c2e985d100f209e47c081bb05493e0618c810f1eb63ba421a818100aa3d2474e80a1185213ac30f86e30d0e187437686a103920cec19484dd07613dfe61382c917593dd62cd858f1d223d3672982e6985310d47a480b3015617247858bf598520fca275c3270632043c7ad8ee9086a060402a8f491d3a028430f86e30da213ac6138c2317be2fd42f184f109c513ae2758319021e3d6c7748435030201547a48e9d0142186c37986570c6a075405382fb027e003c119824305512fd61938319021e3d6c7748435030201547a48e9d0142186437886b7016602ac2e48c2317be12dc2788c21089a2e6e1fa83ee89d70c640878f5b1dd210d40c080551e923a74050861b0de6195c31a80a70156055c2758bf51e9a3cd417d8f2b028a003c06d82331736090c02580909e6b2f7c0ac8b9297eb13ac18c810f1eb63ba421a818100aa3d2474e80a10c361bcc31a8bf505f605140088f3497eb055c1938319021e3d6c7748435030201547a48e9d0142186437886b70c06075405380ab18462f7c0ad8b77127a011c0498bf507ea00ec22681a900c913ae19385cf0a0213aa7b6c3f508990b0e29a853b05853d46090810c921b2eb45b68ba91d3e07444864ed780aa049408644eb9e920c64193813b02ae0c3c0d184eb02b2056c76b8ba1174613c42f18a549daf038c5f380fe989b02cc05380ab0b920fbc04984b717052f9e0878f5b1e923a7421a83191dd2060402780471e562dfa275c10f1eb63d2474e830f086a0c647748181016602ac2e48bf117be3cac1eb8be7070f0dd41f943278632043c7ad8ee9086a060402a8f491d3a028430f86e30da2186c37986a90c6a17242df8c4d1e160c9c6138b3d18420dac7518bdf1dae0e1c2f184b707c6138c527814109ca14e429984eb05f20384314c4910b190e1e1b586190de21a5c0ea810f1eb6029c055815702b224f45c98bf5008e00ec3148093183a0fd41c343279e9231347858319021e3d6c77484350302015474e80a10c361bcc32b82fb064e08cc1218f50864f3d246268f0b05f60c640878f5b1dd210d40c080551d3a028430f86e30d0e075405380af039e3d6c74e820b057e3b3c1934f5183aa3d0605382a89e6b0c640878f5b1dd210d40c080551e923a747834f2b80aa028430e86ed0d420d9c1d74f2786760a92790c5c9149e291425b8f0f89262ee2785c10f1eb60c6477ec1ef1dcf3bfc5ec4edd8a7a0f8a314c0a7015618a276bc10f1eb62f7c18c8bc90ba62ddc75dc17b123b056c2e485e3096e2472751c18103322eb424985e3096e139274ec2871d45313621a8f490632043c7ad8ee9030202cc05580550b920fcc74e8c27051e313274ec4350632043c7ad8ee9030201541438c4d814230a630e86ed181b1a845fbc3650d392f5e15f820a8f670fcc61045df9db62ec225cc6070d75075e02a812503ad07560878319030202cc02a822517960754615819b034217bc5f08baf1256049406e8c2d086a075e249810d1cba0ec20eac2250166075461487b283ab043c7ad8225182e0a1c18c8bcb05f62cfc7748181016601542e485bf0142186c37986350cae1aa45eb8c2d1cd630bc5ed892b186614f45308a4b047208dc1ef85df096212e40eb81d517e715542c64bdb850e0bec0088013028a0f6c11c4bd78632043c7ad8ee9044a305c143818100aa028430e86ed0d4202cc05585c9075e0d941b58f9c892b00cc10542c98926178c52242c385920b0c2c6448f8bc6037425b85390a6605140a084e309ca0be42678495091e16325dac4b71e8505760c0815d0142187437686a11f552e362498f2896e7043c7ad8c1b06323ba405980ab00aa172401d81d1002a08d41b2853d1ed92cd6092872e95a304945c54a7d9e1631542178c5a93e3186405049d992d231024c7c33d05f624fa342cfcf0502306a087c0b30ada043a32ac2fb148d05762e48431086a31047358c3e821f043c0d0815d058f0b1c146828f18150b1e60a828b1891057632a810f03320684055815d182a2fc462482c7184e09040ed821518050b1e18c8bd900d6060402a8e9d0142186c37986570c6a02cc05380ab0b920bec0e9823304863a8409f81430022000c25b8c5b1cd60fbc62a83f51e1e2e1c4b48ec918b9057632a810f033206840c080550ba6)) (q (ReplayFast.packedGroup 6 0x5740cd81991eb6172460d8c1f175a309c61185e315be122461283c51551177e09c80b9018a02cc5b68f1f02ba066c0cc810f1eb613ac5da85df05f615b45b984b70bc62fcc62c848914892fce5b6815d016604e405c80c51e3e12dc62b8c5113c7029c4f14b6d82ba066c0cc8139018a02e40878f5b0b923d245b68b7117e60bec51e8a4f0bc62fee2498bbe97e717245d98c4918862df42498969064e2b6a5b8c5c918362eb461384930bc62b7a5b6cf4902ba06640cd8139018a02e40878f5b07ae177c31182fb16da12dc4864b6d859227665c3896918b9243662d85e31e41188e6218b7d096e27622efcb7f16da25a45dd43d796ee308c25b8969184107562498a3c82bb04e406180c1021e2f840ae8edb17c5057609c80c101722dc40628bed12d2043c7ad8bdf1e920f5c5f84139821e0c6405985c902ba04e45e88e6b12563c2a09cc15d0632043c7ad8ee9030202cc02a813903aa06640cd86e1121a028430d861f0de61b8c31a86570d521b44626892b0c4605045fd85de8c4717246268e6b0b7e3a6c614862301ba051417d82fd1682310429e8edd07c22c44009836f06e213442ee8bf3046930a65df8c2918913a6e2e485bf167a306c7a18bad184e178c2478b10989b2edc60f8c3f1853037417d814497f705040a180dd05f62eca311cbb3177212565ed8edc83ab043c7ad84951e9202cc0ae86e107220a240ea8edb183112567a4810f03aa0574486813906323d6c774818100aa028424a8edb03420e445fd862317c617247358319021e3d6c774818100aa028430d86f30d521864378860302722ec40928c291dba30e2614c055000a01925fdc15d186d188e0878f5b1831125630f86e30da2186c37986a90cae18d477481810166029c2e4849502860504008862305f630fc6248e6b1dba3102311c61f0dc61b4430d86f30d52306c60f8f4317be309c1ee85e307ea138c27384f109de308c61283c508b912560c080a7015617240ab84950c462f9c61f8be51cd605640ad8c4117322df429e804707c20fd40494be78b922e2617d85e3149d188e5f88c491d420bec1218145001e08ca24ac5c918362f7c61385e309c606a447642c38c46028209cc15d0632043c7ad8ee9030202cc05780ab00aa172409c8199033613ac3708bb5121a0bec050861b0c3e1bcc37186350d0e3d2424a8e6b16e62dfc16180dd027d0b0e17d85bf099612dc5a284b50bc62984161832c96ff12dc5dc4b73896e17ca24acf5b176a0bec2e48c55096e178c628832d07e60afc24a46e18dc20a1c1448c3f12563122370cf5b1836307c4958e9c846f3a745c441398272043c7ad815d176a0c6437081a316e60e44144890d1dd206042e484b716fe39ac5f5823717712dfe0ae8319021e3d6c774818117d22edc11bc1251d7904e609d81570632043c7ad8ee903aa0574486818100aa2ed437081a316e60e4414480a10c3a1bb431686a10c361bcc32b85c9096e04e47358beb177205640ad8b9f170624f474f8243046d04e625b81390276060405985cf17d22edc6288ed702b63c7c26984dd0892140452a4b7383aa043c18c81a31db60574059892b186d1b86087815d121a3d6c5da83191dd2060402a81a109d60bec14380a10dc2186c37986350cae3d2409f800f0466090c18c810f1eb63ba40c080550142187c371868702ba075405384b70be6178c7938328921b02cc7db46e1821e3d6c0ae8bb5034213ac14383191dd2060402a80a10c3e1b8c3438f4909d60a1c17d85c9096e17cc2f183290dc22fa473583d68dc3069c45945f38b923a6a275c5c9187e39ac25b8c4082bb0c640878f5b1dd2060402a8f49086a05745ec8bc918520a2405043278a7a31020aec5c9064e05742758a4b149e17cc7a48319034615841c844eb864e17cc21a8f490632043c7ad8ee9030201540d1839109d602841448b7f0bbf03745d644eb89d60c9c5b944eb864e17cc21a8f4902722dfc37043278be60c9c7a4810f1eb617240cd8c1b189213ac5d98493188214f425b8ada82bb05742f984351e920c640878f5b1dd2060402a8be70bbe02842e481a3121a0e422efc5f3064e075418c810f1eb63ba40c0861b0de618d40a080dd0bbe2eca5f3c15d0be610d47a48319021e3d6c774818100aa04f45b98b7f01412e2660d828918912dfe0878f5b0632060405980ab00aa17240d1839105122f7c5d68493096e3b5c610862f07e61b8c1b286a307592dce30e86ed0c5a186437886470be607540878319030201540d18edb17c62dcc09281af1d8e2e2a5b9c5f3086a02cc05585c9096e2fd45dc45f3864e10d47a48319021e3d6c774818100aa068460d8c490512028430d86f30d5213ac2f98c4089d70c640878f5b1dd210d40c08055064e3d246248c1b0512028405980ab0b922fd20aec3271e920c640878f5b1dd201542e4813b026e13ac0cc819b1766306c624849305122b6c29e815c89d73d2427583910342043c7ad85c90dc224361448bad09262b6c2b38ade8dc313ac0d081d5021e3b6c21a83191eb63ba40c0805501421874376862d17c62ec42498ed689d7055c19384351e92075418c810f1eb63ba40c08055183631245f2828902b2056c0508b9916fa186c49e8e9f0de62fec12185f10cae2dca193c4351e92075418c810f1eb63ba40c080af00aa0c3c74e80a10c36) (ReplayFast.packedGroup 6 0x163c2e4815d1cd6165c298813f031e01ac17d89230bc62972520c37513d703342114923924602e406289d892470a1c2c785c91cd6165c2988fb100aa028430c861d0de21bb435b86a1058217247358c5500ee3ec40878a5d07ae31742fbc43b01aa075e0eb83f287af015403b85c909ba135c1d6844d06ca0fd41f8413f82ba04e47d8818f00d6043c09f8a550bee3d6c5da8c1b06720cd42f783d7057e0b7c19d8ec5175a2f7c06e8493166a3ca409d8a410ace29122fbc5f7027204fc52a815d021e0f5c49182c705060a3419a8c07124f0d1c60449238b9201dc120803307e20fd41f9843b03b608f4121858f1cd6165c2988fb1031e01ac02a80a10c321bc43068a3f13d6103c04789270ac2296409d892294ab0e4462445f7827e17240ae8e6b02723ec40c7806b00aa309c6028c1b051a0f5c2fb862d021e0ce415f8905175a3d5460c4a3b8f6625a461849278ba2108c0478a55124d0b0660a8219186504fe0ae807702723ec40c7806b00aa17241eb82c11eb62ed474e80a1027e10ec5fa413f9eb63a7403b84af096a172461187e3015204fa3f1cf5b18463ec4035818f00aa3a74050861f0dc61a1c61385e314761f8c596cf5b1d3a3b3c1944a3b9eb63ec4035818f00aa3a7405086210da61b9430e86ed0d42309c2f18b3d0b7e0be431447e38aee305a314c6290ad10f5e03b810f016e030c05c80c507ae090401280b5087630c47c78b84858304e418782c70b1e17240ae8e6b0b2e14c403b8fb1031e01ac02a80a10c321bc430682c10bc61f8c11e82410066076c1f88a3b14ab04ec52e4a3f806e021251dc3f50486015405086190de218342c785970a62021c4f5808f124d27ae4f58b748fc7178c09c8fb100d6063c18782c700aa028430e86ed0d42163c2e4815d1cd6165c29884af096a16fc5da8b3d165a297417c86298a960db602a869d07620db431442c180ee01ac2e48c27047a0904121803303b60fc460183f51d9a00ec0428b8682bb057409c84b718b612bc25a8fb1031e01ac0878055147e30841448b7f0fc6310419c82bf131e028430d861d0c3e1bcc37686e30cae18b43438a550581263e06080c314762faa3f1cc2105f6178c3f187df016a03544c74b7f827212dc62d8a3f18420a247d8818f00d601540548b7f014203040618beb185e0ab41a98c3896ff04e425b8a3f184205740c7810f00aa1874376862d121a310419c8335057e2db46088a5594aa17ba486c61f0dc61a1c21e8c510162316c144818f05f6178c196890d057e046a5a2c0a9055928fe25b831882bb12dc62b80c50272316c25784b51f62063c035810f00aa057418c8c210512028430d861d0c3e1bcc37686e30cae18b434382c100be28fc62083390bde0afc52ac2df1d8a2dfc5688bea947f315c62d82fb0bc61f8c05a8a3f01a215dc6174a3f98ae173c2808beb09d713c452a42c1821e30441608c4116da0cd2160cc1103a60a245a2818f00d616fc17d85e3046608e4196854f0a760b020aec4b718ae031409c8c5b1f62063c035810f00aa02a422383ab02ba308414480a10c3e1b8c3438a3f09d60ce419a8b6d18220b4c61c4b6d843230e41a38c2e947f12dc62d828918ae063c17d85e306520cec2bb82ad185d057605684b702b9278e213805506d60eba3d9c0c301722de209fc3ef07e60fd41b289e282733d5c2b68139027e1ecc25b818f00d6043c2e78425088a110c6288c4116da315c19c8b7f1e42031415f80dd0926135c7948a3f04fa140451dcec5185d1ece25b856d015a110c2efc15d184104fe7ab8bf30bbe0a1c5ff84b7031e04e4035805516fe315c06e80c50856028430c861b0c3a1bc437986ed0d6e18d432b86a1027e15b462b842b018a02b4054844518a228ec3d982328bbf12dc2e483270bbe01dc221802707e52ffe7ab8bfe931f30bc610830f0ba6173c2e880d3019e2fac1af8b8304ee091c4c74bff80ba04e42ef828717e615b403584b718ae03140c780550856028430e86ed0d42186c37986570c6a186437886b700ba043c05680a9088a314451d82330f6604fc06b81169477015400983ae8f67055c2e882430f66024404b804b08351ece62b842b0ba2107c5c1807f1476135c22645df896e0c9c5b985df1e85075e01380b482732fcc09c413d97be3d0c5d6843503ad04e609c84b717fe04f409d810f16fe310419c8335057e0cec59a8beb1d2a30e209cc4b70b920bec09c80250042009c05882410f652ffe02e8139096e2db45f9c4430ad92db66208f55187104e625b82fb16da2ed403a8ee10482076c09c8b7380ea090401985c908860fca09cc13918212db617d85df9eae12dc08785c90ba20c9c03b844307de0fcc1fa803306ca0dd421180790bbe278c12083d693c701ac0628ec88bbf0a0405a8241019a305a193cc21063301d40aecee1048230440ed8139842a2ffa087c0b3063204e405c80c5021e2dbc5ea89690ada3c2a087c10f0bbe04e405c80c501662db478f815d033617244f18a4b149e2dcc2f1832696e7177c2e489e3149e02cc09c80c50ada05740cc8bbf18ba28f424484d918be13d452349e3821e02cc09c80c516da15b42ef80b91e3e05740cd81990b920bec5d98c49188214f44f18f191889278e0ae819b016604e40628b6d021e0bec62189e3187d043e059810f027203145b6856d0bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x18d4368894f1cd62ea43524b3b8c361bcc32b8635031a01ac2f9832917b62ed2352c18d084a01ac2e485bf1676304460a85e31622138c27384f1091e2f743528baa9753172409c8ba9176a178c55483b716192ed630d86f30d5218d40c68425015202b409c806b0be60ca41ee82fb07ea0fdc1fe8143189e2e1c0ab804b012513962f184e49753186c37986350c321bc4301818d015204e4035810f00aa00140088065028a050410a82fb02ae27a41948b8117370d4c0e24b81889217242e785011f5a06a4508cb010ac22bf24a7c1390b92303c62a85e3149e0bec60f8ee3042a2ff2193c18d084a02b40358443088a3144607828b0142186430d86f10de6183431a86570d520c9c1ee800517b6307c7c7823d1702090c0424327851602a4056806b07ea0fdc1fe8c4b17023e3c0258c1f129e02520ebc1390b92165c2c783ab064e15b429881d714b229520ebc3270ada0b1c214806b021e01542e4818d014228440688b9b00ee075a5cdc61d0dda1a842c783ab0b2e14c421481390d3a17241b58c5b16ff178c5864a1188520eac2b6861d0dda1a8430d86f30c6a18643788603031a163c2cb85310b92284403b8bf707e5284622485cf0a0210a4508869c8cab11242e78501027217245f8832909e21952508c13900d601542e4800500220dac032814117d606a457d4327875604e42e485970b1e0c9c605818f14222ce652a8b098a622966586856116112846214813900d601542218c4106d6278c34f86a10de61bb4354861d07ba02841fe8285070f2df47c78c1a864f10a41d5844900d6043c02a818d064e0b1c22380a10c32186c37886f30d6e18d45088387167202c405685c9022e1a9401884e714b12ce60588139021e2ce21c3c06b031a0154050861f0dc61b4430d86f30c6a04e409983871dc6124c5d482151755284630e86ed0d4210a402a83b0864f063405880ad085201ac0878055064e2dfc0508287051630142498241175600bc08b46a5815202c42cd858f0236072c1a982e4864f110c0c680ad085201ac02a8b9b01420a1c1458327180a0dac7c7823d075a2dd412186a507fa284451f4b9b80aa186c30e86f30dda18d43508a3b07592dfe22184290c36187437986ed0c6a1a8451d869c967f02c459cc117148b0634056806b005e035c0718241028a050417d8f349477063409c806b00220dac0a282fb064d27ae2b68a5493b3028477b810c924f028430c861d0de21bb430186a100ca00141d646e58266060c78d8be505be0ce2369c5c90c6f01dc1f946299d3202d2311cbeb166a2ee2310c283051a301a275c05f016912d65c28f8f1845115e6138f8f170d0f5e03b85c907e60dd401383ef0ba217dc4f580b486db02a41544329984e01d47708c15042a18da0aec15d18a2109c7ab8c5282bb10bc2148f5718ad04fe140828b180d04e609c810f02ba04fc1b6832907ae030405c80c50c4615a42f743d7827e04e40ae836d0652295414480771f62063c03580550b92028430c86f10c1a0f5c2f78c2b0aee310c51d862287af04e47d8806b031e04fc0ae836d0652295414480550142187437686a10c321bc435b810f0bee0f5c22b810f0bee172473585cf176a13ac257c07700aa172459f43d7821e17dc035818f051212bc25a813b05fa0f5c22bcc431db630ea1ebc0550142186437886470b9239ac0878a4500aa028430c86f10c8e1adc30e86ed0d420f5c31086d30dca16fc491862907620cec5a084d303663b1459c43d7821e17dc26b8bb518860cd42b4833b03650ca60c7806b05f60ca405c80c513b2178c03188b286530a1c02f82270b9201dc7d8810f00aa028430c861d0c3e1bc437686e30d6e1a84343892707ae178c1948b7f173610ec1f780b508ae28da5cdc2a118612dfe2e48e6b00ee3ec402a8577185a2cfe34e83b106ca134c52ccf6d07e10f5e7d8828700aa028430f86e30d0e187437686a10c321bc435b860d0b9239ac62a8c3314b20f5c150832894b301dc2e489d918ba28ee123843b173628fa493cfb100aa028430f86e30d0e249c2f1832d06520afc19d805f0ba6174415680cd1d2209e41534927821e17dc7d880550142187c37186870c3a1bb435086190de21adc2e48e6b18aa31741eb83290676248e02a80a10c3a1bb435080770b921a741b28b4507e50db60ae810f12460db406080c3017203143118a3b0ad317dc7628bec86db04fc09c892314aa0a242c785c902ba39ac2cb85311f62063c03580550142186430e86f10dda1adc4938b7f14b23ec4035818f14aa0a2402a80a10c421b4c372861d0dda1a8425784b50b7e2ffc52e85690432152c17e8b3f06d92ffe5748c0a94b3194c35080770b920f5c52c843b181a0fca5bfcc0f043230b2493c1391f6201ac0c7813f1246295414480550142187437686530d42186437886b70b1e17240ae8e6b0b2e14c408785f714b22ed44938a5c89d730fc7628be90a0213aa493c06b031e0a2402a80a1095e12d409d82fd16fe249a5dac5c91cd6043c1eb8c3f066a0d1c61b4b7f8c321bc4323810f16fe291661f8a451d8a13c45f44927821e302c493833496ff188436986e50c3a1bb432986a10512043c02a85bf03a618a41038b41057e0ce22fbc0770b9217da52cc289021e01546098c4303a60ce415f8206948b30fc19a8ec5067606cc5f449238272) (ReplayFast.packedGroup 6 0x1ac02a85c906e208dc050861b0de61aa432a8c1b14aa1a94620807717e919560eb80971eb6017c09c8133021e172432a80d1016a1f2c42385e31f3d195630f86e30da2025c7ad81390b9219542f18a4f09c60bec2788bde86e315b40ebc0971eb6043c0eb830f1d8a0ce476d86e5057e0b7c1b883fb0fc60e42516cbb715a22fa23f1c06b00aa306414480a10c3a1bb43168bb1171604945f143fb888a30da1b8c1d7012e043c19c82df061e3b143728edb1eb60fec1b883908d4b0dac76e45dd875a00441b5811117710dc609c806b00aa0dc414480a10c3a1bb43508ef907610fee0eb8097021e0ce416f84491d8a173c280830f0dca3d6c09c806b00aa17241b883fb0142123c1178b1115fa136456d448f8b92293c52384d914790fee22181d7012e043c19c82df061e3b1437280550c3a1bb431683e117d62ee409280dd092604321f0c61d0dda1a844f143718892173c28085c917be2eb4278849315a9075e0c787e3012e3d6c0eb8237027201ac02a85c90b7e028430d86f30d52123c1b7cb41183630fc52a8e6b188214f43528a4b16220f841b7837105fa17741fc83fb0b19123e04b8f5b03ae08dc03580550142187c37186d10c361bcc31a87e3015204e4087848f167528465258561149d123e7ad805f00d617242df85e3149e2c4427182fb09ce13c47a18b3d091e2f7c5d68117038e035c78b47e3812e043c3f1818d031628445d947e3812e3d6c0eb823703ae025c035810f00aa028430e86ed0d421f8c5168a11942230d2516cbb309260ec23f1c06b00aa028422483ab088e02a405681390b921f8c17d8a4f1e5628b42f18c4f06ea0e641f847e38c3e1b8c3688449012e04e419485e309ca138c24684e90fc5284602f82d7041600bc08e41d7812e3d6c09c806b00aa17242df8443088a063c0eb8c3f1686307c62882fb050e292c52780a10a6e14fc2f0861b0de618d432b86a9028605145ed883b976a0f720ebc06b00aa20ec05081d714220a1c61a4a11812e3d6c0eb8c189077110c08c41d7888602a404b8f5b00d601540eb8119014239445f2828717bd075e22480971eb604e403580550b9e06942808119014213c42e48a4716022bf411783231835046630e86ed0d42186c379863513c61a7451d8c40812f253c04b81390232075c2b68391021e0cd41a38e990b9220ec61b8c3b1cd6035461c80b500ea20fc29e8c189077075c08c8097021e0cd41a38e99027217242cb858f075615b42988c3b1076035405a41d78232025c18781d713d504660c7811883af0a342248ec50b9e14040eb428d821e0cd41a38ec517c5075e09c85c909e2284208cc1d7012e0e440878335068e30240878097066a0d1c19d8ec500d6015414680a10c3208543788be317f2191c08c8f13035d075e0878097066a0d1c21f8c3b012e063c222810f066a0d1c61b8097021e0cd41a38c09012e110c0878335068e01ac0eb828518720dac4f1810f066a0d1c09c806b0d3e1bcc35483dd07fa30647c78b7a83af043c19c82bf00aa028430e86ed0d42194c34e8013040d025e0eb80971886035409c810f0b9229242b68a5514b230fc0308e6b142b310450a80b4967313442c64a158b9201d450a883e94b329542e485970b1e0eac5844a4983ae025c62181390b92165c2c7843d087e2ce204bc097129f3d1c7d8409783ae04e408785c9129e15b404b8c13182a178c06a88430633211c05a409783ae253c2b682c70272172452483ab012e2e242e48e6b0756296418c8f4294b3018409c810f0b92178c42380b50266174c06a80cd01a212d475d8bec812f063403580550142186c37986a90cae18d409c85c918ba0ca42f980d505f6074c5ed83dd0f96050c11983f500fe055c1218097170d292609c85c90b2e163c2988a590272172419482fb1491253e0eb81390b922e6c1638bf7129e10f46098c5d0bc6293c17d8c231dc608546004bf78b2e163c1d58531027217245bf818d00d60154050861b0de61aa432b86350272043c2e485bf16923174194843b121a0bec5ed8a4b17bb293c0a1814507ba14dc29f85e1176b134407080df0b192e6e058818d03ae04e4035810f00aa166c2c78443087e111462b8c1318a60a2c050861b0c3a1bcc37686350d423bd45dd8b3f1ca60b9408d4b818d3e2df637986a893d301d405a432780ee0fba0ebc42b03ae087460541d7831a0c9c0eb813900d6043c02a85c90ada0b1c050861f0dc61b445be806113d230542f1884709c613c45ee80d1016927a6035818d00aa02842e4861b0de618d40c6813900d627a45c082fb149e050c0ab85e3021e19545cd8c3c97031724735861f0dc61b4430d86f30d52063409c806b0652178c2718aa909da2e0418c844b07b92e067a18c2507ba0f0c1fb8c1c93d3186c37986350c321bc4301818d027201ac0878055000a004403281450282085417d815713d20ca45c08b9b81a22e6a5bec5c90b2e163c62a853116fd0c9e0eb813900d601542e485bf015a10941938b41187e063c735844518820b1c52a80a10c32186c37886f30c1a18d432b86a90d4a0014008801306de0dc40a28b7d18360bf429e8b11046a0f842ee855517530fe42c64b7d9f1e08f45be824307fa0212352cedd07ba306c1fe8f8f16f90c9e21281d7027201ac08780550b92063419382c70142186c30f86f30dc6)) (q (ReplayFast.packedGroup 6 0x654145828c865702e406284b4851b01bc212800f00aa028430e86ed0d42018c5ea81ff1dea2eea09cc00f021e17245e880e1183d0466007810f0b922f1460280e19dbe0552031c05500de0f82007c10f001e02dc06080c3018a018c07087b317c230c40388119087e3a5431440e180c6003c060828c80c7003c061813907f6038429c8139001e03841fd832b14aa031408780c3017212542fb8c410a7a172403188e886570cac070c00f01860e1c3d98c1700e203821c3c139001e02e41fd85c908ae0e1c2f1806311d912566188c4318ba2f9c25a43fb9eae003c06280b9018630c462184b506570bec00781390b92018c45442c1867a2882102c32b0409003e0078fb11e8e003e112800e812f0fd422f400f812e0b0408c82c1061e003c04b8c310abe10fc4f542c1812e04e40358055185606341fd8c33051e028430d86f30c6a195c35482c101be159c7ad8495182d159e6158c330272178c2e485970b1e14a458642c1812e30ac0c683fb027217747ad82c087f7025c0078f5718610b061608c16801f10ac007436f85f60b144ed40df8b921dda007c09701be003c2f78ed50aee025c06f800f023317bc10e8c06801f04642bb80df06de3d6c11b806b00aa04642b3818d0142186c37986570c6a04cc007436f8232037c310400f984e3e7c0074119812e037c09c836f012e01d4070cee1180e089c4f740df8232043c06f83390dca15b416983fa81bf046404b813900d601542e485bf0caa1cbc7ad856d0d0a110c222818f1686314461f8c1f01420bec30d8a4b149e1bcc29b853f0bc218d432b86a917b605141ee80e101be2ea2397c1190dcb19542b684450dc308646074655812e30b417cc4450ad9046604b81390b92165c2c783ab02320be42f78b091da90be60c781190caa3d6c09c809705f1195604b811902721774310c5771d6917761d5858f0b2e14c42e48c2b16fe30ca08cc1190ad90b060358055012e3f3c050861b0de618d41138139021e17247b287c7028a035c06e86548233025c09c82c11eb604642f7836f0bba06342b345dd8272025c1608f5b023217bc17cc36f046e01ac02a80a10c361bcc31a865705f2003c17d85678aee2952007c13900d60514007829b04650dbe2e48f65142230ca17ccc170aee309a08cc18f08860b047ad80970272043c02a85c902320ce415f82df05f20dbc13e831915b608bc51e436f80d60154050861d0dda1a8431685dd0ace3c3a18cc493175d0be61d58c21175a0dac48284930c623e541d641198886025c03580550632110c1608f5b012e01ac02a8c1b182e0a0408c42c1831e025c17c836f00d6043c02a80a10582187437686530c420ce415f8f3f15d1188617c82c1012e04e429c821918162f9c60a453998562f9c619436f858e188476a42c1812e0be429c857705810be60c7809705f2089c1b786a59dde0a14603436f821e0dbc19a84430ace2db4608456780d601541f0c3e101410be6056809700d60be412081db0ace1a9413f8f528d4b025c29c4655822e2eba2b3c44300aa028430e86ed0d4214e410c89e3182114e64f78c0686df110c04b836f18160f5e10c8c2a86df025c0358055027e046218ccfcf0233046405042f9982e08646024097929e025a0ebc425085210b421385f312560f5c6284097831e075c04b8f5b00be04e40358133021e01542e985c905f20c64762833506720cec15f82df0a7215b41c885670512028430e86ed0c5a0dbc06a85f7016a01c441f817b0a7a1d345f5815b1705159e0878c2317be2eb406a812501ba02d4397807102b62dda29cc06b00aa0dc4194828901421874376862d06de10f4516436f80aa2fb45688bba86330be40eb80971eb6017c09c810f0a7215b42b3836f0631159e6218a5501aa17dc50a436f8b920dba18cc5c9184e306c61185e301aa0c6229cc37106522f9c621843d187d0ca61948c5d087a31521b8cc23087a307a194c43f088a314a17cc139021e0be419c82bf065215b41b8432985f2025c087833905be0afc76281d71eb604e4194837187220dc429c45338a66028229cc2f9012e043c19c82df03ae3d6c09c806b00aa2eec5d685f705122ee405086a50a672df430d437180d6172406e849315b62b7c2b38f28865301ac2e485cf087e14046118bbb091e03742498adb045e3ca217cc1d7012e3d6c09c806b021e0154194856d046e028430d86f30d520dc40358055012e3d6c0eb83290ada08dc050805f0272043c2e482f906df0bec52787cb0bc602d406a8c5c8653075c04b8f5b027201ac087805506de08dc050861b0de61aa419483719836310c52a85f70d4a3102194c06b00aa028430d86f30d52195c31a81d70272043c2e485bf05f20bec5258a4f1e5605140a185e30bc2313c008800f01c2037c5a48c5d1c8a08cc486854f0a7e2ce41ee42f98c3e1b8c368861b0de61aa40eb80971eb604e4035810f0b9216fc1948c23167a178c27285f7149e2c442718491091a308417c85390a660dac1ee84cd0b190dbe03585c90b7e110c21f8c5718862d1c611836b050e0bec0508a4b149e186c29b853f0bc21bcc31a86a9028a20ec0a141d7831e0dbc04b810f06720b7c15f8edb1d8a0c3c0eb8f5b0fc627aa1b7c06b00aa075c04b86e50dc2028430d86f30d523d6c09c85c90b7e0dc432a836e8dcb075c04b8f5b0272) (ReplayFast.packedGroup 6 0x25a45b743718232019408783710656125222bc0c10172115a24ac58f0b2e0eac298800f021e2f545ec832901aa178c03a886901690dc608c8195058e0194087832b018a0eac53e800f00c62f4a195c5d30b921252194c00f1df9019608c800f03de043c2e48065032a0cac7ad8e9d0a760ca41b8853d0a6a314421e8c568a7702c408c8f5b088e07fc2e480ad021e055401780d71d72055c212859b0b1e082c15f82e70a7617dc1468bbb1846124c0368f288a7702a400781ef1ca60ab419d84af0a7614f4311453b977e2cd45f844af975a2cd45ef4447801e07bc0878bd517b217dc77f432b801e01940ca80ad023207bc08785c9058e0cac194844703fe055401780d701ca09041b8853d095e14d673585f718a512be257828d087a3142223cbd5087a2f42195c58f0232165c1d5853100ca003c087832b0bee31745ea81ff0bc62eec2498af08657003c0ca8119058e02b40f7810f0b92166c2c7813903fe0554176802f01ae039412084af018202e419584570a7a2fac7538b828657163c2cb83ab0a620caa09cc00f03de2f645e289091dfd01960568119021e172409c81950a6a3d6c74e844703fe05540728f5b1d3a0654062842500aa14ec03680a10c321bc43018573018a01545df8ba300720484032453b8ae6309a29ac139032a046416380c5084a02b408780550b92111c0ff8155005e035c0728241095e0f4c7358f43181e2edc5ce806d058a048477944af884a003c0f78055095e01b4050861d0dda18b4272853d18222ee41fd8b9e89cb01545df8ba307f63052257c425015a01542ef8c05175a01bc16280a11dee3cf2223c0c5084a02b400781ef00aa17245e88bd91cd63bfc5e98ee31f1e08f40378bc316de090c050803b07fa3c3404241d7818a1094056805500c6177c5dc8b9f027b01b401c812115e904e62cd858f0232075c0ff83ad01621724056810f02aa00bc10582e704823a74062842500aa065409c8b7100da028430c861d0de21bb430186a1075e00147298b2700c904e622483ab088e065405685c9021e075c0aa802f04823a74062842500aa04e405685c9021e075c0aa802f04823a740628425032a018c0ff83ab0892111c06b8c27027a2eb42f18353092620cc491449183222efc5dc848d8a7a2eb21fdc2c51e750eb60ff859b0b1e0bb41d585970a6202b42e4810f02aa00bc1208e9d00620314224842500aa065422383f107ea0eb45b8806d0142186437886b707f6113222bcbf11d4e2e1a1fdc5c9161a136456c43ad8756163c2cb85311d3a031402a832b027301b409c432b984e30145d685e3058a286a0ebc0c5084a02a400781ef00aa16fc59b8bd9051e075c7ad8ee917923bfc29d8535032a02842f186190c3a187c37886ed0dc61adc35086870da212bc59684e309ca0bdc2748323892212342c641d7801e2f641d585c90b2e163c2988b7f001e2f641d5858f0b2e14c414780c50892109402a8195088e178c43581398142186430e86f10dda1adc35084ae8233003c08785d30b923d5c1468119179e01cc75c815500460394195800f1ef22f3c2e48073021e05540728b9902423d8402a8425088611146208c3f06d60eb208cc56d02323d5c146800f021e172405684250886065409c81d717aa315c0ff815500de2eec06b849315be28f419183fa8273003c0ca8445084a02c40568f57051a043c02a85c902722f44036828703fe05540508bb701ae039430e8b9d0dda0484316810b08ae0b1460741d7801e06542218425015a04647ab828d021e17240eb85df17a601b414381ff02aa2ee406b849315be28f41fdc3211e51075e0eb8f5b032a10940568f57051a043c02a85c907f607fc0aa80d701ca278c03186a3050e1b8c5d68b930c5e14e62498f5087f7075c7ad800f032a10947ab828d17920a1c03141d7801e06542218425015a3d5c146810f0b920fec60885df17a60a2c03681d687f7065421280ad021e17241fd8155005e090429c82870acf0a2c60245399eae0a3403143fb801e06542128f57051a2f14145806282333d5c146800f021e174c2e48119179e01cc75c815500460394195800f1ef22f3c2e48073021e05540728b9902423d840f78055084a110c2228c4107f630fa24ac0731d72055401180e50657125405a41199eae0a3408c856c851b003c08780c1017203145f68b851d4e2f5208cc00f032a11142218425016202b408c828700da3d5c08780550b92028430e86ed0c5a0a3422b832b17aa07fc0aa8bbb01ae039425ac4931ea22e8222bc00f021e01542e48bd103fe05545db802f01ae03945ce812107b72f5c085432b801e043c02a85c900c62f4c0ff81551772035c07284931ea22e7a146c11900da0a1c0ca842500aa028430d86f30be2111422180ad1eae0f6c195828d18ad0f6e036800f03de043c02a85c917a2303c628815503a60f6c06b80e5002a00e45ce432b801e06542218425015a043c2e4806317a630440ebc1ff02aa2ee406b82c5171904667ab800f021e174c2e4832b02323d6c6118bc903ae01cc75c815501ca115c2758495819a03440bf4457801e2f240ff8bad0b9201cc087815501ca2e4c090803903de015422184450bbe04e41fdc3db075b124c03283ad07c33b2c3014387801e043c2e48bcf1836038603980e0823315b419580ad0886111408c81390bbe))) (q (q (ReplayFast.packedGroup 6 0x3c0c98bae813b037c0318ec50139037e031823700cb019403181ff1c7a02760ff800f032606245d3400f80c6003c04e80df02322fcc2f7411980c6003c04e80df021e0ce416f82bf066a0cec7ad80770b923b141638eb902aa0464195815701ae110c257828907210276031810f0182031409e856906e1003e031800f03de043c2e481af1eb60cd419c833b057e0b7c04e828d131e04f40398eb902aa0dc40ab80d71d8a3d5c257853d0721027603181af021e0ce416f82d3066a3d6c2e985cf037a0b2475c8f4f02ae0c641b18ea71da60ca404e82931295027604e800f03de2e5460b8b79007204841148bee86532ebc13e8bac863317241648073021e055406b8eb902ae018c7a78339057e0cd419d800f03de174c2e78ec5164e12bc0bf8289045e08a41c888a911063d5c0478501114e3a3445542c980c6003c0f78329179209f41178bcb1d8a3d5c2b68bd517822e942e784450a023f345e841bd80c606bc087833905a60cd402f80550ba617242e782c700e63ae40aa8f4f01ae04641b181bd016a109416480a100da01bc2ef42c980c6043c19c82d3057e015430e86ed0c5a0b2475f810a8593018c087833905a6003c7b941198b9201cc087815501ae00bc75c815700c60ce416f82bf066a0cec7ad805f00aa3b141958b27095e02a4212806d1d82028408c8ba6858f018c0d78237821e0ce4169800f179906be031859b0b1e037c09e81ff06e222447b3834705d104f606180c100c6003c33c8bc081bf018c08785c90b36163c06f833506720cec15f813d00e607fc75c81551c7a0ba40ab802f01ae0d1c12086a5095d04f6031810f066a003c5e2827f15122f2a06fc0df00c6003c0f7813d0ac60e4209ecf4701bf01942e48073021e055406b802f1d72055c0ff806300aa0cd419c8e3d04820cec15f8b27095e01b405086190c3a1bc437686470c5a06bc0858ba680cb111c031800f021e166c2c7833506720d1c7b882e880c7003c08780550b9201940318bcf18563de403981ff02aa0dc4017803101ae039406f8c411cd60fcc61f8425088610ec1c38241046e295403681930632028206fc00f00c63de45e785c900e6043c0aa80e51732048406b8023005e01941b881ef00de037c6058f5b1836075c29e8a550272064c02a8119014104e6212842f125630fa06fc06507ae018e03280630272017c7ad81d717e606542e48e6b00ee0f4c007810f027a17cc06f8bd102aa00c41f9843b0aee314a09ec5c900ee043c02a83ad058e3ae40aa83710062035c07283f307e2109421d82c9027a0c64050806d00d22eb45bb8ea710390c6602a861d0dda18b42bb84b5177504f602a8c27177e04f45d142c982ae003c0f78baf06322e5460b8c330bc60b2401c812100da08b45f7896d011e2de2163c00f00aa2f2c5d28ee917b2030c21b80a10c3a1bb435082c71dda1b4a1d6c10f03fe0b1c3698031022d0b1e0078bd9179610ec778413980ca17240318e6b07a604e437080de8273019403181390b9201dc087859b0b1e111c0ff815505da00c41f983ad08762eec6098c5d058a178c2498a068273003c08784430da600c474483d48233015430e86ed0c5a0f6a031c06302323d6c032800f03de08942564119832a019409c82c70232037a163c063058e0194223845708623da4121806f0b9201cc087815501ca035c75c815706e207fc02a80a10c32187437886ed0c1a18b41fd82191f8202045ba825f1ea50fee02a8baf172a0fec6034457892a115a09cc06300ca003c0f781391eb60ca40ff837109223a7419485c900e6043c0aa80e501ae07fc1d58a7d001e07bc02a84b300de028430e86ed0c5a1234272853d17f63d445d144e580aa14e45c9448d891a2efa259c05518422ee45cf806d0242124c4ec44ad985e305c29e8c328273065403182c700ca111c03981ff06e21724087815501ae03941d58a7d00aa12cc050861d0dda18b409c806300ca0b1c22381ff0b9201cc087815501ae0dc41d58a7d043212b2259c58f0756165c298806f1772124c41244ad985e3df45d7831900de3ca2223c00f07a9018e031856c87df12cc256858c86e3043c06080c31d861eca09ccbab0a722e42031c065021e01542e480ad0162109421f8445051a065403181ff02aa00bc06b80e50482075c09c8c2d18a22edc5ce806f0242028430e86ed0c5a08640858bd7181d04e603280ad0b92043c0318155005e09040eb80e503fe065421f813883af3f3c3428c168273075c1128c30823308646084063801e065421f828d088a10945e58bd317aa2f44140806280cb003c0f7810f00aa172408c8065179e3de452a807302aa3d8401880e51732048409c806d051214f462083f3084a10ec146819315e904e61c380658232043c2e485d100ca04e47ad832b088e0ca4224807707de0fcc52084ea82730194007810f0b920dc409c80771cd60fcc5e8803102a904e608c8065021e0cac09c44958b9201cc087815501ca035c0ff800f03de015403784330a7a30145c98bad02420b14085862f0dc6187c05080c101722f7c7538b7688af06542e48073021e055407280d703fe015461384e500da3ec431786e30c3e115c05043718b1e04642cb83ab0a620b1c032800f021e01542e4819506e201dc1f9803106ca3a245ec84370bc60ebc43586a10dda187405080b9051a) (ReplayFast.packedGroup 6 0x189c07c42358aae176a114c1310361081602e8eb083af19b40eac6e90cc5074e20b84f8835f032c0388093012207140d7855b060e09ca0e7c1991e6106be0658071012602440e381c50ab609b472341558bd605461838e3a828f156c20d413d89ba136c46e832c823701841df411586c2175c1ac410f8d161aba063c11900260d1c505833481431bc43194063804600bc10540138232004c031800f01422d8c5af806f032e3ae40b581571d4e07fc0078b5b169e3ce45a58b4d0502015c0c8803f018e020430786f30c363e92063c00f0486091c7b48b588143003c5af800f16c6004c0638f5b03ae173c2e9835f00c601bc0ff800f16b63c745a78b5300ae064419e810f169a036408f84310142186430e86f10dda191c31681b50216043415f84d30409043e0078b5916b62ccc2e985c90b7e17447af8b4b04ee091c4a2894d12a624fc29b853f0235031e03181ff0b36163c17685cf0ba6004c1af82f08027031c02f806303fe01cc2e4859b0b1e004c0cb8155005e3d34105401382ba018c0098133028e031c7ad800f16c62d6408a853d16d1004e0638f5b00c6003c5b18b59022a2da400980d50bc60ab429e8433050e003c0ff8b4f00ae2d4c0c3806f027a23fc050811f01762d347af8b4a8027003c7ad8b590a7a10cc14381ff169e015c5a9818700de2d9408780a10c361bcc32b86a9027a05441218235002607441ef8b5507fa26545a5413d8c3e1b8c3438287001e2d4c0c382bf06763eca08ac00f16a6061c0378f5b04663d5c11440c780c601cc2e480c7032e0554017824100c6031c0ff859b0b1e0bb40078b5f032e3a9c099814703fe045408cc00f16b904561a98205001e17445ab8b63169e2d6416283d90a7a04545b48f57083d031e0ae806303fe166c2c782ed018d045608a89e6818f04cc0a381ff00e6003c2e48b5716c62d4c5a78059051601bc0c382c5018e2da4219853d16b23da47718f8f04862d545a580bb008207bc1ec81ae818f01bc02c800f1eae2d940878427014218743768653040e073c0e9824116b1018e0de806302b9019625385b480c7046417d80c700c63d6c00785d30b9217445ad806503aa080c510829712862d7413981d90279080e0078e4883ab018c2e985cf03aa0d6a032c00f00ca2da20eacf5b001e2d6c2e985c90ba204f40ec8b5504e609147248942827b003c1198b6100be172410582d7169e39240ea411980c63d6c06f40c7818e034408c82ac8273066405a4119801e0d4c5ae40c780c63d6c7748119047231041018f5702722f940c18c2b018e3d6c0eb8233187e016c050861f0dc61b4430d86f30d520dac60d8b410b9e17242df8c430a0212dc278813d07ba291c27085370a7e0fe417e83228473173c2e9811906be018c7ad828c8453003c5ac810f16ca2d84143842700b60dac7834119801e2d7c08c82c700c63d6c7ab8228846711144954229801e08e45ac4063837a018c0ae420394aa15d4615411584520c5c5004065801e2d647248be680c7003c5b18063001e01945ab82c9022a3e2c79b406580ca04fc2e4820301bd04fe0078b688233003c5b1411580ea174c2e88ed104790196031806500ea09040ed82c9001e3cdc5ab40659e92003c5b1806301be0b2417d85c900c604fc0c6806b001e2d5c08c8e4900b2074c21880650de6186c34180a1022a0a7c510411580ba0bec0c6806b0676280c15f811501ae051431c86e30cb20a6411942c9801e2d6a160c61f01410a3600785c916b22d6c5a98e4905f60b0211cc2fb0471018e0078b51001e2d7c0078b630b36163c03182ed051a003c2e48b57169e2da472482c5035d018e146806303320b1e00785d316d239245a98be716b23e3c0bd891d16950a367a480628473173c280800f0b9239245b28b5309e2291a114c5c913be276c1ec89d680c7018c0dec00f16a1018e031815d801e2d7a031c06b02ba018c03a8241004a08f41218f8f1dc606340de8237001e08a45b1423781aa10f405a4229801e2da42198b5700b208a20dec15d0b1e165c298800f0b922da47248b7e82bb003c5a8856d088a003c5af806b037a3d5c0318075047a090c7c78ee31e0605740078b630453003c5ab8b6516aa2d2c145804107fa02fc0f7cf8d0109018e03181bd831e06545e741af8bc6283a031c00f00c62d4208dc5e105ee0fba031c06301be04662cd858f05da003c2e48b57169e2d7c724836e80c7037c0318119023504f65f285c90b9e140462184f115f9046e77382d48233003c2e48b5f16c62da417d853d1c92292a031c06301a201742cd858f0236394417240658d52195c31a84b7001e17242df8b5716be2ccc0e982fb17b62f7411c40639eae019408c8bd517820324031856c823315b47ab80df00ca018c08c813d18ae03245f5413d85f6173c28084b7091d046662180c917c9043e0078b5301922d9206fc00f16b1027605a8029022d01960328287050a302a032c5671835018e2228f03084a3ba4050861b0c3a187c37986ed0dc618d4329868700c62d140078065057e2d440078b5f00ba003c08a8e491489019619d84451e0601945018f3f178901962228f031e7e302a031c61b0de618d460d8c21179212dc59f400f80c60194087833905a60cd47ad85d30b9e037c04e83631d4e3b4c007894b1f0e3c52007c06500c60274087833905be)) (q (ReplayFast.packedGroup 6 0x6407f802b0416248c0b281a912da1c620d4c1650052006407f802b0416248c038807303521f140848d5318e2265410c83531aad06a60b28029003203fc015820b0146248c055807100ea01cc3c98109092e071c4eb81a9103d125e0b28029003203fc371879082cb00a400c80ff124601c403a80730f4e1c5c3bf879305620aec337844702ca132c26787ad0dc61eba0b2c49702ca06a409287af094632020b2c16502761eb43d484a51cfd125e24b81271cfe059409d87ac8f271e4c4ca83491ab50b362d581090f260b324ebcd6518ea353c16282191ad60d1c6b349959a9a33bc0ad8d4e8f23248c015820b12da0acc03a80730f220aec33389950f260424162881b027635823c9cd5505f635323c8c0730f261e4409d81091a992656159866b1e4a0c0409d881b131f16ac73a496d856601cc3898727057604ec3338d4d1ac23c94162830092d304ec4a7c841129b01dc0398328928b131c1ea494380e201cc0bd493f80e201d40398d171b6a091c6db492b861201c403a807304e20d4c0bd4923815600a408e491d8b4a1e82486c07100e636c46b081611a3117be2e3807500e60c145e385ee9213153c1168305098a24161fd867e91ff211c19087ac91bb028c15648b9803200ac0fd46938d26131241dc5c7107522ae231841e91530ac473b48a7806e193c5c7853a910717ec1d8486b9f7e21a6756810a90c7012c04a483b8a9e08b437a8f2505fd173e2e781e703d2168a1f1c42f06d60ec45c083e287c30f841d848259a1204a467747e381a6032c68347d3896e0f723e3c04501f11ece06c80dd19e11e6620b84608eef014401a472f8b62168a382c437075d1c060ce80eb02391bfe13586fd819a025237dce6f0d210576139827702da09bc0de80df05f6057237cc08f02fd1bde2f485da8de703940a646f18ac2130a377c39909091bb62ce85128dd30fec359468590d601bc03688630d661b7c25686848dcb11b423f46e3894639fa370c0cf08c11b6e2ed858f0b691b6606780948daf069427f46b38a961aca36ac46d09051a1634287d286070c5c18146d188da1b261d084828d8b0e7424246c38bd613ea35fc2af06360b3235ac67d1cde3dba359c56109c91a16035806d0d091abe1f986b08d5b142401a46a9889610262a884088d4f03f424146a58a12141c01a4677899e19da350c46d06451a76236832a8d3706fc0dc80b48d330a74129469589423a2a349c3fb07591a2e37a82b10d0f3c9418246858f321a0615883048cf301bc034844b081119de03580690356059a338c01b03ed19961b983c31cbd198e0258092865b0bec196465f8dd61a7a32cc0570926151c72e81108caf00f41d783e187c2193a32ac19d01d60532329c55b0841186e040861b03611936072819702d60532324c0bf00861004042464581a218e4780464383320d2c0e545218342045a28ec51d0a42168a31ccee504d618b2319cee502ea09ac319463580da0a1c356463384d213e431681c88c5f0ab4316c35706a2176a2e6c26b0b9918a606a82ac8c4f10ac25a4623805e03fa310c0370802193c30fcb8f010504e602e81388c3b0d9c1d8461b8dd6192230cc1a106e1183e79981b08bef0ac417f45f58802020a2f9c43d1cbd17c6053833484df09bc13685da8bdf3c9437a45e5892604422f0c10d172e05022efc3730235177601281f68ba70d9c1d745cd882e025213ac445016909c613a85d904e116fe11c864e8b3706847984379819e105404a437786f20ddc2d1458d809209bc20c80948ad3063c25a445781a611721dfc457077d0dc6071811685d704941b841af808e05d40d742e385c61654175400780de001a0f7c06903dd159e03688b88ac70314226454788623bd22a2c06917dd150e0268e64846f018411b4541830a3b5a29fc4290d3914ee0348a3e8a73171c7a245378b8e3d7229ac04d03ed13962e1854489b7170c2a344c58b86150a1d9c5c30a8102160348084828301ac0a0414580d605121d7c05b075d020603480808763016c1d9420780b60ec20a1c06b0285016602c82068223015c088410d80ae0432085c05702150f7603783dc810701a4041408780d2021a203c44b080d0aee2d282ba857b169415e42b98b4a0ae21f1c06f07c50bfe2e382fe8977171425d43058b8e0c12181c5c706050c062e38300898717042f244c18dde19da1dec6f9077912fe37c865e802b1bb400a44b58de227c2259c6f10d4d12be34a8692895b1a5434044958d2a19c2248c6950cc9123e34a8644891b1b5c36444578dae1ad2223c6d70c850fee37486da87f31ba435943f38e0a1b621f8c68b0da90fbe34586c487db1a2c35f43eb8d161a6a1efc6e30d850f6e371864c87af1bcc34c43d58e0217321dfc6ff0b990ef637b85cc875b1bf42e643878df6173200ac5f500290dc606e80571d510dbe2d28f6a86c716b4743436180ee0faa04ac0710129082e02f820a86b701dc1f6435980ee0fc2107c05f041d083602f820c8423017c108424180ea090211fc075047d0cae2e484c08653172426143238b9212fa08ec05d0239024e0388092812301c4048411780ba045a0a7c073029d0536039814c82a701cc0a943198b92131217ec06107790bde1bd8e5685ab003c5b342c7801e2d9214fc00f16c10a660078b4e851b003c5a6423d801e2d2a11cc6050de6) (ReplayFast.packedGroup 6 0x135c5724b5b96b62bfc265891e96b7131c267891a96b3382410c8cde8e2f03d438b4b5796ae244c266891e96af13442678ac896ab11b45a9c051009a120a5a8c20b0a592d3e26e8ae08d5b032c04843a58a3614541d286ac969b16c41744b4b855e0ae24b6c96d07a92d260248092968f10ec1ad4b4386f611041ad4b41961e2bcc26e8b30967f18dc21d8422967b136456b4b3b87461a9a37bc3070ded2ce607280fe966f00bc1204b0981662c22599c5e70bb52cb62d4831b09852c9e0f285f69153171c2d288a89623110c58441e983d2076c28a4b09848200cc31b4b0187361d8257ec0d308c52ba628285ad0a4d2b8e73782bc95bf13745714adb803e07ea56ac68103ca0dba568c31714ad2a2622a84a709f529f60fa851894b3065c05a4a4f8b160c12524c3170a7114de1908537115f22bc261468b8b8e1a2a30dc0bb0c3518d60c68634835f17440d74229818208a232cc1930cb10cb6143832c8c8703443214797831e1e5a3ccc0cf0f3117d605f85f48cf3154433c4621817e18822b3c2870acd151e02d85468a8b00dc2a249db884e276a4ecc03f13b11ea607587a88b9b033c2e6453b817214ea523c5e71ca914c603585c900de2f4c735806d17923d6c5b985970b1e14c2013c061004e0a7a342c41104c21a1404a801d047d2916035806d0d011a16054823f00660d6a298c5310d0929062e085c5108928fe25084fa947707042804a2d88fe249e2c985b487c300bc00d81fa801b249c000800d07c128862d38b2e942b2aec2b08ab8942316c42828526941f132c7424a078a1a00d24edc36907ee0f7242bc8570432276a501c06b01ba062c2fc4a01838e1e240e240b1816215b24f8c16d012527be195863693d713cc2ed49e78326124c08649df8326042a4edc2151be1177600b85dc93b3058405d808293af16d44cac5930901191628982038b3a120a0d7c6451dca09840d74027816202bc02e80270046172414c86d31d12124c101881892db125415e49458bd6176c1a784fe8a5f141428a452b8a5e1644295493f8ab6023c211492b82b631ca486c5fd1edd041e01e88370c9d041608381050bf1197e32f80828e9316bc177874891ff1d140fd48b985420d0a43bc48b1b2d195e1b3865690af377c10f8dfc909f084c10a8cda908f0d9c1c2483986ce20de30283d7070920d62d685b4905733840938c8c903f047c6464111822204940958d58822335a40908d9280b3016475781109037072c18481c6901b15b42974803867e12bc38546f986161be23e6c21b19611f2e652821b194d1f1610e82251ba11ed663d821d1af11ebe10c82151bd91eb6282852c8f57005c01281fa8f53067408b47a7816602a40e5479d84ba0aa23cdc37506c11e5e25b81448f2b013c1d4847d079d1e4e0b886f28f2305cc379478b82660f4c19446c78d36140204ec05d0139059e36381668f1317ac731477f894a3a023bac56b07211d8628285128ebf175421184f308fd0efe26683bf080d1d6e185855b011e09da3aac5a50bdd1cee39d815d10ce200c2f48e55104e21b426c884a8e771cec0ae80ad01561d542d683390f6e21fc19088710ada1584714475582ba1d24166885d100e1d462ac84d58a0a13523a7c5ad0e9317a42db473b8e761f72166c2cd0fba0b3439dc15d0bd21cec2db87490e9e1f1239dc4a302ba17a42dc85ad0fa90b360ae873b0ea217ac1668755094616e42d687748eab05740b280ab00ea1d7c3aa822d06721d6c1908e1a8ebf05743af813b0ec208b441584dd10ed1d8603a80731b851d7e0ae87610ebe08b44a6883e8ec3253447f475f815601d419c8e1a859b1d4439d894f0ef2154c0b28757056604ec26582cd10e11d464a687511036207c26b88348ea325343a7c74f106e1364423474f89a6137442b474d8056082a3a4c07700e6164c18c473b8e761d243a687ae8e7705743a481650e7604ec3b0807500e6370c11687b48e9b134c3d54749929a1eb23a2c5590bb51c9e038807504ee09c42ac88b88e4b128423f4717855e0aea0b2c30900e201cc0b2470f9ac6056c67a45ef83be0dba0aec15d05e5125e0f88796859b08b42f74165838205ea0aec0770bd20594184894306a60d240e08013059a125c3c1815d0ebe1e5c3ce822d0bb61e5405680a300ea155c3c5846108960a6c70b415d86920d4c18480750e1e057224bc0770612250c1a4801303820d4c2f4807100e616944a685db02fa152407a84970e1e1d943b687710b8e3dbc26381de8e1f0064015892b0ab207ea24bc549055e169400c802b048607dc15d84951cde125c2e283d500ee01d426387cd03e224fc42784b1045a37a224bc5490b4a1f2c41b85c7070e1334406855710710b363d3877f0f5e169415882cd057612542e38077002625342ed87ad0a922512166c07100e603d40be41658056082c4918165059a125c38b80f70efd125e4a68029003203fc05185e90156125c38987190e4e04ec392874d0e1e1d243a284a3038e24323a6c0731b160874641474980e61c3c3a284891b811d1616282150a711c3e0388073193631941628161193e0d2464c449781ee1e6c1b18788859b00a400c80ff03521d14362875082cb00a400c80ff124601d403981650e761cfc387873705660aec333866b0e920acc16641a9929a1d34251874909a61d3a0b2c94d0052))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a14511832113d9312621e82fc988b33dc6b0815b1ac9261e0f889c69277261c0f8893a98871d3405a4c318076193a146c1a50bd630c4146482b905604c40928daa9883310409881251b4931066218c8a8f1b3104098878c9887049c66d4c419972049c6434c3f81ba043261ec0dd028130ee184817a922312dc675428d8bd60a3403c8c05034a13fc25084a3122130be2058c2e987310ec22f4c37875200c407f4c358916126a1dcc3c107710a362f581a5051a30c623e84fe98570dac21783ae985300dc327428d82c20a3461884810942128c615878918520e8455a4c2b986212042508c2a9867029c059845e986306942f5847709fd30ae0d285eb185630b625184fe985730ac2098a9100fe30b44b14c2f88762dea616c559156930ae0d285eb0a0130a64b1807f1521309e03f888a86030acc1804c0d8fbe303463d4c2580da01ac68d461787d6185a281c5e70a0507860f0820a980f11041bd811a83fb01440fe46cd89c2050476c86cc905b38c423f44df89be0b02370c40d0dc1189625b8dba810f0dac217805b00de062c1618f83021e3c4437583dd0c4a04ec04341598072036c0ac80c110330504603864e902b064c2448bec901710d430e4809885e0dac1d8422989de062411445bf8126007c1ad434d807216fa1a2c34d068a176a2f2c1930bc91ffe067843b081a024c00f83608fbf04ac0928d568f83318c10e8d0e8f473094347478d824a3672203c5590ec102c620380b1105a12943ff47338e6602c2203c4071cfe2062203c0b1080e1e8c2d28809103211b437286a11d020e0c1e987df102a171c1dfc551077d101e40c80b101ea13643c6846d09b20c8c1e986e507061f0415882bb0ffe19b474083f9080e202a612c67b10630ac41804819816220c426c84d710311cce39984d90e451ffe3ff84d9101121ee15f82f2905b21ec26c882c9093124c702406180c2017c02e85b11806167c17640b18162212402f80610a55308e292820c865b06341964c21811e194a51dc5eb147526062ab89808cf3133433c481f8ab2207a530c5c114c1307e2d289c68723172462a83911cd6004a082c0570209307602b8ef28c5f033c31742a3854602d260dc4c9070d306625084fe941f034c7ac463f941e18fc7b74b9d973a2f9a60bc54b0aa22b3a60acd8519c204846d54c13862e200a608c07100ee1082607c507072e144a606c12b023e322a605cec50025301e76c8604980b0c240e0817e912b0c5c44a4c038b6214b2600c46d08e239e24a5c3590025207e28481f30a2907a60f482408daf08b412843418dae0d02088c1111952207c63e423d8592252c11e4bf985622fe25ffc3a1084517be26685ee94c3171c2e18a6097fb0e5c237848297eb01dc5fa4bfb97f638646a182491be92fee5fd8245049a34ea5fdcd29048e37aa5fcc31706012f1e0a58bc69113176c444817a97ef08b417f494b9d4a252c12380de8beb010c2fa4671805e19c25fac37500692fc61ac850706ea14625f5cbeb1ada32040928d5c97df002425a4bed81b204325f5cbe9192e04ac6ca4be9823e04846554bcf979e24d257fc033005e172473c8eb301661b4e36980128a430ba429082e495bb2b9456e84d915fd17f62fe82b89443288457746bf8b521afa5f3c31706812f961f3841a97c7389c2f18e2c97c305241954ba19742361a5efc5b110a6168a5eec0390c9d2f6e2aa8256908707c456a47af908632cc3d78ddc97b307c41b74bd785d22f5607785a2979f264411689ce90a70ad4429437980960de2421c843179d214e15b80349087087c1098cc09063214c42184d310612f4e718803501f6120220fc08f083d2f462d082e48d1716943454ba1974236b2459c31111652e860908ce691b32e8447184dd11b12f3e6fd87af19a5003602d800c979b13043844bcb8b5e2f22073c0e701d2168a5e4c2b705c92f165e28dfb043a334a593c36f062e2c9a5e3c47506552f1610d8bc3844a33025e0cac109ba2a7a5dfc5eb038213fa5ddc39908aa121427d85d5084605d427e4bb988de0e4c23f4bb791d6132446a4bb58b520c6c2b0829d10052ece5be86b8976316b4032c5e700c9281e2858a06975f2bfc5728b1e95ef134c57b44bf897e1a3a5d5ca1d08992ea6259860c969f2be45a78b16974f04cc0bc4ba5967a2c1a5d1c29d068523b6347868891c323b426988e09743135c26c88d6973f158426249778a9625da5cec6fb057509d60308274973703bc7d04b99854225225cbc43b064d2e56755869e9727112c2bd4b2d8ac22cb25c8c5c10b862cc25c7c5050a2d0d0e0d68342971b05e40be80cb01291cbe282872e971716a426149c5853609424dec297067d22ae0388077014602b445549b7822e0b8a4dac47f0baa1bb24d6c9ad136e26f426989b4936f136426b89aa935b26dc4d684dd13892e2605180ab0396250a5c3c0a910c52e162d28e76970305e40be80cb03952cfe59f842096ff0e845bdc37506b52d962a58b6496f317a41b14a7189b229c25bac59308ee16d2401c80309852dce0f882b896e308245b7c52d0a522c362228e5e9603155c5804af1961a134c5784b6d83ba07da5b4c55707421d825a5c1f116952d9e1de868f06852d962a9897e92ef154c4bb4b63808e02425b0c5570a252d7e2698aa0967b135c59e4b5d8b6214342d14ae589ba) (ReplayFast.packedGroup 6 0x5600780ad005a005472f8bb102350056086877910e2021c18385eb001e0eac056887f0ada15841c880150bb5043604387dd10e221fc0b28757015a01d4039822d0ac215b44b48dc8810f02ac19a87f9010e1f72082c55b1c81021e43885c3010e02b403b807310fe15b42b08317188e38bc6e581050e0e0ef425883291081041637885a7105d021e2a5887080430ac45ce400f810e028c007810d02ba008415687268043008408680a3054a088c112805500ee01c4033801900ea00ac03981f7020a37b46f98db71be2349c6f382d705a610bc1b580b91b3637bc1d7818b050e17ea0aec223044a00842d7810d0146006403a802b00e6175c2db815d03520a940fb81051b6e379c16982fb1bdd06a62d785d70b6e089410e80ab014601c4014801900e60c2c07f81c503de098c18981a90e261cdc0d38d671a4a057c6d941a98b6a08940d48019005203fc2da822b034e03dc6b343138156028c0e28019005203fc03880730f0e1d0c38d80f7188a359c16b87de83df02ac05181c5003200a407f822300e201cc0f787870e861c6c07b870f1abd07be00c802901fe088c038807303de1c4c39b81a71a4636bc0af8d6283df16d411181a9003200a407f85b503de08ae252872083df069c07b8d6282bb088c11280ab014600a400c815d06161eec3c1871901fe071439f81a701ee359c1318d6282bb088c1128055014601dc0388067003201d40158073054a07dc0828db71be2349c6f38df305ae0b4c217836b017200dc6cd8def0fb2062c06e8765050e08ac2fc4021821a0bc401041058146006401582a503ee040a010c021015602b40518c4300ee01c4033802900ea01cc08e821d1bf236847038d2d1b7604147024135855a2f12086c7490e75040e10e82250446376a007c7dd001e040c0b2885110e2170c043822300560434106854b10ba201c58087a1102616942f7410d810e08744388103021a219c2d887ad10b9043602a80ad01560084051807700e201d40398c43124605747038d2d1b7638146fc8da1017200dc217836b046208bc50141038ff2003c4388087044a0154051807700e2019c03a810d0fba040c1528779045a38547098d331c2210bc1b580b9062a0c4c783410381460ab41858102821b02ac19a410380e201d413b80158ab22172007c7dd10e2021c1118225043a003c0158015041a082c42e8a11020604d409b87790a9e1b5c3308e6f021904de2ac8788826b1fe43d0836f0cd21a3c09a8137149221fa09bc2fb067d04d6593887e82071d5c0818850821b0dbc3d04103899e21c448e854b0abe171c40383ad160217fc5c98812802b1d5c081810d002a01c4014807500e636e46958dd902be25c46bb410d80ee01c401480731bc234c46df815f12e235fa081c071005201cc6978dbd1bbe057c4b88d7c802b021c0388073002a25a468c401586d610bc118822d045e01540558067005201cc05c8037021a32640f780850c22181c00a8c290206045c6c5410d826a04dc2fc40878a8e15bc043810d10ce16bc23287490e9a1cb62ab872c8e9b02b405184610fea212c40782a108963362396c8ab07363042386c77d0ee2135c3b6456f8a8e021c05182ad0e92219a2a3c087021a325c50840878e76237404343e3925631d2043c08701561cec19842cd80e201d405ecc69017a319c1228c6a817b091c1248cb0810f043403b807100ce01d403982cd0a8e1c343db88710ff2248c3ee83e30622327c6678c6d19ca3354647822f045a08c405e842f06d6062c06e8087058217e41ec8eeb00fa05022a3c10d059a151c3fa802b0a0a16b45a84547821a151c056857110da1ec44328561063633a22a3c0ad0ada2ba21f1c07500e633444888ca0859b01c403a82cd0ab20c1c13b410d87c60434055886710da1f543a483350fea0c5c00c802b041a07ec6618217196914f63e68cac87c704340558029003200ac1f187b10e5a04740fd88270212085c64343e3815a15bc015820f00ee331c03a8865197a14f4665410d821a20fc249882285bf056c0d8410d87c6043405680ab005204742d882df10190f8e41f807700e6320c64984b7086a0dac1f183dd0d563c141d743e380ee324c0398c83096e01c463183fd192a253c03b8c9300e2318c05680a3005a00641fa83ff19220ea45d88460821b21743e885ad015a1d344064105831603741b5842f092612dc32c854707c61a7c3518ed916fa396c3cb814107ba0434117823100f601f408247d18e92216c43087d1062e1fc242dc019005607ec65a80a304420ab466a477380e201d4138885b0ee608b43e84c6998d232bc1268ccc92230bec671483f80e6328403a8cd100ee33ac056856d19da2444194883e99330f644a7483f8a7a20fa64bc0ad0ad90e962ab83a484070e8410189808ca711cc191439387260f9c3294c8187ca0c8a53ec559074e29f263dc50903e62602639cc0f167d319626783bc8f470c5c3d18be698bf3b2c3604c39881a033c61c4c5d89ce118262dc4150cc531660628fbe98af154456148e191b223844794305856208b41824c558b8e390a5ebc2e505d206845eb811698a7156428a4c51874211fa0d9c4f1036509f602a80c304fa0b02627c5c90bb53136027847e98970c8415982fe97a3155c28d4a8581ca03a41954a0f80ea283a1c0c3e70701288e2c98bd093db)) (q (ReplayFast.packedGroup 6 0x48c63e421d8ab6117a02cc05f00b107f6415836283bf156428c41d983be2d2a06ec0dd0bc105061168c4a821f156c20f410b8b3e1644172403b8856065425a400d83fa0e4418d83211145002e184835e800b10ac05f83fd096e050431d8eeb021e184c1ee800501050026064862680070024630800319ee09fc1458285042a33ec67f8cf919ea33f41a3870e8007002c67980090006028c630800d0a7e33fc39f8d0704660a0a005c00b000500260858cfb18c2086467b810b19f60024630803b0a79042e004800301aa1d9201dc1d918c208343ab8003001a03542168d071a1610a42928d0280130024390853f19ed002e3f180d10add00266308289050633fc3908cf70076002400082bf021633bc0c88003016e31840058cfb01a233cc09288690c9d002e01d806b19e2002415f810b19de000c630800b001a15e43f18cf3067a1c3459a403b857e042c6778191000602dc6308055096a3c243238efb043a00ec3ab421d821633bc0c8800318c2002c0068d070fc603546798cfb05d60cf4678870d062901660ec83768077000c63080d10075000e38c800319f500ee1198cf280073184001805f0511000e0078c61001600345b58003043a088c01d8cf719ea33f42758e9303b20b6416b8bbd084a0b4402c83771a02098c6818657046e394c67942639a0233fc6858441087a0edc20e831304c5078e0f1820c8007003c00680b5000600ee630821d044633dc3738cf48007003400780631a0e31842218d05088a340c4f18f950c16147c3908cf70a46000c39b864f19de33f4729856c800731840058b6b000600f401d8d0119ea3a4c0ec8377057e0b7438942c58852174a11bc1250d8908ce67e82bf05ae0b4c677823319fd01661628cef001e016467d851f1a0e003411b8d03018233cc05b83370396124c3918e3511810cde02c8cfb018217bc67942c5818233cc02c8cfb0a3e341c00688250bde3c8a085c00b0e99018e06a8f588017042c681843500160cdc0858d0301ae018c677800b0326124c21985471e51002e005874319ed002e0318cef058a042c681806319de064c249843301ae0cdc0058f2886630d2c1984547805e01b42a343378216340c0318cef01ae008c014800d016e147c05a8d070876196468242c599fa0b1467f82bf001a1db467d8347066d1db610c8c608217318408582bf005e082c14447658856341a2b6c12519e5042e085843d1a0e11142b6410b98c21c8467b810b0eaf089467d410b805e00343ab806319de10cc06b80230052003405a80b701a231846798125030a042c60e8e5b000218243274757885a308c6854743805e1d0a0a2c145095618da031c06319ee1c8610e8c608a8f090467c40638a8e018a389c65919dd10ce219802f048233e41438cff0a7f1c84389443399ee0a1459b8cf8885b10b421b84331a0e340c6828077046d08ce0c880570a3e04943ab87650c06181c765896f02160024008828f1a1608cc29f8d028ecb147c32747578322015c28f8001000a000c01d810b19ea18c477d86e71f2a14fc68185251a160a3e216828f1e111d3600681168e7703042f2c1310c9d147e0628c6087df18c41f7849a801b31840068289843a33da02cc0c318c10036630800d0e6e33ba006c283057e31840068059024a342c679874d032e07643d98c231a06179424984350c623e541034283841607643a68c60801b31840538223044a33d467e8cfb1d260b5c1698cef001a3944679425986fa120a02cccfd043a33dc02c8cef05ae1cea080c3c505ed01660928cf300b233f2079c493040d0166053857500b100360068f491a15003663080c1020233c421c828319fe060405780ab00aa2dac1118cf519fa0764749800d0dce0afc16c82d11a06147c2d180f306ee34047df886b17de180a006c0c10302029c2498435001a0a041438cfb19f2068e12c82a882030694080813303450a0e6308289050633e467d8ee30e9b088c67a4743857e082a08ec1a102391cfe140828f19f6342c06a843f09d51cee105802f1f411cde1118cf519fa0b5c749472781a204e202cce5119f5002e004800b00b11c861118c608e3703b45ea4719844a3182389ccfd177a33d2387c259054d1c360ab814c86ef0ddc3bb46c599fa0b5c67745ef86a633f22b7c57919f515b62b98d0a8a8f0b5c67e453d843e33d2258c6b51061125e1328378885f26f437d8b72875f2b44540431193da29741888a1a875727b418d831713b90e460fe88b3117907f60fe88a086c7375c65481291b250ca6094812f0262353a18ac0c11e59091618a8249048a344a18acd0d048e366a189c3131b120ffc683431388020fdc68242cd86ce1c1213bc0b9114d098e2f18a928457111408d422180220ec210bc221043a085c65942219bba088c66041fd912a225a0f7c7c50f9506a610b821d197505760ae8dcd043a328a0aec223042e3292015c02b0f6903c6078814c805700ac10d8c7882070574081853c82bb08841118217197d043618b8c5480eb155c1d08c10805b1284362401989421202007c00f002b253c007801510a2135c43f400f801e02b40168019023500ae10e82251af10066056802d001e397c5bc8015014600a400c894d06c612942ea85d7171203fc3628485055a01c403a802b04ee1c340fe82cd00ea125c3b982251bcd021e12482471ae5) (ReplayFast.packedGroup 6 0x2a1438b465b9216133c4fb465994ca112c53445dd8f1a17746e781291b1d18ee0f8899e8bbb1e3465145cd9cf230ea2b3c4c71515017e185805e81cf0abc3c14017802e039a281c0170d0511d600b87f0883f005c23a42df802e0b7a1f1c0170cb10e9600b86e680c7005c031434b802e2f7a1a3c0170d490b8e00b882c8547005c507428d802e0a8a124c01717e9085600b8bd283a3005c429415d802e0e920aac0170d3502d600b80b4806b005c01a414d802e38c209ac1ab117102c60d380f7121902be00b80b318661b1a030c55b0ded017e2ad808f04f101760e08c3a8083170c2e08abe804f1eec54f4025808209240e880810cb6159a011c71b022d005e030801701621cac38e401780c202bc09a85e90b6a164c0588025004e017c02e8023002e11fc24080ff06122ccc0e08503020605742e6828d083e1f02057c0b109460182012c13500c217a40124061900a01840584025802e00940a681f6814b155c31d406180be009400b806103ee209a030c135004e1e2409a80af014a15640aa834700c22c820aac1350bd6053402f8102829b04d41838027002e009447f40a5826a17ac013805f002e009405283070bb615640a6880a814b029402f8017004a0aa40fb87ae829b017c1338216815f1eac0578739026a070402e82f30e2a12840fe40af87c61ca42ee82e3026a0d2c1f180170046055c07f805d029a02bc4068d5118ee0d4c0928d62829b03dc4e340af802e04d40ab8027014a02bc0aa8092815f008c0ab80af029a005c09a802302ae03fc001805f004a0904138835304290f8e00b802302ae1f9210acc45042a0f8a1a5c0170046055c07f8025005a07ea171c2e30bba009400b8135004e04dc0fd42e382ae1eac171871502ae0174011801701fe128411942e3900e017c09a805d0046005c171834b01fe04443984827814a0aa408145dd80be029415485dd0205203602f8d6f18ee08646b947ab90f612843d547e581fe00b23d5c731026a005c02e8233004607f40e080fe8e6708546cf42a5817a2fec0948244826b009400b813500be029415281f702050ab623284a31329057602f815c826b017c05282ad0e6604d43f2805d05421eac17a882703de20346204827804e02bc05281cb102607123d5c05f014a0ab43d581028e671ccc38e88270e572ec4395482b8ab23902413c2f5026920962ac84f89047171460d48158616023c2ad827a90270c2c2ac8b3281330264327480f831206c2406c4a30161202e0fd87ae8fcb1f9409ac0a500be04d2403c05f0f5d1f9605887e505e91fce10f8cc88fcb1f945d887f2859f080416746458aae0e8432247f9873a12944da85b48feb164c2528e8a81cf039c23d82de8fe301cc52c47e380d201bc68f4085884e0ff42268a1d01091f7e036806900de34e23eec4a109091a0e7188482865b063419682fb0d063b640a1447588ea11cc01a435b88860d6a2b4c06b0ad11f6624487128fab067c07847d3814e02cc23147d189ae2d7a043c08700051f361998e248f970e345f247c59cba1c4a3ddcab1093223323dbc4eb165d1ed603680691a6d1ece221879a8f6311c407f479798a216744c041df8a0a077a3c3cc7f0252356a093c12718e11e0e2a58b848517023407f428785160a1c6fc411d81da04723becadd162502ee0c180ba82b3060c0ac434d807a0d32079c43501e5194e1f386528ef3152c5cf46d78a9e1b5a13ec06d04f91dde2508bba8ee70664791423d9da608f23b8c0b918511b8621d86e08edb048c40a4765890e202a3abc5e715110b660ba82d885bb05ac16e474d80d23092296c19d1d2d0be62c785970ad60be42964743819e316a39fc12317d11aa626686a88e6f0ad45ae472f86e60962391ca951552136455147218b4a26ea38cc0cb13e10b7e0268e7a817702ec16f471781fe013c3724713831630fa387c43107ee13c44ed8bb30ac50ea60258375081e0ea2386c05d00e6067471a46e7833e27a2362c4a30cbf179c27d465981fa03ec503463b8736106a313c2a116cd14964e889b10a4a13644e0461787a61a82180c3010bf704cc34e45ef8522002a2f0c3d10bbe0f3a2e9c4a51d0514964e78525139e01944d1456f8566263a2b6c4a30901151e07a8ba68a7f0bdc0a3453d8a0a2602292c5ad1395148e3728c2f0d41147e2a9838689df154c4e244eb8ac22caa22bc55707ce0e5421043b789ea115a122c3b7048a3442262c0d10395117e26286690d1e117c49c84eb12920a8419f831b12c913ae4ae895f0bd216b42da847d171d1316499845f0e2e24e222fc45f0b5e257428a85170baa11f42da445f8b3e165c2ce895d0e5e257a0f1c1e305d110de6e98da1024a3302219c4a31ccd10b602183850c2e020a166c05b0599107e092812718dd06160c281b082b304ac0ac441d87362f420a9c32302a50ede03c82451b3209346d14391817e00dc32f89e286ef10d427784870762317c24d436388760d821a6c2291e661cea19bc0db06990c5621887d2862705ec023817885d70134024817c85cb131448282fe829f03940a742dd81ca065c0a742d981960b5e023809285a3163c0aa42cd859a10dc2fd42898b4a390a0d4c1a91996088c6f2428589a20f52141c031003e03fa13fc9750896259a131c455084508de56c84d915f508ce60a82331ab204bc64642338252))) (q (q (ReplayFast.packedGroup 6 0x16b428289f50a522a84157820105960c8451542cb8b520ed41654471953a266c1508aa11532141451586f703ea07b4629895683eb07c40ebc6d703ae2f6202cc46f0b2616742728b6f08e216842cc85b5090a175402c852e83e707d40f98034905b03644ef478785e216bc17a4423905a193a1d5c5d5084504b609683ab15d9017603c805c8def0a8437d4457811e115c236880d18f61bda39fc5eb04691cce2d2896c883712843774329911608b445842eb84ce2ecc4ed42e98802393c1624267884e0fdc2b142218966276a10cc96f1d96124c21a822113cd084e13782ea825b0eac432411f823e04b410c82131156122c6444219996e122c643412d90ae087c10c8876824f2fac19481270e7e04b464241278652049c63a425191e6227418d88b6823f047c2458d9b0e66322a10dc267054d07be14b825082472e843c3812f0246323a0bec17f083605f208fc8ab1be100ae44b802b03de089410d811f191103f614180ff03a20ba2029c0fd00a524162c989048e4b10d470245098a1224ac39247e5873a1f942894959894a39f24a7c81f006a07d40ae45098ab214240f985189257167453e814c898b1724030441b832e13121ddcc0718920eec20d47838996134458287831595248e2a989348e5711b4395491d87422f42395c5c916aa2db2290c72b0fc909362d88520810f38e460040038006021c1268d808e5f0a0c39747318cda199c0ea8f2504ae1cc44184913827626ea488cbcb136d243658c84cd15990e7e07e839e920b16742d08bd687472ee410a83a301fa1212029c3a300a521a64348b3091ff2c7c2668ad28a432d3407185208e53158429242e38e520b8a3d8ce810f621bba2ebc5d717010d76334867b0a8d098e1cc826286730ce41ae48eb9e92018c5f9810e8ff3163c2ed471d80662b6a2a3cf6f0a8e20c2122c46d048908f611e871d1cf11fd622a8a3e870f17041c347f389021c5c61b847e8f170e843f947158bd61e2a272c7f50ff1042e1d0810a856f153c272409d856e0272104c4d50411070e05181c282cf132c0b345a3917a168a341c5eb0e290fa63418e7e848b05941f4824491bb0a6c12b48c18ab214ba067c30b019d22fe2e4894d08da0d2a042c0bf01091f962ce87e509051c7638e850a847b0704184823c8a2b14542cb85da8b9b2fc4009450b8382142c2e6450f94fa143a45ec39d171d22ce2f58c4e9157215c662821319ad12fe15088aa84a3094425f89bc849f12fc12742eb85d62e3237ec0490df922ae14d89508da31b4448d84c912251b4626884cb158d02463688090914f154c2a889669147152c59248a19242133c58a489f924a1344566439f873e1b5244bcc0d1ace329c0908d90912b021c6b843cb8796106a43fc1ad034e247a122cbe1016902f61228121017921ee380869c883f253420f832a90db17142e38a4c90d32c7426c8af290cb227c583486182ea108242dc357187508de42d823715e1216e11b8b1a90a72b745d78af70ef9214603f8bda909f3a940f5484b887a118a420ca9108962ac241fc8bf08962312417c8df11d6137448047f388fe01d40a647d19c1604a46d047238e46213c65c82191be91c8e6ff87f31bc519d633a87230fa22aca416c039006e000a281c0c10369033e2e487448123080c03a83a10aae2ff459f80490a0631ec04880a9019e18dc73646538ca60742413cc070835203610183a118f607d428143cb980e0f2a405ca251029201e1d0893e900b0e7425447f1848209e23f2c0fd01f60d1a3f1c203130203f407d8075068d1f0610c8e1c849324fc124810e8f770df423f41b3819206ca0aec15d06bf141c1af47ad80d61f8a08ec2db02391a4e2e186928d9b063c36647ab8aae31ca1c8c3fd07210cde0978336801306240044005831e00120d9c18903651d562e38754809f007c046804f167d022e379869c80a7022c029450b838230140728c3a876b2f3437843818a160ed41c68473070109ce2ea85d704e51bf613286fc8f2b3e847c4847109010f461cc83d08ddb155c376428b8732156c74086ef1d0611bc238828b167d1e361cc842287572cf45a7431187560c4211bc23709ae2b7a3c5c1bb0a011e265a187948f071284741420d8742083239cc95509922562398c13300f230ea38ace7106f23012287c39704290826282800f181e082428944778a1e11da1afc39516c1070e14681c3060e0d7a322c049009a05fa2cfc5050f5a0dcc5b7420d8aae19145e880fb0419139611683050f1613920f1c5eb1c7d042e5b086450b22167c2cb859d03c6038c08b81a10215168e28285b1001e14545c785d1074e0e5c5b8871a84132dbc1048505074e1c6a28dc51b041b303c00785130b3a165c2c8871482171424106810a88ef11dc2d1451b801e146c28a872b874e0d1a376c3a10dda3142394c38f04291c7600d8094847b0c4c04a8c3a82270d84019823e813b16c417381130139031e063823c8e3705341a541259b52049466f4717989a120238ac2df09051a9e1cf86a68df70dbc37d861487d30c8c6408a3b07d22d1a383c20918051bde59d86e781f600d201dc28100750ba607182e8865f0cbc05a46c7955e133454746758e46135c26e8a968603023c0bd42b385660c844c786750cf60c02352ca2f099a28a2005c5eb0382002a34dc7070de1059e0b384ba8d07) (ReplayFast.packedGroup 6 0x2a41fa84010491043e7cb8da08013330400482051c1210ac05b810f0d7611341fa83fd0802381c701837506b5043e0d280a703c903ce23e8e0280130814704842b016e38341808dfb01a2374c66080091c0e0ff422680f30d75002670683011bf6034402d810f0011079630381e4821f0c046fd80d11ba6062466082051c1210ac05b80a90aca0ba470180f30d761b3c22684e307ea12ac3cd40f3814e3c1430380f30ee2043c6d040099ba601a41028e09014e002430181e8860308142bb8e0884932dec701405780ae04fe696809f819a09246fd405780ae330404f80b7049237ec0688dd3027e35ec095816105ff183c3b8413f827e381c04f82051c1210ac05b80a91812374c17f86030c12182c0e683db07da11341fa84011c96380c25584e30aca301c3328e0d0a3a382c25e822902b636ea17fc0a706021dc209fc2051c1210ac05382ff0d761ae430386eb178637ec06680d11a5a374c66083fd13b204fc3b8430186e210da17fc2051c1202dc22683fd05fd015e1028e0900ae0bfe69680cd058715e46fd400180aa1aec35b8607001200043274249840a15e47044057840a382421580b7015201a41248da100ae064c25a82c30d6e0fc422683f508020ff47018e071c9612ac270848905cb199470542498152028c1248dd30e4e089a169c56904971ea46dd4085998200dc6fd82051c120214121824703de1eba124c069040a38242158249001201546604249840a382405b80a90c061adc22684011c0619947058cc1006e179211dc5771bf5089e5e18dfa840b330406a81f3844a37ea0f7c23b1bf107a66608dd303cb1dc40aec437021f04ac08741419b761ea46d0413f886e043e1b88d7a81a711f46bd40c79ba6330421b812b040a35ea056c5610b960bfc17284ad0b0a1c2c37840138b2e00cc2ac835f18a6144c1cd8013127a10541648579058d004e2e485970b1e004c73586370886149c50a813e8027031c009403380661be4185830101ca01cc0ae80330df20c2c18080e500e60d7c0f94033815a034c0198031003e0e541248c2109ea0dfc23f40d3815a023c1858559100e114427c8f770da502b605687a701a60d7c0f240d3821e034c0a041e58e5a079405687a7178e18da0f2c0ad03e6202a0f1cb091d1102b60f18077014602b40b2814083c70d7c185894f03c61be4072830083c715640db81e30eb618b41ab8353051a23ac2c78597027e302c2db84410a4e1eda0f1c55903d105060878c210736118a015c02b14b5017e2f6810480572cbc4e6802b15060c5c02f829102820dbc59385391cde089c09981ef159a078c3ad81e48283017c0158a8303c605040f2c29d12f9050602f81ed052220540a0405f80562a0c18b833f095e017a0a0c02b15060c5c0f1830b05a6050425784ad17ce06942a3414180562a0c18b870b09d6050202fc5a500562a0c18b85c7067e1bec34781ed0cd219ec7b785f7106203d4113813303ca0f54125897d00be2b342a68b2a80bf017c0f141e583da07941018b2083cb2b3426481e485a72b340158a83062e27343338e6f1e4a20c409981ef939a16942a8882303cb1a7458541e380562a0c18b89cd124a02c447c41419442130a015ca5b02822c8428a8559060e078c49281ef0b8e00ac50c8b2f05a607920f1c9cd165e2cac0158a19064216940a08b210ab2171c43384eb0ad6152c52a81e503c6243458c8457098e2c2a15bc553056d14562d289cc86270e842ab851b0ce2247215bcb4b03e219b40ea88dc83cb16a419084eb0c0105064be802b14322cac52d8b2f0f6e02562d48140805700ac169809503ca25f458c8a5b139a3dbc3338f250cda0fec15885c7170a131c5858b2b0f6e0ada0f2c09516320b4c0158a5b0626273415885c710ce2e14263890d1616115c590409580562c8418989cd165602544be85590a2902561898a5b1ede079404a451583c615ac3db813e85a7152c595402b80562c641698b0b09a62bba169c02b01ea1b5473f84a9073a2c82015c31301ea23e418485eb038230140bc87a90a2a2c2c62786d50096106437f811100560b4c005451595de137459743138a2a2b342a88a5b139a0ac444f89250b8e0c4a277c1f109dd145652d8b2b0a2a25f416589cc8a2b24944e68a5b05622cac2e383070ab6152c0f78313970a03dc47c41ef899e132c58c88b3161506f618b81ee812b0ac4116830505fe04cc187800b03820c240bd80cd062617ac28a8095164208d452d81bd1f1e0bec06f451580160704184817b0bd6099413585151641157e2a58551151d047e08f87228a530da41ff83151752020a05ec6a70dcd000e05e80031129007600e862289d30d1c5b041f78c8a07da242c98712f111c601982f98b2e163c10582f9027e14a450a440389ba08021a0c98f09821a441a043b589b20802192c5ad0b6d0bbe28285ad1d262dba0d4ca150351080654d820115310b2e14d81f48403266c2828aa10596255c62981ed04022a7c3a48a670dee28aa165caa10402266c14d81f1153e1d2453386fb14550806100855f10021ff402089f50596255c2a9829b133616940f88b4b0cda199c24a81d50bfe38cc12b8aa10b52130c1ea857b064a0654215840309d202fc72642cb8ab21414289881f153e16b4105859e8283050419088ae840311c45338a9d13362a7c54c874f05de)) (q (ReplayFast.packedGroup 6 0xa1c0318e0d032a0b3200dc0ff01d211fa003ccc1000a3824014840d1c0e105c1fa80251ba6006c0b68dbb02ea35ec06d8157181204840978da11c161dcc0c783450c5a38046fd8431096e0a04061800680532f1437e82168037001470480251ba60024660801b038e13d470587d1025e00bc6bd401b998201540028e090e86380c0128dd3181206040cb819b033236ec7008da100d604846bd863305b237ec1fa840d01860a047038369086214cc18a40058012015c0128dd3010a006c00281c4803700a470280251ba606646d0849319821f442508200800b021402b8005004a374c0dd8cc101463b943568d7b0036048408b8da08147302400480251ba6001402b8085037617ac1378a0104d61eba042c0291c0a00946e9800900ae071c0cc8da10926065c6dd806b033638040c081c90852016c0028c09198203140908d7b0c7237ec1408f091e0a081a02bc005004a374c0048c0902ea35ec66081211b42066402b81cb010a3cc44828482810b3024042862d1789021602580090109015e00280251ba605d46bd8cc1025e382c0bb8009181213dc2ed80571c06012c042c58d08321bfc3d74057800a00946e9816d1b7605d46bd8cc1025e382c27b84e700ae381c25b82ea80af30240128dd3000a05dc2ed8cc1018a05d46bd816d1b76036c0ab80291c0a10a402d84110d0a084c6fc87af0c6a3b14700402f808e39a2014c005004a374c0148d7b02ea0b0c49e8216805333040128dd3024236847cc8031005208ac0404029804a374c66081211b42066479880ed1812241428e8080800b00146d080571c06034c6604005858634b405f80251ba606647cb8f31022e1ea46bd82bf005e36ec0af80051c0a016c66080290402063c04282e101563802042cec5179102062b98e0c8053001470280251ba63e5c6bd8d2d0f5236ec0af82c30332045c0148f3100120e4470380810a5600ac5238643122100160128dd31f2e35ec69687a91b76057c0cc811701ae015c701800507860214705400585ee00147034085825e3302040c443027101c670587d1025e3e5c6bd40579a5a089c0128dd3198201547628057144a00946e9835106ae090c324860d1c0210ac6048071050e09742ed40719c0202fc03484b5032206340a0405780120aa201dcf991b41009666081a5025604c421b8d7b1c16038c012803b1f42045c3d4824d016636ec2ef8c0705fa380c70383c5096e1c3c704403b834a04c4705812b1af610dc07180c11c0a01c46dd8085007611f434e8e03007a0d9c07f8283008e34b40ad8529085a100470383f506c6382201dc1a101c611f47018fa1057e288c5f08e0506ce00f40ab81a11c0202cc6dd87250312030402a81a5007634b40bd80810a5210b418580571c0e0fd4089403b82ae068470081890182015405180570076076c3d7825b1e81028e7028367007a187434f83d7071102160d2815c80e306943d48436804b06940988e0b025635ec21b80c10b4216540388d2d006e028c15f82db056a380423e8e03004a3814392824b031203040ad8e0100aa0214055c24100af37e41438056804b038c60481170f5202ac6dd815b0a52381c1bd82df1bba09040128df8814706940958d7b1f1210da042c0f30103380401b806900aa002430e869f1e0a1bac78480810502090c1548dfa80e306940958d7b086e030402a81b31f1206746dd806b0342380402380710312038c15f82b503a203fc1b28157083e00ec6fc828705f6015c51e84b71c0e0dec70287251105015e17d806b027a0bec0358143065a3bac26f403b847e096c07840098146029c004859500ae374c01d8d2d198202140ab80b70256031c6bd804701f902de01d8d2d198203346fd80571ba6081470480b701a237e406580f184be1eba068c18909e210ac13e83db054206d2065c00903ce08fa042c03b019634b201dc0571ba6081470484f1085602dc068844d0d721bac01d8083006e330201dc0f11af6015c6e9803b014e055c0ad808481a30814704840101a2380a078c2051c12015c6e984f1085602dc01f8161039a380c0688bab0105034601d82051c1202a41fa83fd0f36381a01dc4ab0d3a00ec0ab8009014e03c201dc2051c1210ac00480b7019634b4034811d1ba603446608dfb00aa00dc09f80ed1b4207cc61e8dbb03ca07bc0408e01007618320f9c03700aa01a4775861305820a4c04041ef81a237ec66080090faa07940b58545024235ea076c0ed1f3104fe004818f032606546dd8da11c020b6c380411d819634b41028e090856002405b81a509e2062409f8e01023a36840e68e0303de13841f88651086e06c20f7c0a9092612241728e04839b10045d585f4827f06241028e0909e2069400480b7014e04fc0d881b3886e03b408b413f8312081470484f10856191c0e684e30bc63d2c70640cb840a38242158009016e03340658cc11bf6374c02a813f023a380419e828103660b4c323413f840a38240658dd309e202dc6d08437030a192c303813e83d305646dd40d381a61f420f2c243048e3da46fc413f99821dc409f40d38242034a04fc4271c0d02160a78dba801300241028e0909e2374c02bccc101a207ca004c0571c0a027c69680091ba603440f280851c0d079666080d11bf60814704842b016e079422686b90f5e1bac29d8243048e07ba0f2c2051c12) (ReplayFast.packedGroup 6 0xdc705800709ce001424483ef0fb100f602d8037007a1b9416e403d806e382c244805b1c06001c27380051ba6330401e860907be126a01ec03d0e75028e01b8e0b000e139c00280a31b4230d410c86c08147016c01b8e0306ce382c0028f9700e30ddc6e9405b80e2382466080430e8634b402d8e05000a1dc430483df006e382c00384e7000a020e243849a80e3016c70280371c1610a400384e7000a121c24d86c11d96081a02dccc100b60ee4704405b80b634b4003807107fa381c03b8441089200242bc8dfb016a1c545054071800a1dc430583ed0172001c273842b0899016e02180050e86382466080c500b61aec3038c311bba24f45e2405b80861d0c704800905ae001c27380c5010100de07980d1000e33040698d2d006e02e4273800500e2382427a8dd30312016c703843106d20ffc0518dbb018e140c06580830d55032e19d8e0700860f74255814f033e380419e8eb71bf5031e05c8005018d028e0ad852880b7016c06582f680e3032c02d8cc10146109c03840d181a634b402d8cc1000a090c06e8e0901a20f0c13b84011c0503460688e0705ee016a068c0dd1c12330421380d081bb090c00380431982034c696803700b6139c00284f5078a374c0c4861b02b636ec17b85f301ca0df40a940d38012001c0218cc118122d8c16b855b01a6377406e8e0913d609a410f8dfa81bb001c004804305ae2d8c02d8449094211f429f40d3800e002402182d716c6156c6608c0904da27ac704842b01a1016e6608e0500b6382421480d1814603ca02dc0f3000e13d46e981891982030439280cb1c0a016c2738005007a193c30186090c0e08641ed8da10a06186438f8e011e120c7446740cb8942001a051c043000e139c00280a318b212e42b1409f8c96181c62c8cc08087027c70180431a5a05d46e981711b76060c003815709ce0014660803d018206c432586070c9d027e0218d2d02ea374c0b88dbb0306055c003809f077233042738005018206c432583db0c0e032c6188ddc81970de424b825f1bf637e4392827c813f33040218d2d02ea374c0b88dbb0306001c273800502ae382406481b10ca20fb432586071862377404086fd178902061fa840f013e1132021c0811ba633040218e03019611f470540cb82ae00143b8860907b608a2040c0431c06055c003816b1b76043c002818b010213d470587d90c563b6461e84ab096e39147034081998238240c58037000a02dc3b883f507fa180c70380a1187a12ac3d980808087010c05c8cc0818f192c041c6071f7d010e0218e0b000e055c27380051982188470484f51ba6062417f4043808636840658cc11b76001c27380050ee218241ed80bb1f2e374a021c4890086055c00280c70d46184c3b280831c0a0fd41ff8e071c9612ac0658dbb03160372065c15702d6374c1a68cc0818f055c00384e7000a396c1ed8713030a36ec0b58dd2816f1dc405c861e815733040028771178a085c49e8d2c8003062406480050d761af4000860707b61dc461885031a5a0a546ee893d1bf500a666080050c0e1dc469680291789028e00483f508020b5c69640299312085a003c005014623140038e09005213b470540a38052382c0038e09000a028c055839d09da23ba055ce0b1c12001470186e50792392c70383f709da234a051c029000e0f42014c0071c1211f4701802907ea3304002803d18b218141eb838a80e30bdc703402988fa380c0038e09000a00a40388e0506ce028c660803d106e3162051c47d1c0600242008d2d05b20b5c6e9815702e236ec66081830192001462c860907b6021627881b080e3129423e8e0300e20fdc5a18e0680e3001446a406398b20fdc1b488368053001c7048005107d001e00386a100ad001e00380090051015e00288e0805310ec230401198be1272003c007002200a470283b908fe1b942c985b910a500a60088e0b000a00a46e980571c060d9c1bb40578816381c0148dd30022018c70540298022001c60480290732104c2ed80050012206c0cb88cf0d3a2362014ce0b000a380c37282dd1f2e36ec6d084890f8a1d92008c3f5000a302423e8cc11c0600f400880291c0a211c1f5860b0ee2193c69680c30c6637ea014c3c5087a2bf2008ce03198200a46e9400787ea00240038dd300ae382c00883990816381c031884b1c09018e002836b06ed00466048e0308fe03a44828fa11b42330470583f5007a1cec301860512de0f5c1c280110912150202bc47d1982380c014c0c1005200f4002864f0c0a0f5c42383851c0a0d942f94029807a00141e2864f10723812003c3f5000a001c1cc8e031f2e368401483c51982381401e884704321a5a014c0051d062382003c005000e102c703847b06460b746dd8025896e230a003c5d515fa10ec4308e60800b00946e98cc100e2001c6968cc10172015403480051c1200946e9800909ea00a40e38181033606647008da100ae0f141e38e050e4a380c249836707623c147848281050e37ec0d1821680af00946e98009000a382427a80290fa6071a014c0251ba6001470484f5000e34b46608037017200240ab802908c6116c21e843b087e0fd47028e071c1a020c1b586111e0a1c12017c3b91c0900a60028e09078e380c1e28e05001e00946e980071a5a330405c8069001208946fd8217144a3b140d181b71c02)))) (q (q (q (ReplayFast.packedGroup 6 0x314327860b07da00047038427004a382c276844c8013001c6bd8cc1007200a40088dd30002381c0028c0900c6382421e82231bba00243028771015634b45e281770c5e1bf40e987988013001c6bd80051982000470383690072088c6ee80111ba600241eb8eab070a0fd41ff8d2d1692055c0b680430f8d009600f8cc1005200047038005078a0f0c7048e03018a0fdc1b48106803f00dc70480290076397c00f80071af633040088dd3000a0024604802517ba1dc40618d2d1bf600bc3174025840200047038431007e00947018369000a180c25983dd09ba233a01fc0371c1200a40048080806f000470380251c0633040028036807700947018cc1005200047038005087a382401bcc59006e080430184d30441009601483731cbe2c340088dd30002381c0028c0900761ea40e789051b760c64012403b80520ee47048e0d047636840c98cc1018a383405980550022374c0008e0700de001c6bd80050076180c303896f051e20b470082bf066100ee66080c5014500a6022803b0022374c01481990002381c00280091f32020c07781c71b760c6425b84a1118500ee0088dd30052000470380071af600140ab8cc1007201147cc803b010603bc6dd803f09ea38240c784b7018a2062022c0111ba600a40cc800718123cc44828480807f0cac02b40299b4238140008e07000e35ec0028cc1007200fc0148808807f21246d040298d463e5472d860b01322fb2008c0110052380a008c0011c0e004470484f1000a00dc6604029802200fc6968e0909e203240c48005001200a432586bb00e206c2017c417043a1b62008c01100b6001c6bd802f1c0601140008e070862062403780051982015457a4081887a025a02dccc1013600bc70180011c0e10c4002805b010a020432b8e048103001c6bd8009078a10f4705876d001e368404080b4810b00bc0038e03010a381412c85f2810b001404d80011c0e10c432b40818002381c0ce862501e1016e72d86090136001c6bd802f1c06011402d402f810236ec039802f033a33040008e07000e35ec00280090072030432786031d9602d421e8c2b1c0900be0038d7b000a368466080390182193c3018219005d02060008e07000e35ec25b8159198101c60ab80810cc5010e06d8dba802303046604001800234b40088dd3007f001c6bd8161007d00060088dd30312010c2068e0900e2055c021840d1c1200446e984f1085603241fa844d00023302038c0111ba60324002809f0109010e0088dd30086380c00280711c12032404984250882381432b8cc0812700446e980711c1203240028009031213c404f81b102ae024c00f83610086001c36a409f8086380c002809e80e3004405d8dd28023004400480711a5a028421d840d018d02860218e0300ee00140048e09198201540628c590c06028401d80b71c0a11041bd81391b4202d423a8181033636ec4358e01085615a418f8144816f00140218e03198231643018ecb058900ee0038d7b01ae036401d4071800e010c6bd80711b76057c6608e03008a001405b83f5019501c60218e03000e35ec00280831b42036405c80bf1c0a1c9403840bf8202004205cc0831b42001c6bd80d90086380c00280091c1202e4702844108e902e6214807193ce124c3188f950c39010e00880071af600140218d2d01a638140388e09007e02fc0b0815f1ba636ec66084230c06020c10c8da0810703ac7cc4071802210ec1e380d0808700440038d7b000a0024207804b0126055c660803900e20f1c0218e0880e3012c004840f0126218c0088c09075220ac0388e09087613cc22e40718012103c0258093000e35ec660803902ae0014021c0c50c9e181475580e8802301c46dd80b91a5a382c1e980090106382421d840d01ba3814008815718ba010a008c487000a1d0c70180110ec901c61e980711c12020e66080c5010501c603880071cfd01c605c8d2d081a10ec70580050ffe392c1b0816d1c0a0d9403840b987a6330405c808281bb001c20680ec8107382c70380071af6330401c800501ba3824276842b0c9e180c304860b1d960f7c1f6844d07ea020c0798e030eca03b4702408389da381c002844101063812079ce0b01ba38242768cc1085600140038d7b0072193c30583ed089a0fd473f879a807b33047058e09000e35ec00280390c9e180c4b7876d1b4203c401e83ce81e3001c6bd8199033a07a46e940dd9982002421d80dd08c210ec0038d7b0072001400483f5081a34b405b816102be374c23a8dba81bb33042738e0b000e35ec01c80050c9e18241ef849e807f001c6bd80dd000e35ec01f8005198208e43b840ed9cfe392a074c0f9000e35ec06ec0d901b60502069c3c305ed034620580bb076e374a065c0071af636ec0af8cc1017200140048e030c420cdc7048e0b0876031e27a84608177330421d80071af6002406080bb0c120f6c063815702c216fc69640c788760024230800509ce203a05dc0c10147001c6bd803900b700143274043800e35ec06d8435000a121c36684ab1c8a380c3b28b950f8d00f600780090ae609d4706403798b212e41334007800e00dc01e8da100863e5c27e4043808602ac0518e05087a02ec72f80a31c0a016c01b87ba81770024021800708aa0b5c696860907b600f46d084e7000a3e5c6e980bb0e1a36ea01ec03d1b76) (ReplayFast.packedGroup 6 0x28607c80a08227179c0b684fe8143028425385e70cbe13fc229806702a90286035806900da044c3c2875d0f02028432e8f2506061e92089c11d02261ef208ec7690ec6040c07a86e30ed613743bd411380d601b442140f981f203f4087c4a3009902e659b80b8821b19fc1fd806d10fa01bc359886e821729143cf4107894a0132081c6b5148903e607e804d01f212943de40f981f2040c035806f00da291456a867d0cfe07b473783f907f63dbc33c80f5020e1acc40b820310bd041e0f688110406216207cc06f00da01f442a80f91099040e3d2810189b21e3a07ec06f00da21f43cf886f0fb603e652280f38dd219fa078c06f00d201b435486af0d6503be14680e8809f156c02740eb92262642074cf9b04f5036e5a981fa81ab0f545c2849505620af40f8894680c3228c60b803316c9013608980e91cfa03bc07985e90b6a16b45ba848101f61c5c1c780f901e203bc2f48b750e2e0c242da87f90b2216540798061009a03ac73e835301b603544a1846106da085412e81ea81f303bc2f483090b6a1fe42d685910b2a03cc73e85e10152396406d81eb0f3a040a074ce7d01d203ce07783090bd203cc07c847f0a221b6a07cc5e9124d03ce2f48a2d0bd21c74026883500c22dd424082370d42148c3c440ef87d2018407784e50ce903be1f48061025903a607e85e901b615ac0d440db906a0842030cbbf01d6036c0798e7d0f2a01342f486c300c213fc1a9834f01de1e5441a8825189203a2077c9270fe503a6108811f0ce225c415640db8bd213fc27282ad038203ac1a98e7d176200742a1820f020501360748e7d0bd203ac07980db023a01340228127069e048441a87570aae08d41dd80ee81d303a406d810701d617a43cb8e7d01e60474026804500e203e42ee8353130a04240808d9a81f318ec49940db81e60134022807d093239f409c887b0276042c06d80e9009a03cc07c84d9126d03e607481f901e60134022849901f2043c2ee40f981d203ac02680451cfa0d4c772872303c20a9206dc0eb01d2013402280f31cfa049c086834906a6036c091829b01f104ee1f48139809a26b2074c04d01d213144d640e98bd20b442da404d8bd201343fa80e9009a39f42f480eb01e6047409c80ef128a104c51641398d860132074c04d0d8604e4026845101d104e65df804c823b073c27f41078dda07e2077c2d50532122c14f406185aa122414c404d820e03bc00e80610f1601343cb4061820e03bc00e8e7d1f1204745dc8543027204ec43980610bba07c422f413b823a030a09cc0f301d639f41a98e610416397c08f41078bd20c240838121810604762f489271d01044e2f48a2c821f1364017410d83f235746ba81091275042e18485e905aa08d2083c2350b323142080c29b126503f62f4883481f324bc4988321126d03ce10085e90b6a16b42728ae681e3084408140ef8bd2275a076c29b10a103ae2f485bc81d31cbc72f40dd8f0e119206dcda50242336a06cc29b1731035e2ad808f17722cfa069c0f50159034625385e7019716d43c385bc80370e84048801b0f2d032645888ad09ca030a063c0550951030e06188ca818b026429740c38186221414d804503ea2292061c8cd01861d2404188cd1192026446040c3919222d415088cf010623040f680450df6229201ec54f00790206282808081830c845c540bf8dc6128c372846d0d3a05243c985e70f2205ac44480e50e2e25342e4882b072e0d1c288821508ca16542d685af0422213a05dc5ad08c902e62e481e2816f0e74284409f8bd6027a05ac50d0e0d02b603a880c814f2da408540a38b620822050c5530d31027e05381c281371724238894a81330bbc7478559181d024e04189ff1132010404980990136027c050890b01ee02ac05189388157004c0a840a38b4a147c0f88ae2814300cc49c80a113a9027e4ea809f006624e4050c2cb13f9027e32d84a30dd9026e44c809301320bc419289fa8133169402085e90bce27944fb81ad11721a3c04c83bd041a196a04cc54b13f9024e44c85a5008227cc2a880930bd2179c4f289f7035a1334313409393e6154444c80410126242c07b84d1170a0ac44ea409393e6024c49c81f10132119421984a3177e1e1a04cc55113ee13343aa89d48127207c17c882a8107020c04989f881072adc04188c7156e28c41598200812f15bc10040938126025a003c2a1000d025e55583b5156d024e55a80858b5e1192041c403154902062d6859f0a2d01f64df89c309ca267203dc3d90a9a04ec31f84b11ede061c33686670cde0fec7398f25088e38dc34081690b1211a4235822f046201f403d83b3087217e2038c39908aa12843fa83ab1dca13f2031c35f129d016e5298a2f09ca294202bca8f14522554165899880ab129446f84a111e21364480404b88da0cac36a8b5516710116449888f09ca2232021c2a10219006e026801a807f2f04553403d845a06f201dc5070a3100e646a8c27110100de3e08cdc805f25ec0f889c8805308b4056883a804b0c3c2f7401f808e03940b880fe8023148c36240098b4a0762003c3170ac2169c4014005854e07e425f848505ea37b2000c0091c0600a400f83c11c120004703800507fa34b402583f50022374c38c8dbb1982031401284b7007900160028cc1003e001c6bd80390052002470183c11c12)) (q (ReplayFast.packedGroup 6 0x174404187450aae015a021c0970bb2174404180090baa1d142ab85a50a9201041ea84af01b2010c45c81a5013201bc02b40998bb217542e88745128101be2d285490bb201041d681d503e201bc12b873300f203d40bf890e807b256c3638a69007a1a92049c109165a2f3435f40818682030a004c093001203e4060808313fa25841578b4b1572199c33580c3007e080404c81090b560b3c04040c18a4a00260048561012f03cc049c55901050026061800901f217642ea85d10106024c3a280f301820c8438484c1012d002607c803f009a17642ea85d10a92020c3a28557094601044ea898d12821a9400440f98e9200fa079cabf134e28dc1658964807f2b04100803f14de28d40038abc81db1544142403f946a00fc4b189a505962af201fcab501da2ac409b85c9007d02be00985eb019e20ac00586fd015d03c62d4832106ba1a6a013c4a908b621040138e2a81db080426c8ac08127024c4c240dd81ba10ca070cae70056139410040c98aa607c43aa403b872e00ea009c013026d01ee2ab8bfe8023004403d40c7959e259c1168a3881730a6c1508952815f156400985cc80df07c4076406d96262aa42728b0680d7154c0d5806a80d316a429b40458bd6306200dc82f0c2e00e4478801b11aa23f42e180450b4a20bc1df8383018e1b9200dc8f511fa011400d803300d9006e00d8055018500e641785c900d222ec2f58039060e1d1447a40398bf602bc037803911aa220426880450b4a23f42a685c307aa123c0b480f508da006406140af80d222ec2f588f5105e033c236832b008a222c47e813301920ca4182867f03aa13ba050c5eb015e142a037c06f005614f447a406f91ea07b4050806f0cda199c73781d51e4a22c447e854b00d222ec2f580450b4a038418380d30ab2313c05c40e1808a0ac447e80691176222c19486d7060a2fdc12a8291061e057c005888080df07b40378044814307b40228ae300d222ec05083070ab20384009873e81c3011403488bb0bd6313c47e854b0b4a02e65db80b88143028445840b9870e2402050c88b0cc223f40f6829b0dad01be1b780c880db222c16580c880d3240403488b080d731944764069808a0c5c158842f11161bdc0f6802b11ea077c1ce80c2806319cc30a401180da00c43ac80f90ff60044422806b00de01a4419846702ce069c39a406d8022038436f84ad01f201ac03680a10fda0c0c3e440a18022028452080e10dba123405c83f300d601bc26584bb0b02152c37a40e1802201bc03686b3017320f426e882881430044018874b09ba1d1a008c0110fc200c40088759002203f405088550dc603d408e40a18022028433b863d1e4a291400887a4814303e43fd4011806201bc036801101421d4c07980b8814301ac037806d099e028433b86410c7a0fec79286b306061f5a050c0f900d601b43dc87f70a960412008c0a1002102e601880f900d601b439e83030e810286037806d0d661b7c256803100d602e418180a10e7902e607c8116814301bc03686b30dbe12b4247806b00d20c0c3c080c9034e0282008c0fd109a128c00840a181ee058a033c4a105c500c601887db00620434085403181f2028405c803100d601b4070806706060c5c33d868f067e2f9c14b876f035a1c42033c06b00da019c3bd40e18062016c3b1806900da03243c081ad052e07c41278688817300c43b387b900d601b4421878480cf210c3d2403181c203c401887ad00d201bc0368d3900ce35142f883a480cf01bc018806901e204046a5806701710406078806900de00c43d688911a8a0384033852d1a2a044c24984891a8e35243328571080e04b2070c06701e200c4034806f0f5a14b468a88911a8a0384222811f1a8d038603780690172352a018c067006202cc221833501c2040a018c06701e204043a6806900da224469a81210eb6282c018412180da01a43a6852d1a22392c3da811f8926044a018ce790062039451286f906c1040e078874d112201a4078806d1a7a019c05c8d348203019c5888101066a0386070806701e201ac0348d2101723472080c067161102e62f1811310aa134c422406781e20c2c03380b90066156c1c9846d0d3a2cec0a5803501d205f407a811f0f9e040c080807c823f1f8408ec1030f49044e3f58833062e1f0a05cc0b90225045e3dc8a450f090416345878481e301ac037806d020a023c05cc0f10171044e035806f00da04163f7884d10aa1acc36f84ad0606016a078c06b00de01a403686a90d623c9407887d70fee0c0c43a40f180de01a435486b107e63c942a8806b00da03c426d8a4f0fc102e6035806f00da1fa440b88110d661b7c25683030f7d0286035806f00da028418580b91666047413081051b8a128c0894105861602e459982610bce0414035806d02420c9c5cb8359023e02cc27d803102da045c2538d8d00d601b464e871f0252128c6e3412181720c2c599811f037206bc371411f8bce13fc28084a7187104762f380b9020a204c034806d023a1d343ef8b430f6a1ea4688849310410476251811d00de01a418580b9166609746a085e709fe13ec0dc82a30aea352a08ec11d0bce02e408286c5172e2d1c239832a823b179c07084bd0ada193461640e19612038205cc06f00d201b4298811d16ee02e45c1411d8a622bfc7b182410a6207fc036881d1759) (ReplayFast.packedGroup 6 0x14c18781f105361cc45b9405380a22d9400e81c114be1494158897f00160a447a081f116e619b40ea825700f230ec0038c010d2901460288b1d098e13340108acf009711b402540518a4a25fc0648a5e803b24a452f8525056216945c8801b01ee0aec24a80ed159e02441d0801d0a6a2f42027c72913a5013623680208097314400284a880931b54010403f8646008201ec69d004100ee01e8476806717ac0b2803b026e00cc0678049014202bc0258265059200fc797404b807604dc2cb8c52809300ec0b280b6807f3d5c51d403b977e12840878ab4807300e401d89c714ae248400d80f71ede39bc45180350b4a2ca41c38783156900ee01d8a80807300e4594403b807e00ec01a40478bf6008201fc979138e2c941658a568077295c594803f0076008201fcb25061207044e380f1142e217451d803f008e027c1224047865e116455a403f8152091201dc4dd15d500e619d83af00720cec1d78f7a80732c943468e330de2169c575403180622fe200bca7300a229d2002c017094a013400282f1002e12943bf85930b75005e00b8853007217543fa40398836098c02384a10f621ddc4298017802e2c0474184a1006b2c5457584d91651005e1cc8b21083a08340254005802e00ec01a80390ba6001201cc03b0072139417a80a6807300e422a812c8077256401c845510a600e400b803503f2256422a83990b92253436a846d00761cdc037838100a500ee4ac8b21006b0e6420e803516aa01243d5403580ea005c1cc867109d1005e1cc803908aa005c01a84a5078a0bd408c805f0ab6304417a80a7164202d4314803b011a10340a6832310a500ee05a82f5014e090402c8270806b0e643778e8301ae00d200bc3990ab63044183801708fe166471d803b011e0e8c0748355010e216a01dc017051500d602787b0802f00e44ac84550076214c04783070ab60e64608844f0daa005c1cf869d01f605240778034807700e401d839912b2115402c803f003a11e442983070ab6115419186e10fe100fe1cc803908aa256401f40598a8600fe36a8852807700e422a89590ab60e6460880ad00c6039434e885280730e6401d855b00720f2c02c83cc807300e401d839900da051a01cc5b1160200ec2ad878d011202341cc8c11028e24fc2e486d508da174c3e583e50ca61cdc01a80e307c200fc17a8039013900fe183832f1c760b9c17683551eb609ca01dc39900ce17244a686d508da174c01f803b16020e0439b80bd00df298436a8c1f12ee03d44e388a101a900ee037839900ce11b436a80710aae00ec03d80a5003e0f944f7407180ce174c590406f862607e2036ce6b0799019e033803f10a5019e25283d080cb26cc07b891680b30e641e28826807311b401c808a80a7014c1f1871a808716bc2db4039833e0caa010c007007213940108039020e29e2010c021007201444dc403d872e0e9c0e8402180ca001c01c8059008601b40108b031412024c56b402180da23a4010888700ce2ed444d40218042090c01e88d10066239201ec88700420fd447488d700da0cec01c856109b2238c2f384a300ce23940688813106a00f2033c065010a00e2032c059174a2be202cc00709ca00e202bc6a700cd00e658280390ab200ac26a8006807325cc5268b0f059626ea010c02100ae00e402888e4808716bc03240218042010c06e8056804326ec036804314f6246c07b81a70042293202bc06d00de0164037805700de01c403684d9122901c603681ab00e215242a58a4b09b20ac418b80b10bfa07b456b852f11cd01c62d285c118ca1a3c09a406f80fa010c02d8a77123201b418b80b111c501660218a7080a31394003404380a21d2402140579356136403640518efa29344368051123626ec390801b01ee3dbc24a80ed158e004c582405180da015c02886d1007e001a028c9730aa61c841c38e6f00a226ea02bc9730aa626ec3908b5b070e39bc028cbd91499010e0208b05008226ec506891b008625cc15b802b00fe2da4563404380da01040218ac70aa21b442ac89bb141a0abc39083871cde0ae40f6852f0055010e069806d0b8201040098b5b141a26ec0738b0e8083041c003403f80e2106a00bc55b011e0f9c1c68420800f00fc00b810f007e01045358007008600fc00b85e7094601442d7820113f60abc18d808080a300fc2328016800f2aec0288007012e00fa028c03f010a005a021c03f1342010605d801780de010c0208083007e02642d780070e9214bc28287610fce01445b48c0f03a2116c32c82c70696005c02c40418082015c51940418136169404c80070082020c29785050ec201445b48c0f054222fc05f80c306861a3c1de84cd0acd02fe5b4855e80af02fc0f6809b000e020c2978056817f0dbc334868f01360a841a180c28137026403e8aad000e020c3b0852f0a0a0e841d3839703da2a3445f8551154613243aa805a80b311dc02c4099807e010c0038097818a020a037c9a7076a01f202bc3b51575010e55d83b5155900f63ba809a80130a746094007807a00244c9898d0a4a269c0038200807b020c004803d14da17642ea85d10e8a252406c81f5143d00f62ec803f0ba2020c2ab85d50e8a010c02b84cd09a200f44ad8903017e1ce201ec5d9007e1744041804300ae133404b85570baa1d1400481f101ba00f202bc5d90baa))) (q (q (ReplayFast.packedGroup 6 0x38ac25381c90006002466f8d83025e38ac25380190bae010a00ec00319be36a4094801b894a38aa00cc0090036375451280191c41006e09581251f12360a00ccb59043e3a4c6fb4015809a002c38b808501fe039401e40138006021c00180090196013401280fb00320c2c2ea801501b6090400940158006002400a85ad0b5e1e1c1088795178a28940fe88fa802b1754026807500ce005200cc81f00dd00562e7801384f2007c010400f801207e401780b9054e37d2005c087000500260208002800b122c0704003800a005401c805f0006003c4a88009144d000e01c80030016013403640038006012c009800b009a00e4453801900f209fc03288410b4a17041ce83d508fe12bc02a887f0d11006602c80131722229c001804b0b4a0eb41fc802d0006260c58f806b1259000e0078027000605cc0b7801b0f5200a2001c00b004e04cc009804f114e003c0018023003a03d400d801900c10076024817f170e0072011c00b0072000c013816b010a2014024401d80722dfc01f400380160134001808b08fd000e01387a90036003c099804f004600740d281bf02d605b475282ab0006260c3d18946803b004c0078027009e169400e8b91114e00ac0bf80f508fa00c425f82a700f6035470f84051a7d00c600782f480571ea400d800f02e200a617a8110804f002c01e40239d1e008a00cc0190069008e01c800b004602240244023801601345a981ed002600e401288a700ea003c07a80fb00460b7c288821b0f0e12fc7c28b910042387c7078171018e2f3c69f84050e6500960398076804700e43f28006802700e4106800b00ea00e41d0804d0d92003c186823500261d7c00f803c8027003c2f6400b96ca002c0098a630096132401c898313a62b4c3f181ed06de19b40ea829d0dae0072009c00b011e274a005c00b00461714007831709ba0232005c7030096132401c800b041a28e2005c0130015008e26e8a42803322a4258831711fd004e1588317085d004601884dd008d003e008804f003a0044007804d00ea001400c802b0026012c18481c102ca017439b805703ee0252009c54b0b4a2e4406a4011801e01d400281370071003e00784dd000a004c019804b003a00a42f5801910f224b45318011007202ac5694013801e004c26e89828027008c0158013003a013c01281ed0a7a1212012c0050382003c2f58019057a199c792802509ba298a012c2b1004a075a009c013001228e2011c0050096171400c80810b4a035400784dd0045004e26485550b8a001400c8071009d003e007896b0012290a007c9b3000a00640198013009622a452140058106003c0268027000a0114453801d009e00ec07a8483073a00e201dc063172200ea022c02700561d4401c403b970a23fc01a85610076026a013c00f00a2009a01dc04700d100d602d84cd1471009e1798026805b012c04e80910106025c01f807f0059003e02280350ab2013c2ab801d013e17442a4802b01262e442d885a501aa023c07a84d7010a0124007803b0b45027e03d84cd012701f402d82cb12e9011601c804500561354420845b058e028a022c045000a12a40498c50813b2b4c56284d91591026e50984d9140901960328ad2813311bc23f409792ea13644b5408f930603245314025804a2fda004c01d05960022030c0611722023a04ac5a31569024e041804c8123247c26c8916811f169445483d5128e016c51384af174501e603c807c811b26cc00b896b053a0a2203dc96713520b2c51c407780ee01ea037c521125601ba032c44b163d017602e801b0bd60bcc19c830900ca19545cd802080cb0444379803c80bb3d040dd82f3022a067c01e4045800a2ad2016c3d30811008e2a9898280330244087801b011617ac2808019021e03d42418599009a008c60283091c7e105c0bc8c331801008e04680648033043c07a8019005a1f74250805d0052006c03280f7011e24b200cc0f5003216742cc8593021e128402281bb004608cc00d402d808a001407a80190b3200b42f5834f0aba176a048c1c1021e03d400d8065000e0064026808d89ba0232047c01909ba0132046c9d301ee24b2045c03901130e740034087894a001a042c04d0901020e5728af7163d0206014804f926a00260278008807f013401f40218656008203dc319004101d62e4802080bb00cc34140298052271a029c4d900f900a64e987a100a6017c03e400b89ba26ca004c01d1322274c04a898b005600744c880390b62274c004899700b2002c39585a2801700744c8803905362f3c49185c70042017403a858b00520c3c005804b120e1bd40758686801717ac184800b1e823a9428580cd01be08d411e40758d26132403a405d932215fc2c1877912121b7c09980eb0922241c02e82528013002418b857d0b0e00a203cc44b135101d602889a880e3169406a406f8a1e11fa025c0510da211b4025803900db1a54003404b80722d6c0258b5680cf077406d406385620abc4f0405993a601f4029c4d9136500762928b31003a2a1c52f831700a6016449440538072014c5a08871003a033c2f6805f816e001a02cc0b10035014e003803916620074543897f053a00ac45e852503da1bec52f4051800a001a009cc170026228a00ecb41007200742ac801d060e22cc434401d807201445b2801d0382297c29282b112fe) (ReplayFast.packedGroup 3 0x2a40598009087a00345f18003004200040fe8035006d000e21e8002800b00bc002403589da00d2002c0311b4e388c0028e26807b007c0178210807700bc00380191645007e014801e8073046c2ef8098801300245a2403580120942019c0091415000e362800280630024188402f8d96000a016c5b5000500ae2f38002805316bc0014027894a000a012c0090665008e0048a7e804300240e5401f8b76000a00ec5b30005006e00482f08033139400140178012005a006c003000e00342d78003094a16ea006c009003200343e64019800e000c66f80191baa04c400d40198006002400e819919be1ea47cb8d83025e)) (q (ReplayFast.packedGroup 2 0x8c0028b16800300ac0008003162e003c269808500260052001c02b000600ac029802b09b200161508004801700640034001803a0002004c01b00010016008805a8007136401140018016007c0028003007a00bc7988033000200c401b40058b36000e0128003005e15aa001c02f000a00e4002803d0076) (q (ReplayFast.packedGroup 1 0xa4003802700590006028800b0056000400b88db15862bb44d78ae118ae13342e085a5035a189a000c02b000223dc26c88ee800300ac000849900fa) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29878 : (runProg 6 (evenMask 217) (s29878,get4 s29878 0) p29878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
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
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h68 h76 h84 h87 h90 h93 h106 h107 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4479 u36 36) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5463 u127 127),Z917,Z917⟩,⟨Z1937,Z6384,Z1937,Z1937⟩,⟨Z3341,(R Z7588 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z268,(R (R Z4749 u60 60) u76 76),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R Z5641 u50 50) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6744 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3596⟩,⟨⟨Z493,(R (R (R Z4903 u60 60) u76 76) u127 127),Z493,Z493⟩,⟨(R Z1470 u30 30),(R Z5822 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6893,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3879⟩,⟨⟨Z705,(R (R Z5309 u117 117) u127 127),Z705,Z705⟩,⟨Z1706,Z6076,Z1706,Z1706⟩,⟨(R u57 Z2936 57),Z7107,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4599 u50 50) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5513 u93 93),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z1975 u110 110),Z6472,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3388,(R Z7692 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4812 u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5679 u36 36) u107 107) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u106 Z2279 106),(R Z6772 u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3645⟩,⟨⟨Z548,(R (R Z5045 u50 50) u60 60),Z548,Z548⟩,⟨Z1566,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1566,Z1566⟩,⟨Z2656,Z6931,Z2656,Z2656⟩,(R (R Z4004 u36 36) u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1755 106),Z6152,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4308 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4644 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z6580,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3455⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4840 u36 36) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,(R (R (R Z5707 u36 36) u60 60) u127 127),Z1352,Z1352⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6808 u28 28) u68 68),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3725⟩,⟨⟨Z621,(R (R Z5223 u36 36) u93 93),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5918,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z6986,Z2740,Z2740⟩,Z4071⟩,⟨⟨Z800,(R (R Z5399 u90 90) u117 117),Z800,Z800⟩,⟨Z1845,Z6236,Z1845,Z1845⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7328,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4692 u50 50) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1112,Z1112⟩,⟨(R Z2080 u120 120),(R Z6713 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3530⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1386,(R (R Z5796 u50 50) u107 107),Z1386,Z1386⟩,⟨(R u47 Z2423 47),(R (R Z6844 u28 28) u68 68),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3820⟩,⟨⟨Z663,(R (R Z5254 u36 36) u117 117),Z663,Z663⟩,⟨Z1657,(R Z6004 u68 68),Z1657,Z1657⟩,⟨(R u56 Z2827 56),Z7055,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z4196⟩,⟨⟨(R u65 Z849 65),(R (R Z5429 u60 60) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z6308,Z1895,Z1895⟩,⟨(R u47 Z3230 47),Z7495,(R u47 Z3230 47),(R u47 Z3230 47)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4510 u36 36) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5482 u50 50),Z958,Z958⟩,⟨Z1948,(R Z6412 u28 28),Z1948,Z1948⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z289,(R (R Z4780 u76 76) u117 117),Z289,Z289⟩,⟨(R u7 Z1145 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 Z2196 47),(R Z6751 u68 68),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3611⟩,⟨⟨Z503,Z4953,Z503,Z503⟩,⟨(R u126 Z1542 126),(R (R Z5828 u51 51) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3883⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5323 u90 90) u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),Z6104,(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,⟨(R u57 Z2945 57),Z7158,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4268 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4607 u107 107) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R Z5521 u36 36) u93 93),Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R Z6496 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3422,(R Z7740 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4818 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5686 u36 36) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6783 u28 28) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3663⟩,⟨⟨Z555,(R (R Z5052 u60 60) u117 117),Z555,Z555⟩,⟨Z1577,(R (R (R Z5862 u50 50) u60 60) u127 127),Z1577,Z1577⟩,⟨(R Z2661 u116 116),Z6955,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨Z771,(R (R Z5371 u60 60) u90 90),Z771,Z771⟩,⟨Z1761,Z6180,Z1761,Z1761⟩,⟨(R u57 Z3031 57),(R Z7252 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4324 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4654 u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5561 u51 51) u93 93),Z1082,Z1082⟩,⟨Z2030,Z6600,Z2030,Z2030⟩,Z3470⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4844 u36 36) u51 51) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1360,(R Z5736 u60 60),Z1360,Z1360⟩,⟨(R u62 Z2356 62),(R Z6814 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3739⟩,⟨⟨Z629,(R Z5235 u36 36),Z629,Z629⟩,⟨Z1638,Z5950,Z1638,Z1638⟩,⟨Z2772,Z7023,Z2772,Z2772⟩,(R Z4088 u107 107)⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5407 u50 50) u90 90) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1865 u116 116),Z6248,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7342,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4706 u51 51) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5591 u36 36),Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R Z6719 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R (R Z4879 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R (R Z5803 u50 50) u107 107) u117 117),Z1391,Z1391⟩,⟨(R u47 Z2456 47),(R Z6855 u68 68),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3830⟩,⟨⟨(R Z677 u30 30),(R (R Z5279 u50 50) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),(R Z6028 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2851 u51 51),(R Z7072 u28 28),(R Z2851 u51 51),(R Z2851 u51 51)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6324,Z1908,Z1908⟩,⟨(R u126 Z3303 126),Z7506,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4539 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5490 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1960,Z6428,Z1960,Z1960⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩,⟨⟨Z294,(R (R (R Z4795 u76 76) u90 90) u117 117),Z294,Z294⟩,⟨Z1182,(R (R Z5661 u36 36) u60 60),Z1182,Z1182⟩,⟨(R u47 Z2206 47),(R Z6756 u68 68),(R u47 Z2206 47),(R u47 Z2206 47)⟩,Z3616⟩,⟨⟨Z519,(R (R Z5000 u36 36) u60 60),Z519,Z519⟩,⟨Z1554,(R (R Z5834 u117 117) u127 127),Z1554,Z1554⟩,⟨Z2605,Z6905,Z2605,Z2605⟩,(R Z3983 u76 76)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5338 u60 60) u90 90) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z6120,Z1741,Z1741⟩,⟨(R u121 Z2955 121),Z7191,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4618 u107 107) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R (R (R Z5526 u36 36) u50 50) u93 93),Z1041,Z1041⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6516,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3430⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4824 u60 60) u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5691 u36 36) u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,(R Z6795 u68 68),Z2304,Z2304⟩,Z3671⟩,⟨⟨Z564,(R (R Z5194 u90 90) u93 93),Z564,Z564⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5871 u60 60) u117 117) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2665,Z6965,Z2665,Z2665⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z780,(R (R (R Z5386 u90 90) u107 107) u117 117),Z780,Z780⟩,⟨(R (R Z1790 u36 36) u51 51),(R Z6196 u28 28),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R u121 Z3059 121),Z7294,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4352 u51 51)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4668 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R Z5566 u50 50) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,Z6632,Z2058,Z2058⟩,Z3475⟩,⟨⟨(R u71 Z368 71),(R Z4851 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R Z5749 u117 117) u127 127),Z1369,Z1369⟩,⟨(R u62 Z2368 62),(R Z6822 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3754⟩,⟨⟨(R Z649 u93 93),(R Z5245 u60 60),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1646,(R Z5968 u68 68),Z1646,Z1646⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7039,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4100 u50 50)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u68 68) u116 116),Z6268,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u126 Z3197 126),Z7412,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4400 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4716 u60 60) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R Z5617 u107 107),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6731 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3570⟩,⟨⟨(R u65 Z430 65),(R (R Z4887 u60 60) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5810 u51 51) u107 107) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2463 47),Z6885,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3866⟩,⟨⟨Z683,(R Z5288 u117 117),Z683,Z683⟩,⟨(R u1 Z1678 1),Z6044,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7083,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4228⟩,⟨⟨(R u20 Z875 20),(R Z5442 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1922 u117 117),Z6348,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3319,Z7515,Z3319,Z3319⟩,(R Z4448 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4590 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),(R (R Z5501 u51 51) u60 60),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1969,(R Z6456 u28 28),Z1969,Z1969⟩,⟨Z3382,Z7639,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4801 u36 36) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1194 20),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2249,(R Z6764 u68 68),Z2249,Z2249⟩,Z3633⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5029,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1558,(R (R Z5845 u51 51) u60 60),Z1558,Z1558⟩,⟨(R Z2611 u122 122),Z6919,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R Z5352 u36 36) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1749 106),Z6136,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2959 121),Z7203,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4295 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4628 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5540 u60 60) u93 93),Z1049,Z1049⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6548 u28 28),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3446⟩,⟨⟨(R u7 Z335 7),(R (R Z4834 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5698 u36 36) u51 51) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,(R Z6802 u68 68),Z2313,Z2313⟩,Z3690⟩,⟨⟨Z606,(R Z5210 u36 36),Z606,Z606⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5894,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2731,Z6976,Z2731,Z2731⟩,Z4062⟩,⟨⟨Z788,(R (R Z5391 u50 50) u90 90),Z788,Z788⟩,⟨(R Z1813 u107 107),Z6212,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z3120 u122 122),Z7320,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4679 u50 50) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R (R Z5577 u51 51) u93 93) u117 117),Z1103,Z1103⟩,⟨Z2074,Z6660,Z2074,Z2074⟩,Z3522⟩,⟨⟨(R u1 Z389 1),(R (R Z4869 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R (R Z5791 u51 51) u107 107),Z1376,Z1376⟩,⟨(R u47 Z2407 47),(R Z6834 u68 68),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3801⟩,⟨⟨Z653,(R Z5250 u36 36),Z653,Z653⟩,⟨Z1653,(R Z5984 u68 68),Z1653,Z1653⟩,⟨(R u126 Z2816 126),(R Z7043 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5422 u93 93) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6292,Z1879,Z1879⟩,⟨(R u126 Z3208 126),Z7489,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4729 u60 60) u127 127),Z247,Z247⟩,⟨Z1127,(R Z5626 u50 50),Z1127,Z1127⟩,⟨(R u106 Z2166 106),(R Z6735 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3589⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4896 u51 51) u60 60) u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1459,(R Z5817 u50 50),Z1459,Z1459⟩,⟨Z2500,Z6889,Z2500,Z2500⟩,Z3875⟩,⟨⟨(R Z701 u110 110),(R (R Z5301 u50 50) u60 60),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1695 65),Z6060,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7096,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R Z4248 u60 60)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5448 u36 36) u50 50),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1926,(R Z6364 u28 28),Z1926,Z1926⟩,⟨Z3324,(R Z7568 u28 28),Z3324,Z3324⟩,(R Z4464 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4496 u36 36) u51 51),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z919 20),(R (R Z5477 u107 107) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1939,Z6400,Z1939,Z1939⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z269,(R (R Z4770 u76 76) u93 93),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z5645 u51 51) u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6748 u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3608⟩,⟨⟨Z494,(R Z4925 u36 36),Z494,Z494⟩,⟨(R Z1471 u30 30),(R (R Z5824 u50 50) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2506 u110 110),Z6894,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3880⟩,⟨⟨(R u7 Z707 7),(R (R Z5312 u60 60) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u57 Z2937 57),(R Z7132 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4600 u50 50) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5516 u51 51) u93 93),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z1976 u110 110),Z6476,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4813 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R Z5680 u36 36),Z1222,Z1222⟩,⟨(R u106 Z2280 106),(R Z6779 u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3647⟩,⟨⟨Z550,(R (R Z5047 u51 51) u117 117),Z550,Z550⟩,⟨Z1568,(R (R (R Z5856 u50 50) u51 51) u127 127),Z1568,Z1568⟩,⟨Z2657,Z6932,Z2657,Z2657⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5359 u36 36) u90 90) u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u106 Z1756 106),Z6168,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7227,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4646 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R (R Z5557 u60 60) u93 93) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6584,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3456⟩,⟨⟨(R u7 Z340 7),(R (R Z4841 u36 36) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,(R (R Z5719 u50 50) u107 107),Z1353,Z1353⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6809 u68 68),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3729⟩,⟨⟨Z623,(R Z5227 u93 93),Z623,Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5926,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2741,Z6988,Z2741,Z2741⟩,Z4072⟩,⟨⟨Z804,(R (R Z5401 u60 60) u90 90),Z804,Z804⟩,⟨Z1846,Z6240,Z1846,Z1846⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4695 u51 51) u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1113,(R (R (R Z5586 u60 60) u93 93) u127 127),Z1113,Z1113⟩,⟨(R Z2081 u120 120),(R Z6714 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3531⟩,⟨⟨(R u65 Z415 65),(R Z4876 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5797 u51 51) u107 107),Z1388,Z1388⟩,⟨(R u47 Z2425 47),(R Z6849 u68 68),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3823⟩,⟨⟨(R Z673 u30 30),(R (R Z5256 u36 36) u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1658,(R Z6008 u68 68),Z1658,Z1658⟩,⟨(R u56 Z2828 56),Z7068,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5430 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z6312 u28 28),Z1897,Z1897⟩,⟨(R u47 Z3231 47),Z7497,(R u47 Z3231 47),(R u47 Z3231 47)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4518 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5484 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1951,Z6416,Z1951,Z1951⟩,⟨Z3359,(R Z7593 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z291,(R (R Z4782 u60 60) u76 76),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5655 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z6753 u68 68),Z2198,Z2198⟩,Z3613⟩,⟨⟨Z514,(R Z4954 u36 36),Z514,Z514⟩,⟨(R u126 Z1546 126),(R (R Z5830 u51 51) u60 60),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6900,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3886⟩,⟨⟨(R u7 Z716 7),(R (R Z5325 u60 60) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1738 u36 36) u42 42) u50 50),Z6108,(R (R (R Z1738 u36 36) u42 42) u50 50),(R (R (R Z1738 u36 36) u42 42) u50 50)⟩,⟨(R u57 Z2946 57),Z7175,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4608 u107 107) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R (R (R Z5523 u36 36) u93 93) u107 107),Z1030,Z1030⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6500,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3424,(R Z7759 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4819 u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5687 u36 36) u50 50),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2295,(R Z6789 u68 68),Z2295,Z2295⟩,Z3665⟩,⟨⟨Z557,(R (R Z5053 u117 117) u127 127),Z557,Z557⟩,⟨Z1578,(R (R (R Z5864 u51 51) u60 60) u117 117),Z1578,Z1578⟩,⟨(R Z2662 u116 116),Z6959,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4030 u51 51) u76 76)⟩,⟨⟨Z774,(R (R Z5382 u90 90) u107 107),Z774,Z774⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨(R u57 Z3034 57),(R Z7253 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4656 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,(R (R Z5562 u93 93) u117 117),Z1083,Z1083⟩,⟨(R u56 Z2044 56),Z6604,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3471⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4845 u36 36) u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),(R (R Z5741 u50 50) u60 60),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),(R Z6817 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3750⟩,⟨⟨Z632,(R Z5238 u107 107),Z632,Z632⟩,⟨Z1640,(R Z5956 u68 68),Z1640,Z1640⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7026,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4091⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5408 u51 51) u90 90) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1866 u68 68),Z6252,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u62 Z3191 62),Z7369,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4707 u51 51) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R (R Z5593 u36 36) u51 51),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R Z6720 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R (R Z4881 u60 60) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1392,Z1392⟩,⟨(R u47 Z2458 47),(R Z6863 u68 68),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3833⟩,⟨⟨Z679,(R (R Z5283 u60 60) u107 107),Z679,Z679⟩,⟨(R u1 Z1672 1),Z6032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z7073,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4223⟩,⟨⟨Z859,Z5436,Z859,Z859⟩,⟨Z1919,Z6328,Z1919,Z1919⟩,⟨(R u126 Z3306 126),Z7508,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4548 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z971 20),(R Z5492 u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1962,Z6432,Z1962,Z1962⟩,⟨Z3376,Z7636,Z3376,Z3376⟩⟩,⟨⟨Z295,(R (R (R Z4797 u60 60) u76 76) u90 90),Z295,Z295⟩,⟨(R u20 Z1183 20),(R (R Z5662 u36 36) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u47 Z2207 47),(R Z6758 u68 68),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3619⟩,⟨⟨Z531,(R Z5010 u60 60),Z531,Z531⟩,⟨Z1555,(R (R Z5837 u60 60) u127 127),Z1555,Z1555⟩,⟨(R (R Z2607 u116 116) u122 122),Z6906,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5340 u36 36) u90 90),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u106 Z1743 106),Z6124,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2956 121),(R Z7192 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4619 u107 107) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R (R Z5527 u36 36) u51 51) u93 93),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6532,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3441⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5692 u36 36) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2306 47),(R (R Z6796 u28 28) u68 68),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3675⟩,⟨⟨Z599,(R (R Z5196 u36 36) u90 90),Z599,Z599⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5874 u68 68),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2722,Z6971,Z2722,Z2722⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z782,(R (R (R Z5388 u60 60) u90 90) u107 107),Z782,Z782⟩,⟨(R Z1791 u51 51),Z6200,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z3116,Z7296,Z3116,Z3116⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4670 u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1100 u30 30),(R (R Z5570 u60 60) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2061,Z6636,Z2061,Z2061⟩,Z3501⟩,⟨⟨(R u71 Z369 71),(R Z4852 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R (R Z5752 u60 60) u127 127),Z1372,Z1372⟩,⟨(R u47 Z2402 47),(R (R Z6829 u28 28) u68 68),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3756⟩,⟨⟨(R Z650 u93 93),(R Z5246 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1649,(R Z5972 u68 68),Z1649,Z1649⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7040,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5417 u60 60) u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨(R u126 Z3199 126),(R Z7413 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4403 u51 51) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4718 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R (R Z5619 u50 50) u107 107),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R Z6732 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3572⟩,⟨⟨(R u65 Z431 65),(R (R Z4888 u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5812 u60 60) u107 107) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2497,Z6886,Z2497,Z2497⟩,Z3868⟩,⟨⟨Z684,(R Z5290 u60 60),Z684,Z684⟩,⟨(R u65 Z1689 65),Z6048,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7084,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4232 u50 50)⟩,⟨⟨Z897,(R Z5443 u36 36),Z897,Z897⟩,⟨(R Z1923 u117 117),Z6352,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3320,Z7516,Z3320,Z3320⟩,(R Z4450 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4592 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5502 u51 51) u127 127),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1971 u110 110),Z6460,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3384,(R Z7643 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z305 7),(R Z4805 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6766 u68 68),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3641⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5034 u60 60),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1560,(R (R Z5846 u51 51) u127 127),Z1560,Z1560⟩,⟨(R (R Z2612 u116 116) u122 122),Z6920,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z6140,Z1750,Z1750⟩,⟨(R u121 Z2960 121),Z7204,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4296 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4632 u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5541 u93 93) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2007 71),(R Z6552 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3449⟩,⟨⟨(R u7 Z336 7),(R (R Z4836 u60 60) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5701 u36 36) u51 51) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2320,(R Z6805 u68 68),Z2320,Z2320⟩,Z3691⟩,⟨⟨Z609,(R Z5216 u50 50),Z609,Z609⟩,⟨Z1606,Z5902,Z1606,Z1606⟩,⟨Z2732,Z6978,Z2732,Z2732⟩,Z4064⟩,⟨⟨Z794,(R (R Z5395 u60 60) u90 90),Z794,Z794⟩,⟨(R Z1815 u107 107),Z6216,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7322 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4680 u50 50) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R (R Z5579 u51 51) u60 60) u93 93),Z1105,Z1105⟩,⟨(R Z2077 u120 120),Z6672,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3524⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5792 u107 107) u117 117),Z1379,Z1379⟩,⟨(R u47 Z2412 47),(R Z6835 u68 68),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3806⟩,⟨⟨Z654,(R Z5251 u36 36),Z654,Z654⟩,⟨Z1654,(R Z5988 u68 68),Z1654,Z1654⟩,⟨(R u126 Z2818 126),Z7044,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5423 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7490,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R (R Z4415 u60 60) u93 93)⟩⟩,⟨⟨⟨Z262,(R (R Z4730 u60 60) u127 127),Z262,Z262⟩,⟨Z1128,(R Z5630 u60 60),Z1128,Z1128⟩,⟨(R u106 Z2171 106),(R Z6737 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3591⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4897 u51 51) u76 76) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1461,(R Z5818 u51 51),Z1461,Z1461⟩,⟨(R (R Z2501 u110 110) u111 111),Z6890,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3876⟩,⟨⟨(R Z702 u110 110),(R (R Z5302 u50 50) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1698 65),(R Z6064 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7097 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4251 u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5449 u36 36) u51 51),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1927,Z6368,Z1927,Z1927⟩,⟨Z3328,(R Z7578 u28 28),Z3328,Z3328⟩,(R Z4467 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4506 u36 36) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R (R Z5479 u60 60) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1942,Z6404,Z1942,Z1942⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z270,(R (R Z4772 u36 36) u76 76),Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R Z5646 u51 51) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6749 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3609⟩,⟨⟨Z496,Z4929,Z496,Z496⟩,⟨(R Z1472 u30 30),(R (R Z5826 u50 50) u60 60),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3881⟩,⟨⟨(R u7 Z710 7),(R (R Z5315 u36 36) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6084,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u57 Z2939 57),(R Z7133 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4603 u51 51) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z5517 u93 93) u117 117),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1977,Z6480,Z1977,Z1977⟩,⟨Z3412,(R Z7736 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4814 u36 36) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5681 u36 36) u50 50),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u106 Z2282 106),(R Z6780 u68 68),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3651⟩,⟨⟨Z551,(R (R Z5049 u51 51) u60 60),Z551,Z551⟩,⟨Z1571,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1571,Z1571⟩,⟨Z2658,Z6935,Z2658,Z2658⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z758,(R (R (R Z5361 u36 36) u60 60) u90 90),Z758,Z758⟩,⟨Z1757,Z6172,Z1757,Z1757⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7244,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4647 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6588,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3458⟩,⟨⟨(R u7 Z341 7),(R (R Z4842 u36 36) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R Z5723 u60 60) u107 107),Z1358,Z1358⟩,⟨(R Z2347 u111 111),(R Z6811 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3732⟩,⟨⟨Z625,(R (R Z5231 u93 93) u117 117),Z625,Z625⟩,⟨Z1635,Z5930,Z1635,Z1635⟩,⟨Z2743,Z7003,Z2743,Z2743⟩,(R Z4076 u36 36)⟩,⟨⟨(R Z805 u76 76),(R (R Z5402 u90 90) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1849,Z6244,Z1849,Z1849⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4388 u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4696 u51 51) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1114,(R Z5587 u36 36),Z1114,Z1114⟩,⟨(R Z2082 u120 120),(R Z6715 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3534⟩,⟨⟨(R u65 Z418 65),(R (R Z4877 u50 50) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5800 u60 60) u107 107),Z1389,Z1389⟩,⟨(R u47 Z2427 47),(R Z6850 u68 68),(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3824⟩,⟨⟨(R Z675 u30 30),(R (R Z5257 u36 36) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1659,(R Z6012 u68 68),Z1659,Z1659⟩,⟨(R u56 Z2834 56),Z7069,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5431 u36 36),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6316,Z1899,Z1899⟩,⟨(R Z3233 u64 64),Z7500,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4422 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5486 u60 60),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1954,Z6420,Z1954,Z1954⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z292,(R (R (R Z4787 u36 36) u76 76) u90 90),Z292,Z292⟩,⟨(R u7 Z1148 7),(R Z5656 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 Z2200 47),(R (R Z6754 u28 28) u68 68),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3614⟩,⟨⟨Z515,(R Z4965 u127 127),Z515,Z515⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5831 u51 51) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2548 121),Z6903,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3966 u60 60)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5328 u36 36) u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,Z6112,Z1739,Z1739⟩,⟨(R u57 Z2948 57),Z7176,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4614 u60 60) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5524 u36 36) u93 93),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3425,(R Z7765 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4820 u50 50) u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5688 u36 36) u51 51),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u47 Z2297 47),(R Z6793 u68 68),(R u47 Z2297 47),(R u47 Z2297 47)⟩,Z3666⟩,⟨⟨Z559,(R (R Z5056 u60 60) u127 127),Z559,Z559⟩,⟨Z1579,(R (R (R Z5865 u51 51) u117 117) u127 127),Z1579,Z1579⟩,⟨(R Z2663 u116 116),(R Z6961 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4032 u51 51) u76 76)⟩,⟨⟨Z777,(R (R Z5383 u90 90) u107 107),Z777,Z777⟩,⟨(R Z1787 u36 36),Z6188,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z3046 121),Z7261,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4659 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5564 u60 60) u93 93),Z1088,Z1088⟩,⟨(R Z2052 u36 36),Z6612,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3472⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4847 u36 36) u60 60) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R (R Z5745 u51 51) u60 60),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),(R Z6818 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3752⟩,⟨⟨(R Z646 u93 93),Z5239,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1642,(R Z5960 u68 68),Z1642,Z1642⟩,⟨(R u62 Z2780 62),Z7037,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4092⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5410 u51 51) u60 60) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z6256 u28 28),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7398,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4708 u51 51) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z5594 u36 36) u117 117),Z1119,Z1119⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6722 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),(R (R Z4882 u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R (R Z5806 u50 50) u107 107) u127 127),Z1393,Z1393⟩,⟨(R u47 Z2459 47),(R Z6868 u68 68),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3854⟩,⟨⟨Z680,(R (R Z5284 u107 107) u127 127),Z680,Z680⟩,⟨(R u1 Z1675 1),Z6036,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7078,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4224⟩,⟨⟨Z864,(R Z5438 u51 51),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6332,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7512 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4550 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R Z5493 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1963,Z6448,Z1963,Z1963⟩,⟨Z3378,Z7637,Z3378,Z3378⟩⟩,⟨⟨Z296,(R (R Z4799 u76 76) u93 93),Z296,Z296⟩,⟨(R u20 Z1187 20),(R (R Z5672 u36 36) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u47 Z2208 47),(R Z6759 u68 68),(R u47 Z2208 47),(R u47 Z2208 47)⟩,Z3620⟩,⟨⟨(R Z540 u76 76),(R Z5021 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1556,(R (R Z5841 u50 50) u60 60),Z1556,Z1556⟩,⟨(R (R Z2608 u116 116) u122 122),Z6911,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5348 u90 90) u117 117),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1744,Z6128,Z1744,Z1744⟩,⟨(R u121 Z2957 121),Z7198,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4620 u107 107) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R (R Z5530 u36 36) u60 60) u93 93),Z1046,Z1046⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6536 u28 28),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3443⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4826 u36 36) u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1276 121),(R (R (R Z5696 u36 36) u50 50) u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2308 47),(R Z6797 u68 68),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3677⟩,⟨⟨Z602,(R (R Z5206 u60 60) u90 90),Z602,Z602⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5886,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2723,Z6973,Z2723,Z2723⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z783,(R (R (R Z5389 u90 90) u107 107) u127 127),Z783,Z783⟩,⟨Z1794,Z6204,Z1794,Z1794⟩,⟨(R (R Z3118 u116 116) u122 122),Z7308,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5571 u93 93) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2067,Z6652,Z2067,Z2067⟩,Z3503⟩,⟨⟨(R u71 Z370 71),(R (R Z4857 u60 60) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5789 u107 107),Z1373,Z1373⟩,⟨(R u47 Z2403 47),(R Z6830 u68 68),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3757⟩,⟨⟨(R Z651 u93 93),(R Z5247 u36 36),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1650,(R Z5976 u68 68),Z1650,Z1650⟩,⟨(R u62 Z2792 62),Z7041,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u1 Z828 1),(R (R Z5419 u36 36) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,Z6276,Z1873,Z1873⟩,⟨(R u126 Z3201 126),(R Z7448 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4404 u51 51) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R Z5623 u60 60) u107 107),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z6733 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3574⟩,⟨⟨Z440,(R (R (R Z4892 u50 50) u60 60) u76 76),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2498,Z6887,Z2498,Z2498⟩,Z3873⟩,⟨⟨Z689,(R Z5296 u60 60),Z689,Z689⟩,⟨(R u65 Z1692 65),Z6052,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7091,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4236 u51 51)⟩,⟨⟨Z909,(R (R Z5445 u36 36) u107 107),Z909,Z909⟩,⟨Z1924,Z6356,Z1924,Z1924⟩,⟨Z3321,Z7518,Z3321,Z3321⟩,(R Z4452 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4595 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z5505 u117 117) u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1972 u110 110),Z6464,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3385,(R Z7688 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z309 7),(R Z4806 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6767 u68 68),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,Z3642⟩,⟨⟨(R Z545 u107 107),(R Z5035 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1562,(R (R Z5848 u60 60) u117 117),Z1562,Z1562⟩,⟨Z2651,Z6923,Z2651,Z2651⟩,(R (R Z4002 u36 36) u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5356 u36 36) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1752 106),Z6144,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2961 121),Z7211,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4635 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5551 u93 93) u107 107),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z6568 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3451⟩,⟨⟨(R u7 Z337 7),(R (R Z4837 u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5703 u36 36) u60 60) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,(R Z6806 u68 68),Z2339,Z2339⟩,Z3692⟩,⟨⟨Z618,(R Z5218 u117 117),Z618,Z618⟩,⟨Z1614,Z5906,Z1614,Z1614⟩,⟨Z2735,Z6981,Z2735,Z2735⟩,(R Z4067 u93 93)⟩,⟨⟨Z798,(R (R Z5396 u90 90) u127 127),Z798,Z798⟩,⟨(R Z1816 u107 107),Z6220,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7325,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R (R Z4375 u36 36) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4688 u50 50) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R (R (R Z5580 u51 51) u93 93) u127 127),Z1106,Z1106⟩,⟨Z2078,Z6688,Z2078,Z2078⟩,Z3527⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5794 u60 60) u107 107),Z1381,Z1381⟩,⟨(R u47 Z2413 47),(R (R Z6839 u28 28) u68 68),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3808⟩,⟨⟨Z656,(R (R Z5252 u36 36) u50 50),Z656,Z656⟩,⟨Z1655,(R (R Z5992 u28 28) u68 68),Z1655,Z1655⟩,⟨(R (R Z2821 u117 117) u120 120),Z7049,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5426 u51 51) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6300,Z1893,Z1893⟩,⟨(R u47 Z3228 47),(R Z7491 u28 28),(R u47 Z3228 47),(R u47 Z3228 47)⟩,(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨⟨Z265,(R (R Z4731 u60 60) u127 127),Z265,Z265⟩,⟨(R u7 Z1132 7),(R Z5631 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2177 106),(R (R Z6738 u28 28) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3593⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4899 u60 60) u76 76) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1464,(R Z5819 u117 117),Z1464,Z1464⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6891 u28 28),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3877⟩,⟨⟨(R Z703 u110 110),(R (R Z5305 u51 51) u60 60),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),Z6068,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2933 57),Z7100,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4252 u127 127)⟩,⟨⟨(R Z915 u90 90),(R (R Z5450 u36 36) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z6376,Z1928,Z1928⟩,⟨Z3333,Z7581,Z3333,Z3333⟩,(R (R Z4477 u36 36) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4508 u36 36) u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z943 u51 51),(R (R Z5480 u107 107) u127 127),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1945,Z6408,Z1945,Z1945⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z271,(R Z4776 u76 76),Z271,Z271⟩,⟨(R u7 Z1143 7),(R (R Z5648 u60 60) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u47 Z2194 47),(R Z6750 u68 68),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3610⟩,⟨⟨Z499,(R (R Z4950 u60 60) u90 90),Z499,Z499⟩,⟨(R u126 Z1541 126),(R (R Z5827 u50 50) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3882⟩,⟨⟨(R u7 Z713 7),(R (R Z5321 u50 50) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6100,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u57 Z2941 57),Z7141,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4604 u51 51) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5519 u60 60) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3413,(R Z7737 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4815 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5685 u36 36) u60 60),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2285,(R Z6782 u68 68),Z2285,Z2285⟩,Z3661⟩,⟨⟨Z553,(R (R Z5050 u51 51) u127 127),Z553,Z553⟩,⟨Z1574,(R (R (R Z5859 u50 50) u117 117) u127 127),Z1574,Z1574⟩,⟨(R Z2660 u116 116),Z6948,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4020 u76 76)⟩,⟨⟨Z770,(R (R (R Z5362 u36 36) u90 90) u127 127),Z770,Z770⟩,⟨(R u106 Z1758 106),Z6176,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3030 57),(R Z7248 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4648 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5559 u93 93),Z1079,Z1079⟩,⟨(R Z2024 u111 111),Z6597,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3469⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4843 u36 36) u50 50) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,(R Z5730 u60 60),Z1359,Z1359⟩,⟨(R u62 Z2351 62),(R Z6812 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3733⟩,⟨⟨Z626,(R (R Z5233 u60 60) u93 93),Z626,Z626⟩,⟨Z1637,Z5934,Z1637,Z1637⟩,⟨Z2744,Z7016,Z2744,Z2744⟩,(R Z4087 u107 107)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5406 u50 50) u60 60) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1855,Z6245,Z1855,Z1855⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7339,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4704 u51 51) u60 60),Z194,Z194⟩,⟨Z1115,(R (R Z5589 u36 36) u107 107),Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R Z6717 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3563⟩,⟨⟨(R u65 Z421 65),(R (R Z4878 u51 51) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R (R Z5802 u50 50) u51 51) u107 107),Z1390,Z1390⟩,⟨Z2454,(R Z6852 u68 68),Z2454,Z2454⟩,Z3829⟩,⟨⟨(R Z676 u30 30),(R Z5266 u60 60),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),(R Z6016 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2840,Z7071,Z2840,Z2840⟩,Z4203⟩,⟨⟨(R u65 Z854 65),Z5432,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z6320,Z1902,Z1902⟩,⟨(R u126 Z3302 126),Z7501,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4424 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4536 u51 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z5487 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z6424,Z1957,Z1957⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z293,(R (R (R Z4793 u50 50) u76 76) u90 90),Z293,Z293⟩,⟨(R u7 Z1149 7),(R (R Z5659 u36 36) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u47 Z2202 47),(R Z6755 u68 68),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3615⟩,⟨⟨Z518,(R (R Z4967 u36 36) u93 93),Z518,Z518⟩,⟨Z1553,(R (R Z5833 u60 60) u117 117),Z1553,Z1553⟩,⟨Z2596,Z6904,Z2596,Z2596⟩,(R Z3976 u76 76)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u106 Z1740 106),Z6116,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2954 121),Z7188,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4616 u60 60) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z5525 u36 36) u93 93),Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,Z7786,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R (R Z5689 u36 36) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2299 47),(R Z6794 u68 68),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3670⟩,⟨⟨Z561,(R Z5193 u90 90),Z561,Z561⟩,⟨Z1585,(R (R (R Z5868 u51 51) u60 60) u127 127),Z1585,Z1585⟩,⟨(R Z2664 u116 116),Z6964,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z779,(R (R (R Z5384 u50 50) u90 90) u107 107),Z779,Z779⟩,⟨(R (R Z1788 u36 36) u51 51),Z6192,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u121 Z3048 121),Z7293,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4660 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R (R Z5565 u93 93) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2057,Z6628,Z2057,Z2057⟩,Z3473⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4848 u36 36) u76 76) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R (R Z5748 u60 60) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),(R Z6820 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3753⟩,⟨⟨Z647,(R Z5243 u117 117),Z647,Z647⟩,⟨Z1644,(R Z5964 u68 68),Z1644,Z1644⟩,⟨(R u62 Z2781 62),Z7038,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4096⟩,⟨⟨Z811,(R (R (R Z5413 u60 60) u90 90) u117 117),Z811,Z811⟩,⟨(R (R Z1869 u68 68) u116 116),Z6260,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u126 Z3195 126),Z7407,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4399 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4715 u60 60) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5596 u36 36) u60 60),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6727 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3569⟩,⟨⟨(R u65 Z428 65),(R (R Z4883 u50 50) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R (R (R Z5809 u51 51) u60 60) u107 107),Z1427,Z1427⟩,⟨(R u47 Z2461 47),Z6884,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3861⟩,⟨⟨Z681,(R Z5286 u50 50),Z681,Z681⟩,⟨(R u1 Z1677 1),Z6040,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7082,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4227⟩,⟨⟨(R u20 Z866 20),(R Z5439 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1921 u117 117),Z6336,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3318,Z7513,Z3318,Z3318⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4551 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5497 u50 50) u60 60),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1966,Z6452,Z1966,Z1966⟩,⟨Z3380,Z7638,Z3380,Z3380⟩⟩,⟨⟨Z297,(R Z4800 u76 76),Z297,Z297⟩,⟨(R u20 Z1193 20),(R (R Z5673 u36 36) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,(R Z6760 u68 68),Z2242,Z2242⟩,Z3632⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5027 u60 60) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1557,(R (R Z5842 u50 50) u127 127),Z1557,Z1557⟩,⟨(R (R Z2610 u116 116) u122 122),Z6918,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5350 u60 60) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1746 106),(R Z6132 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2958 121),Z7202,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4292 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4624,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R (R Z5531 u36 36) u93 93) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z6544 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445⟩,⟨⟨Z334,(R Z4831 u76 76),Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R (R Z5697 u36 36) u50 50) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2310 47),(R Z6799 u68 68),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3689⟩,⟨⟨Z605,(R (R Z5207 u90 90) u127 127),Z605,Z605⟩,⟨(R (R Z1604 u87 87) u127 127),Z5890,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2729,Z6975,Z2729,Z2729⟩,(R Z4060 u90 90)⟩,⟨⟨Z787,(R Z5390 u90 90),Z787,Z787⟩,⟨Z1797,Z6208,Z1797,Z1797⟩,⟨(R (R Z3119 u116 116) u122 122),Z7309,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5575 u50 50) u60 60) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2069,Z6656,Z2069,Z2069⟩,Z3519⟩,⟨⟨Z387,(R (R Z4868 u76 76) u107 107),Z387,Z387⟩,⟨Z1375,(R (R Z5790 u50 50) u107 107),Z1375,Z1375⟩,⟨(R u47 Z2404 47),(R Z6832 u68 68),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3763⟩,⟨⟨Z652,(R (R Z5249 u36 36) u107 107),Z652,Z652⟩,⟨Z1652,(R Z5980 u68 68),Z1652,Z1652⟩,⟨(R u126 Z2815 126),Z7042,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u1 Z830 1),(R Z5420 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1877,Z6280,Z1877,Z1877⟩,⟨(R u126 Z3203 126),(R Z7449 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4720 u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,Z5625,Z1126,Z1126⟩,⟨(R u106 Z2164 106),(R Z6734 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3575⟩,⟨⟨Z452,(R (R (R Z4893 u50 50) u76 76) u127 127),Z452,Z452⟩,⟨Z1458,(R (R (R Z5816 u60 60) u107 107) u127 127),Z1458,Z1458⟩,⟨Z2499,Z6888,Z2499,Z2499⟩,Z3874⟩,⟨⟨Z692,(R (R Z5299 u50 50) u117 117),Z692,Z692⟩,⟨(R u65 Z1694 65),Z6056,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2888 56),Z7095,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5447 u36 36),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z6360,Z1925,Z1925⟩,⟨Z3322,(R Z7526 u28 28),Z3322,Z3322⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4596 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R (R Z5509 u36 36) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1974 u110 110),Z6468,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3386,(R Z7689 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4809 u76 76) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1199 20),(R (R (R Z5678 u36 36) u60 60) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z6770 u68 68),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,Z3644⟩,⟨⟨Z547,(R Z5040 u60 60),Z547,Z547⟩,⟨Z1564,(R (R Z5852 u60 60) u127 127),Z1564,Z1564⟩,⟨Z2655,Z6926,Z2655,Z2655⟩,(R (R Z4003 u36 36) u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5357 u36 36) u50 50) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1753 106),Z6148,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4307 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4636 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5552 u93 93) u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z6576,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3454⟩,⟨⟨(R u7 Z338 7),(R (R Z4838 u36 36) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R (R (R Z5704 u36 36) u117 117) u127 127),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6807 u68 68),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3696⟩,⟨⟨Z620,(R Z5222 u93 93),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5910,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2738,(R Z6982 u28 28),Z2738,Z2738⟩,(R Z4068 u93 93)⟩,⟨⟨Z799,(R (R Z5397 u50 50) u90 90),Z799,Z799⟩,⟨(R Z1817 u107 107),Z6232,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3124,Z7326,Z3124,Z3124⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4691 u50 50) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z5582 u60 60) u93 93) u117 117),Z1108,Z1108⟩,⟨(R Z2079 u120 120),Z6700,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3528⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4874 u60 60) u76 76) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R (R Z5795 u107 107) u127 127),Z1384,Z1384⟩,⟨(R u47 Z2418 47),(R (R Z6843 u28 28) u68 68),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3809⟩,⟨⟨Z657,(R (R Z5253 u36 36) u51 51),Z657,Z657⟩,⟨Z1656,(R Z5996 u68 68),Z1656,Z1656⟩,⟨Z2825,Z7054,Z2825,Z2825⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5427 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6304,Z1894,Z1894⟩,⟨Z3229,Z7494,Z3229,Z3229⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z4732 u60 60) u127 127),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5632 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6739 u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3594⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4900 u76 76) u117 117) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5821 u60 60),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6892,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3878⟩,⟨⟨(R Z704 u110 110),(R (R Z5308 u60 60) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),Z6072,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2935 57),Z7101,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4256 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5452 u36 36) u60 60),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,Z6380,Z1931,Z1931⟩,⟨Z3335,Z7584,Z3335,Z3335⟩,(R (R Z4478 u36 36) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29878 ok29878)
