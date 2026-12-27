import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27696 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105557411561496) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 1103472078054785036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 828752500785184780) (lf 3227913) (lf 3227913))) (node (node (lf 94568470126724) (lf 116555346771992) (lf 94568470126724) (lf 94568470126724)) (node (lf 1107986675349635222) (lf 1117009263874179130) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 7181475939) (lf 134702523777060) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 999881587628425238) (lf 3522875) (lf 3522875))) (node (node (lf 1677910025) (lf 8412616103305648078876) (lf 1677910025) (lf 1677910025)) (node (lf 125908377215173) (lf 1144019866924957760) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176132714901618730) (lf 1103490773510832196) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506539) (lf 792726999885283370) (lf 3506539) (lf 3506539))) (node (node (lf 2886000675) (lf 1035933474257109032) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 8191102041038283653128) (lf 7986798679) (lf 7986798679)) (lf 981879282806915083))) (node (node (node (lf 106663500726404) (lf 94563771711512) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 9150539918246993887276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865737) (lf 1130488178797658132) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 7969786150348663422988) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 126450951569432) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956091) (lf 1117019159478976570) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 138001058676774) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 7453250307880231714852) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897477251082) (lf 954848890023739420) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736550504384708614) (lf 981894675970048072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1648386740300103726) (lf 138002266128458) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3473785) (lf 108864000032838) (lf 3473785) (lf 3473785))) (node (node (lf 3020234789) (lf 125351037075496) (lf 3020234789) (lf 3020234789)) (node (lf 1958091) (lf 1144040757645852758) (lf 1958091) (lf 1958091)) (node (lf 1121531563521802424) (lf 855758702970912776) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 954868679756480519))) (node (node (node (lf 11074117765) (lf 136347495383064) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605737) (lf 900825483422728250) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765696389844703002698) (lf 1130488178931875862) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162407) (lf 7305604288900155785236) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 1116978477548240924) (lf 10403111059) (lf 10403111059)) (node (lf 106115624304816) (lf 981890277923455040) (lf 106115624304816) (lf 106115624304816)) (node (lf 127008828350631) (lf 1130514568553513002) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 8191264186018032074788) (lf 3539285) (lf 3539285))) (node (node (lf 121506572230797) (lf 9150620974244193681436) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 9150620998433449492552) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899)) (node (lf 3473791) (lf 999903577860980798) (lf 3473791) (lf 3473791))) (node (node (lf 88859811084653856798556166) (lf 136347495612456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151123) (lf 9372063007504822370404) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 972852293282758664) (lf 2007261) (lf 2007261)) (lf 1117009263874179083))) (node (node (node (lf 79791760605869320014209030) (lf 1035937872303685656) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 20669939732) (lf 109958276907066) (lf 20669939732) (lf 20669939732)) (node (lf 8523604059) (lf 1130493676758532122) (lf 8523604059) (lf 8523604059)) (node (lf 3178801) (lf 7674755343157132083220) (lf 3178801) (lf 3178801))) (node (node (lf 85771907383428) (lf 85769020981276) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235375299) (lf 105560230510656) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 134704134553680) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 105557411708968) (lf 4228112407) (lf 4228112407)) (node (lf 972891882211819716) (lf 1144034160575987788) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056419) (lf 7674539163777948139528) (lf 2056419) (lf 2056419)) (node (lf 94560953106439) (lf 999910174930747466) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 10920940892388331929608) (lf 864785690750566444) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 117112149942421) (lf 1130507969201946632) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443547838) (lf 8191020978444014092300) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1144050653250650123)))) (node (node (node (node (lf 286731) (lf 5771690008) (lf 286731) (lf 286731)) (node (lf 11068532857727317475340) (lf 900814490588217388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 138001058463756) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 8191093036038052151308) (lf 3178765) (lf 3178765))) (node (node (lf 94568470126724) (lf 125351037157400) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576115739) (lf 7114244154) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789603) (lf 1130512369127571492) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7674728324857902694426) (lf 3408193) (lf 3408193))) (node (node (lf 5972893717) (lf 9371846795140289593372) (lf 5972893717) (lf 5972893717)) (node (lf 1026937276696404162) (lf 981894675969966152) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742765) (lf 1130525565414785092) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 882798992432857130) (lf 3309935) (lf 3309935))) (node (node (lf 11476967587) (lf 109956263641128) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162629) (lf 9371981933915436531796) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114783975) (lf 7231889363602151653384) (lf 17114783975) (lf 17114783975)) (lf 1144008871808172043))) (node (node (node (lf 2483101701) (lf 94565113888792) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 8412697176895033917484) (lf 3288719399) (lf 3288719399)) (node (lf 8120901657) (lf 134702523645972) (lf 8120901657) (lf 8120901657)) (node (lf 3326231) (lf 7453376395475658784780) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 139646433312792) (lf 1204243) (lf 1204243)) (node (lf 11732417495893935505438) (lf 1144050653250650170) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074083391570215076) (lf 1130514568285077542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 765702103586127908) (lf 3391821) (lf 3391821))) (node (node (lf 119857237680274) (lf 85769021210652) (lf 119857237680274) (lf 119857237680274)) (node (lf 126457260597442) (lf 1117002666804428872) (lf 126457260597442) (lf 126457260597442)) (node (lf 2089199) (lf 138002668781648) (lf 2089199) (lf 2089199)) (node (lf 3219847) (lf 111063023288394) (lf 3219847) (lf 3219847))) (node (node (lf 6778298373) (lf 139646433067048) (lf 6778298373) (lf 6778298373)) (node (lf 1071978771065159878) (lf 1026940568922259546) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1040507) (lf 8191237149027105013768) (lf 1040507) (lf 1040507)) (lf 1116998268757737479))) (node (node (node (lf 13221798021) (lf 954868679756480536) (lf 13221798021) (lf 13221798021)) (node (lf 11215841098488869093392) (lf 981890277923356730) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066907) (lf 1130500273559961622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 7674584206371291693076) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1116998268757835840) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 1130534359763107882) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 999889284209819684) (lf 3359067) (lf 3359067))) (node (node (lf 990878240020267148) (lf 9372062967922403770396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745161) (lf 9372062992111659581512) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091)) (node (lf 2684551175) (lf 909834883848290372) (lf 2684551175) (lf 2684551175))) (node (node (lf 15503515811) (lf 1117012562409111592) (lf 15503515811) (lf 15503515811)) (node (lf 14698569923) (lf 1144050653250650218) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 5682263784414951669772) (lf 1810621) (lf 1810621)) (lf 1026940568519524363))) (node (node (node (lf 13422895236) (lf 116553870311448) (lf 13422895236) (lf 13422895236)) (node (lf 12819308711) (lf 5771984954) (lf 12819308711) (lf 12819308711)) (node (lf 69825364451415) (lf 134702523695130) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 972858890352525332) (lf 3309873) (lf 3309873))) (node (node (lf 954848892909928580) (lf 864776895462899740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 8486484164185122619456) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282128667113555558440) (lf 138003206307928) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457381) (lf 7305793449980110340134) (lf 3457381) (lf 3457381))) (node (node (lf 4362313753) (lf 5771837480) (lf 4362313753) (lf 4362313753)) (node (lf 972891882211803272) (lf 1144039658134208588) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1859763) (lf 6493992579054663139336) (lf 1859763) (lf 1859763)) (lf 116553870016523)) (node (node (lf 58827831877675) (lf 94563771826220) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 1103496267042521096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 6272568601973985820684) (lf 3195139) (lf 3195139)) (lf 864776894657298456)))) (node (node (node (node (lf 548899) (lf 7113867288) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 981879282807177260) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901719) (lf 1103492968776024076) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 828755799320117260) (lf 3326221) (lf 3326221))) (node (node (lf 385055) (lf 1026940568519524376) (lf 385055) (lf 385055)) (node (lf 11585104751532957909018) (lf 1035947767908483130) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1130525563267301412) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 6494001601647080685604) (lf 3195205) (lf 3195205))) (node (node (lf 32437673631771) (lf 1026906483658948636) (lf 32437673631771) (lf 32437673631771)) (node (lf 1026937276495052932) (lf 1144024264971223112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941733) (lf 1130517868967493702) (lf 1941733) (lf 1941733)) (node (lf 3424627) (lf 999892582744703018) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 1026930672914726952) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 1026940568519524438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528440295513) (lf 828759097586614280) (lf 66528440295513) (lf 66528440295513)) (lf 5771837451))) (node (node (node (lf 4630618117) (lf 109955995090968) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 8486529189186280128556) (lf 4228243499) (lf 4228243499)) (node (lf 14564360392) (lf 1130512368053829652) (lf 14564360392) (lf 14564360392)) (node (lf 3277083) (lf 999876090070286348) (lf 3277083) (lf 3277083))) (node (node (lf 5570207763) (lf 900805692213231644) (lf 5570207763) (lf 5570207763)) (node (lf 17047224511) (lf 8043681241621995257920) (lf 17047224511) (lf 17047224511)) (node (lf 61029942616135) (lf 137999850209318) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 7674638258362913259556) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 981894677043822664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973843152) (lf 138003608305758) (lf 15973843152) (lf 15973843152)) (node (lf 3441021) (lf 1071978769453793374) (lf 3441021) (lf 3441021))) (node (node (lf 125355869642914) (lf 1035944469373550632) (lf 125355869642914) (lf 125355869642914)) (node (lf 1513254010118275088) (lf 9371981937213971415130) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2089211) (lf 7674737322161552801800) (lf 2089211) (lf 2089211)) (lf 119852807847947))) (node (node (node (lf 581639) (lf 105560230330392) (lf 581639) (lf 581639)) (node (lf 12886352044) (lf 1116998268757737530) (lf 12886352044) (lf 12886352044)) (node (lf 9224362949183415074970) (lf 1130512368188047382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 7969759133148945661972) (lf 3260715) (lf 3260715))) (node (node (lf 1946361877) (lf 774704904928591900) (lf 1946361877) (lf 1946361877)) (node (lf 6644392003) (lf 8412670166292385923136) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720617126) (lf 1130517867491098672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 828759099599880230) (lf 3490139) (lf 3490139))) (node (node (lf 990895282651824268) (lf 94563100622888) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 110514274869385) (lf 1144030862041055308) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 6493929528659879837704) (lf 2023669) (lf 2023669)) (node (lf 3892510731) (lf 1071964470836527172) (lf 3892510731) (lf 3892510731))) (node (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 1130488177992351752) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975227967) (lf 6493920523659648335884) (lf 69826975227967) (lf 69826975227967)) (lf 1144034160575987723))) (node (node (node (lf 352267) (lf 126450682920984) (lf 352267) (lf 352267)) (node (lf 16577405079) (lf 7114162234) (lf 16577405079) (lf 16577405079)) (node (lf 17047478490) (lf 1130512368456482842) (lf 17047478490) (lf 17047478490)) (node (lf 3473717) (lf 6493992586751244533782) (lf 3473717) (lf 3473717))) (node (node (lf 10256524826167014998022) (lf 8412580074508629049372) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042086981) (lf 8486529200181396406336) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930564976683) (lf 138004682702958) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 972868785957175334) (lf 3424615) (lf 3424615))) (node (node (lf 4362280977) (lf 7114014760) (lf 4362280977) (lf 4362280977)) (node (lf 58829979607107) (lf 139646433312844) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 7674584199774221926408) (lf 2007269) (lf 2007269)) (lf 126450682626059)) (node (node (lf 90068884532267570048622602) (lf 7822284272944942678060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834291348) (lf 1130525561388253192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 6272586616372495335436) (lf 3285391) (lf 3285391)) (lf 981870486713761816)))) (node (node (node (node (lf 1597573) (lf 864785690750451736) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1116987273641558060) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882073) (lf 1103503963892465676) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 765688909446594572) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 1035953265466703896) (lf 3288473613) (lf 3288473613)) (node (lf 12953559197) (lf 1035953265466703930) (lf 12953559197) (lf 12953559197)) (node (lf 13134568226422340206660) (lf 1130496976098770982) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260743) (lf 747687705076613156) (lf 3260743) (lf 3260743))) (node (node (lf 50031738740763) (lf 1144000075715411996) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664485213765386246) (lf 8486457146985404858440) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826438324327) (lf 1130534361642156102) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 999903583229689918) (lf 3375481) (lf 3375481))) (node (node (lf 1351717) (lf 1144024264971190312) (lf 1351717) (lf 1351717)) (node (lf 1827025) (lf 1035953265466703958) (lf 1827025) (lf 1827025)) (node (lf 206716307046488) (lf 101164197412872) (lf 206716307046488) (lf 206716307046488)) (lf 7114014731))) (node (node (node (lf 10000343173) (lf 119852807700504) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 136354006204616) (lf 972858891627593748) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845))) (node (node (lf 10134659219) (lf 981870486713860124) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389105) (lf 9150485886046581620800) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 138001058709546) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 101166076461092) (lf 3391829) (lf 3391829))) (node (node (lf 1946329101) (lf 1026906484061798428) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745223) (lf 1026930673317609544) (lf 57730333745223) (lf 57730333745223)) (node (lf 15839396016) (lf 5460866824533992112136) (lf 15839396016) (lf 15839396016)) (node (lf 3359103) (lf 7674737351848366751806) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642884) (lf 119852807929896) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 1035953265735155812) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 7674755336560062316552) (lf 2056429) (lf 2056429)) (lf 136347495530507))) (node (node (node (lf 79790579942186610048679940) (lf 954873077803057176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 417811) (lf 109956934729786) (lf 417811) (lf 417811)) (node (lf 14832803997) (lf 1130525562327777302) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 101165002719252) (lf 3440941) (lf 3440941))) (node (node (lf 5704425477) (lf 85767678803996) (lf 5704425477) (lf 5704425477)) (node (lf 15235326147) (lf 9371900858127027437632) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498665) (lf 138001461477438) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375457) (lf 882806693175001126) (lf 3375457) (lf 3375457))) (node (node (lf 778271) (lf 1026915279751708712) (lf 778271) (lf 778271)) (node (lf 119311039013061) (lf 1026940568519524428) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056439) (lf 7969669054559328321544) (lf 2056439) (lf 2056439)) (node (lf 136347495104523) (lf 999907975907491910) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 26940786647049) (lf 1144040757645852712) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 1130496974085505032) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902529086) (lf 7305577262904345001996) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1144039658134208523))) (node (node (node (lf 80999653353768227677749252) (lf 116554004594712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819161239) (lf 981901273039798330) (lf 12819161239) (lf 12819161239)) (node (lf 729169) (lf 137999044902938) (lf 729169) (lf 729169)) (node (lf 3391803) (lf 6494019608349008805910) (lf 3391803) (lf 3391803))) (node (node (lf 1237138) (lf 9371810766343270563868) (lf 1237138) (lf 1237138)) (node (lf 97926681115941660810297348) (lf 1035933474525855808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133265261609034) (lf 1130525565012131902) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 828759099868315690) (lf 3359083) (lf 3359083))) (node (node (lf 10625612833327407104016) (lf 954868679756480552) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 12175328519691862294538) (lf 1035944469373567060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495)) (lf 900814488306286603)) (node (node (lf 11544125602) (lf 864785693569187884) (lf 11544125602) (lf 11544125602)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 7969687071156861091852) (lf 3514795) (lf 3514795)) (lf 1116978477548142616))))) (node (node (node (node (node (lf 286725) (lf 109955994943512) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 900814489246040108) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 1130496974353940492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 7305649320498383061004) (lf 3260681) (lf 3260681))) (node (node (lf 10470137988) (lf 1117009263874179096) (lf 10470137988) (lf 10470137988)) (node (lf 1107989973884518550) (lf 1144030862041055290) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 7181492323) (lf 138001058660388) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119))) (node (node (lf 5972893719) (lf 8486403079600620503068) (lf 5972893719) (lf 5972893719)) (node (lf 117111478853765) (lf 9372062987713613070400) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613)) (node (lf 3162479) (lf 972878685991010346) (lf 3162479) (lf 3162479))) (node (node (lf 3422904355) (lf 105560230330408) (lf 3422904355) (lf 3422904355)) (node (lf 59928551710789) (lf 9150566961834990714964) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114800375) (lf 747672311913824264) (lf 17114800375) (lf 17114800375)) (lf 1026915279751708683))) (node (node (node (lf 1089541) (lf 981879282806915096) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 981879282807259180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426865689) (lf 1130493676355878932) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 792710507210866700) (lf 3211543) (lf 3211543))) (node (node (lf 401425) (lf 1117019159478976536) (lf 401425) (lf 401425)) (node (lf 69823350956063) (lf 1144040757645852730) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307497435301) (lf 1130507971215212582) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 7674611236765148987428) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897410068490) (lf 9150539909450900865052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127007083520195) (lf 1026930672914841672) (lf 127007083520195) (lf 127007083520195)) (node (lf 1648386740300070958) (lf 1130534361910591562) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3506553) (lf 1071965575314260038) (lf 3506553) (lf 3506553))) (node (node (lf 55528357437477) (lf 126450682921000) (lf 55528357437477) (lf 55528357437477)) (node (lf 1827015) (lf 136347495776342) (lf 1827015) (lf 1827015)) (node (lf 1121531563521802424) (lf 7305793433487435923464) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105558888153099))) (node (node (node (lf 13221601413) (lf 139646432919576) (lf 13221601413) (lf 13221601413)) (node (lf 26941055115281) (lf 105558217064506) (lf 26941055115281) (lf 26941055115281)) (node (lf 12765696389844703002650) (lf 1130493676490096662) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227943) (lf 7969687075554907602964) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 1144000075715117084) (lf 12013723795) (lf 12013723795)) (node (lf 106115490054320) (lf 1026926274868248640) (lf 106115490054320) (lf 106115490054320)) (node (lf 135805726941351) (lf 1130517867088445482) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 8191291207615796346916) (lf 3359063) (lf 3359063))) (node (node (lf 103914386137229) (lf 9371981903129110954012) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 9371981927318366765128) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 5682263782215928414216) (lf 1007715) (lf 1007715)) (node (lf 3506559) (lf 7674737355146901635140) (lf 3506559) (lf 3506559))) (node (node (lf 10847144904496058220550) (lf 139646433148968) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698586323) (lf 1117019159479009382) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 999873891047030792) (lf 2007229) (lf 2007229)) (lf 1144030862041055243))) (node (node (node (lf 1122436) (lf 109958276907032) (lf 1122436) (lf 1122436)) (node (lf 169328146415636) (lf 1117002666804314170) (lf 169328146415636) (lf 169328146415636)) (node (lf 8523604055) (lf 1130494776270176282) (lf 8523604055) (lf 8523604055)) (node (lf 3211569) (lf 7969930269934786052116) (lf 3211569) (lf 3211569))) (node (node (lf 954848892909928580) (lf 1116978477548388380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 1116998268757917760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 138002669437008) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375461) (lf 999900283486847014) (lf 3375461) (lf 3375461))) (node (node (lf 6375596055) (lf 109955995090984) (lf 6375596055) (lf 6375596055)) (node (lf 936859236700815496) (lf 1035953265466703948) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056403) (lf 693629116385280008) (lf 2056403) (lf 2056403)) (node (lf 94560953106443) (lf 999913473465630800) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 1400875) (lf 900814488306401324) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 1103489669972656136) (lf 121510599237829) (lf 121510599237829)) (node (lf 9408965512754617893054) (lf 666609717644263436) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 85764591550488)))) (node (node (node (node (lf 548875) (lf 119852807553048) (lf 548875) (lf 548875)) (node (lf 11068532859376786243596) (lf 9150485875051465343020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426882133) (lf 1130507969470382092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 738667311682322444) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 7114244120) (lf 253969) (lf 253969)) (node (lf 34638576050203) (lf 136347495612474) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 882790196339834906) (lf 3440961) (lf 3440961))) (node (node (lf 48929945329673) (lf 954848888547278876) (lf 48929945329673) (lf 48929945329673)) (node (lf 954873085387358340) (lf 1026930672914759752) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693645) (lf 134703328591940) (lf 7315693645) (lf 7315693645)) (node (lf 3342703) (lf 891806191687614506) (lf 3342703) (lf 3342703))) (node (node (lf 12013838499) (lf 954873077803057192) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1117009263874359380) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089207) (lf 7305676339897124077576) (lf 2089207) (lf 2089207)) (lf 105557411708939))) (node (node (node (lf 4630585349) (lf 1116987273641295896) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 8486484153190006341676) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 138001058529300) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 909804097522712588) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 1144050653250650136) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719620923834398) (lf 900825483691229248) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1099008066820014244) (lf 1130517866820010022) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457357) (lf 828759099465662500) (lf 3457357) (lf 3457357))) (node (node (lf 14631010459) (lf 1116978477548617756) (lf 14631010459) (lf 14631010459)) (node (lf 1646665) (lf 1144024264971305032) (lf 1646665) (lf 1646665)) (node (lf 16040960177) (lf 1130534362313244752) (lf 16040960177) (lf 16040960177)) (node (lf 3375485) (lf 114361558171728) (lf 3375485) (lf 3375485))) (node (node (lf 125905692565667) (lf 116554004594728) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (node (lf 1007723) (lf 882780300735184904) (lf 1007723) (lf 1007723)) (lf 1116998268757737483))) (node (node (node (lf 73735) (lf 105558888153112) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 1026926274868150330) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675210) (lf 134702523662358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457321) (lf 7969732111551181389844) (lf 3457321) (lf 3457321))) (node (node (lf 7748434236364146507923) (lf 8043555121041219354652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 1144019866924712000) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 1130507971886301232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 1071946878650482724) (lf 3391835) (lf 3391835))) (node (node (lf 990895282651873428) (lf 94561892663336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 99135754527527676485877828) (lf 116554004594764) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811059) (lf 7674512142180183867400) (lf 811059) (lf 811059)) (node (lf 2684551179) (lf 8191291225207982391364) (lf 2684551179) (lf 2684551179))) (node (node (lf 15436406946) (lf 1144034160575987752) (lf 15436406946) (lf 15436406946)) (node (lf 14698569875) (lf 1130480481410842632) (lf 14698569875) (lf 14698569875)) (node (lf 1126034063100707004) (lf 6051198665889813790732) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 119853881704455))) (node (node (node (lf 1638537) (lf 5771984920) (lf 1638537) (lf 1638537)) (node (lf 12819308695) (lf 119852807847994) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451359) (lf 138001058578458) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 999880488116797460) (lf 3375413) (lf 3375413))) (node (node (lf 116558702747780) (lf 7822284264148849655836) (lf 116558702747780) (lf 116558702747780)) (node (lf 46734412161093) (lf 981890278997311552) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757367775272) (lf 138003608961118) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506533) (lf 8191246172719034187814) (lf 3506533) (lf 3506533))) (node (node (lf 237593) (lf 119852807700520) (lf 237593) (lf 237593)) (node (lf 1663051) (lf 1117019159478976588) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691)) (lf 5771689995)) (node (node (lf 58827831894059) (lf 981879282807029804) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406036) (lf 1130517864806744072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 6493929530858903093260) (lf 3227907) (lf 3227907)) (lf 900805692213133336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495235608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 1026915279751970860) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973401625) (lf 1130514566540247052) (lf 5973401625) (lf 5973401625)) (node (lf 3162383) (lf 7305676342096147333132) (lf 3162383) (lf 3162383))) (node (node (lf 9961448981879765155846) (lf 119853881704472) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 11585104751532957843482) (lf 119853881704506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930430971973) (lf 134701181108260) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))) (node (node (lf 50029725442067) (lf 1035913683047907356) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276696404100) (lf 954873077937373256) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941677) (lf 1130525565549002822) (lf 1941677) (lf 1941677)) (node (lf 3473779) (lf 101166881767472) (lf 3473779) (lf 3473779))) (node (node (lf 15235080355) (lf 1035937872303685672) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531337228) (lf 1035947767908483158) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1693419988264484952) (lf 7305703361494888349704) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 119852807700491))) (node (node (node (lf 2483200005) (lf 5100748824) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 1026915280154820652) (lf 7449468971) (lf 7449468971)) (node (lf 16644776148) (lf 1130514567077117972) (lf 16644776148) (lf 16644776148)) (node (lf 3293467) (lf 6493929535256949604372) (lf 3293467) (lf 3293467))) (node (node (lf 1812127763) (lf 85767007567900) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 1103512761730449446) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 7969786163542802956324) (lf 3244369) (lf 3244369))) (node (node (lf 1946378261) (lf 981870487788011548) (lf 1946378261) (lf 1946378261)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973843120) (lf 1130534363252768862) (lf 15973843120) (lf 15973843120)) (node (lf 3473789) (lf 130854232637544) (lf 3473789) (lf 3473789))) (node (node (lf 1026915284114751620) (lf 116555346772008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712329) (lf 1117012562409242714) (lf 1712329) (lf 1712329)) (node (lf 2056411) (lf 8191246156226359771144) (lf 2056411) (lf 2056411)) (lf 125351037075467))) (node (node (node (lf 1122313) (lf 1116998268757737496) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1144019866924613690) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1130514567211335702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326251) (lf 7674638249566820237332) (lf 3326251) (lf 3326251))) (node (node (lf 46731190542357) (lf 9150359765465805717532) (lf 46731190542357) (lf 46731190542357)) (node (lf 13356277955) (lf 8486457142587358347328) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1103500667773452336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 7305703377987562766374) (lf 3539291) (lf 3539291))) (node (node (lf 253979) (lf 954857684640038952) (lf 253979) (lf 253979)) (node (lf 119311039013063) (lf 7114244172) (lf 119311039013063) (lf 119311039013063)) (node (lf 2056437) (lf 828744803935240200) (lf 2056437) (lf 2056437)) (node (lf 105557411430411) (lf 909835983359918150) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 26940786663433) (lf 1144039658134208552) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 1103472077786349576) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975096895) (lf 828743704692031500) (lf 69826975096895) (lf 69826975096895)) (lf 125351439925259))) (node (node (node (lf 614411) (lf 7114162200) (lf 614411) (lf 614411)) (node (lf 12819259559) (lf 136347495530554) (lf 12819259559) (lf 12819259559)) (node (lf 6376071249) (lf 1130514567479771162) (lf 6376071249) (lf 6376071249)) (node (lf 3506485) (lf 7231862349700968775702) (lf 3506485) (lf 3506485))) (node (node (lf 84023517438318590189256710) (lf 8486367050803601473564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042021381) (lf 1026926275271098432) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076801099) (lf 1130512370872401982) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 999890383721447462) (lf 3457383) (lf 3457383))) (node (node (lf 204817) (lf 136347495383080) (lf 204817) (lf 204817)) (node (lf 12175256454401242972170) (lf 1144050653250650188) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2007253) (lf 8191093033839028895752) (lf 2007253) (lf 2007253)) (lf 139646432772107)) (node (node (lf 90068884532267569981440010) (lf 864785692227010604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775721031) (lf 134699302060040) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163)) (lf 1026906483658555416)))) (node (node (node (node (lf 1335443) (lf 900814488306286616) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1144008871808434220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385289) (lf 1130525561656688652) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 828759097855049740) (lf 3293455) (lf 3293455))) (node (node (lf 5435957261) (lf 125351439925272) (lf 5435957261) (lf 5435957261)) (node (lf 12684992669) (lf 125351439925306) (lf 12684992669) (lf 12684992669)) (node (lf 13134568226422340206628) (lf 1130500274633703462) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293511) (lf 8781397866791225835556) (lf 3293511) (lf 3293511))) (node (node (lf 50031738707987) (lf 8043735265026314502172) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736542807803314182) (lf 954873079279550536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076833839) (lf 1130517869235929162) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408249) (lf 972885284000301124) (lf 3408249) (lf 3408249))) (node (node (lf 2751766563) (lf 116553870311464) (lf 2751766563) (lf 2751766563)) (node (lf 1958097) (lf 1117018059967332438) (lf 1958097) (lf 1958097)) (node (lf 136905775325369) (lf 7231979435594699227144) (lf 136905775325369) (lf 136905775325369)) (lf 136347495383051))) (node (node (node (lf 11074084997) (lf 125351036928024) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1116987273641803820) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 134700107366420) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 675621314945531924) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 1026906483658653724) (lf 10403094675) (lf 10403094675)) (node (lf 106115557171377) (lf 9371846814931498893376) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798918) (lf 1130507971483648042) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 8191237164420267802660) (lf 3424597) (lf 3424597))) (node (node (lf 1279038238836817932) (lf 9150611967044938924060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259986953) (lf 9150611991234194735176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007735) (lf 5682227753418909384712) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 8191246185913173721150) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 125351037157416) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 9150621013826612281444) (lf 5704933395) (lf 5704933395)) (node (lf 2056413) (lf 909801898499457032) (lf 2056413) (lf 2056413)) (lf 139646433067019))) (node (node (node (lf 79791760533807327459983364) (lf 109956934729752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 981894675969933370) (lf 1466531) (lf 1466531)) (node (lf 121510666338460) (lf 134700241584150) (lf 121510666338460) (lf 121510666338460)) (node (lf 3457325) (lf 7674728321559367811092) (lf 3457325) (lf 3457325))) (node (node (lf 83418980732527781374738436) (lf 981870486714007580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161600707) (lf 981890277923536960) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 134703329247300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 891813892429758502) (lf 3408225) (lf 3408225))) (node (node (lf 2080595991) (lf 94565113888808) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 1035947767908483148) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 675614717875765256) (lf 2023651) (lf 2023651)) (node (lf 85765799510027) (lf 8781650087062056714310) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 57727649128485) (lf 136347495776296) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531272257522401300) (lf 1130500272620437512) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 14093884496544902398014) (lf 7453151215494289850380) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 126450951569419))) (node (node (node (lf 81000833945388945089052676) (lf 981901273039798296) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16577454231) (lf 1026937269984591930) (lf 16577454231) (lf 16577454231)) (node (lf 193520355442768) (lf 1130534358689366042) (lf 193520355442768) (lf 193520355442768)) (node (lf 3440955) (lf 972878684648833046) (lf 3440955) (lf 3440955))) (node (node (lf 1677910037) (lf 900805692481929244) (lf 1677910037) (lf 1677910037)) (node (lf 117111478853827) (lf 9150620994035402981440) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133265261609002) (lf 134702925938750) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 7305703380186586021930) (lf 3391851) (lf 3391851))) (node (node (lf 1335331) (lf 105558888153128) (lf 1335331) (lf 1335331)) (node (lf 14631395522) (lf 116555346788436) (lf 14631395522) (lf 14631395522)) (node (lf 8121147479) (lf 828753600028393480) (lf 8121147479) (lf 8121147479)) (lf 94563100622859)) (node (node (lf 1400994) (lf 9150449846254446313516) (lf 1400994) (lf 1400994)) (node (lf 47834326425623) (lf 666609718919331852) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 8191048000041778364428) (lf 3383707) (lf 3383707)) (lf 1144000075715018776))))) (node (node (node (node (node (lf 548869) (lf 5100601368) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 8043681230626878980140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1130500272888872972) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7453223273088327909388) (lf 3293449) (lf 3293449))) (node (node (lf 11543879812) (lf 1144030862041055256) (lf 11543879812) (lf 11543879812)) (node (lf 16711688377) (lf 119852807929914) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1103489671851704356) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887))) (node (node (lf 48929945346057) (lf 900805694495195164) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907571875973) (lf 954873077803089992) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742821) (lf 1103496271069052996) (lf 7315742821) (lf 7315742821)) (node (lf 3244399) (lf 999900283755282474) (lf 3244399) (lf 3244399))) (node (node (lf 6644129827) (lf 1116998268757737512) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 8781397851398063046664) (lf 16712130791) (lf 16712130791)) (lf 94565113888779))) (node (node (node (lf 872488965) (lf 1026915279751708696) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 1035922479141011500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901705) (lf 1130494775867523092) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 972878683977744396) (lf 3227927) (lf 3227927))) (node (node (lf 663569) (lf 1144040757645852696) (lf 663569) (lf 663569)) (node (lf 69823216705583) (lf 136347495776314) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820260036) (lf 1103490771497566246) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 7969759141945038684196) (lf 3195211) (lf 3195211))) (node (node (lf 120407060603027) (lf 1026906483659030556) (lf 120407060603027) (lf 120407060603027)) (node (lf 15503794375) (lf 1035937872303800392) (lf 15503794375) (lf 15503794375)) (node (lf 17114718439) (lf 1130525566220091472) (lf 17114718439) (lf 17114718439)) (node (lf 3539321) (lf 972888582535184458) (lf 3539321) (lf 3539321))) (node (node (lf 6778331173) (lf 7114162216) (lf 6778331173) (lf 6778331173)) (node (lf 1958087) (lf 1144050653250650198) (lf 1958087) (lf 1958087)) (node (lf 136905573990584) (lf 7453367386077380771848) (lf 136905573990584) (lf 136905573990584)) (lf 981890277923356683))) (node (node (node (lf 11074183301) (lf 900825483422728216) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 954868679756480570) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765696389844702937114) (lf 1130494776001740822) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260711) (lf 6272631656766815633428) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 7379472334386467536924) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1035933474257207360) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1130525563669954602) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 936838889426518052) (lf 3424599) (lf 3424599))) (node (node (lf 121506572181645) (lf 1116978477548781596) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333810761) (lf 1117002666804592712) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007699) (lf 6493920521460625080328) (lf 1007699) (lf 1007699)) (node (lf 3539327) (lf 891820485338775620) (lf 3539327) (lf 3539327))) (node (node (lf 10847144907794660253702) (lf 1035947767908483112) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14295916739) (lf 1144040757645885542) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 1071931485487693832) (lf 1941725) (lf 1941725)) (lf 7114244107))) (node (node (node (lf 13422895236) (lf 1117002666804314136) (lf 13422895236) (lf 13422895236)) (node (lf 20669825044) (lf 1144024264971190330) (lf 20669825044) (lf 20669825044)) (node (lf 6376054815) (lf 1130496975293464602) (lf 6376054815) (lf 6376054815)) (node (lf 3244337) (lf 8191291198819703324692) (lf 3244337) (lf 3244337))) (node (node (lf 116558702747794) (lf 1144000075715264540) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 1144019866924793920) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 134704671424600) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391845) (lf 101166210678822) (lf 3391845) (lf 3391845))) (node (node (lf 6375858207) (lf 5100748840) (lf 6375858207) (lf 6375858207)) (node (lf 972888033719779464) (lf 125351439925324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056371) (lf 6125057697579801018376) (lf 2056371) (lf 2056371)) (node (lf 105557411561483) (lf 999917871512141912) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 25841543503907) (lf 94563100737580) (lf 25841543503907) (lf 25841543503907)) (node (lf 121510599237781) (lf 1130512367248523272) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371)) (lf 774704900767711256)))) (node (node (node (node (lf 286739) (lf 125351036780568) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 9371846803936382615596) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603545) (lf 1103489670241091596) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 385041) (lf 136347495612440) (lf 385041) (lf 385041)) (node (lf 32439015923739) (lf 139646433148986) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 1130517866685792292) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 891797395594592282) (lf 3522881) (lf 3522881))) (node (node (lf 5972893705) (lf 85767678951452) (lf 5972893705) (lf 5972893705)) (node (lf 1026930679425286276) (lf 109958276939848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 1130514570432561222) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 8191264189316566958122) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 109956934729768) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386436) (lf 1144030862041235540) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023655) (lf 7453250292487068925960) (lf 2023655) (lf 2023655)) (lf 5100748811))) (node (node (node (lf 1409392645) (lf 1144008871808172056) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 981879283881033772) (lf 7449485359) (lf 7449485359)) (node (lf 136903762026697) (lf 1130507970007253012) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 8781559983183671934988) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 774704900767809564) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719070832476190) (lf 7822320312737077985344) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7305703376888051138596) (lf 3490125) (lf 3490125))) (node (node (lf 119857237680274) (lf 1144000075715493916) (lf 119857237680274) (lf 119857237680274)) (node (lf 44535120453701) (lf 8412697192288196706376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040730801) (lf 134704670769240) (lf 16040730801) (lf 16040730801)) (node (lf 3391869) (lf 999917876880851032) (lf 3391869) (lf 3391869))) (node (node (lf 125905692565637) (lf 981901273039798312) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448841) (lf 1035947768177016922) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 8781532959386884407304) (lf 1007707) (lf 1007707)) (lf 109958276907019))) (node (node (node (lf 188423) (lf 981890277923356696) (lf 188423) (lf 188423)) (node (lf 11215908654132681310224) (lf 1035933474257109050) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224371956933029675162) (lf 138001058545686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 5570617411) (lf 954868679890862144) (lf 5570617411) (lf 5570617411)) (node (lf 1071983720075411622) (lf 1130512369932877872) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987))) (node (node (lf 990895282651873420) (lf 864785690750451752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 114912455614661) (lf 116555346772044) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 7969660047360073564168) (lf 679987) (lf 679987)) (node (lf 94560952975371) (lf 936856481612562500) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 981901281160872082) (lf 1130484879457419272) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089087) (lf 6124985642184786214924) (lf 2089087) (lf 2089087)) (lf 119853881704459))) (node (node (node (lf 106507) (lf 119852807847960) (lf 106507) (lf 106507)) (node (lf 12416508055) (lf 125351037075514) (lf 12416508055) (lf 12416508055)) (node (lf 12913288357382577635358) (lf 1130507970409906202) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3391797) (lf 6125012669280108625942) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 864776896133988380) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 9150566950839874437184) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030211084363) (lf 16443179112) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 891803992664358950) (lf 3539301) (lf 3539301))) (node (node (lf 237585) (lf 125351036928040) (lf 237585) (lf 237585)) (node (lf 50032947060803) (lf 1144040757645852748) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 7231862342004387381256) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119852807553035)) (node (node (lf 90067113590792198824411146) (lf 94565114003500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 6051225687487578062860) (lf 3252619) (lf 3252619)) (lf 85767007469592)))) (node (node (node (node (lf 1204357) (lf 139646432772120) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 1035922479140929580) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426882121) (lf 1103496267310956556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 1117012562409111576) (lf 1140957193) (lf 1140957193)) (node (lf 11585104749883086422042) (lf 1117012562409111610) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 1103512761596231716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7674593222366639472676) (lf 3211591) (lf 3211591))) (node (node (lf 50031738724379) (lf 85769021128732) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 8043735289215570313288) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 134703462809670) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 891809490222497840) (lf 3506547) (lf 3506547))) (node (node (lf 12013887651) (lf 109958276907048) (lf 12013887651) (lf 12013887651)) (node (lf 1712331) (lf 119853881704534) (lf 1712331) (lf 1712331)) (node (lf 206716307161192) (lf 792708308187611144) (lf 206716307161192) (lf 206716307161192)) (lf 125351036928011))) (node (node (node (lf 4630683653) (lf 116553870163992) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 136354006204616) (lf 1103496267847827476) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391773) (lf 828744804740546580) (lf 3391773) (lf 3391773))) (node (node (lf 3422773267) (lf 954848888546983964) (lf 3422773267) (lf 3422773267)) (node (lf 4362592305) (lf 8486403099391829803072) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 1130534359494672422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 8191147092427720228900) (lf 3342673) (lf 3342673))) (node (node (lf 1946378253) (lf 9150566931048665137180) (lf 1946378253) (lf 1946378253)) (node (lf 57729796874311) (lf 9371927884122838220872) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857723101360) (lf 134706147213416) (lf 130857723101360) (lf 130857723101360)) (node (lf 3506557) (lf 7305793463174249873470) (lf 3506557) (lf 3506557))) (node (node (lf 125355399856260) (lf 1117009263874179112) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 1144034160576118874) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 891787499989942280) (lf 1007725) (lf 1007725)) (lf 126450682920971))) (node (node (node (lf 40134925950981) (lf 1144019866924613656) (lf 40134925950981) (lf 40134925950981)) (node (lf 483379) (lf 109956263641146) (lf 483379) (lf 483379)) (node (lf 14832853205) (lf 1130517865746268182) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 7969786154746709934100) (lf 3375405) (lf 3375405))) (node (node (lf 5704458261) (lf 864776894657544220) (lf 5704458261) (lf 5704458261)) (node (lf 13624713411) (lf 954868681233039424) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1130525564072607792) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 792724800862027814) (lf 3277151) (lf 3277151))) (node (node (lf 253975) (lf 94563771711528) (lf 253975) (lf 253975)) (node (lf 114912455614601) (lf 136347495612492) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267)) (node (lf 7113736203) (lf 8191291226307494019142) (lf 7113736203) (lf 7113736203))) (node (node (lf 57727649128487) (lf 126450951569448) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522516036) (lf 1130493675550572552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983)) (lf 1117018059967332359))) (node (node (node (lf 1155085) (lf 136347495530520) (lf 1155085) (lf 1155085)) (node (lf 12819259543) (lf 139646433067066) (lf 12819259543) (lf 12819259543)) (node (lf 778329) (lf 1130517866014703642) (lf 778329) (lf 778329)) (node (lf 3522869) (lf 738672809240461334) (lf 3522869) (lf 3522869))) (node (node (lf 10256777031044749778950) (lf 864776897476165660) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 97926090784102505085681668) (lf 9150611986836148224064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 1130514569895690302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3228009) (lf 8781650069469870669862) (lf 3228009) (lf 3228009))) (node (node (lf 532505) (lf 900825483422728232) (lf 532505) (lf 532505)) (node (lf 12175328511995280900106) (lf 981901273039814740) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2023543) (lf 738665112659066888) (lf 2023543) (lf 2023543)) (lf 94561892663307)) (node (node (lf 11544125602) (lf 8412580083304722071596) (lf 11544125602) (lf 11544125602)) (node (lf 52232775720983) (lf 137997836943368) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935)) (lf 1035913683047514136)))) (node (node (node (node (lf 1597587) (lf 94563100622872) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 8412670155297269645356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120901717) (lf 1130534357749841932) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 7305703363693911605260) (lf 3326223) (lf 3326223))) (node (node (lf 139273) (lf 1117018059967332376) (lf 139273) (lf 139273)) (node (lf 1564735) (lf 1117018059967332410) (lf 1564735) (lf 1564735)) (node (lf 13134550210374361710628) (lf 134702523793446) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 828755800930730020) (lf 3342663) (lf 3342663))) (node (node (lf 85231410240267290920763402) (lf 8412670146501176623132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821732469624815622) (lf 9150539933640156676168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324271) (lf 1130522267282505802) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424633) (lf 107764488405060) (lf 3424633) (lf 3424633))) (node (node (lf 3020202019) (lf 5771984936) (lf 3020202019) (lf 3020202019)) (node (lf 1663175) (lf 1144039658134208598) (lf 1663175) (lf 1663175)) (node (lf 136905708437720) (lf 7305766411889671651336) (lf 136905708437720) (lf 136905708437720)) (lf 139646432919563))) (node (node (node (lf 13221568645) (lf 126450682773528) (lf 13221568645) (lf 13221568645)) (node (lf 26941189365801) (lf 1144008871808679980) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232909840411) (lf 137998642249748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 1035913683047612444) (lf 12013707411) (lf 12013707411)) (node (lf 869299194305118384) (lf 954868679756578880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214782563847118798886) (lf 1130511270018580522) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 7969885242734605287460) (lf 3473749) (lf 3473749))) (node (node (lf 86322065875085) (lf 9371972895929856196636) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 9371972920119112007752) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 6051162634893771505672) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 891817186803892286) (lf 3408255) (lf 3408255))) (node (node (lf 56627600613411) (lf 126450683002920) (lf 56627600613411) (lf 56627600613411)) (node (lf 6107619411) (lf 1117018059967381604) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 8191291192222633558024) (lf 2056381) (lf 2056381)) (lf 1026937269984591883))) (node (node (node (lf 79791760605864921497911300) (lf 981894675969933336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466515) (lf 1026930672914726970) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 137998776467478) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 7674737328758622568468) (lf 3506477) (lf 3506477))) (node (node (lf 117108525670547) (lf 1026906483658801180) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 1026926274868330560) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 138001998348358) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440993) (lf 909828290939273254) (lf 3440993) (lf 3440993))) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 119310502109321) (lf 119853881704524) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 7231817306008113594376) (lf 2023635) (lf 2023635)) (node (lf 864776894657298443) (lf 1071965570348154950) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 57727112224777) (lf 139646433312808) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530437) (lf 134702523547656) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555360443678942) (lf 7674512144379207122956) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 136347495776267))) (node (node (node (lf 81000834017446539126980612) (lf 1026937269984591896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974287270054) (lf 1035944469373550650) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 101165136936982) (lf 3473723) (lf 3473723))) (node (node (lf 13745439023113) (lf 900805693153017884) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571876035) (lf 9371981922920320254016) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261412394) (lf 138001460822078) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441003) (lf 7453277332776530870314) (lf 3441003) (lf 3441003))) (node (node (lf 2617548835) (lf 981890277923356712) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 1117009263874195540) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 7305658325498614562824) (lf 8523800679) (lf 8523800679)) (lf 954857684640038923)) (node (node (lf 1417261) (lf 9371810775139363586092) (lf 1417261) (lf 1417261)) (node (lf 65427317907527) (lf 1130484879725854732) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 8781343810401557757964) (lf 3178761) (lf 3178761)) (lf 94560953106456))))) (node (node (node (node (node (lf 155659) (lf 116553870016536) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 8412616112101741101100) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5973401685) (lf 134702523580428) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 7969732107153134878732) (lf 3326217) (lf 3326217))) (node (node (lf 11544002701) (lf 119852807929880) (lf 11544002701) (lf 11544002701)) (node (lf 16644571321) (lf 125351037157434) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 1103490771363348516) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 101165405372442) (lf 3350935) (lf 3350935))) (node (node (lf 1677893641) (lf 9150485866255372320796) (lf 1677893641) (lf 1677893641)) (node (lf 125908377182341) (lf 109956934762568) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742797) (lf 1103500669115629636) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 101166479114282) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 1144019866924613672) (lf 11208532131) (lf 11208532131)) (node (lf 59928551710733) (lf 9150621005030519259220) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040055) (lf 6494019600652427411464) (lf 2040055) (lf 2040055)) (lf 1116987273641295883))) (node (node (node (lf 1409359877) (lf 1035922479140667416) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 1116987273641639980) (lf 3288719403) (lf 3288719403)) (node (lf 5973286937) (lf 1130496974890811412) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 101164465848332) (lf 3277079) (lf 3277079))) (node (node (lf 5436219409) (lf 136347495776280) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705567) (lf 139646433312826) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099008066820260004) (lf 1130512369261789222) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260747) (lf 8191120070829955956772) (lf 3260747) (lf 3260747))) (node (node (lf 10470252690) (lf 1035913683047989276) (lf 10470252690) (lf 10470252690)) (node (lf 15503777987) (lf 109958277021768) (lf 15503777987) (lf 15503777987)) (node (lf 1958119) (lf 134704133898320) (lf 1958119) (lf 1958119)) (node (lf 3187075) (lf 999910180299456586) (lf 3187075) (lf 3187075))) (node (node (lf 6778363941) (lf 136347495530536) (lf 6778363941) (lf 6778363941)) (node (lf 1958111) (lf 8486529214475047567450) (lf 1958111) (lf 1958111)) (node (lf 2056315) (lf 7674728314962298044424) (lf 2056315) (lf 2056315)) (lf 105560230330379))) (node (node (node (lf 13221666949) (lf 105558217064472) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 105558888153146) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765696388194831515674) (lf 1130496975025029142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309863) (lf 6493992585651732906004) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 774704902915325980) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 105560230428736) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 134701583761450) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 972867686445547556) (lf 3490135) (lf 3490135))) (node (node (lf 846763051944411276) (lf 1144000075715657756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874249) (lf 1144024264971468872) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007667) (lf 828743704423596040) (lf 1007667) (lf 1007667)) (node (lf 85763786211339) (lf 7674755369545411149892) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 10847144907794593103878) (lf 119853881704488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 9372063008604333998182) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 5534689831825006821388) (lf 1941693) (lf 1941693)) (lf 139646433148939))) (node (node (node (lf 13422895236) (lf 1144024264971190296) (lf 13422895236) (lf 13422895236)) (node (lf 12416606375) (lf 116553870311482) (lf 12416606375) (lf 12416606375)) (node (lf 8523603999) (lf 1130500273828397082) (lf 8523603999) (lf 8523603999)) (node (lf 3260721) (lf 936830093333495828) (lf 3260721) (lf 3260721))) (node (node (lf 116558232961156) (lf 7379562406379015110684) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412128323) (lf 8412697187890150195264) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500509225) (lf 118759604838488) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424613) (lf 1071957877524906022) (lf 3424613) (lf 3424613))) (node (node (lf 253981) (lf 116553870164008) (lf 253981) (lf 253981)) (node (lf 972891882211819656) (lf 1117018059967332428) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1859795) (lf 6272631650169745866760) (lf 1859795) (lf 1859795)) (node (lf 5100601355) (lf 1071978764487688286) (lf 5100601355) (lf 5100601355))) (node (node (lf 58827026571307) (lf 954857684640153644) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307415701) (lf 1130514566271811592) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 6051207673089068548108) (lf 3187075) (lf 3187075)) (lf 85765799510040)))) (node (node (node (node (lf 548883) (lf 126450682626072) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 954857684640301100) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973401673) (lf 1130512367516958732) (lf 5973401673) (lf 5973401673)) (node (lf 3260685) (lf 7453232280287582666764) (lf 3260685) (lf 3260685))) (node (node (lf 253959) (lf 139646433148952) (lf 253959) (lf 253959)) (node (lf 11585104751532957909034) (lf 1026940568519524410) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1035953273856082082) (lf 1103500666968145956) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 936833391868379162) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 981870486714155036) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 1117002666804346952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 1103496271203270726) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 909820590197129258) (lf 3359091) (lf 3359091))) (node (node (lf 11476983971) (lf 981894675969933352) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 9372062998708729348180) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2039929) (lf 765686710423339016) (lf 2039929) (lf 2039929)) (lf 116553870163979))) (node (node (node (lf 2483134469) (lf 105557411708952) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 136354006204616) (lf 1103489670777962516) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244315) (lf 972854492306014220) (lf 3244315) (lf 3244315))) (node (node (lf 3422724115) (lf 864776894657396764) (lf 3422724115) (lf 3422724115)) (node (lf 17114341567) (lf 900825484362317888) (lf 17114341567) (lf 17114341567)) (node (lf 65428391796839) (lf 134701315325990) (lf 65428391796839) (lf 65428391796839)) (node (lf 3178833) (lf 7453277329477995986980) (lf 3178833) (lf 3178833))) (node (node (lf 14631002258) (lf 8412697168098940895260) (lf 14631002258) (lf 14631002258)) (node (lf 48933166964805) (lf 8486484168583169130568) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906513073) (lf 1130534362850115672) (lf 15906513073) (lf 15906513073)) (node (lf 3416479) (lf 118759604682840) (lf 3416479) (lf 3416479))) (node (node (lf 94569074278532) (lf 1026937269984591912) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436448785) (lf 9150621008329054142554) (lf 5436448785) (lf 5436448785)) (node (lf 1007675) (lf 7453376393276635529224) (lf 1007675) (lf 1007675)) (lf 116553870311435))) (node (node (node (lf 319495) (lf 1026926274868150296) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 105560230330426) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029609626) (lf 1130507970141470742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 6494019607249497178132) (lf 3244331) (lf 3244331))) (node (node (lf 5704425491) (lf 8486276978811053899804) (lf 5704425491) (lf 5704425491)) (node (lf 5570650179) (lf 8043735284817523802176) (lf 5570650179) (lf 5570650179)) (node (lf 1108012517094375590) (lf 1130514568956166192) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 765703203097755686) (lf 3473755) (lf 3473755))) (node (node (lf 8117414155484147122316) (lf 900814488306286632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502125765) (lf 1117009263874179148) (lf 119310502125765) (lf 119310502125765)) (node (lf 13651140118577370775602) (lf 666607518621007880) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3892510727) (lf 999906876395864132) (lf 3892510727) (lf 3892510727))) (node (node (lf 22542605918217) (lf 125351439925288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 69826975227999) (lf 6272559594774731063308) (lf 69826975227999) (lf 69826975227999)) (lf 1117012562409111563))) (node (node (node (lf 221195) (lf 125351037075480) (lf 221195) (lf 221195)) (node (lf 16577405095) (lf 126450682921018) (lf 16577405095) (lf 16577405095)) (node (lf 17114587355) (lf 1130511268944838682) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 6272631657866327261206) (lf 3424565) (lf 3424565))) (node (node (lf 47830836387863) (lf 8043645193033766928412) (lf 47830836387863) (lf 47830836387863)) (node (lf 55531042054213) (lf 9371927879724791709760) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084331) (lf 16845832296) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408231) (lf 936839988938145830) (lf 3408231) (lf 3408231))) (node (node (lf 532509) (lf 126450682773544) (lf 532509) (lf 532509)) (node (lf 58829979623499) (lf 136347495776332) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 7305649318299359805448) (lf 2040053) (lf 2040053)) (lf 125351036780555)) (node (node (lf 90068884478223274941366282) (lf 1116987273641410604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 1130522262853320712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 6125012663782550487052) (lf 3260675) (lf 3260675)) (lf 85767678558232)))) (node (node (node (node (lf 1335429) (lf 94561892663320) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 94565114150956) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106505241) (lf 1130517865075179532) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 7969759128750899150860) (lf 3244303) (lf 3244303))) (node (node (lf 139277) (lf 1144034160575987736) (lf 139277) (lf 139277)) (node (lf 12953559213) (lf 1144034160575987770) (lf 12953559213) (lf 12953559213)) (node (lf 59930162274341) (lf 1130534359360454692) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227975) (lf 8191102056431446442020) (lf 3227975) (lf 3227975))) (node (node (lf 50029859659795) (lf 1116978477548535836) (lf 50029859659795) (lf 50029859659795)) (node (lf 56630687899719) (lf 8412670170690432434248) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1103512763877933126) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 972874283515314224) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 1117002666804314152) (lf 15235113123) (lf 15235113123)) (node (lf 1712327) (lf 1144034160575987798) (lf 1712327) (lf 1712327)) (node (lf 206716307161176) (lf 972878683709308936) (lf 206716307161176) (lf 206716307161176)) (lf 126450682773515))) (node (node (node (lf 9463472261) (lf 5771837464) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 9371972904725949218860) (lf 7449468967) (lf 7449468967)) (node (lf 16644776136) (lf 1130517865612050452) (lf 16644776136) (lf 16644776136)) (node (lf 3490077) (lf 7674521155976508391444) (lf 3490077) (lf 3490077))) (node (node (lf 5570256915) (lf 85767678656540) (lf 5570256915) (lf 5570256915)) (node (lf 175926223028272) (lf 900825485704495168) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 1130500274902138922) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 792723701350400036) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 9371927859933582409756) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973613744) (lf 138004682096744) (lf 15973613744) (lf 15973613744)) (node (lf 3539325) (lf 882809987549134910) (lf 3539325) (lf 3539325))) (node (node (lf 1026915284114751620) (lf 1144030862041055272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 9372063002007264231514) (lf 5839167571) (lf 5839167571)) (node (lf 25502367852) (lf 8781541966586139164680) (lf 25502367852) (lf 25502367852)) (lf 7114162187))) (node (node (node (lf 40134926082057) (lf 109956263641112) (lf 40134926082057) (lf 40134926082057)) (node (lf 417827) (lf 954873077803057210) (lf 417827) (lf 417827)) (node (lf 14832853149) (lf 1130522263792844822) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 972878684514615316) (lf 3391789) (lf 3391789))) (node (node (lf 5704491029) (lf 85767007715356) (lf 5704491029) (lf 5704491029)) (node (lf 14161584323) (lf 9150539929242110165056) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 1130534360165761072) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 516127) (lf 981879282806915112) (lf 516127) (lf 516127)) (node (lf 119310502125705) (lf 139646433149004) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007219) (lf 7674521149379438624776) (lf 2007219) (lf 2007219)) (node (lf 136347495104519) (lf 936857581124190278) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 57727112241161) (lf 1117019159478976552) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531272257522515988) (lf 1130494775062216712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902529118) (lf 7231790286609372577804) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1117018059967332363))) (node (node (node (lf 42334217805837) (lf 139646433067032) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013854871) (lf 116554004594746) (lf 12013854871) (lf 12013854871)) (node (lf 778321) (lf 1130525562596212762) (lf 778321) (lf 778321)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035))) (node (node (lf 10256777031044682629126) (lf 9150449837458353291292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681079912863791333380) (lf 9371972915721065496640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 58830516477995) (lf 1130517868430622782) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309929) (lf 1071947978162110502) (lf 3309929) (lf 3309929))) (node (node (lf 532497) (lf 105558217064488) (lf 532497) (lf 532497)) (node (lf 12175328519691929477130) (lf 1026937269984608340) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8523817079) (lf 8781388844198808289288) (lf 8523817079) (lf 8523817079)) (lf 864785690750451723)) (node (node (lf 1409195) (lf 8486367059599694495788) (lf 1409195) (lf 1409195)) (node (lf 48934106488855) (lf 1130534357481406472) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251)) (lf 85769020735512)))) (node (node (node (node (lf 1597603) (lf 954857684640038936) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 954857686116761644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973385241) (lf 1130485979774369812) (lf 5973385241) (lf 5973385241)) (node (lf 3195157) (lf 7453277316283856453644) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 1144039658134208536) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244511) (lf 126450951569466) (lf 35738356244511) (lf 35738356244511)) (node (lf 13134568224772871192612) (lf 101166210834470) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457353) (lf 7305676355290286866468) (lf 3457353) (lf 3457353))) (node (node (lf 85232590831888008332066826) (lf 8486457122796149047324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504451858438) (lf 9371900862525073948744) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1648378493627318318) (lf 1130525565817438282) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251))) (node (node (lf 6778298403) (lf 119852807847976) (lf 6778298403) (lf 6778298403)) (node (lf 1827019) (lf 1117019159478976598) (lf 1827019) (lf 1827019)) (node (lf 136905708437688) (lf 7674701293364533772296) (lf 136905708437688) (lf 136905708437688)) (lf 105558217064459))) (node (node (node (lf 10000375941) (lf 7114014744) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 9372062976718496792620) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033349713947) (lf 1130534358286712852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 85769020833820) (lf 14161191059) (lf 14161191059)) (node (lf 106115624304824) (lf 105558888251456) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143526567) (lf 1130512369530224682) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 891802893152731172) (lf 3490133) (lf 3490133))) (node (node (lf 103914386186381) (lf 1035913683316555804) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120437257) (lf 1035937872572366920) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 6272523563778688778248) (lf 974931) (lf 974931)) (node (lf 3441023) (lf 936853183077679166) (lf 3441023) (lf 3441023))) (node (node (lf 10846892702916925472774) (lf 7114244136) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5839151171) (lf 1144039658134257764) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 936823496263729160) (lf 2007277) (lf 2007277)) (lf 116555346771979))) (node (node (node (lf 79791760605869319544422404) (lf 1026930672914726936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 20669939748) (lf 1035937872303685690) (lf 20669939748) (lf 20669939748)) (node (lf 6376087639) (lf 1130534358420930582) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 891794097059708948) (lf 3522861) (lf 3522861))) (node (node (lf 117108525670533) (lf 1035913683047759900) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 1035933474257289280) (lf 14161633475) (lf 14161633475)) (node (lf 57731273269289) (lf 138002266783818) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490145) (lf 936849888703545382) (lf 3490145) (lf 3490145))) (node (node (lf 6375596059) (lf 1144008871808172072) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013001) (lf 1117012562409111628) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603)) (node (lf 1116978477548142603) (lf 936859780147445834) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 57727649128457) (lf 1144050653250650152) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307530389) (lf 138001058430984) (lf 119311307530389) (lf 119311307530389)) (node (lf 1148555360443678910) (lf 7969660049559096819724) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 139646433312779))) (node (node (node (lf 95118293049477) (lf 1035944469373550616) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287270038) (lf 116555346772026) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 972859989864153110) (lf 3506491) (lf 3506491))) (node (node (lf 48929945346069) (lf 8043681221830785957916) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182403) (lf 1116998268758081600) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288167125515646877738) (lf 1130534361105285182) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 7969786166841337839658) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 8412697198885266473044) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523800663) (lf 7674593206973476683784) (lf 8523800663) (lf 8523800663)) (lf 94563771711499)) (node (node (lf 26941055131685) (lf 900814488574951468) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 1130488178260787212) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 6272631652368769122316) (lf 3211529) (lf 3211529)) (lf 3892641816))))))
set_option maxRecDepth 524288 in
private def p27696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423c845901ea11f2f6462381d302021ff280fc181203d407600d80a3011e08a402785b105620acc0d790750ec63f82047c22903ee16c40459087056209ac15990891fca006c00a81af00c641d480e808ea11b0554629506f84aa41ba845c1d303aa2fd2844c15502a63102843c15302aa31940dc8c46a10b03c405980ab1841420e660839d197d4206027822d205141fe0fd817b203d41f60c084b9038d41ee38b8642a0f3311c6138bd920ef03f40785075839a074c5ea46018e2e1802839cbe7073a2f92833c04f03a6419a821cc6320863262838c04d012640c407b506f84be064c148506d8e7619da800c395200141ae12f8fd90b2940e63269039049141a62dc8532a0cf009c02c5065995212e4686460b8e52182a831cf8d04913e0e2a785b71f061c3a830c5fb0bb5417e2fd8fdc8bdb34441d18d248103010404041c58126185c2f6864303894176394864ca08b013c822505b82a604d482cc09300f6415e30987270c1141560218084a04700dc040464180ca17d62de85bb006e00e40a745f38d3a024c2fa861c8bcf190432385e70be617f434d9022a0a7024c30986170bce17b42fe86972047408c02e505181260c6c30b904f8e2e1a5a826c6470dae1a6a825c04f00a2329a824c17b03f5411e1358ceaa08b06040e0432185960ffc19050439fca410600d81faa07f1894078503d815202cc7f28c64a077029c334424780f2091c30590398e52198a81bc03900c540d68178092a0671c5c31250318c4a1c5c30b502f8c323e7c07846698126186c12585f30cd140960ad815f18b1408e002831aa04301bc0388c64a003029c04f8bea8c431c9c3104d2f9a5e17f27f8c3ff01ed18c638386309fc7063c0fd45f19fc60d162f88c97200232d41a281cf20450d167f88344a02f0acc80b501d9f4a091a1a2c5f1192e32d40be804f20020d148108cd7041e3324038822f204a4072816c7172057185c04950298126185c813c5ed0c863fba812d001013a408e7fd8bf6a04317c464b8cb502fa0d142de85b9047608740fd801b1fca31ec03780a3203f08a4027901d9ffe024a2f8d0010be204c480dc04101053fde7fb8640a033056c0785017848e3e940df50158e4e19022f8d001068a085c66b8211199201042de85b105620b0c2f8806317ed404e394862ca00316c41588345200240462de85b90442403e112900d831207ea349c7270d2533c63948614868b0d146784fff9ffe186a805c5b105620acc804c179012634bc31d50078b6604aa1a2c5b1068a335c333c2b905610d160fb8cc9068a07fc64b8201183a01043338bf70be204c404045f1844e16c4158826b04d20acc62f8cb5020217c2333c04100c517c60e980a31fe205e431f85f10cce0932322c6270e0e1912802c6211fef1c9c2fe461f8e52187a1a2d00319e20ae466b8ff7068a06c464b81cd04d232d2801c5b10561400615c8cf09fff06fc7fec5f30c8d3fde2d88ff705613fee01b80629ff31cf437dc72f0df53fde67882b312b6252c0fb8cc903d61d843b18ff10572335c0518fe09feb191c04985f30c3506e62d98fec836306c400b81b89fe70d740344ff18b66054c0aa8c7b1fda317a047c091011e3fbe0c081be9fdb03040974fe1848e3e3604986611a5f1c9c3094a25826204cc09a8c3f183a00fc0404a099a320e74691459d8b7215842a9803b007a12a21a2c3450b7216cc2b08553094e12942ce853106b20e545028a091a460dbc4ff459d8b7214c40248f8d1a6e0cec1a4c3971a310d162dc85610ab2154c6978a251fc2129c252859d1a6e01245058345069234ac7c6cf8d17ed3fae16983289fd3006400f81ae9fcf00f47c645fb8e7217ec395c72b0b6d3f862dc85b30ac215642a984a50b3a0bf451d8a2f14320dec1b78d22944b3f845124fe58b6604ba512cfe31a5e15842ac8c5f1a6e132c51283f507ee34cc1d18d18944b289426e89549eef15dc7bb4fe384d233c27f0c26b19e13f0e29285de83273f0c33b41918322064c2b64fdf8ade10b42ce45f98bf21c8a7eec5771f8d3ee67dc86769fb709847ecc71b1faf1cbc3364fd5873214c22fbc71d0bee1a2c15b4fd38bce1abc1d84fd18b0e15bc142859e9f9f160418b84009f9b3e640104fcb831201040d94fc988f61ae439786da9f8f16a42ed4fc58e723f0e39d866a9f370984337c5b71f3619ba7e0c3ab0a611c46388854e8d771c7c35d4fbf8b62160c2ef4fbd8d6e1b2639d86c89f771b247dcc73b0e313ede2b7859c8d871cec3614fb58e3e19ba247c01b003a123a7d9c2990b953ec62c98faf88f61c7438f86dc9f5b15c425285c507d13eae2048fa9876e0f527d3c015003a0c2a7d2c6410e4e19827d1c5b1052e172a7d0c6991f3f1c1c3134f9d8b6e1b9c7cdc71f0e613e660c5818d0ad93e5e2c184709f2b0d7c0324f93874e14c27c8c0bf0799168e2c285a28b4b15bc2d245a18ade160c2d04f8f97ce10f45f84f8d86b601927c5c5b7056e1cb439786889f1310a42cb4f878b5a0dbc2838f85888216dc3648f838e761caa27ec5ad0a0e0dbc27e4f818b2a126c7bfc71b0dcb1cbc3724f7d840e3dee2db865b0e1a1cca7bcc5ad06de111a7bbc5950bb23dd638c8f738e761ce27b8c57b0832165a7b7c3c5078e00827b6c5971ed7150412f4f698b5a117c1de84408697103c1d683170695) (ReplayFast.packedGroup 6 0x8e465150f1996a08d467f50ef8b6616c465d8cc10baa10f45d850ed8baa0a2c15650eb89ea2a4a7facff503813e967d2824ca1d3093c0fb50e7853a0a0a872c181051607f40f64a4788d2291a871c04501c1438602581cf0052016286fc24f0581437614582a8a1b716cc2384c97999242ec64b50afa15e319a86cc07100e633041ca84771985435e118822719954356025802b0686016a869c2391991434615a824ca19f12b40e54cf18026024c67885e89857041c0808c2b189a433605c80f8a197432c63d50bb831242ea865c28b199118ce0ae806f0c6543260c482208d3b1a1c34e50c7841e07da319c2a9023a1a1436b8632a18b4274861cfd92079415e82b8092a18306240d750bf8e5242f630a8092981304c409a8081181142ee10681f8a13f09a41604c57a13e315a859c115112142c6025809500f2016c849c6010c19421605980f0a0df0a2c0f64c49877a117c2214c1f80e207b233cc5270ac215642dc8678917f3f9405d81508cf3132433bc3970a61176e15082b68337176c159859d0b6604ac7f281310152310431f819a8c9f1cbc33c463f809602740aa817901e240cc31e419b8bb619dc2ce8c410eaa20fc2d888a9037222fc2de85a7013a066c62482c103b20a74837419b8b3a06e42d9812b02620acc45f85650ab20ae484b8283189e310c0ab82a5033606847f18179188e193c31f46778bb616740dc85bd0586254c84b86770202041c60f46778aca15642ce81b904fe22fc2a9829d0b4e16c4454883f04aa0a4433b873b0e3242142cf88a6a10b42740ee8c828bb7167445f8c41210a21442ed82b703b242c22edc83f0b6222a42d386890d1a1cbc34786790e8a0a442a090930bb531060dc85b3020e040460f8c21817604ba2cec8bf0b7a42cc633859d17a2074c6358c6304d209b463682c118820404842459d8b3a40dc61050b9a13a42de12a8fdaa1671674610903717a242cc84790b30b3a308445f85650ab216c485b8c4104fe0a0c1428101115220fc453825504c219d43478725213a07746308045030e093c0d750b78b3a308405c88bf0b7a16ec85c8c63039e318402280e1214a0532859c8bf216e42cc85cc26d18d542de80190b702023102308c6b50d0e184285bcc6d210b16c484250b5804a00a45ff90af98c2194610b82508c9f1c1c32881ee8103085c040459d8b3a31ac14390af0c9e2f42857d0af0b3a22fc85880fd188209b4859cc6303ae31e2858c5a70b6222a441f8851054241ba857c59d117e16c463582870c9e2f440e78c6304d209b46368c4101fa4216454883f05422142327c0cd0b76154c2b1864f21560fac1f7842d0cdb00f4034464f8bea018a2cec64f17a2033445f908501a219b463081a50b3942b60ed8c788b3b16f42dd814b00c6167449c466d8c9e19b45e850858c9e2f44842866d18c1421645f81a511361674031466da15a018a327cc6b050a033445f85b1020e22a441f8755114e193c397871b213a13740ef81dd03ae22846338c6118c6072412790ad035d193e12a804b117e169c336867904be0a4414a819b0342073c15282a703de318c327826d0e2e31043129084a15b03342de85bb0aa6158c024804107de053c855d0ab01a2035449050ab9102035c3fb50a98b6616c423850a798b2175462f50a5842e0212851c595214316dc38d872f0e59192e386864a9a5f024c697805a825b005401b81510259427e081810d179d315e62b810117dd17e62fc86bea13b15dc2ca50978b6604bc09585bd0b76006c00a80bb035e085c0a846cb8e5e1b2a849c5b30b6222a4449846911153fc628b85328e3b1c7c38e4f898c36024a627cc6d0372313a45fc9710b6227742de8ff1053a0a844c182bf050a276c408857704aa424c45f82610cea1a3c3928f88917f20442de85bb0aa6158c06680d501a2041c4d988bf07de052c0a880430372018c5e750939022424c7ec9096a13706e463550998d8e1b843a14ff192e216cc4e385b113ba169c4df857f08d2176c39e872f0cf23fc235cc72f0d71425e07d8260a12b09541305093850a276c40885770206165a848c5650ab20a0a847c2b918d5422e2bf84630bb540f612a825ea03b16cc80e501f8b6600940138c0b185a407605d813d02593fc612a82908e731cec39c8fdc9f1f319427a8c7298ff00ec0314c259f1e2f42235c11908d631da047c5b10562023c2de823b0585308e11382291931252e0268cc5197e40f40b18ff08ec30b2c009408f811e1d844a58c2304d240dc5eb81df1961308e13582690b7a16ec0a58c4518c6309407d81330fc9252e7f2801b002a09a40318bd7035e076463f4761811e1ff43b0894b1fca06e400a826900c631140808bd6929716cc4ab894b0b7a16ec0a588ad022a09a4631495381763f923b0c0a3019a1d843b185b312ae252c14e85a704aa0984335873b0cee0a3c14882270232418a069c0d317fa04cc5ff40d3827204d4610408fa03a023c0fb85bd0b76154c2b18063002a00dc01c803b007a3f94135814d07de028c8458953204207340694953984603ec62140d383ee407c456895301a6309a845c7fd039a205c2d98823007617d463081150fc9407604781f70b7a16ec051901d002a3f94810826b211e407c0e99075179e0104022814d17962f3409c80fb0fc9407613581f7203a3f9481080a3011e)) (q (ReplayFast.packedGroup 6 0x43b40894cdf83a63352089c09d022532466568d330ac215646898c8b89a611ae25c8a9e8227045c4a58d331a3e044c67c8647198a13d42358185830a32b2235c117129634cc3238cc500de043c2d88aa319aa074c4ee908108d625c2551c5b122860ac2323c06f00963f8c65681fb046e05ec0c48c91039e06fc32386d70c36054c0494113822e252c699806f0096057411c80930c2a1ca4316864d0d4a044c7f191251989044e08b894b1a6601bc0ae804b0472024c30a87290c9a32b40898cc509ea0a2c0c081f28227252c65681171a6601bc0ae804b0472024c0898cd503a608e41b6c0930c2e1c5c321906303fa07e40bd81be8227185439485e90c261c9c304894b00de012c86381f703f6306c0fe817b004a43f403c836d0226004a4a5c1171296322c8328aa3072a11dc67b826919c52a8e0af806f05160e7481680a12256175466f85610ab216c42648aa2a05b08c48165083872a44a2816c04b012618643838683223640b2658c4b11961419604e811700de057c4a5906519fe08cc02580930c2e1c5c3218c8b073a0e5423b8d110466012c83e8caaa0cb045c645894b02be01bc14590650baa16c489e5065a0ca02848955065846240b602580930c2e186438b87070d2e1a0c1ce8d19055a44ac02583370b6611a4814c319151b0b141bd494b9916045c0af806f0b62419467f894b1fc6420c65d82b121da09e41598c4701660ffc31f9071022a2a2428e8a8c9297252c64585b3205133fe2f88cfe92974194645839d022e057c037804b1992326465d823721da40b4312894b188e09ac65c513d88be2a32894c5b90a694196645811721da41947f1806f02be012c86980930c361b5c3848cc90baa148c66fc4ad0b66337c0e550ed813e02540509129072a33448638c16a0cb045c2d98c8b20ca40a487650fd804a01f2876c5d5022e01bc0af829d21e2012c049861b0dae1c248418c990972148a832c5b3199240a60fd8cdf803e0dea645c117087a348c6458cc10466057c037804b19be02740494d21872e34342d886791a4212c45514cdf822e10f46918c8b198208cc0af804b0b62185c38b86250c863fbc67a82b119be40a46544fef8c321c1c3418fef1a45411e69185610ab216c48234c8b887a322c04f8095199e431c609504789a641945514fef8466057c8764cdf80963fbc0e98cdf0572333a7ffc5b90a61322e08b843d1a46057c037804b1fc607ec654817b031208dc6458093039e3ffa08bc3a10736045a812c09f21f934260e98d088237012c165811a8ec3012c08dc3370635045e3b08d1f1a4a0e9468982cb066e44f467c8117198a046c7d2d047204934267d28fee823716c415883370ec2347c050811b00de012c684822719aa450e15c8ceaa05309e48429122822f3494050806f00963f8c0fd8cad02f6062464881cf005201742fe87270bca004c08b8113205144f63b083a51a260cdc050811b00de012c0ae9135198a08c4684c0930c26185439387290d5e19341d8836f06fa0e040f88d09183607f482a513580963f8c0fd8cad031208d489a8c90a26744cc049513b83a63fd289cc4771a35443e2dc85388ec3046c3b0843d074a0e84686913d08c2443a3b0c39b07421d841189143087a057c08d806f0096448c68d80b30142024c30a86170e521c5c316864d0d2e047468d83a51a1a0cdc89d913903d9450e1cd9142a1ef080487b514382361d8411883a100de10f468d80a102be012c04986170e2e1a5c30a87290c9a18b41d28d0d066e44ec0f69139023a44fe05480f8a277012c0bd801103020c6c8678ca8a27304c40fe80870b62304c03b846114e91d8621e815f00de0e8489b913a8237046408a811b227e44e462c85b10ec2450c67c5139874244e421e913f023604542d8912319ea450e15882b30c7d44fe08d8119227e1d848238cf8a05301bc8a18cc5045e40a28a1cd2500de043c2de85bb20fe33548638c1b029a0e04459476180de0a2c6628fe3074207ec6568d1f02f6062411a8c9100521d848a0c39b1a491d8602580a10126185439483a50bd21d84689513f887a44e41d0913d99ea09ac66f5139887a44e41d0913b874a343289cc28b02320e6c21e806f074244de0258cc11a363f8c05081fb066e32a40c48235191644d604981cf005244ce30b860100b944c654b8463150944be69983ff18bd44b61ca8d24a2570e546955129998a330c21e83951981449e67f8a25051607f4091800d03d9187630e8092a24b0a2c0c1c5a70b6213d421f90ff154e07c40f983750ba2060a891cc59087a314a504cd33087a2822865d0d3219544868428c58a23f344c23b8d10a23b33cc67c839d087a33d2841d083087a3312865ccbb046633fa853d0210b6616c48658a97024602cc85350cba1960a2c6238cc50baa0ffc236511b8baa0ab288cc3e70861445e0998c26a22b03f4079511380960404079511184a20acc154510f8b6616c454b8a8d087a0ffc629510d8336442e7c78c7aa21313d41bc5107a1523312882c5b30b62175421e8936a1a708c4869510388ee31d20c2c26919d5060e0c281832203143c7c150ff84620a2c007801102460dc40f950fd83be0cec829c04b20a543ee1ff90708c7f040431f50858202421287cc613012543de15a828b13c143d686b822b197543ce8108c6503023fd2878d0f1046e) (ReplayFast.packedGroup 6 0x185439486a5022e02dc1678fe3022601bc60482ad07320e7c7d28c2b1a3502de1d39140816b045c1678fe3022601bc02587612196024c30a87290d4a02d465d8cf719fe0e546158cf4816b01bc02580930c2a1ca4326862d022e044c2d985a70b620fe41458a93152e048c2ea85d3001a02dc05a8d2b072a07b47f7850909ee3e0a1fcc6190e0e1b5408b82cf1fc6044c2d985a70b62252c66185d508da0e5454b8bb507fa0fe4660828909e713cc2768f828ec301bc2d985a70b620e841cd8d1b19ee1d8466146098b66344c6628d33073a0a2c8758d1e855b044c0378d33198a0ab46158d1e822f0b3c7f1811704d2054c13c8609190631342f84c89a10a3142626c06f009632e411980930c2e1c5c31290851899320e1d28cdc8c13045c16785b102a63f8c2d9860908ee11c40c24c2b859644220c2c1851989182608b82cf04d20e9c3044c0f8b6616c48984117822e329a551caa3198930267f19106822f0b3c7f1811300de012c2d985a70b620e9c1d083a50c76045c6798cbf1a2634343b0c28b04622a4c54b809309e213dc2e986150e5218b460781228c7705740af8cf8822f01bc0258117012618ec3b0823119b11d861678fe30c7632e208bc63b074e0b3c7f18ceb07420cdc65c8cd9022616cc2d881170516118c54b463b874e0b3c7f1806f009618ec049847719f208c4662463b859e012c30b87170c4a09b423b9120859f054c3b082cf0b620ac415c863b19ba0e5c671476198120b3c2d882b105721d841d18cdc9813054c31dcc89059e17c42d882b1057232842d882cf05620ae4159806f009608dc25c8093038a184c0e78727190618ec6158c0902f132262d882cf05620ae41cd8ce3074e0b3c3b0c5b105620ae4304c47719d50b3e167860919ee1d84546c39919f11d860af82cf0c1233dc651806f00960e541cb839b19ea33cc8788cff059612e404986170e2e1a5c18d833b19f9182630482cf022616cc2b085590b620e641d183a7073e3e946458cab1a36134c25c8bad15222ec427a82a1151a43a45744643826a4412304c15d059e044c037804b0b6616c43b090f10126184c39386090bfa190c64483971a4a32ac69585d5152e0a2c6618c17217607ec0fb8025191a005c00d81fd21c201e4068813101c230da321c1130b6615842ac85b1062a134c3218cad196a17546588bb08c870574037804b0126185c38b8643022616cc2d88d0309722a445d8828b0baa331482481c69a070574037804b01261854394862d022616cc2d385b11a6634ac4a583951fde0a2c5498a97024613c427b85d3181f02dc05a8f828ec30574167806f00960e841cd83a51a3632ac68882cb046a024c30b87170d2e173c18d833b1a51173e25a8d2886ef1ca435242cfa1520b3a168c04b0126184c39385fd00ba000c7fa42cf8ec2044c037804b0b66169c2d88c0f19f233cc0af839d074a33d48788cff0126184c30a87270e521824316864d0d4a340c002800f00220b3c16881231a3232ec14684f5176a07bc1bb85cf2201346686381f7181607f41c0807c9a0744241b98cbb0702431c6054c0f8ec2012c0898c0f194f0eac7ff446d8baa11b2644c1130b6616c46898ca71a32175454b828b197e42ec64481cf1395303e0ae806f07420e946868ca7046a024c30986150e4e1ca4304862d0c9a1a946818373000a43fc65f90c703ee303c0fe807c9a0708d4037837d0702340c60790c7008632fc8728084988732d425a8d368ec30cdc18a811300de012c2d985610ab216c43b08cf91946057c6218cff21e2134c25c80931762185c38b869708c60c7a621c11300de012c1d08cf50596310c08d84b519f9310e34a86970e521c5c352861706e6024c1c0822f1816431c65d4761866e0c541d5806f009605743b090f10752024c8148c430b6603e400e837a988701bc0ae804b0126186438386d50c2a1ca43168113021e429c8979135217607ec1ff8c4302f6325c62250298c2e1c5c34b8337009616cc81441178096185430b87290e2e18b434b811706311d860ae806f00961d84049823508ee32b23b0c3a1066e044c02586150c2e1ca438b862d0d2e045c18c876121da317662e84b5195a0ffc6224c5d9a620ffc62e50ed81f20574037801b015202e40fd8123023e0a2c88b411782ba044c037800f0596048c1458116a103024c81880f2822742a40895065845a08dc64d506394e229d4816c51914dd322e1cc83a31a2113be68d8d2b09ea13ba60bcc17218e330a0c1c62d0c9a1a940c144ef862a15842ac8c8b19550b36326806f00220b340f984ef1f09060e145823102ba01bc0c14fa587320e9c6954cdf8096024c30b87170d2e12e408d839903f633440bd913a992f012c25c81cf1fe92a3611c806f02ba012c04986170e2e1a5c6608c99151a2a8e1d18cbe951b12e408d83991985252e30b87170c8633247f18cb5053a43c40258c97039e05f40df4647845608d464d4117873644da089c1171296044c1ce8d130c8e2a341568cf91f4a06166998185046601bc0258181154612e466f8ff4855b2a34037815d05160ab2546c0a122590ab61ce8d331a2608cc02580930c2e1c5c34b8643205a186438386830c2a1ca432683951a4a2a343b084ad039605ec0f9851905592a362d98a8ca05b34cc1198d13009641f46564647822e252c6998cc50c8e))) (q (q (ReplayFast.packedGroup 6 0x3f8c5ff85b3025e02ec05482a5013a06e405a819b1862434c0258073012602d40cd8fe30be6012c02986170e2e189402c84f520f1016630987270bfa012c61f802701fa01640ef8d3686db1d842e982a5016a43c41b681b9151a058436a83a318a12a362e990f1054a1d841b681b9013a16cc097801b015202ec546436d816a2ffc6338c7318e2318c039836d07461b521b6c1d3013e012c1b647618ba602d40cd8c091fc62ffc0dc809d0c4e434c8548bff0b6604bc05d80a9037202d40cd804b189a01cc04986170e2e18942f9876109ea44bc88a8c3e8ec3012c6138761198917ce2f98c5e989b012c6608c531866347c03880fd07fe4202618cccf196e13d466b4c098ba60a948788c1718112a360fd8a8c98130c542ac856109a602d463d8bff18e6318c0ab84b900e602d463381d3013e16c466f8c770baa27622e9c2a5016a012c2d983a7074a027436a8c09037204bc00d80a9017607ec62a85d31a1a3144618807301fa40d22e9c2a50b663024097801b03f6315405d81b9016a0e9c36a839b189a072c25685d298ab435c87a8cb68ba7174c6948cc319a201c48124c4d982e302605a83a707360dc21a4c47718ed0a9605a819b009616cc152834918da313c67f812f203e02ec61680fd181201c411984f519ea0e746798395073e027467b8cf9066e058c6974c09869230225ffc0b522190d2605a819b189a2ffc7f18c5506920ab427a8c8b1a1a0e5c68d4c55854a3f8c62a85b3025e006c0e585610ab20c542644c478c7e311a62ac0b5033631d463d83951f1d2ffe05a8c4d18aa1b5415285b321e22ffc63781b9025e006c05480bb03f63224645c39d072a3442644c09d151931be63a839718e1315605a819b0b660e647d2839f18ea346c09784f5003607ec6614bff8ab20a942b0831509a6313405a85b117fe0e546958c751956349425c81b90baa31541ff8ba097ff02d436a82a521e215942ac8bff03720a0a5ffc0b5033631ec6318c731f1e01cc85d90c703f631845ff817b012a325a546c0b50336012c54680710126185c38b862518de13d46299077186531be0258c5f20ee30fa546c04b00a62a340398093206241e22e9c3370142012c2e98a8d18a630cc038802701fa34ba626c2a5194d305e0dc90908c4f058462f8c530be713d462345cf999212e464c42a58a5a02741528cf7016a313c63685b3025e02ec61680fd203e012c1d083a7074a33d467c8cf3059632221b8d10318ed0a961b8852d013a02d42d985b107420e9c36a85f30b9e31d405b8d1b037204bc0398c5501520ffc5cb8a85054a41c22f9c0b5074e1b541d2809d009616cc6268c7100e208c40dc812f0126314405480bb0c2e30c438b80fd207d173e05a83a70daa0e8404e85b30b9e2a346398d1f00e208c460b45cf8b9e3f8c05a83a70daa027402585b30be606e4097801b015202ec0e584ad0236174c34c82310e0e33146238c270c4e1d861ff91148be701cc2e78fe3066e02d41d386d5013a08ec0258c65046217cc049837d0702184c6378bff0e4e010c04285fd049e31e485a90af03ba01722e7c0b5074e1b541d0809d0b66173c6548a8d18e6347c11a8071182d173e05a83a70daa16cc2e781b9025e006c0fd87610462317611a8c988ec30b2c0398337013a012c2e980930c2e1c5c34b8c5d0631173e05a83a70daa027463182350ba612d463c43718a5a02742e78cf7016a313c63685b3025e02ec61680fd203e066c02583a1074e0e9467a8cf906e233ca2e7c09d016a0e9c36a83a50742173c11880710a5a012c2d980930c2e1c5c3128c8b0ec231d405b81b9025e315405480bb07fe445461b4c8b816a012c2d98c71037204bc62880a9017641dc6184761816a012c2d9876118e6347c0dc812f18a602a405d83ff222a30ca60bc1b9025e314c05490fa8b9f14b460b85cf1fc6330c05a8c650372311c2d9812f0176309c07e80270336012c1d083a7074a2a346628c4d06e30dc4644c33707fe016c18c8c838d2617f2604c0b50b6631b44a58cba8b9f305c05a83a1074e0e946048c4d151a1b5411a85ce982f02540508c168b9f01cc05a804b0126185c38b86970ec231d405b85cf03720c8462a4c4d816a16cc638894b197d302605a9042951b02d42d98c731982252e820812e8ec302d40cd836f0be51b560b0816518b206e463b45f380e60cdc02580931fa6184a2e9c04b00e617cc08d40b5813a02d227bcca319fe16cc2b0855909a633cc25c8bac88db0ad4524434585620acc0258d08816b0d1405a83fd8736443a1a2c0b520d10b3e2ea84b91761045e87890650689044e611822f193502d60a98117059e3f8c05a811304f201bc02582ad069208cc04986170e2e18941fe839719110ff6025908518a9044e05a8117059e3f8c089818599160614156834907fa0fe430443fd99ee0e5c67943f98b6616c414585d5152d0d260c283491a550ab66618397197d06161cd83a51a2102d605a82cf04f2045c7f1811300de012c15685f108da0fe40c28399073e330c68d823307f911b605a82cf04f2045c7f1811300de012c62a8c47072a08cc62983fd812630ac1bb861487f301bc2d985b101660ffc5ca8b970a3a41c2156c06f0b660e6c05b8cc318aa303c05983ff172a07ac83840b5822e0b3c7f1806f009602d405b90cb01260ab45468cf6855b) (ReplayFast.packedGroup 6 0x408c1fc8131024204740599122887f0ea466880a301250fe62de85bb204643340a542cd8b7a022c16085bb029a0e9c2d9811905160b3421e88db02de29221b8c3a70335060e2d98371051610fc30483f9030510fe21e8a09183613d409a88e086e33324601864319890b3e02c85bd0b762fdc6128bf107f22f64863814d0c862f2a166cc1b1a4a04d41c088d6833701645f8847717d5046666184771989022e08c805901162f4208cc11900b2022c5f04119833616e433b81188117022c0f981fa855b0ef47c34119811607ec85d90c703ee07f40cd806f02ba07cc08c4289876e3e0a08cd04b00b22f9c08c83990ab2158426980590b6616c45eb8bf717ca30941678bf08337022c0fd8059033607cc5e8419b81160e940fd8059033607cc5f0419b80de066c296808b03ee07f40fd90c72176412c0f9805902322f9a0f9c01700c5046602c8bd717d62f545e58235005e0e0404d905700f9022e2b085590116066c05b815d0c7633d46518cbb19fe0e8c27a84d319e613dc25c8119153d066e0cd8c6d074e1b520cdc3a70c75061602c8be1062a16cc88e811306aa019c01c80370bea034c4994091851210fc2e884f2811715942ac82830122022c05b418391b604d460e40b7a2161672045c08b012202dc0cd90210b6615842ac85a7030a11741d183992096134c0c18cf5195234341b88d23051612e40498a910c2a185c3948717059a1a5c05a831a8307156404885612042022c05b81850746134c825839908ba066c0c18ca319e60ab467f82cb0972024c27a861709ee2a7c38b81150d2e24fc18d832b0c81060e82585b3051607cc0c18a9309ea029404986150e5218b43269127024107ce27785ec83070a2c825818303e50ea6052809283e732d40c080a501261854394862d0c9a07b40f981fd06de289408e8001015a416c61f8c1d007e018a0c2c3a9062a0e5c0c291391a3d06160cd818519f232b46998d250c12013c0c1c0a5217e060a0c2c43d08ee06121d4c3a9075611ac67a8d1f1a460a2c2ea904688d711ac67c8d33051613d4648446b8ab21584269843d030a11ac27b84f519fd11ae2d9828b07f2310c54840b780b216cc2b0855917ae2f845f38bf7051613d45498c250746134c2358be4812314b40cd80b718ea029404840b78a5a022c0cd8091055a0dc41a280a5016d0dc60528d1a868b0a2c21e8c0e855b029467b42a580b202945f5408b854a31948108cc119923264027819b0ac215640458093014a330c1568399072e173c66284d321dd022e64c804f00b22f6430b87170d2e022c6628aa307320b2c2e78cc306360cac196866d1979022e30a87290c5a022c65d42a58a5a330c64c804f00b22f640cd9021074e0e94152809301363fec60142a5998232fc1658c65198a10f402c8bd92042185439486a506e60df465e81e7807a018a0cdc19b046208bc651419b98ba32ea048c3a520960e9c29690210126186438386830122066c0f3837083d710f467541e7874a412c04986150e52193431683a70a5a09440fe81e70516044a0f3c1ed001a06040918ca9087a32b20cdc2b3074e14b40cd90dd06e1066e1d381178a5a044e67b847719f102d6195806a81231854394862d197633046328cc5011710f487640598b620164089808b05620acc13c80b521120e7c04840b5822e016404585b104f20ac41598fe3016a02441d385f0822f01642f9808b80b216c408b808b073e0ac41598090822f16cc045812f003607ec04581b900b2045c2f880b5822602d40cd908709ea423208bc0590b620ac415983a7012316cc09780a9200e04c40dc81130c7e056462c408b854a044c045809100b202d402585b118c6319c0e9811703ee07ec0fe82b102f6405a08bc0b50226022c04880590b620d14632411380b2044c04e81170b6209e415882b31fc616cc0f39007025e1d8409880a90742311c11985f083cf016404e85f3022f044c15281e70742045c2e941e782260a941ce8059016a012c2b0855918c631c463381d304520e842f884d3097243cc3b8907e8227027402c81130b6209e413482b11fc616f431382c30b662a3409780a9200e04c402c85b105620acc05a819b1882311c0f581e7049e205a546c0b517fe31941138c67069314b463a83a70691189e08986270ec316cc09780a9200e04c402c85b104f20ac41598fe30096310462380712015189e02c81130be709a405a8c6a82270274089436da0060ae4140411380b216cc2b285590b620db415882b30be606e4803812f050204c400d80a9057207ec0898c468be701642d882b1016a318c114908f18cd0db61b685d38b6604bc054801b200e04c40dc8059009616c415881fb05663104623807120110db615280b518ce318c0e980b518e601cc025809320fe185c8138c64854b016405a85650ab216c415882b921360a0202cc0b50b660164636812f003a0a941bd8cf4854b02d402c8c4f18da16cc09780bb185a03f405482a5013a01cc1b68ca31fc631540aa804b0be50db605a8059189e05541528059199602d46278c6d0b6604bc05d8c2d01fa027483385fd0e4e184c11480730096024a02cc2a500b20e848414059816a066c2e9836d1fc62ffc0dc86270ba60db47f18bff0b6604bc05d80a9013a06e4869804b00b2314c6198cc101fa01c42f9c093009640ba02cc5d306da)) (q (ReplayFast.packedGroup 6 0x16da2f7c7350b6d17b639685b68bd71ccc2db45e98e6216da2a7c7150a9d1796389854e8bc71c3c2a740138bde004a2f0c5eb0025177e2f480128bbb179400945d38166013480c411d82a604722e8c5ad1891173e2d4908a8b9316147ef45a78b623f0a2d1c56f0b45129e2b884a68b3f16c42f1459d8b62177a2a9c5b10bb914862d885e087d715cc1f5444d8b661132227c5b3089d11462d98450889716cc22544a58ae21292255c571095512a62b884a887e315cc1f843ed8ae60fb21f4c57307d10fbe2b983ee89ef15bc2cf44538b66114a045c36b011513ce0ae86d489df0164839446d8b0a3eda1fec05917e10fe602c8bee875301645f5436d80b22f9a1a4c05917c90d1602c8bda859f01645ec42cd80b22f5a155c05917a90a9602c8bce83e701645e641f180b22f2a0f6c05917a107ae02c8be0833701645fa411d80de02b4099811c82e308240a4c671028f1c3432d4117852e0872069c1490b92051a05bc6d70d09022e00685650ab2022c0dc836c811700342d882b121d205c408b8ffb011642a42ce85bd0b7605342d9903701a607ac499408b801a15642de85bb0b6615840a6808b07460e9c26985f1016e13d464c8c03197e04d425c893106de244a045c08b18ee02dc2969102811705c40cd811702e216f42dd814d0b6616e465c903701a6236c0f4808b1195066e039843d06de32b46628c1b009e08bc04b905b0046018a0b8c1b3022f00342d8866681271c9c315408b98fe088a006c08b00b2045c045805902e200340cd8fe318aa022c04981b900b22f6c0518bcf02c20ad44a98bcd01f601640dc8bcf009a01cc8038131201105c60498be6825b02ac07d80f0801b022c0068059022f024c5f0400d81160034049c12d00c500360cd8fe3011606e402c85b117ce2f3c5ec807302ae0134118811717ee13d40f8839917e217540f68251160207f429087050e121c2c38b86d70d0e189430d8653012607bc0b8800d01e107b627a823100b206e45e7804d02ae01cc2d881ed1152024c07d8097179a40745e541f180b23f8c5ec84f5046206e45e7804d02ae01cc5f582a501261854394864d0d4a07b412881fd03de00440bf837517aa0e043288bca83db186438386830c2a1ca42f4823100b206e45e7804d02ae01cc2d982b3055617545f883a3025e425c5f280a901762f541658bcd02fe00cc009411782ae01cc7f185b3074a14b408b84ad0396006c09741b380b22f7a0cdcc17011504b601c85bd0b7616cc0964091809a013c622408b811602440cd8c6d18ce0ad42de82c100b22f4463f8c671fc631942de85b918c208740ff90ad1299066e048808b1fc60d2405b4185803e0c42048c09107fa41a20c1c187036904660c381b2812316c486d8090822f01645ec82a517d62f945fa823100a20b2c19a90508123022c7f1902100b216cc31d809117c233d465d8cf9087a045c67f90cb09ea1f2c0c28cf318561a9439486150126025c7fd8c0a8123022c7f180911a3e330414581191a46175469091388233347c29691388123022c04882cf1fc616f42dd85610ab23fec0a68183062a1324089c1f3039502460458fe3204214b40cd83a5012209440fe8fe30232044c31d81ed0126184c30a87270e521abc316864d03e23494661843d051641bc006812283e318ec7f18477198a34c4689828b20de0cd40f8800d07620dbc09140919fc614b408c83a5022607b40484119846204620f6cfe3014a34941a28cc28227014488f409198fe14b431d8fe32042154c2d985610b72024c30a87290c9a093c25380911a4a330c646843d051605fc547896b034607b2048c0930c321c1c34184771fc6331414591108117022c0488c6d18c6191c63380a318e601cc0ab804f0126184c393866121a2075463c40918122022c83490a90225048601d806682270e6c0894065802e0192048c5bd01160b04090864702ba01bc0488ca9199e0ad405182cd0752347c23684ee875301645f38d230b6616c42ea8aef14a6045447c85f508ee11d468d8f951a390b3666782b50b7a0b042dc8cc1051610fc1fc40918116048416683a9012216e421f446d809e0e640fb81fd042240ec7f081cd191902462de808b058204840488ffb00b216cc2d88bf7184a2fc415a85d515dd02462de82c10b7605342d985a70b620ad4279846d183604d447788d511f2024447a44f38b6634cc60e843d026a23ba1d4c5bd0582191c0ae806f00b22f6c64d8cd708da33542778037009e01645ed83990746334466683a9059612e430b87170d2e019c195831a89df16f42dc900f03ed11b62d985b1087a1754235caef02ea225a166c08b024216e4166843f873214d2090c08b024207dc0fd8189002e07f41d3864702ba01bc21f806300b22f5c0519075009e0ad47f0443f99aa0e6c23b8cd08243022c0908cc10516333c2de82c1056a0e9c1fcc5b3149216c45298a471a3d04861cd812086e3186404942cd8b7a022c16082cd1ff616f42dd85b9044205341b8828b07f210fc21e90f7183510fe2d9846c87f316cc6028cd5026a10f446d43718b6632dc6018cc5026a0ad421e88ee859b01642d98bd917b63094145846c8243048464c828b0116326c2de85b305820ad4524843d074e32b2090c08b06e2191c16683a7009e057403781190516060421f86150e5218b432681ed03fa) (ReplayFast.packedGroup 6 0x189c3674f958c2a19aa48ecf950fe6035448e4f9581a2035c43e4f8f8e361b9424c4f778b063eda714c5250b12154a708c5790b2534ae2858d2a86cb0d941cb83689a6f00e40344d3389021262698c53f0a82333a697c58b055e1482695c2ed09c212621e8c54907a2127a398c5c70b8a0534398814a9a5312142524c4f894e12940248c4e9a4b143c03b83938bd6186c1c94d2388c21102690c2fd060a0082044c0430111347e6bd8ed906663b6a68ec0cd04c5346e2f48fb504bd346635b8d138d86100a2d3c5890b4d34461028e1099ab141c66a4d0d8b0613da684c58509ed153e2a7863b07a9340e28b829d0b3933fe1308cfd8c9a1c942cb4cf98c2e19c267bc0cd029d33d609a8dca98bb31742db4cf39fae40f2671c4810935337e1b784f899bb0dbc2204cd9883e0ee41eb4cc988aa332266bc3b7081a0f5a66ac48103d233461b784fe999f0f5c666c261199719343604cc987861142529ca530445330e2f5861709311ed63da84fa997f16bc2f64cab8b5e32aa347c4830d1d32f612a8f9a997717e41eb4c0b981617a265ccc4907a932de2f68543093532d60c781ca99630d0c0ee8495132132b64d7899b05da262a655c50903d21cac836828e832b06540cb856c9953061c0e54ca7810a0a6c0414ca3841e021239cc7390e31326e7bf85949933120424f4a25944a0c6264bc4f50dcd324602280e68e0f00d43834c8d8a260212645c0c7025d3226024802098f3122c63bc58d0ad931d6258831a80cb01940e5421984320212345cfb50d150afe14e82be98df11fc24d4c6d876e101c1eb4c6b87e60f5a633c3b7080e173c1eb86bb0e7d31862c384f681d702ec09340e581d600540724c3f8a1630fa62fc3c307d1317631c813a98b31a1437e4c558a2214e2629c5110b9531462b7829b0a26172a189c5a90bd50c2618480190625313e16a830a989b16a4624c63b0bdd311e06b83da988b11541e183ea988714145ef4c418d721b9424c854907a930fe178839098670f0c1f74c3185420a4a616c5eb0c4e13fa16bc567094e129402482d7061530ae30a8654984f15341304c2580de01c45f24c1d8db611ea60dc3011f59305e2308444981f01bc0398bd507721b34605c6bb07ad30262a68294980b15dc2cb4bff8912121c0104bf78786112a5fac0d702751f6e32382088f6b189c2f547978f2e1f6c28387b48f2f1f6c2d5806f00e601c42db872b0ca2185427f854b052a1e5a5f8c5b70a76165a5f7c5af0e560954836829497d742842c94be78c361b3a5f2c25505292f860c481f497bf01cc0388bd697b742842cb4bd98ba21b3438e859697af120427f4bd58772111a5e8c0730ce92f3e00a81ae979b010c0414bcb8c161a52577c2cb06762a8e18d8c8300b90c8602683ff06423e8407b4a8d827201e2529c5710369291e015833306362896641805a941338b425c8e2892a70304093407d8962147a018c09b00620e2c03e4931824e04ac064844a91df0d7c03548db8a56172a46ac4590b950b7616e82db0ad9232e16c830a8f9714a42a946f782fa1bdc870477186ae019a3b0c6910e77006c07047378576172a39ac025067e0e2c02d8733a12601ea398c03f01091cbe00a80628a5f14bc2e5472d846640aa394c03f01051c9e02090a48e3f0b1c18c47178c3e036a38ac255051d1c4e186801f03691c460a185ca8e1f0514041470d803e0c32385c56f0b951c262e385388e0f0f4c06d4703851a3e0a37fcf99036d1be6300805c8def17f480a81be843f0b1c18d421b843e171c10d46f59f3a127a370c2270dc11bce31f854e8de31b2422046e985a60c3216cc2d905ae15b2373c22703fe05fc370d03903dd1b7e2fd85d68daf17bc123c64308f500be11481cd013200bc10282468dab0ee417583d48da317a47da903c8d8f02e487146c58202174a35fd04d0635091e0368246838b013c0e246b58b524182357c09720b51ab603990248bcf01442f346ab84564342354c07318551a96028907c8d4716a482f46a180da42c234fc5a91eed04b60aa812c8d2f0554889405980b23092348c045035d0176025805c80bf012c02f405b8096016a030c04b00c114062d5850089ff16ac27f44fb8b5613ea27cc5ab09f111162d68444888316b422041bf809e06fa03ec06d00f907be03881ee823f01bc08f412380de048a18ec05106390c6e028831a80f301b403c437580e60dd218cc05106310c7e028831e8387013c0e141c7809e071a0e0c04f038103de02680f681e7013407940f5809a03d2078c04d01e10dce039837280f701b403d437980e60de22ebc5a90bad0a3e2d7828e888f16b422344438b5a110a14ac5af05290a4e2d78292852316bc14845d98b521762347c71f0e211a3638f86f08d0f1c7c36246858e3e1b9a2f6c72f0bd91a0e39786a88caf1cbc32b46358e5e18d22f0c7170bc11a0638b86f48ceb1c9c87c45dd8e4e1772333c7270e05197e39386a28cb71a3c34646518d1e1a02326c68f0ce9191e347865e8c731a3c31c46438dc21b7a320c6e10da118fe37086c68c771b8435f46378dc21ab2316c6e10d4118ae37086368c4f1c3437f46258e1a1bca30dc70d0d551866386869e8c2f1c3437445e38e76178a30ac73b0df1184e343870a8c131a1c35a45f58dae1c222f9c6d70ded177e39485de8be31ca434845b78e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x10a442f50f588c62e42879c11517c91eb62bd87ac983b1b2c60e414f992204bc0a74b7788222dda5ebc50517ad43c61438c808327064c38a50ef8b5e32f27dcc2a1213a3ee438a41978c761baa0c4c1970312129a7e2cfc50bb143b62cb8bdf8e363f5c35c8bdea1d715341eb504ba096166264cc5ab193143a62d48c72a1cb1c6c2ca50e38e361662830c5ed0bd21c6c7da90610b29438624290d6a1bb31241ec41cd839a12f286bc58509912dd6230846316e930ae20f8c2aa15f120c61650a9a0ae1c6a83cc16f1289348e1dc8d229e1b0ee469185771e1941ce2c187ca8fd3035c06a87e886db11841b65003809206d27ddc06306c53e3e2308bb29e1b3eec2ca4efd8aa2172a751c3a10a6938b65f2819320791ce639c85969c3f0c5c25d4dff890614642804da78c9a09826c6c1ad0951326606b85b7185a19342a5826098f73ed41304c738bda1c6c84e4c2d8b5630b2638c71b0b2531960b5884e98c7160c29040e9817603a262ec41b083a101c5944c2b8836101c42d4c27882221e2546c5ab0a0a2a325efcc2707ad2a362408c2c94a7035c62e47db8b521f162bb8bda8f7f42842cc47b78af62f6a3d6c41117b51e0626a8f8e8eff16fc529477d8142400a126c0a704990c860b183208ef714148574779875642a23aac33b1b4d048e0af81228e6b00b4546470f81361cd2355c0a30d551a9611986a48d4300943504701805a41ca32ec505193114ae06080f8825b013409644d380de01cc639839d18e201c46328fe318c60e8463d85610ab2134a266c03f0e1d111622284cd00da01cc28985110a5606c4702452b8a22144c29544cd899a111403680710a2614440d8852b1bfd133628984cd119a0e841ce85ab0a0601cc03884d10ef21e5a32cc4b90bcd11162228659099a144c3bd85030b5601cc03680710efe3c3423b87b68cb311142898085002e01041ca81f500e214442958ea708ee3a8a295c77d034a06843c144cd8ef61714281807300da01c486e85110fa6069c10486590caa197438e86c90c6e0e4417282f105da1efc3d684cd07d20f0c86b44cd885a1f743e28f710ea911163bd85c50a0601bc039806d00e2117426690dd0a221f4c0d382090cb2195432e8fb50d9218dc22283910f9a0b9417887bf078630aa266c45d0a0601b403885ab073e133429581990b6e1f6c380452b80e601c40368e150a22144c750852b04323c3c01b8d8d03ba1df2295c07100e63a8428885131dfa01b403880731c2a021401b8d8d03b21df2266c513119a0e7c288877f099a06c43c044cd80da01cc46690790a5638ac71681f50966065c3cb83a309991e0603680731c0a41e42888e1f039a1df23bfc085002e07d23bec76f034e1d8a3bcc4831859134e25c84d30f2d1c063bd85c50a0601bc039806d0a2614443c18bdf0dfa1c0438e86370c820e4422282e505e20bb43c0877d0ef20f0c1f4874d085a1dfc7b88786a1bb144c3c250db8b5216b43e850d780e61f147b487cca1a7101c1ea50d1834e0822615c3ef019a09923dbc5eb0c360e3a3bdc5110f66144c281806d00e21dec0d387b7041230ac5ef50cb855e3f4a863c4d90346143463750bf803600540da4aa39546070a85bc569099d4016802805a863b0b1c18e45e79546179a329c1810ca542d602280e8a1633ca479984f51e0d42be1788c98a15b16042bd857f178d42a619b8f42a14f163424284c8a14b035c633509b85e20bbc4c4444981921122849c35f1fe542461e1844ca11f15b416c908d891a0082845c2c906fa0dca466c18f03e922b645681a1034a2332456c8ad034e22ea844c51304a1421e28584989f1f15e423f8f8f0b2942161dc83d4a1070ee479850818bae3dd42cb507f8bee166283ec1af095141e603680731c1d3cc635c83d49bf304e40998df88e2f1c5c3114f278366172a782cf311e4e13d4782507782c60ffc0794f439e860cfc1a18f56a0e704e404b807a9e8b159c1f74da7866a369a7a1cf43068e3d12837c5111a5141a63268264a0cf15ec2cb50659fb61652822c22f20891bde0e786f686db1ce484e408b81160db267eccfd212941862a082609b4f0cc46d3505f8902141424d505b890a129a6cacd951b051abe03786aea0af3f5c13244d189a2156c2664df5827204cc6fa50518a9a15042004c538ae2314a826c5770bad412e38d90499fae097a823c1a52079350e85b85989a7734ec69c81351a8534ee09c81331a752a8e00880031545410e28884a4a07f17c42ff503b852e093c1615039866e0cd46e150318a2a172a817c0d507b5291e1638a46a05333e412f42f58be20bd2813c5871f6d3d9e6cb81031aa53d6e07d8d529deb04040838e348c8b071c32280f69aaf355c07d8d4a9dd73d6c7798eeb09623bd27adcf671eb212cc7ad4f67896a12e47b35025848e3f1a810c2b70e8b196c3a24d95839a3652123c2470e85407e08081071c6d40762e58459061540660ea8d68a02f115c2e54e9581aa402466590949ae33a540eb8d70a01f073c6df500b890a133a804c0d518d9294e2e18a52a007180c34c83370632001402d45e78bce07027ffc45702a13fd6163832f06311be637c86b29fe700dc0334fef807a3fca7e9c58b0b391126224812e824710f40914fc385c215b2329c22f038d07be0f786530c26147a7d6c5eb0c4e13e227ec4fd1f4b) (ReplayFast.packedGroup 6 0x1074556521d9692106c5c751d585420a3a615cc2b23a9486e44b921988be223a894c04701cd02fe53b846914f102f605e80bf0ad936468948ed103ae364290bc12f01a5485681e82a10325484e5208a4914863f245224c1d88c23072908c3cb0899483e2bc8ba0a25307540ef8d7a881b103456b4417882e102c20b84231095106620e9128882f2b3420c88488813105c20f8408881b2b8c2068852885710842158878a41b107458d841516f5441e1dc91d6882f2df4441841716391026432840911190d9e1b3910700c5482e2be8b9ea413120427c50e78afe439a903c58d09952e362d485ab171948161789204a3af475c39550998afe42642eb520585de2c3a893c411085222225bbc41d16ed18ce0d391270cb902b60568632a34b10442148820a30b16ac8d2508da30a126a245c48b2119439e3618f73077a11a42018fc701da439a84cd0990805110e2a68442a403143490045d1a3e61742901c6b922a91ce62bb87389a27344c38c5029a0521972900c1a723de17a28e6c45d239947be3428fb504ca097c066854b23de0fba671c50519c52f662088bd8a3ff195c34451fd8a1a141451d51fb834e2fc27bfc5251faa38a2671c5931efe338a8fcc6c30e312f9e0cb877a871b2f9c1c646f18de21b8a8fbc3a309a147d62188f76a2e706948b951f3821e052a316c62d0dd547c620f80d521d717a47cd86bb21d547be172849ea3db11842318886a3d7120427d4c7b98f61ad28adc5ab22b5191e10486470dd947a68148ce29f7f16b42d58ba898c73efc1d38c629f4b3e9427c51e7834e346a8f2c4d718dd285e0ba885a9427284c50b51e38b563e743bd51e1807e039a8efc4a5009206ba68cc3b71a3147568ea8b13082621627bac5971eea17625ecc57b17b1477628b845d2261476e2f691558db61cf48aa4c1d983a11028ecc61f0d29475e3648442a3ab103c21388789f930bac1d6841b1f9242128e9c6cd0d7642128aac57f08c6455266cc5ad0b562d72666c0d5199a33628e8cd2109490f3600d801f079944d606a9134848b0ed4228423f848a08fc1b851cf8b5216ac5e44fab85d63eaa8e6c5170aa5472e1729042a39314a48e3c3b30a61471621190eca387144482d51c187720dbc20d82eb075a0f541c6861b0d793ebe28884aa96cb14445b24a1f9f5e165a507ca0f0a1e141c50f4a0f969a142450751bf87723de28d3c017003e0c2a8cec2eb1685420e841919c98ef15c42428c76a31b16ac8c64bf197e219348d3825ea33b46742838509142146f68de84db09ba262a8decb1909ce26c258fc425163d46ee12082b6955b10945564c5d98ba46b4441841316f946e603a8392a36f0eb48d051b58ba2117c60e51b3873e0e8489851b1886e0fa28d7c82b0826289a8d6c4290822109442d51ab91160dbc43551a98b5a16ac5d94bf18e4a2fc28d3c5470a822f6a8d2c72b0d923de28d1d1a30a0e142450d51a3947a143c5b851a188be30747b4519fa33e141c2848a18a33f28ec2878b6ea33b28b42878b5c94670dbc519519b84a6097a8ccc5110e15465e2ae83dd1f6d408681085d8a32b068412f51938392464626783a50995463e7cc81aea31b16a42d68bb499ef01d467b51518b5a45428c5c46308f5462634386cca2df45bc29d854719fd461e7c0871b0a9641228c2c5412051460e28585ee8fef460c47a81750fed460e0b7816b10a1460667c8c6ea2ff2c040b78946a2fb0ef422050f588c243d28bdc58d091a15b28bcc1a7034a25728bbc3ad08f545d62708974a2e315dc8b85173834e255a8b8c57b172d22ae0b588aaa2df2f6c63dc5e90a8231ea8b6c199215145ae2bb857916d945a647b81750ff145262829148a11f1634847516788aa0f0c8b2c049008a0fba170c51105c1458e2888530a2c3118451945f78bee16527fcc531211214da64dc505193634ca519ca331ff2454a8afc50d0bd945760d381a51299456e7ce8d32a2b303541eb515781aa43f28aac5d71f8211ea7b5c64d1ed5454e28c857d0bad45461dc8cb8a29f0bc4620514d8a0e1f6a876c0d521d9452e0d39104a29314244fa5147834226ba8a2c71b01a2415a8a1c4630bad45062028f769c3f120c28c8e1ea27b33e4132513b8b0e10c47db513980ea082a89bd0eb04c544d66669008a263160c2a94fad8a2e3eb2888c57922213f0e1d585170a690b7e16f8fc2a0d341a42db512f8bd6189c5194b658332416a509c50514250b8600f801905c128ce241851909f10e4603b8390942f28cc286850b142d28ce519850f16c944b60d3877a942714242838a12a0fb01dc7bd820885c30b8416a907ca257035c876512988222dea1c7c3ab071d449e67c8262a2431bac376864d0c764484131512581ae1074876512389aa3842876cd3121d944862a683d8a23f141c2828b669f83145c7e0511d8a0e1414488511b872a0e84298511781ae34c487e511585aa0082751c3951d45444e0d28c6ea22313542ca510f8ce6193431d85b70a8a0f623c0c50b0f0114862c58520924305bc490510d880a409a857c507215d3126579816f12710f6e62483da9817035c605510b876e302a884c2f10a1632e2883c361007a0d9a882c5ab09021414881cf9d093544062d584810a0a3eb287fc4e709b6273287ed0a90b2d43ee7ec8598a1f315fc23486b498cb319447850f7884a)) (q (ReplayFast.packedGroup 6 0x29326cace991b2a35d274cce9903a6073c75b4e999d32076476a425784ae0982947c5730b6611542e5528d873244c2945c46120993ec62bd845f1f6149c622c9270a51315dc64d46f187721204178908706de1bc2943c04707d133761de8cdca50b11641f74def827204cc6f75283812a0172940c2ed210d39067208dd89c7f38fc6e64e439bbe04d47214e41826a390271fc1351c7d463e01d918e9ecf00a402d410d9ece04340808e7aa4ff072c137819081e702cc079527d8166047a93dc299029906560ca81f49c77040471d4129887604a293bc2cb063538ce012805a9aa3005493b4d459c6635446a24c7b8b5231ea0dbc04900420bfc0db4df180e201bc6f85279894206da7c6c22d1f1a093293bc01d061949d628a84a491e71fd40ba88f2a30f00e407347efa30e05d40b787eea30f212c0b588ec8ff71fec42a816b11f11fee0ba816f0ff5147e284851e822f144c08b508da11a461c2ca41b7809206da0d7c485238641bc0249191039206ba846c53d211949ce2bc85190bad49ae2d9926aa4e33dbc1f447418c4a1d0286fc29721bd38160f182031c09485e2059217180949be5de850b16dd44ce0259132a4db0b2c18c4e33820e0404719509188aa4242935c4570e1549a684a8ccb18d9499e04f805ca4cb0c0428a8d28a00b027409680272009498e05583c10805498612a829099ff10a467f525f8a161eb292ec50b21d13d361998f4ca4a711647d952518602410a7cecf9d210d49362d782550bc532ee65d8592a457144c1278532a42f1c6c35c8fa89e8b14547a284a8a4271444907c3011a51482e0ca81fa849b08b4126477d81f61df2904c505241147ae28291eaa06b16c46294d338a0a34ca39ac0970e69049622b8124881314542044aa78b522a9a62fc45518bd289602690348efb05549284697867e00ac02d400f82021df419b8f9f0d2e003c0008a24a37b3e9c89451b18a223dfa8cec0d7212945ae12a8cff81a233fa841ce571b2e03f473d501d8086011c0694f27890e0bfc2524e25a49a12aa6a8c10701f6354213fc5690ab609fa6acc57724152c7e261856c8d831c6c8418a0e899f1634267441b85360542111c3c3078e04ba0a7d01d1ab20a6c0a7841b044606ac0d684592361106e6ac829b029e144480e845905fe1024183802101ba0542204c4890356129a0c4c18903f5053e6ac85110812416c0d6906f0536053c80e8571050e01a40d985cb1f4e44a422b92168813053c1438d5905364074288857108122c7c0d680691e4d10260a782871ab20a6c80e851108ae10e48b58199035a06ac034919d24ba08ec65491bd1c4a102436085770836494c91592369c4b3c947708e251b2e3cbc78d838503ae0d0c4c451bd86f600746489216a33b3e9c8949216a2d70a6c58fc51124b61b5624482ce8d832c7c36a871b0b2e16648b585790d8246748de441b8836301438d8fd7207a292423092128447144411184a9091207ea856d0ad241d496e0fd8222a3a7118c36b4d23a3a6348a7e2c2a11f8a40f2138c2710ad949560f482069eb7137455a4ef59dea3d6c6a3524589ce1efa908c1e9246a07c67ca84fa811f0d1404781f09dff09549084ef983424912553c5af0b562a9a759c5af0da12a5e2d685af152d3a96287850914e13a860cc903c9d3b40f4710c1ff0e29385e0f187149c0b381475782011d41344677c8d111d39381e7038eff1c42080c7594a7d94fa146453f4e079c0e07fc1028e169c0f381c1008ea4a4230a8414851df89ce136c4ec4125824a4842147c1e9051d3566913814f04a10b3e28884a6829f40740a7851108b23562047c1f7011e08041674d598ae20a6492a414f8532407428885711ab2496c2e585b323be093c1109041029d477e14c814d02a23f94348418b8ad2062c8ef525b9ab20a6480e851124b6093c0d5925d83f6088292dcd59179e32446ac8bcf08ae407490b525983d238b25e7c01b179d495e02484a49ab30a6480e85110ae2356492ac5cb117f22fc0a65253883a46f291bc41d246d38e61bd848705aa12a26acd01d08ae144425384ab090e3e9c1858047242d35366ac8d4d020238e2928c0ab01e5493e12782249ab303ec0838d58a49b0c2c24384a6a497093c0fd821c8dab3f5c35c903d15062a5c53286d514e93f9600d8fe4a3633dbc8d852438ac6172a905d0ad24154076921901d0a22492c02081af091212924f4c46313d148be9178a3ea48b49148dd5243a03a144492184aaa49740747d7524788ae0f2c092924724930e7c228524788ae11340928020a48b33cc3445243842e4892920c997075a269a90ac1e9242948fe2c6923da45215b291dc46315152d0e5a184dd133148e60d08e2ca46f109452b5235834240f2919c281246303142b6522f979207a4554522d9eb240e47b1522b854217da80ed01d20a948a612d825d0041407680e8217244f1444912c53924470e6c2994f758aee3dd2910c3990a6d42062bb9080a03b010c80e521f8a0e2a9a816d02d14e1487655285191541470628391c0a03b0a6c2888571094e1584243901c882f0d64813440d882e10327b6cd991e26074c7724b4988b23dbc01080dd07d51b0636089df1692137c5e346c1a37a1b0484289cb09ba2ec2360c6c10c7619343918f6c963f487420e8b1e955b40f4541441b955a2ae420d8ad6955b) (ReplayFast.packedGroup 6 0x1619a800518ea0b2c6ed800b88ee1be2002c665000a09346e981d51b9a09a46ea8157014e08b412581fd00a2413c81580710ccd001600281d51ba6373413482b51ba9001633284b1066a08b4053805117f60924002831b0d36413c2f985f509d213ac03e85230a3e457c395873d0c2a310c81582a308ce3f72002c22d014e199412484b1066a01440058005063e1a6c82785f30bea40ac27585230a3e0a8c23386a2800b002c11680a70cca09242588051000a1c1481585230a3e11942bf82a30d6900161638dd70022001411680a70cca09240fe84b1066a180483d868100ba07042748d391b9a124401e81191b9607fc333c8cd1b9d19962588335045a1994330904f0cce31d418f85230596118c6ed86f9873e3782373d1bb0d16465221fc529087e1f2a187c5ab061d1afe286850b14351a964db82a112cd1836306820303fe37aa306cde7040239c21bacad701ae23da188c31101a203544644311903e035c3f2430f8b5a16bc5494183830639841c28ddc83070e2c1be8dda8213028437c86c4816b028c3734037858e31d2018c031049e2f7405a8109049e00c42e1851317c6005c01b925a821300ec2b88182816b02d418780f881eb05541fb80f4816b15442ab82810ade093c143407981562892018c56f049e0a1c03c8031061e15cc12791e118520424672856f0ae610ca03cc24f062202d403c824f03fa1a8409885730d4901e61ba80a1016a00c4014856f049e07f414383110d7e01e4306860100ba077467646bf8ade04c46b546a581ca04e46144375816a00c4014856f0ae6093c0fe8375050e0c44670809519da077494185ff0c1601e409880e51852349c0858ce486eb02d42b78573049e07f414383110d4204c41ba80e518510dd660381390d410c462b78287180d06161d886b106ee0dd2018c09d016a00c41878573049e07f435f81850622303435286a1026204e485a8c2e862308343bf85710ae60124188403180621afe1278217030b15bc8784031849e0614015830f00623054600833f0d4a016c303860908ee1afc60c46c586fa0ec235fc39f07620df46084031861e093c0fe80b50ade43c401585730d4a016c35085ff026204e430590b5006230d2352c573020e324461441858a5a15542a88185072e132232cc5d51621061605a852d0ae215bc0c28ca9192632541d98397190e12c43624185830a02d42968659041a0ecc1cb89b11a1634d46578cc71a2a0b1c35284b90d7d26c62b8856f17d21b165a0899309c62cda32cc5710ae6324c64a8c7d190a12cc0eb89cd13620bc44d14185816a14b42b885550aa215cc184834d099206140e59003192632546438c7d046e075c32c41858ae215cc00b8184861f15bc12782871a0a0c3c05c8c4b02020c3c05c8c4b017631a42b890bf1902341404e8cb10bfa18843624cb1816a3d9a187cd05049e15bc1438c290ae242fc6408cb319ca349c00e80150ae6345c1878cdb196233b2693c24f0ade0a1c05a8ced03ba041c2b8880d100612541ac8cda9a2f3414029801d002a15c42b985131a020c441b14d01874a14c2614c56f050e30a2659c24f1a0232ca687c80701ae1f8a680c56f0ae60ecc62e41099a020422659c571217e15bc6598d0121e1341600a824f17c534062b8856f0ae6101c20892ac9967042423c8c34994b2e7c27189bc97d32fa425984b51a2d2fa665984b119492f8e0318bdc8c2318441d840b58656364405a8d9517c6349c6828d0f067619b45f44be3816a36546bc8d0b1a020ce419d8d0711de2f8a6bcc32b1af136561cb80b51b220cac2b885730612341205ac56f049e0a1c05a834319d902d612780b517bb15bc1438bdc8eff007c00c877e9b230cac6c8833d067e01ac5f94d91865615c42b983090656342c1a3806b17c535e62b88573061135ae2b980e5050e041c614491f923e3ae477281cf1b31247e48f81d703a235aa48fce9303ba35ea3fac7f501aa247a6bbcd911ed935a60e881d71aed22be6b4817502d622ba6b4c80102de1f8a6b2cd951af235a46b252bba2ba25fa6bccd9503b607740e88d78a573142c4ff52b78a1617b26d5c337065a36aa627cc4f061146168cb843081cf011c05c80e6a16f36f419d8f549f4b141c8c24f43874613221c7c38f0a6d390e1db840b07ad37e66fc8e429d2303448b74e4786de141c7d284409c83080c1008e469c7b157c2b484c89beb0cec7a14cf599ea38f26b4c1d703be07747484d41896a36da69fcdf51c8134f669f8d691a7a07fc6a04d698402080c6b450198abe42da6c3cdcb092a375a6b2d0191ac934fe69f8d67040a361a854c4e3034a42a484e52b58a261c2a959c459053240d2948c5ab1b4f141c2f64c9b9a66326c37685411b4d408e27192909b1b14541838d8c841f083c81152b18dca4126824854b09394abe285908c838705f40e781c2a55b2e140d289b4a557152c12f4109821215bc4468573083a21e2641cc8324d94aa68509110a527143494952a79906017a952c47f19851a5e0508696a2b714148ad52a3885221fa950c1a711394a7e06a8922a437035445151eda3da486a7c6c0a71f194a762c68282a53709540f48294a53306948625297a51a458a46ac5730536235294ac281246603e2949c1a7211931066208c708e1b005c3865291834a423276ac515094d3a664fb8af903d2))) (q (q (ReplayFast.packedGroup 6 0x37740028dd9000e00046e6822900ca34e40e980a30006375c015833f002244ca001c0051bb2001c0008dcd0452019469c80a300960b4c001902b002301cc0b64003800600146ec839d1bb601cc19484ad0021000e0328d39000e00046e6832b0005008e00283971bb1004600380011b9a08a40328d3903a6028c0e240058002373415180651a72001c0e982290146046c6f14001800237741ca8ddb002200146ec401180020d5a002c0011bba029c0008ddd1bc6001c0328d3907363794258822d02be1ab2000c0070476019469c8de303be0d1c01181651bb200146f283a7074237846ed81230a3e0ffc07b926d00021a7430380108047378c00383ab0476008c1458dd88047001c0028102800f37440038de280230cdc126400780ca34e400384ad037e008c6e68ca90022372c014807d1bb212c419d8de500ba0e841d385fd1bb63784349926d1ba60ffc274407d80ca042469c4023800e12cc25a84bf1bc9002e0e180290d45001e0328d39000e2ff45fc800b0046075c0ee81bf1b9a372c6e9818704de09a4133809d0cca375c1a1807d1bb2044c523407d9bae37546f283a3073a0e5c1928de10b3e060c32c402380163794011807d1b99008e0be800b0046376471e81191bba0e541cc80f51bb637840328d3900e60cec091809d20a504660328d390676001c5fe8bf9014a04646e581870b1a19946eb818f00561a74303824c8047001c1d18327064a37840c88023039200820c8c0651a720e5c6ee8347049a18142f984eb0b1e11cc21b8dde82fb019469c817d1b9a32a46e5801102323764084c397021237720c0c191039504660328d39067600a4577805d1bb617f41cf86931bc2046428f417d8016379403ec23700ca34e4008811b1bb201f40c08dcf217605f46e5411b8676179a008c0650021002e0328d390736377405283a5074237646ed811b0d363ff400581bf15de00a46e58ca91b9a411418e41bf80ca34e40eb81dd037e3732005c39b1bba019469c83a11bb60e946ec811b0d3a181c34d8ffd074e37841a380a50016373426181c104920d0402d41c180ca34e40038bfd17f2000401580291bae372c0c3866504ee0702005c065001634e2081c1031bc901960328de50736040c6ee41bf9952372a032cde3037e12b42588dd9072e37742598dcd0d0201920e3c22d205506fe0df8ddd076601aa0dfc06b08f2377c0df8dd91bc60cd4052835d1bae063c23b904f1bc21acc1cf86c51bb506fe1d18de1072e11dc6ee418f865a087a081c3a7020505966e880a3074a0e746f28ddb0396061c0c78dcb1b9e076c64b412382c6059437c4109874637846548dcb00520e746ed8de3068e07740848dd705a611cc6ef834f0651044e080851e800708a4300907b0005004604e8d38801305645e84007800e378416881231b8e05540038de100120e9c6f24009801237340038de1037e37640918dc7009a044c25c83f52056413c83d81c7002205f41cc831b1b96377419b8c7f1a7100260918dc70642002418f4321800e378416881231b8e044c054815507ea2892004c12300360022168c0a507323772003c0071b9a006c16890cf06410b460df8dd90152048c6e3816307fe044c1fb4007837e37641688de50972048c6e3816307fe044c0548321000e41c2168c1231b8e058c0df8dd907fe044c05482d107ef41c41fac01b00e20fda190c1bf1bb2048c6e380a9014a37741cc83951bc20c846ed4357872e3772063c0c7019208c20dfc1231b8e013408980a9003a0e8c1ce83971bc2376c6ee816300e6029430e90710c120fd46ef81bf06520cac1a786c51bad06fe1d18de10246371c0b183971bba02940548113073a376c0399071009a3e242fa83a51bca12b423185228007074c1ab8003037d0a2e262853682db0e746ed4123824637541358dd2824703046e480a9003605b42338631074e0e846f08ddb02460a2c1fb44bf874a3762233c16d05a203046e4815d04923734027806f02260dc2168c0a5073637720b6c0c11b920574054801b1bca0b440528ddd072e0e641ca8dd91bc2376c21e816d0d4e1aa41fbc1fb1b9d05b60528ddd073237841ca8ddb087a18c40b6811e85a337940608dc900de044c0ae82491b9a013c7c48ffd05a212cc6f142d18492373400d81fb0ca6373a118c4c1098e15b207bc0f71f4249b20e0c3211b8d044e0e0801b03f6373c1188112845f12fc58f41c19b9a08bc8208dce82bf058c0af82d080fb12cc11b81d703821924309807c86af074c933427184ba031413843418202371a18fc1011a710c7685d8dce82330ffc18f407d846e075c1d18397073a148c6f08ddd1bb60d1c050846700f903d607a81138232375207ac23907363792005c33b03ae12d455140098396018c6e38de3004600ec01e8d870012375c6f18ddd067a01ac07a83571bb20b1c08986950be20bdc0058182820711dc6f040f58cea3772004c03d1bae12b46f188ef1bbe0d04081806b06aa37641fb80f51f420c72003c0070012191237cc6f91b8d030e06192308df309e46ea46a39fee0172340c3570ceb11e46ef466782ae08ac33a466585b2322228fcdd309d309b46e34113863612b425a81131b9911960aa815305a3371c2958dc8854712d46f1424d81420172124c26d1ba507be11981ee823309a46e940a78732378203ec07305a1) (ReplayFast.packedGroup 6 0x32c2670cce119ca2eec2728b4099cb137c26c8b3a99c3265c4e884d713ad1de63bc8dbf1e9a3d5a475cb391956281a3bcc77911d636d266dd10f04c2151c2a690dc999711641f84c1b8ab615742168c1a998f34cc62c9208997b33d409c81331bd932ce0ff8e0099630ef42cf4cad80da01cc6fb40f787fe03da082c11b0209325e2d9856d07970f2c1e48020992b01040da4c918a162fba644c15302aa39b224ec47f034a1272643c46108be2caa642d0c30b25320607c828298fb3d4478484f51e9114d61d3853498d339040004c4b9896034a61ac3331869312e7ff8fec988346b42098864986b1c7c01592a697f714545fd84091a4130be8d6888d084e2ca22afc55f0ad2132a614d1fd146a14245de4c27834a411c26c91809833135c23f9280982b11747c3449d89b21272608c4d90e89303614b829b22d1239e47380d11089301e2bc84dd0b291ce62308738863b118418e4bfb97f61292600c50b08cd2ff65fe84e309ce2aca5fed17512fd2fee5ff81ad09552a0e20491d0863b045418e48e591ca035c5414bf997f2034494f4bf99106035c3fc4bf78b5e1efa5f4c979034a2b425f1c255034a1d125eec0d719792f4620e8a66972715a412e91d0972321f4282888096fb14145b84b3595a6146456a4b1fa256235a474cabd225623a2577c8e101ae29fa24cc28709312a8e0ba88e6944b332c131473985421ce250dc901224a2cea4d8c55f0aae26c24e6c55f136315942b5920a928f049c2284401877a11a420049378af60ef422f859323f21002084c45f075a042248dc50b229d092622c8248921315fc8a148eb866a36aa464c50924a91c1627192988aab006c38242dd8aaa0b72461c2111f95023e808808e831b063493c48bf812a38ca08bc24f022d22ae1f98ff4914b17346ac46ad8b1e1ab2354c5130d51225e22a8bf690ff0d7c69b486980da37c240fc5610ab213242dc853106aa16c42d9847107fa0d4c23a83f88feb144c92547e584ba48ca3bfc29724b51dc6289925a8e8b14148f447318a16478a382c015248d1be62de88be8d9b143486846ad8aee42b2354c297249d1a9e12d917a8d47138487f469b85a60b6c1f746819642118c59a4675808a3f32079c15b01e5058602681611f1100de19880368cb3149c324c325214d0b762ad85690ac20b72322c0df01ba122a316c2f1083a310230ec4d5167d0b462f791510c820b4422046138dca34ac28585430bd91836316834a8c13118c81246078a262352302c1cb1952122425345f58a4a432a237c46f0f9517ce289824f0706493a2f3c57f0542176c3a28fc68b9f344c2c9459f822a475a291c0cd23e5147e2b8903089d70a742904113852e044a261d111197e1c6a24dc49b19f2130a274c5050a1a27e2263c0771ef6082a215c48d03f5105620a842a86430c843068de88987095413144c1a27a31ba25fc5870b4e14946868269099512660c08280892b39dc0808d7a88e70ef41bf838908823ef47d44467834a11962f585b70c2e1934955849a8887430c60243f78822419a1fac40700f90e3615085ce870706c40da851321910d5e1db857b19750d062b4825d04b63484821432781a20354475431d9fba1cf432786cb08860a42175c31d05d62682190c0750c1a39bc1028e78863f01d41008d1085d732b418e82eb13210c7684d8cac85f31fd406b80d110fd017e0ee849500be40fc17c42d186fa0e0c36b42bd829a00fc0a542ad8bd2150c24c428b8a16141c5df4065852e0192124c28b049205ac447428b84920a2c1568249057a22ac216816b10cd0af615e824908aa0b440b5831c85bb0b74194431d880a225c8f688a5077a33748c48fce85a30af412483e308aa17140b583ad1a52225c8f6889f05da042215ec2bd04910ab612482ad057b05ac45442ad88aa092415e828b23da225c156888e857b0a2c28384051d210a8e4cc84e316790a2e0b58876849311548c68947049224f4240891908aa24dc1b785c5080a24b41de845f23423f0472342498516252448c8455126e0dbc2e282a31212483c4968943077a117c24182491c8d0a8e14589491232141c202924511850a2e48c8455126e0dbc202842d121246dc496426f8a1e142c514424d96be143c517416d834a05b41324249882215ec1de8f6908be1b3438e86870b2612c42004237883a2faa10fc5130e6107460d2825520d5071e285850516b907160e28ef71d96073c6e241c59ad236140ee8e9a838307040e281c708ee35c20e3ce9703ae35ca0e2c1dd03a2360423b8d7e8383070476484771d8907060e081c3039e11dc77941c388ee370a0e0d00f1ddd06fe289824f0a71064617890868307150c7c04165a2e215ec2bc8b9302ca46c45c841658af605948118505172905f614d814a82db33e424e41658af626e200cc01d003203820afc0d501a2246a08dc4290235048e20e92a2800b00147118e0b03fe386208dc413083e2df2085c4631725041608d8883080e223207fd08301fe38d40858d5281ff041407f8d4682371074613411990d2107443a4113849e0af2084c50706de0e3466e41038a1e41f207ac5150951029e205807d876e0bc41ea40658a264a3a02ec5ad220d00e62b4855b04f9008e05181c680230a64160400780721dc2002c0051e02080c75b4005840a0804754400387fe3992000c4650046)) (q (ReplayFast.packedGroup 6 0x2e7427189c2851b149c14642eb963a17b2146c2eb0ae62ff430e855f1c7a09cc133839d0b4e27341d182a3112e0a3478c8f050542298427389708c3b0bac2c6858f151a10dc30e8f430c8b11642b3864507d52a3671482eb0ae6163c1438437235a2c2c30e8ce9051a116409283c318be2a348474b0b8b1e0a1c21b91ad1e590a36151828d09c243d2110c21d192a0882175c58f18ba10d4175461d97fa22bc27184e70c390a8e15184e709c2274a582cd3703650bae184858f050e3c6c17584e309ce217c8e28b16951b4a1c1f54a41942617b2512c57708c2287a502c4110852223a475cd2f074e432a33ac0dd0ce9239e234857b1ee61b0c82684b10801131e28784c68d1740f434585da899f072426748c58aaa0082368c5a90b562efa367c5ab153512be1db80d7144a0f5a1edc4630822420214ac29d21bd0a362308680848b108c67e416382c63f440b18245051a126c14a8a41156a25d48ae8ab704aa304214ac29507b5126e2928e290b4e34341e8c26923ed0a562578a04851b16c414685130c0e09147bf849b1a720a5432a81a507a21b4232ac1751005126e52083db82ea20c214acab512ea2aac473847f09b20694285849a848b18745594163848a0f6c48388c51416298c59d828d161e058c5a2825500ee143424081e9041219ec32a82950c2a043c08a84ff16660dac66443db8d9e0f6a33dc4810a1a19ec33e8685028e189c24f86cd070a13fa462c24514c62cec1ed828d0b6234e403286071666241c587850b19622ca2122c24507a209141ed8d39055e169c36788c50bda1c6c617816b22462182462c3db05820abc2d38905118a240c6a984d50af22c1467146cfa1960abc14685730b62116414c88db00210b0615790de848b1b3c12242918ae6494a122ca5d07b60914480885f151a3a42122c291140e09541468d3908b22ce458581e917de23ac087829d0b4e2cdc2bc90af09060dac1b78f83048a2cb2148c255051a16c469c8065052e093c3038b2d12020454395906d05220a7416043db87b62c6c4324b1d87a21b3e3678b0a96370f6c42f8b1b0a16215a58dd02310052c6626e8b3687b705ac1ed4b1583d247aa589c5171fa61ede14e871487b72a8c2d8828d0c0e0f6c2578b13140d0f6e617828d162a16c43038d390bda1c6c3db83db140a2ae21edcf7107b52c560ba8ab29627143c58547b79a72298c3db8a58960b241c21487ea951b43dc59d4a5783d22f5a50dc2e51995281669c86d102ea069c40d494f834e253a48dc52b029523ee2088b2482c7069c50540f782c602ac07b45f9a01217e41fb47038af6428a378c4d922251b8e2898f7e8d9f141c59c45e5886211b2146d1f5051916462038cb88927035c93443dba3f6280a146c28d162e2c142858b1d1a721eb4589428d8b220a3450d8c5d09260f6c2858b0f224a23ea1edcd390bd232e435d853f17b617921e8c50b0a0a2c32146c59107b60a3462e849307a10a36146859107b6115c2d885130536172c1848c5d085e124c68343db9a722cec5858b390a0e1eb459143d18d9e143469c85e919720f6c34281a707a11b3e69c8a0b13fe497c501449398ba34e46ac82f1160e095424987ac8c3b05d442f45e5961e0fd459445918b22297452a8a571a72142c1788f77080a32e41db8a588b2329745318a5714aa48dc6b884e312c5125e48d8c708927125c249904a895f143495c428d851a29545858b0d1312141469c85e91f6a411a146c28d0b222c5458b8b1b095e30541b7861d22611646146859105e217943678b310dc62cbc2368f7f0b4e1014289829d140a1bc41ea854d19551bc635e861722591b8e3678b3105e2263c26c915a8d9f0bc42858d788bcb296c6c08a608b232cb41dc85911c5211747c38b388b232cb41dc8b371672120c2c88c15226116461b785071a723eb2146c28d160a2c2c5878b0d0a0a2a345f584e3131115d60cc8116895f0ef4589444189c613544c9428d9a720a345968b151666142c2f486bb014e2c82146cd470e06142c1468b1b163a0dbc2408c2d03d228046c885131efe2c62146c28d1c5211741dc82f10a1634e4257836f0b2211043678f7f0c4e144c66a8a0a895f2d149069150851b0ee469c85750bca2d145a0848106de142c61691011f4a0a342578f828c3b145c88045e58a1634e42c8861c8aeb0ee4178850b1a722cfc1b784810de234cc663845d0dc6185c28b85530d9218542ba91bf09fe0a342f24b3f9a724a9459f4cc786de331a6c8cd3925511c0e6a38d39162e2cec1dc8b390a0e0dbc7d28f8708ba38a459b857909061c0c8574d878b160e642a94d4794ba298c52d8a5705e2142c6a391509b030dbc17883b91eee101484286bd0d6e189c364920923ba1102546c57b160d1646240836f07720bc465c915b1f4a2a342c887029aff0a741484d719236438a5f5cd391ae22faa6bcd14122a135c62058b069ad715e48514d699e9e3d2421e8e8a9ab32c749028b3a9aa7069c4804c418322065c03e4c2f988230ba6a3ca590816295a69cc5af0b56298269ac5ad1f0934ae0e492068187030c07c4cbb8a76151465d4d0b8a16342a67ec0d519f9337e2838cde9a4f108c8954c3388aa30ca68bc51511a9345614d821c9a27141c8514d0b8b5a17a2682c47f02d918b6285862c99eb142c23f8f9c99cb0f9c8944cb188be) (ReplayFast.packedGroup 6 0x5d43f94425884a102c2118836931f3cf46d083331e6d0a36075828c92e30414797496f811e0c3c3df491381fa39fa47fcaa70f7d23f62198f2e91f7033461942798b5209e2473c3011f5d233e1d98538917b37bc71f477f8b5e16ac4b8410b88c2042a3b0c41d17191d5620e8b888d8f2a6c5368a8719ba2a3a33ac5110ae23eca332c4e922922bca32cc2f1159517ee81a814e8bf3149c29b44e79bea1d546d1833d1b6109ce2428273094904362b884a1021912662d785ab13d9110e14d851e87f30e941d1855286cf06645f840f78b163202047c0f7011e0c7628885291b0e14c20dfc2ff037d0be62fd890885a7145454142798b56277213bc41d151909ce18382ff23262c820dfc485060e2c82089cd2117fe129207bc0f7011e14442b8811304ee06fc18092511e4e159c2b0855b0cea4a120dfc4e704ee0664089808f01ee06fc35686650b1e165c38d8fd708660a1c673827317f600742aa847104f23cb4556915723d909ce16991a317b506fe07b81bf011e03dc2c7843309ce1ab433282770332144413983ab05f10b4e16987db141e110c06a8ea5102d09e633286ad0b2e1c8c321918d063a165c38d86b91fae1c642218bdb04be153413c838914d629a44738a6e84f30f5453e8278863b11ec512846308862a1217ccaa717b6468c2218a1f1d4a27a2169c57721f909de2c7808f01ee1444255830108660ecc139c531074a0d9a089c4e701ee023c288858f02260c049288f271f5e159c2b0855b091209cc17c83ed07de101412481cb04ee0a1c01c829d1eea145c8e34277822603dc047830124a2159c288858f09ce3c9c7d785610ab609cc17c83ed07de09242028659063a437c1fc4273868215c413984988227139c2c7843304ee0b4c80d86c7167e14ac2c784330cca03946fc85f909ba044c3ed89428bf322dc45a85f90fc51b1e273858f086609dc07b86c7037f0ecc0df46c789ce163c219827705a6023c07b86651fd209cc2ad904305ca1b1a13bc6650b1e09da169c08f0a2212ac17286d509ce19945e6877f0d8d09ce1a0851105a609cc1d982b918a9199620e84110cc91b1e35685970e361ae45538bdb2346283c62392170226137445b466596f213744d54659a07614442b884a51f5e159c2b0855b231e0ecc302c531074a0d8a273c08f0cb203da212c41114ed09f620e8a0e84f33014840871b1e622dd20c5c16f11e5044e467850f122504361ee856c81ef03dc2c7808f029e044c086827d04f2062c21284dd02de240a212c16f11610be605c80e1008a2c6213ec42504fa137447d427d8822263213cc57709ce136c17c8b1b1379062e7ad8974821b03dc089858f011e053c2888b39132604340c5826b21be268c2b3895304f21b1c25083ec84f315dc04784ab16320b9404480b9235a31142cb8df912de1c6447e890311ce23fa0c5c08f0a221f14302857118ae062c2b385690ab646b418e82d68317023c28887c52086129c18391ad063a353486f8760821b023c2c7814f01ee181459c8993021a40ec28887c50226268c2b4855b091209f414e827903162f3c05c891f188a22f44c7418b811e12242ad85690ac214442b88b190cca062a4d1c51107f2129a086c5110f8a04324c9cb39011e14443e280f70c0a044c2c7814f18ba264c18e80e51a9a437c07c8015179e38924c9c9a31f4e023c2c7814f01ee181459c80f91325268e047858f029e03dc3028b3913263ebc81d83f8932714443e280e501fd0be627384db075a268a169c2d32086012491482f905050b4e2b482d2863b0a7415c8ff11ee9062e0478511163240ec0c584a509122ffc13e9167053a22f44c784dd165e240c18e8a5e850315a4140498f8b5226244c989950abe263a4b7c4e709b627544de89c50212268a45ec4e709b625bc45e831d13892c6625584a715330c1c5ff49479b2e041c72b47c5824219b425546058c0a137427388608c0b200c26d880e84fb072c13e43f9979e03e217cc5110c090b5e93f828285a732a414142818ab609ca13bc28701ca395c17c84dd115d09ce30282808227477c5a140f78b1e023c288858d20de470c2428049086e46b407b8f272322072463f83f9164103de2c7808f0a22053c83791c3235a10dc0898049090a1634627830b05ae3e9c03482d301c60fe480590a718ee145c13382770ff63c7c7928d971cae39ec840833b01ed044e83791c3009212142c6851102263c9c8c881c90cf22c82089d06f238601242c6851106160b5c2178c5d05a6402c63f83f918ee09cc133811303151a8e15090f88abf141c1b7912e8883145c7e942fb85f62d22047c08f08821a8c26e8a990abe2ee2351c08f12da273c2afc5af0abe141c3d686a28883023c26a84e312de27542d7850508811b3e2d786ce88831eb422046a3937613745cc428da1220e7c146455f96c613744d044418b1e135465242a38d4611043518b1913210a361e18455128e02ec228408f851a023c1d98b3f142617d41518aa7235a1f12047c28d037e0a3450985f5154e157c0478bda967f093c28992248be70a5c2f94b398b1e10da047c4290822222427188088117022c0474b37822a3e92146c52705192cb68448f7e851b0a341d98ff8964315cc7b7923e9637118c50f4b17a1123e4a585c28b16d12a3620889aa939b171c299461d8b7e14e22afc5770af6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7a3f6c9291682198a3b0c50716c617ea3aac43718bd09f60b78914844f2b94091c16f125903de0918357011e089c13e80f686af16bc2d58a7e84fb10445a5850716f5089e047822701ee16bc2d58aef1959089e091802f011e089a091c41d011e048c13e857b0b261c6c35c8e430f7e16bc2d58aee84fb2fdc13e41238246145404783570b321c6c38c86b90eaa15ec1db8fa905ca12a423e924c844f089c490850702de242a3aac7550a0e4494486475591a224a2331ca690a0e2a222fdcae10a0e2afa21cca7f0a0e299a1abc27d06ae2bbc2838b1e84fb234446c424b8a321fda113c8e90a0e23d44688ad48247023c2c78433020a089c09180e50b5642ac61c4227941e089c87688d10fd9089e283850f21da20a207bd0a30af615e44938d4116f100e63aa827d0ec2428a017d1c30072239c01740e78ace2a0c942402f849603dc01c80e7005e0ae414c85111f5e1b5411390551a4202e462540e781ee0a641678faf0daa072c2b4855b20aa0a0c0738c4a805f03dc098808f0b1e10cc08282b31f5e1b540e58f171de23b1c82a802f1c5d03de01c88e701ee0c462c7810481ef23ac0478bdf0d5203da140c51909062e6201cd1ad007102261468c448073163c01c82990bf6022412780390502162c157829923861b540e58faf059e41548de856918960a0a140c0390b1e053a01cd1c30112093c475803881ef03dc47f4039811e022401c82810b1e0aee21b8f2e81ef468c2bb80f68503144415d928f231a0c442bb8cf481ef43ec14040398112093c7d791a701ee00e4047843880730abc0e5803881ef3e9c8d380890572023c0e580f708732a9c35683118b261c6c7eb87bf05030a04188403980720b3a07bc0f70ad20b3a044d1c30b1e02246a684390a2a0a5c11287f5002e020a29ac3990a6910e647581f7011e163c04384370d5a381c55390a30623231c52f916b10390a0652f85090a1e48d44d240898112163c0a782af00210226044824b8daa1fd2113c281094d0226288858f08720acc36a81f9044e0224255422781ca023c70383110002392c7288e5502fe089c04c824b0cc641746a18c1e9aa7235c06888329a9b0a642fd40f588b203d45418f448bf7116447385fa9a8f16ac6894bdf979a3eba468c0d71a622f7c2c948c7918e23426a0c0d720c134be38d8d2b8b5617b267ec26b00192416482816f156d33d68d187be8d4b1a944bc481d903a20a2210c42121092546285850d12a12ab62bb85a9213a428c38d895922be142c4a84a5f94be3a94556495992b2143c4d0412382461efa2e7c57b0b9d33ae5ff8c96824735ac0914ce994e60dbc54a4ce7a34a46ba264c5250991338644a836f10e930166548813082627024f4cb6717560dbc5de4207840e47fc8dd437f93d20dfc7b449bb95922bfc1b78aec93671eb44dd4589980a363a264c589064a13224d6c9ab1366266c66e89ac92cf25fc4bb8a1f12f118b64b3862d12c9332688f926e917716c490548b5917622d450f88b2998f068c8814cbd85e233d265dc429082220da658cba3080e2e2a656c08f0b5e16ac65d8a7e995310a42088808994b39d40808d74990f09dc4e084071369320622f8d3498fb0c5c4324c2f985e2ef263cd01f1aad31c62d785ab154931961818c32988f31a47224971886625c235fc6bf188d315e28585b6989f05d447b4c4796d2143c51b4bfd84de2d6247bc85302d623da190c32101fa34f25d0cba10ff122f65fe88bd1a9d19de1d28676931f263c6238d9b06763cd2623c34306623672617ca9d03d228d2616d21d155130562d990168dbf16a436f4bb1a16e0d1c81c8db288a7113422985c522352e860b7885283db05bc422410b82162ec422f8ba08373054c0aa81ed03720a92489ce69122637020e7c1cf1a75304621e8dba980b3c040e98ece97fb041c71d4497901a125c4094bef873e1f2a45ec0fb1ab512d683a82cc839f32f40e788bc89672fbc6bd4427985e46b421344b1896212cc25a8f2289633b6c2588ee697d72fac6be84b11b092fbe76d83371dbd2fae2598d4086670d0c1994bc1811e3cba3bccbeb18fa0cce1998bc08d03321c34044f597d613d41988bee89cf139c3bc44f59b1236b427a8da497df36bc6db84f51b152fae6dd8d8f09ea37125e0cf5d1ea613d4785446997362eac2348bc0884f109c207888c97730e8c1d29130973307a402f4b8d911a05ac4954b8988e233aa28fc5b308ae147a5bac30701be30ca5b1caab1c3e2b12245cc79091648fa3aac5790aee1d525a1c5790af62b7a5a0ceff026704cc84a4b3d85ca0e4a156c5950e361c7437282ac967315241ec4b2f9fe635ea590c50715852c6e5fd85fa9633141c5364aad8a0e2792546d29115852a1e1e1924921212a162319176903b1424283881c90931414283886e892f201c24b88048fd33fcc69b8150864f1fa419388489507037c06e8bfe94fb16c430348c78a0e231a52fcea513d9287e20e8d7085470a8c67044018afe100249bc411126d060e29d818293d310447d8400f813a003a4eac48d1a55155600e85548df316ec37c49bd82c62cf23dac06f1959167e2de85b924b5138e2d7859e80bf16ac3da40298052017a0e8c4e303a11fd614b87f4830716d40c1431f84760c7a333c0a30ccd002e0e7800a934701d47024993932605bc632499391e2) (ReplayFast.packedGroup 6 0x1aa20bfc4911426423204fc09f05360a642c78287092206c475c915d02ea19ea04fc0dd01be15cc248858f03920f841e28287013e207c35381b5222a12b475c81fb1e663c1c858817f252607ba04fc58f092207241f083c5050e15cc06f82e5019a116467786a711b6482c0da83d91d723c1c7898d9903fe05fc04f81d919361b821ecc0df00c50f1629383d883931164248858f09160fa42b181c9022e181c0d841c988b20fa41e2856301be15cc143860d03922d22245c0df0a4e163c24883df07b20a1c40f80dd0ae6122c1298405019a3f6c2cc481f903e2c121ecc3d9022d24460d2894e921b0ee460e490b811e31ca482c40708c60edc48490990e7a1ae407d8cd691ff068483448fd83323aca47bc82b03d22102020c041194e406c6468c1487630cb41d848f5879a3e62103c241040d23a6296928c891f05ac551418b891e0ca200cc427086e00644a38ba08033109c21b818b00320ca478f418b91ee2e340ba8c7d03152366950882a8c1b157430648b38dbe22ca463c30101ce1292360c29b11aa4a3c36048b78ace36347b7474188c61d0245ac45f1c8d0b6e1d1839d06520b6c22544af834212ba459cbc9245e2f1c241805e835f16340d747418afe454c3a08e1e903b2ec491647f584063bea3f6c2dd1fd612923b0ca9901cd1d560e583cd03011c8e17286f48e07277c26c8bc68dab41b458946c382c62aea0c8c191032e0fd2360c47107f90afe231857f057e1ad235fc9f7062e27ca354c1a712b500060008c69040a393a34fc80505e2201a33dc1a7034a1ff2247c0190d35030e061848f01f10b7e16f837a8cc705ac4a2462d905605ac469462581be319230cc5af0b5620fa306c5670ad64a52304c2ed0c1a30622fdc5a923a5153e1db85810a9d0aee0f482bb25350bee17d92708abf02ec89445598ab23bf2291d0950a46498229fc4910362045a28fc50d198d1086177842087b348ac0d8427d822e00e413e83d9158605bc48843d987b209f401c808f0a3e15ec85185470b5624e467f889a8a3f00e408b827d07b2147c0b789248a3f023c56e87030b562bca1ecc5070072045c13e8c4886af0bc41ec427d86ae091413e9023011e0ab428f82e5019a30cc66c808f214615ec4ce427d848a045c282827c86af091404783570b5614148ad87bf2046147c1e9899a86af24548928b4c848b0914285808f2046147c15680cd05ca30cc18790a30a7e15ec4df8969116e2cdc4dc4245811e142c81182ad05e20d5c12242ad855a14f429d8cc28a3f418429d854720c912d622a8a86892f16c4148442998363f7a211c5ab0abd062e159818a8577069c33d42798afe182212dc25b172500a61a1802884ef30840a8424584ee1efa08bc08f048a0b0408b4245848a00e45099023252625544ad85ab0e05091608b80390bea284c36789b314261b3c85185b70a8215e432691951461045e04781168233101450d4117822e00e408c89a904f20a2c122411980720464811828b16f904665b486d10516046214ac1a51d65091638189c282331c0c5ce4117822e0aec289824f0232181c751800d053a3fc434f4119848a427438d86e50aee00e42c7925d0bf6046430c82950c59091615d81170072091425a880d1342273c214914c848b0aec3548ffb022e144c127909d0e323dcc01c858f16ee108c24b851f0aee2a3c448824516fd147e113843317da334c0ec8c8e892f15dc2c7896d135e0a561228496822f427438d864f057600e408b81e3052a147c03290e90a16198c3828d532151147e92e8624852b427438d864f0a3e019435f88dd052a1c5235fd09d0e36193c7eb86bf212a2f9406890b28d7f05ac41d466392ca22cc879899e8c4b427438d8fd70aee17ec312862d233a22d2312c705034a2f4488b88d68c331c140d2905f14e117ee53387051335147e48e90b9107623746938a7a896b093c08b86a90c0e3f8c7fd84b5068913c620884291115108e9458fc314490aee01c82bb08461afc04792932046257a211c2bb0072023c5568a1320450aee01c82bb0d7e274c51b81a117e210445ce434b811e43a215dc039011e284c87441198b1e108c08c428d92a22562113c299182903d614d851e811316cc1e1923e8073470c017c089044e00e4017830101e900be2c78105005e023c2c7828711f900e611388e71f5e00e411380f78a22472201cc227060a0b94044808f059e1b542b4855b051a00e407b428d8ae215546754227a35a163c0178287011e0aea07bc5990d8225ba044c0f7044e0224017808f0695022607b8089044f239c8d640898a06089c2c585b101ee00bc2b8858f11ce10dc146827d050e022471c8f2509e23c0c4d881fb196a122494a434b8b3234bc3fb428d8a0e1fda113c0f711ce46b407b88e7005e023c2c786ad051a089c1a582e50c32428c2fd8b6d16220c5c49b875516c118663aa918c8bf7141c8bf434b8d5a164c11387210c320d2c565816f12310d2e6a38bc506962d1a146c08f0d5a164c39186430e321b0c7b987210c4a1c6c3278fd701ee239c01790e90cc6231c28382e5120a17ec3f687f5062e100440e828d1865198e13e87610cc60e34831890884fb09f456348c78e46190c39086190e36193c7eb8507120a17ec3f6834b0fe917ee54285fa903b05bc49946638cc62d0448647f58e36193c7eb893f1682)) (q (ReplayFast.packedGroup 6 0x41dc1ff86290d3a1c7a007c139001d00b623a8ee0801f00ac76f800f1db60e8c484400f9dbe001c726802d001e3b641c5832d00f5003e7f78edf000e393401680531af6013400783811dba025623b839f1dc5013676f86111af5004e0aa80071c9a02ac0268139005a01cc0298c9f0efa188c8198f9f0c16187c31e870101b60e141e78ed9007a0d6c18582c502f2004a042c8ab23b21c1a040c121059d00fe7f38d7a80534354772400f917e025439940079dca003c040803f1c1a0214098809b1db200a41958053073a3b6c16380071dc221fc6bd88bf0d4217f40fe869318ea3b9c29689211da100fe01f808481732b7c26c8adc81034334040403f807e32342668c9d19421c42040ce771dba02040038ee08103026c76c800f00520cac029887f06a635ec76d80e3125249b461a8e0d0d3235dc48f8f9f01720202071c00f00520d4c76d83ff00c30e647714007880a001c030409b801e00a40038359013502e609e80f281373b84030c5a50209003e76f800f1231008e01183a71dcd003e76f8495010a014c0078ed9000e3284098870f1c1a050c09e8145008210ca007c0b9001e026c73b400f80520d3c76d835d1af60294195800700a6003c1ff84331dc6343403084710876055409880070c6249f42af8e82817300a41a78edb06ba35ec02380a50656001c07180e9015202e47418c891cee003c1ff84331dc63434238843b01ca18c408f8135179a3832072cd7b00a6018630188bf00c238346bb8727123d024e0f687ea810b001c0724041843e1c2a014c029000e30ac77040298862001e0038029005724547704007800e00ac1f38ed9080a00a476f8053085a21ac446838b0712383401f8729010a29f43ed888e80570f9c76c80291dbe0f3c02980070656010476d82c7012640dc6bd802b05ea1a5a049c3e71db2010476d838b06fa0e24706803f0e5204c409e8e830126018c6bd409382a6014c34b85fd012611dc8668e7707f634d493e4041885a0f9c76c8ee500820df41ce8edc8083014c0478874800f0f9c76c80291dbe0f3c02980411db6001c1ce8d7b1dba0cfc015869706fa0b2417a404187ce3b641f280291dbe0cb402042f585ea17fa020c0531942215c21b838b1c1a00fc3948c51010900a62688ed9072a00a41cb839907363b8c44b804110fe347c3409131086d01067718edb1dc20cbc1f9802e805313441ca8edd0052317c7708ed900a624b42d08041127e38341c2841110e924fe268802918be24b401f872914fa0212020d1ab110d00a62688ed9072a3b7416483cf00a621fc2168d7b1dca00a47498edd00a632740478875114e0e141b78e0d00822252496c05308e247b477144d1872e0f9c1cd8ee50b4a1344258808f052903ce0798e829253320c45f4927872e3b6a490c201040a3b345f08e928c230d1c772409b8172339203dc09b0c2201ea029c0531af6248473b80fb206e3932490c0531af61cbe39780f8892b40dc6bd405380a6125248ec4771dbd09d60ab81551dae09d473b491988f23b8248ac4791dbd242623b8ee291b70d0c7724495892a041c8668e4c916b30f461d85ca9147023c94943d987b240f242dc28712e11bde08386f681170034045826903651cd62d785b70ca23acc0cc8f8b0e2a08ec0f1873a852b0a5457d81751145098e13191210ce6127c307c63b1671174628785e8852b0a5439a90ef15410a563078299154216bc066921b170e116414a8baf173e1cd42f786410ba11cd65b5850717850a565b580cd24362e1c6198c45154210dc4eb83011776142c14a460f95422dac39a8a390a1e16bc337873514722a8412a860e8e6b2a8412a8b6b1282228c06890950cd619cc836862b0e6a04545d78065170e3a545cf47359afe04ec03b90df1471081e15082068c1f46544eb44019ed246242004371934e068450c4025804a00b46a7424788c6091c484423f90e601f444d41e59f521ae41db85a922aa140c65c41798c1e0e1c03980970e6a0dc40bc819d03ca08fc7be481f8ace15a4065473b8a263452190c3bd116900061908001188d1cb600b873a8dc301c439646a9887611c2353d1790c1b27440d08a348bef066401c45e79c4217da26ec5b71ed6428a0c9c19321290f867eb86b90bcd00be0178a17155e26341f08b25164e120c8658517055e29641f490df14050fa6284921087b3066408b402f94b22cac1ec8b2907d22c8c4c683e1164a13748628199005d179e130854d22b107c628481e903e242522b1c2410291122e38d819919e50f861f08b2307d32c9c2828d390bd23ed44c6904714b10f8624283e114063b540cc8b0714b23acc2838b2687c307f40d743d99fa2216c0ba8aae82930684464814924690f16326865116810e0e0d681ab00410b5e2c38286855b118c2f3427f8ab615a416b827e83ab144488d41d3855a074c6da81d51af9074e0ef81d31dd90ab678a8d9303ae3b4a0f7c98512e60a844ef41d980a201cc81540bb82a2053405d9186839305d48ae92bb034227d20bfd14714390466047809f8b1a124408c829b0392027c08b824f00920e0c3038ffb0335027e04f811902fe072417285990e361b9469982ad0a162b1c0ba88728393046414d8513013e11642b9924307dd05fe53e840519960b94502928909e104662488a13013e05fc0e485ab055a04643df41c9a046) (ReplayFast.packedGroup 6 0x44ec83791c3009212142c285110ade0d3c162825b192e26b201bcfd10a2210142c3832d2276455435c803705ca3ea44bc80ed82ea201a01bc57f08c6173428884ab094a00dc2b484890756072c13c847b053a1b74141868701da100c1db86a4865b3f44288832d01cf129407388ae865b144421687c50fda09d4793858708c610142b7830707ba0c6c1d5839907fa060418a8569072a225c123847b0a2e1b6477590e713890c6e2888531074e207218ac39907fa48f2185c0fd20090bde63f905a85eb135c30442c78a1e0e42162c48d099d02562bc8094857f15c467542738b1a09ca13dc5a905f102262b9808884eb00bc4b1880304ea3a544c54275805e09d411984590caa25d414c87e904f6266414281b30e16140c15f427b8caa25d413a92b302c509d6458816b100508ce1198199131226542838997011e34e426e42339312265c69c803902c6083c4cc821f256e1c6a116c6810d81088e483816f1571087e047909c841f2974107821f1fa22aca10fc991043e26f41508ef9140e2c7439a421f9202087c559816910bd087e7e8820f937a2cec04790c5033209f44de8b3b011e43140cc820f022e2aca107c9bd167615dc04785950e4a196c38d864f218a06641508fb90bb6179c0f1823b0e76281a106c5191f89081e106922483e3120c66f415d8a0e334209bc511118e053a04cc2fd1a5100d60d384810a1209540f4903d1c5a40a4338866b006a051c313906d0d9a232427d84ff0e2a026409b83850472057482c41ed83d242540f886d50cd5076627e8cdc83a72c54681828e831f066413e417b8b0e3f7a0abce2500861dc2001ce5d000638da09ec1a5139104d60d38eb280b710b4079813d235229f40ba872b0d9218540ab8a8b144e04d412a858b1736016c5d1415782ae10b47b488eb1375055e21680f311d605d4576413d885a03cc09e82c1189d04f621680f3189e10b407991a90e56185431685f5052a198c216813d0a2e432a09ec48309f613e40f48ce881e710b40798157027a10b4079819911ce051444e41798b52476a0acc89501820ef4640415781e610b40aac8a702a7141c43a4145834a204a09eceb3108104e624086f481e7023c07988e7033210142cc871b1fae40f441f9291106503ce20285990e3603cc4379291113504d628888c681e710142cc80f302321c6c30c92b710e621c44198505098503ce2cc871b0dca09f40cc905f03064adc43940e9878a16da072c94d0d7e074a071c0fb1aa9036e42e886306de215a060cce1114d02c692b84a6814b07a4103409b89060fa204bc57d204102562be85811749023624384a8810b237c862894280f715dc2ca871b1fae01e67508038801f19ec0074061960605bc4a4405b9956340c58a40539a324022026c57f08c60edc20385a9221617ec2f786df0d6a055c052863f047201e4201403f9026343440a403798fe1444302402d88e609e2015c56709420fba013c4191961008e84e871b1fae0f62009cc6f0dda193412f854708c9003e41281a1101900260b788c0800f003c48e800f02b2025476e80071c9a014c0048ed9006a004c011802706560d7c1a98d7b1db6027402d860103b1009e0048ed9012a3b740038e4d004e38341c287010c1600ac4934027804600241cb8edb004e424c68f40278026001c72680091db200d40078159012a3b74029809703b2413c300805b24da009c6bd402b8026025476e800f02b201cc0288097217900a6111928480473b8423a800e8027004c0118d7b124e009e00783ff00f5008e0048ed9124e014c0468315148e008c768852d09623b92009c08d00123b640098d7b004e236c0174027800e39340048ed9006a003c029832b00b617f4349871f1db60d4c0164013802639dc89f80231da2009c76682330a5a3b9a013c0231da2002476c800f012a3b740038e4d00a614b477383971db6009c0428ee1212638341c28ee50e022f2c01b4027800e39340988139041e3832011c22d07363b9a009c0951dba002476c80071c9a003c3be80231af6004c7068ff3000e3934055805306560d540268eda80473e7c301808d00123b640298028801300247f38d7b1dca0cec4934009807e025476e800f000e3934029804b004e027402d85fd0d26197c004839b072e3b9c76d82cb24da49dc22f851b06f1003e771839900563b8c1d1809b0046018400780e3096502be35586670cc1008e771839900a6001c7268ee301ca35ec013809d00b617f431080231cee02ac0aa80f080473b8c06d800f1c1a010c04d802f07463b6c04a8edd0596014c0038e4d01ca35ec013809d00b617f4349831b0b021804028840500e6327464f8ca10046054c13a81571d063b5c06083a704f63b9c16c84b7004205ec2ee80af01621bcc9314023812a3b74028807300463b441d38ee70dc2328c76640e581b6026c336400f800e003c7264097812e02745978e0c81b70e6404a8edd07463b6c165809b1db2036c3588edf014a1b12071cff31c19036e0038e4d006a025476e80db07323b7a06dc5f106ee0df484582f7087612440b184708137036c19580951dba0e8c76d82cb000e3934029835906ba3b7c6bd8ee5014a009c02d85fd0d26026c18d40db87320e8c76c80951dba3b7c1be80a51db63b941d886b3209e063c04dc3a7096102561ca80951dbd01ee3978e76809b))) (q (q (ReplayFast.packedGroup 6 0x68a00fc83b007e007442185a9014a3004419401d803a1f9c053816f1fa220ba00ec83f003e007441e401f906e007c8d8883a803f12042d580a70b06029423680ed080a20cc95b8c410db620d48bb8fdf00bd00760538583003a20e441b801f107620cc17a8d8100be3f7c41a401f803a20e42418837014e4a5c28b83211065007641b8457090612b42d580a70b0616c42c0822d0352007c00e83c901e620ec2218bff057e205c1298509032210a417f82db05c20b8a0c8c289106903ce00f8483014a20cc17a805f032203cc17d422d890608b441d8833014a0bd402f86250323064441a422d96ea20d441984830b560b2c01f41a988ae16c446281a9088612241168835080e0edc40b85090b56472c65c422d8912029c2c185b10ade0f0c7cc82ce8353115c05385b10352314440b41a99076452c052c0a70352029441d842900be08b441e84df007d08b6052883b106646c40d1c843034620fa052c0a5045a017a052c0a703521724052883c835320dc41a81a9107620fc30c803f1066095c41e84830597141c2038511014e0edc2b78c0b0fce068c42192970a2e0c8441c80f5044e205c41785eb1972068412081470c4e082c1c284f884af20cc8d881a3108506a601f883509b220f441b80a708da10141db8619221220ca076c45d08c638a442140b3811e1652053c8411976029c41d883707ee1c6c35c80b3106a10cc41b83b707aa0b9441980391f5603b402f40b3906e2104053883b023a023c420803903320fdc38d86cb1fae099412f80cd0a8e3114419883906fe1eb2053c841014e32ec08e883707ee1c6c05387510e9e02cc41c8c45019a059c82b411d81e610da059c08f07ee1c6c3658fd71ed2117c5ec83bd126e173c16585d30166188c809811d04ca095c0d485de814f20dc2bd8835084a165c38d86b9014e20ca0d1c51100f6210417c85170a3214c40d1883c85f3141c13d883680f70be42838505011e21bc03d883285f334ac2bb808f21c9091624881a503623afa116c4e5007d036e0d2826502da183c33940afa30a3eda02fc05f10c5029626c803e81273e2c75985b7047606643288e170439017e057805f0a2e024c0528513045a058c433851910c211b49158531080a21141d582450ac205bc3f5926b11aa217406d890d10b1091602f8517014a144c057822d02c6219c28c88610a620e5c86b422d80be145c057929722c6219c28c886103470e5c87040a580be145c052820f0a2208b2052c0af1fa212440b18867103600fc0d188451062142405240938126171c02f8517045b14cc122825081270a6c14b809280bf017c107803f034a1414759883080bf00bc116881b00be219c2848d3905f109167e880ae845b02bc7e880af00be1444122846d1a521014172809310ce1f1407a885d01b608b4691885880bf02bc8d8805f10363f44122c861090634e442b85070e56185404984f901ea036a02fc50923622184241805f03d220c20b3c1a5007d0426282890a815f2194047810910ce058c8d888610af202bc2ca4109811e4274057c71b2522215a044c6e5034a412201fc03f015e201c044881308162022057c0e7101a20142858089102602bc08c880f09aa43a440a8a7d001e4aba057c81301ce20341228804811300fc202880508da203c4048f7701ce0224406403f8212163c18d880501ce203440480af102a00fc2d8881102ce201c687807d1b021af4405861708ae1dec628800e82cf20240738355101902be40480e7101a2014285874b0e9216a405787e304f6118c457816f02ce145c36b922b1f1a1ff400784c6815f20242bf85a906360334073880d100a142c3a5874908c60c4c35a92b7028e45542e285c70a2602bc0a887fd001e44e218dc31b10120cb41978813050e15ec047811722da164a197c32d01ce2034402832f102a0d567bb80f304ea0bd440785250b4e0f44714432f81ce2034402850b0bf60eb40bd8274865b039c40688050a162024196858f007e16942fd80f3075a09d2196c0e7101a2014285916f10250c6e073880d100a142c403869f19b50c56203920281cf202418d8815062a118c1968585101e039c408432d862a00047db431b862a20240008f76862b3014084c813021a1c6c0848804821b023c2cc4109a5222042076cc7f06c9039e28880011eee3edc40a855b22a6129439e874305ca1ae432180e724a209d4402840f22ed039e40380e5876e434a044c8110a16205401bc51904f500067e8803700021444044880112f23a544b040898efe02244db881513ba26a428391f081131dfc07683b702ea201440887ff1efe141c12a880f0bd2160434740018a223f4407380371fa2000440a802182ea261a000c037085a0224288810d0912072c1f185610e1612841f383dd060e0b9463085870fda1f1413a8f271fa215bc8d988bb252e00840728001074e201440888970212202a072c26b18c500062b0881f074e24c444b8607027e0c5422f881d11d205d400080e4862b05d44be410d87ba0c1c2c3842d0a221fb43e282751e4e15bc16783150b6248a4086431593b248a418b83490ad9022613a85111e4e41bc2428f7f05ca0c1c4d489dd011204244e540378a2215bc231803720de470c2c2848500920cb49098f2707ba09d43e283151a020c6a196c03720de0b942318511080a455435c86cb1f52) (ReplayFast.packedGroup 6 0xdbc2f786411ed22232038c0a7019e0364066887500e243ba067c883019e49a444640d9823a3112067c88317f2033c06b80d9021a227443a88a7023e03d4415411f803616bc28385e90d7616dc3288eb31106095421d8757253632ac0ce829f023e2234082862f1f520b9c2f0410d892201b2039c1a1102501c628388a680df20ac28588f70c8e1dea036c875113a229c037806d110501be44e88a70a0a16ac2db864d111a04740ac8c45019a0c6a036c1450e6100ee1788874803700ec00d808f00da166438d864f06b500ee01d801b011e0434621406d845a006a01dc01b007601cc037807100da1f7c10f871b0c9e30c43cc40738036023c039810d8dfa1c741964073803601b408687970b5601cc3ec87b3043e141c8504073a386006c047807300e240340ea8f0e821b01cc03884831bfe0b1c27f406d80de01cc03883550e36193c37d806d0f2e043414e835b090613fc2838292821b01b43cb83550e361bec327835b088201cc038836480db0d5438d864f23620de201dc03b0036023c0c3813b021a084c10f806d0fbd061e14b803a80db17d40c3403b803604ec10f808f0076043403687d8852f06940d3801b0276087c086877305821d8a01dc13b00360c8414b803b0276006c10f801b00de1f445ec87c6864300ec00d806f0eda2f643b54187a2221e5a036c5f5045a38443cb403b821a006c01d808f00da1dbc190803880db006c04788a30ece1d8c50f80650ed100ee086801b022e023c19081b1049e006c0478071245600ec036818711861622036c07300da0e84715432180e601b42b88511044e406c0ea8e2a852f46c460387968277043438d829706fe195c0368071064201941af8783142604ec104435f8df6195c036807118860d7a190c64f06f20c843278683070230943c6438180e601b461f437f8e361b2c37d837f00de01c43e487d30f663de42a4815c86ff1bec3278c4306b50de6612879486bf1b343c24321984a1e3a14bc5710e361b2c31a806f00e601b4190851106f20a5c160879d182e1e4c113928f06bd0de600d80390eea195c036807103320824287878c86cb120c280432186421c6a1afc35f0f1d0a4e149878c86bf2fd43ad435b984a1e621aac01b065f023c196c22d0b31084e82f8c591885043600d82130e36043420887a2821b043400d42138f3e4a443d3413b83421dba00dc01b0276084c0ba8746842705bc09dc01b02761d740b587528283101c8aa401b803604ec3d581750eb104fe2aa8b1a803704ec109813f003601bc038832d028230c4150864f0d120adc197824102ea1d32197c1750e950506037807102821e22196c175003d084e00d87770f1601bc03882128643193c61242139c5a06843b24141a4721dca09fd1b3003601bc0398071027e07dc742413f8036084c2d8856f027e050422285ca842701cc036807103ee385200dc3210426006c3da807300da01c44a58e1480370c848d983a10562006c109886900da01c460183210ade322c2c382de8037252c00d91310642084c037806d1bf637f46f985d5065a117c3e8401b8642084c1cf8f970ade01cc0368c130f6a04bc6458449003615b4036807300e238541d383a308561e5c50481cb1c1d0cb63d187c705421e42109c32d09a6084c22b8c5084270cbc19684d300de01cc038835506b6235410991b31d090d6e037807106be0d6c3d88c910f250d6e03780730b5a0d6c5ea435f80de01c43d78c910f1d0d6e36986510c8230948c1878c86ab0cb4269806f00e60d543ca87c9184a111433f88d50c822f543de4355865e0cb4204806f00e601c48d981fb1d090cbe14d851324d60cb4269860700de01cc197879d0fa21f0c5ea86d30ca23092197c29b0a2649ac86d832f06aa1ec439585070f990d560378073182e1b4c3288355184a1e2a1aac06f00e6305c369865100e230c40ba8750865f01bc038906d065e1e943e88c310f250cbe83686c900de01cc0388c17088e30243ce432d828231442698fe503f601cc0388cc121b20e7c662413b9fa21d6409d8fd10f9e01bc0398445065a1f040b5875f092e1f8460b86d30ca230943cd432d81aa107c607413b9fa204ea163c5070f7504ee2d9813b0ebe115c3ee879b184a19f43138c430cea1f5a09dc32d0fc216a4037806d065e1e1c1aa85b70bde294c31c86370f8204ec16388fa86ab1e1c28787b8865f0cb43f085a9065e01943e0432f80de01b452987b90a0e1f72196c06f00da3f443cd8c250cfa19fc30d862b065a1d7c5fa813b088a1f040668c33058e15cc22a8fa30f0d0b1e1728073058e1ee2196c79b184a19f4313832d0fae310c3ee432d853215c42228c148643115c2d98c508637425400f4313922e05bc5644311913605ac49c42f98242066a0dad16503690026004898485c7313c5d042e1890a132216dc5b71f36193412a826512e606844f742cb88fe136428f42c3a13e0b0a0c3c18719290afe207841300bd0a2626c84c084c7069428582f104c5095e024871280773fec01d85f2845b13c42d5822d0622023c8938039033213748d68301080a00e42c7850919ce06b40318364845b13c40478cbb04aa1d140d28ca882a3116436b840502a2332c03a8b3c835311fc62041a385e2153a0c8c5b70dea04ce32692aa81e7035466d40ed82664982052c40f0bf5007e00f8833003a)) (q (ReplayFast.packedGroup 6 0x81456b808f1216431428281990425087e2838abc840b2b642368405148a087c4f8851304b6081481e425b8332470c5f44245834a25e210fc5091d6606640d38213a3862b42102cfd722aa2b32101c08f09be0a52046c2ff011907ee01c822d06cd078e2948fd50f95075663c88bd068e0cd40718d488357139c0cec48f00bd065e294859c817f40f47ec832e81330cbc38d8fd70072066412f80bf014e02642c6858f04a612142b8851120de053c05885b11195056e53388d111ad02fe5b281af238606ac242815b014e0264197871b1fae40f491b85710b1a1ae4047858f04be09942a68253192e46c483788e5085e11c41728f6507aa02fa053c1af065e1c6c7eb8485007206642b8858d035622dc05385bb233615b2053c0390356066404c832f0e363f5c04788b705f212142b8858d037e15b42b582531a3a0fba04cd213013200e4197871b1fae066481e8425065e1c6c7eb8199207a163c12f80a70a82455c0cc825f0a8e40f44f38a7714ce143c3d64099845a023c28a82f70336121404c80390356056c932832f0e363f5c0cc903d000e15c491f82d307963e44138808f0b1e029c219891282c30cbc38d808f0bda43a454b415b835a00e208dc1b104f9013626e853b0a8e41aa00dc01b0099044e00d816081ff006c67840fd8036177a078c01b2179031600d86688153006c7f040a196de28640f48a72800f1214003904280173bd401d40078b1a13dc17e8007060a48a42c68571090a0c94162808f238631fc0d98c770946044c06283010865001e24282cf01e20e6c0038c7f1e420b1407880a906c5001e2428007069e410a003c0f119de16342428571098a1f94169906f095a0d446cc832b01e2131400380fd1e5602840058eb906023cbc2d1811b190e2f846bb8f070e4e194c71390150bfa22fa07ec48501fd03c607884850b1a429c4ea80fd01ff0d3482140fd9e560c8c24284cb073a03fc1a7835101f903fe794848524ea3c74466837d216234245b740fd890a33bc2b885a306d20c1491f8d21018b031405e80ff007503c63248325090a00e41628f21208602a663f8d99094602a41d08f2881530cac25692770d323e7c12d8cef090a15c42c68c771a4233bc05480c5019202f473e8e871cb2056c07e80f0830f0bc40d2850b04c6152c2a6849f032e0d5a0acc1a124b101f657b865915b10076248801d0362126c8b98159138a00740ac89570a1a173402d807d18de1bb4326903d12d505660ac85cd003a016c03e8bb911d20cac0ce824482b3173402d81d509ae071c0ac801d22e6061c376864d207a292400e91730b9a016c0ea84d7092206c475b8bb91d7e0c5c4dc8241144507560e381d502b200742488ae91456069c0d889c504823ada0eac5cd00b601f40e3ce290a4a48820cecec500d60cdc6ba4187a0be2eb451690c7138d05661428d0c816705ac0b7884c80fb139426b89c4803b02cc6318d0d04d20074714852523ed00762e6805b02b2069403e86ed0c9a40f400e8175149105664dc899f05ea27120aad20b079a07ea09dc39920e502ce142903a80fb071c8f2807d05da2d6a03ec65d23ca2eb202dc0d9016604ec0b181550a06144c02d85831f6e3f7c20281590b56061c03e8fd115cd061e2c18fdf02b245cc2c18fdf1f6e10147e885ab00fa2b6c56781891581016e5d58513145e069c5af8bb3030e2ecc2898a2f0a06016c2c581a7090246a429483b30aa60e8c391836083132f9c1fa41878e622e0a0aac0d9016604ec0b1815517563dfc14a8bb30a0a27240d286f10dda193481e8a9482ab3f440aa4159972a2e044498e95152505560ac81550a0a2b9c0b2c175112105562c18fdf02b216ac7db840500fa160c7ef8adb109a0554567407d8bd205d435d8887112221b403e887a827704ec07b8ab102ea21720accaeb02ea224a0aace951491054e2888188827703dc09d414582d600ea09dcfd11665047e08b82c1036102ce059816314b62c2401c81991d66141c59840b3823e02cc5478a6b05c22a442bc808f061e344c54940b3823e16bc0598199007209f45ac808f1752141c85187bf0af2101420e8ba716fe191426440b3a07a193439281650165047e047811f14d64a4c95789eb03321b8c13e8a9114fa1e041788a78823f023c2d781c702ca428a08ec08f0b2a1c6c7eb903d021b2a4c9488a6a82073acc54a40d9820603645db4103972e0fdc38d8b6125222ed206ccfd108d5030606a83e080e708041028e9e80e3344418f82031d5501be6c18db509723712036c1a51779019648b8b55169e124c539403b80da21d44538507007601c4429807300de01940ac888c80e7144424b813680df1fe4453882b11ee21d445385ab00e6040a01dc03b17f2220c45385ab10ea141c2f486bb01b100ee01d8883114e01c44298299021a20ac00f825510ea03042d984570cea227446c82f1057601bc319810f19ed043601d810d01ea0302086c89d02aa21d444188a70b5617a435d83f5111900ee08e81e3021a220c453803f023e04ec44e8bd7034a1bf4342803b0cb904ee45380f5112a21d48e0886520822fea08fc11d03c6220c45387f902a6326208ec07110a604342ba88a710ea141c75980a6821b20ac039801f114e20ac2848eb2806b006c01a40d998da2232067d03d1f2a3352038c87500e2225445385ad0a0e) (ReplayFast.packedGroup 6 0x3e48668caf002a42fc45a823500c6324c5f9809d0ded03ee11d85510aae316c141805f061606ec0f0803e81cf023c67640798ade15c403c80310d4d01e6018856f0ae215cc0d881050866323a02fc5c10b8616fc08080fb17e640dc45a402f82a601e40cb802f156a0a1402f85b10b66042c5c4405f82a600bc0cb8ab502b6017c073829102d6240a017c19702c601e47e88abb0276083c0ab802e82c7056c07380790ade16c40b1905b090a34a40248f27232e48fa0cbc17500bd056e0ad85e500f1056e03c815b00be0a140a981751569056e630807882af039c03c846d080a2adc282817882a701e4000820f04ea136469c8b1d08cd04ee000807881cf171c2e285b900f2039c0a9849102c6055c506813b0d862d1c13a856314c9055e09d81571556055c0a989ff034e2c3490a8a5482af09d40a98911092206c409d85031a7217ac2f4846720d23acc0a38fb5019a097c2a586f502b609440ab415b85e20b940a98911027609d47da825f04a612440d881630b8a16e428180790ade077c0cb91ef1866056c2ae84710d020df416f8ec0832f2804120803482b7054c48884910362058c2e283f1186611c43408ec311de35ca0abc50302ae3ac41ca8eaf070a082c4f1415787560df429b83a11d5d054e2e380790b72171495a413b9fa201e2073d199041d01e6073813b041e34e4197871b1fae17b403c850700723a8452a407980f2298209dc0e7065e1c6c2488d3905d503d6150852281cf03d45058b3f1572087c07380f514162cfc289829b029e0a4c275821281cf083c0738b0e823f0a7414740f584ea06845318eb30a1e2c3a073c50b14c63acc0d28232819705bc01a40c991ba063c81e40b181620a7c05740bd8d9e17b2058c0af0106144c2c5846f032e1f2c21f829d08ba08ec197871b0e4a196c18780bd045a023c058907f034a259a05ec5ed056e2c8457940b1865e1c6c7eb903d061e0cbc38d86cb0d8e0cbc392865b0e364adc15b8a42815f0cbc38d831d014f290404ac49911461b3a042c47f09062ef2038cd1100e232cc70d4083863a047a037c29904ee49ea000cfd1000101965f5806e809b00fc0ea82748003489c12880010106156c7db843107660132000c001010a020c2b485710ab6158416f8d170a2a489410a819d18a5000600080830ac2345c042804d02562cfc2ad8fb711de054c2048515090a072c2558bcd07ce086c296813b039e07143fd824b11e5000604185611a2e156c0008fb6809b020c2b08065012a013428a84ab08120a6c68b8156809b020c2ad8095052614543e28065081212140e58fb703820006000804c812b020c2ad8fb70a2a0194255835d081212140e58b3f05260704103817501cd0196041855b1f6e06b4250809500ca3eea04ac0830ac2025468b913a812b020c2508561010a315410a8c53090a2cfc0eb82dd00d606aa042c0830ab6158428a84850ace2cfc2b880f50526114c4a981e3056209fa041c0850a2a020c93a85bd012a02c42b88587227615b47939228812b157405740858a2a129c04182150a72105c93a40838a2a02c420480950106161c7db84310ae20d0464b4083812a021428a80b124ea129c2c38fb718fe44ec1ac81d722c61c2c1d08083011502560428515094e49d47939197251e02542ac870b1f6e13dc2b2900706f60f9c1c18cfd0195025693a83e3204d021628a926b094e02c493a840918fe02147938429063a2d2468b8459223211c41fe81f3123647b407d82a4810b14549358515094e49d463f85710b0e44ec7db82fd17f60d041ac8c5506f6085c045856d017a03240694065874a0d4c8b1404d967e1fba00cc039033201342c7829302b6001c59f803903320cbc38c8f73011e0254053822d0d5a32140328019010a05bc5264065a43e29d200cc019149e05bc47040198a0e49cc2318a68800f2cfc14f8019040a098c15d825b058e001c14a80650332239c1118203048a141c83c4065841a41e200cc515000e01941698eb3033212ac473843700310b4e5548a8b185a09ea163c29f00c90aee552850714e5019659f8515000e019214fc29302b7162c3e54095954e0cbc01c871b03323f5c2f6808f207a099457784390a0e10740ad4065954e0a5404a8065053e0aec5528c2d2476141c36f42bb8576098c28382a1174625148528b8a857716dc877864d0ca20dd45a082a1181a024a14fcaa71552096c4a48bdd171d00663368007167e109c1438bc1050e0062003c293167e0a1c04c8e29000e053c171429787322c5a149c515167e0e6458b8534840f00044bd419d8ab614547db81d722760f8c7d781ad040e06720ebc42908b50676031855b1f6e15c4242856703022cfc28a913b0cee0f8c0ce88af09ce0e6c3fb84f50ef20ccc0eb833b1dd109c62d5850721d5098e564850715fd096e5b98507179109165b78b55161e1d045b9420d8afa083210fc16f120d084e6388b0f15722d145318507012508164d3850713b504fe22b829b027d0136047804c806b25e41028ad1063a00d2102c1a5040900d656c8213006a2b4c56a8ad9166a15f410f86de8427118c5664205806a2b4c10284d912f108168828ad483db1c6c1974035840a46c45688a45006a2b5c197871b1fae091481e4035948a46c456887a11efe12fc56a851308fa27c401a81ec840b2b5456c85a9148a)))) (q (q (q (ReplayFast.packedGroup 6 0x417c0cc827d013e32fc534902d07b502265a9838d14e101be04792ae80bf0254051832f0e361ae4058805f005e02a400e8421006a10540378b510e72299a037c32f0c261c6a02fc0a901620cac197871b1fae1c7400e806f1a16141402f89a9208e29d202fc32f0e3a028c685871b011e02d4533896514862f44786808902ee017a05ac0a3065e1c6c7eb808f092240f43828255016a259a054c02304fa0a6c0ab40a3822e0256197871b0332023c372905f012a2d340c192b6812b0664047832f0e364ac417886e520be415c06a8872804714fc01140918896007203bd0910039008e03b81ed1fae0cbc01188a3012202542828a3d13da095481e9047016902560f68023154e17b2048caa709d217b2011c1ed012216bc95b80910922284c0588119011e130c011409183da12444518095256e279203bc4910235017e02f8a2480df02c40b0404f80de16e414c824f044a3fec03785b90532093c10e8fe303fa0acc1a282cd009e08a483a81b9014602a2037c0770b7616cc7fd806e80ef06cc159807703d6003404885bb0532085c84b814c81230dac277805103fa0d141159001073e13cc06240778b7616cc0fe82b300de0ae4134826b037208441a280911846028c0624011828a2ef400e8011173611a40c7401180ee00ec49d801102d22bd203bca9d029600ec12a8185003a333453e8b8480230b0451a8bbd18522e6c54e8c2f04aa004449d89d1232a01dc335829520da047c2d340118582004203bc5810906095451a87d513a218348ca814902b219c4335823d0486044408a81470c4e4934078820909fe0efc1bb807706e5063e1de8f8716cd05160c28145127506160c2813102e506160a58a9c82b73f24017414b985218347594011953a30bc5cd815b0b8a0a640c2810f24f6052c15e80cd0432004414e8192830b1a9c716415b96ce2ef40ad858b003a27a422f917d03b21b4c28b86510f6e16720c0c3b905a105ce60681578a26055a0aacd5d087a369207ec4e7005d03ee07e869481732b8407d8add157e16ac0aa897b017230020aac4810b56142c04c858502e6055437a417385e20bb401a8fdf005d03ee000809995c6212c04c817315b9026604c80fb0b1e04de18e8136813302645a1858f006a103406a85f721f905ce0478ae1065e1c6c372905f02ab06944bd40fb91da09f40cc80fa806300c40aa4165806223d2061c0310185058e018818082bf00c43aa415b8062089a0abc0311829054e01886fe818f00c4063413d806208c209dc031045d04760188194822700c439b4109806214ba082c03105b103be0188f98817f00c42b640b784aa2aa2059c2672031016e86680f9078e0fba029c5db03fe4752011d293142900760118fd1003a008c05f8053003a00bc4be8aeb09ca2f8c5244053803a008c0298fd11099014e195805b00a6118c00e80b30045014e00e802300a602ce7e88ada80a70cac02d801d004602cc029817b0069014e209857f120a014c06a8e9501de319c11c82a902e602dc08940b39fa2008a03cc31507e900760ba8023003a01e40598823034e00fc12080d98d16007a059c1fd10da208c06c80b31126141c00f810385421cd206cc023003b036400e810481cf0a84049407982ca0004011c0b30206039c06c80b1063a29f4011832f0e3a01e47df85e88047008c073805b020615e426d85950e361b9460c80b301b202c453e92931421008e05980e701b2040c0588a7d00b6008c2708119252628aa011c0b301ce036408180b114fa0c740118ae714522e9c19785a70e361c9414e8fd70c9e196c15b8e9d151d039e09d810301ce0424081832f0e363f5c81e819900720472084c13b020616a4084413b827a2ea4081832f0e3616a409d413d82060cbc38d803903323f5c81e8a928047040c011832f0e361b94047808301b216a408b819920be04ee95b8b5c8047040c04180d9011e008c081808301b2023c09d8b3f0aee16a40598a9313d604dc284823714f104ee09d8103010603640738ba88277040c04180d9023b040c0478ba9213a1c6c5ac8507197d040e08e8bab027a040a099c50b0b521bd40998c5682072d7c08e8bab0a16040a08ecb5f023a141c5d9411d952a04740598b3f05262bb439a829d0542148406c411d849a2a5408e829511fa470a08eca2f152a093418e80d905022eca086c50d23cd042e177802e816b1c9432d871b0c9e176c05a91d481f7451419740bf80022b9a059c0bf000202cc49788b9034a043406c85a901f641a4282893281f702cc3f880bf11720004497810d01b216a40af817b01f600ba059c10b0165043605f8001003a24bc0b58890817f042c05f8aed02162bac197871b25222b0205fc11d017e0cbc086871a817f04ec0cc80bf1d662ecc2838b5e827709f408ec16f1269042e7e8810b010603642bb818f0239042e59f8a95145e27240d0824d1d650416000889081f7243c2728c0081cf023c874850714d502761458b6920be2dc203ccbfd04de1434508405f86fa0b240c2403180be00c42df922280bf1874018c07900be15c42b7806b17e6023c01881b10d4e2f4a03cc57300be15c4184805f005e15bc2b98c5d086a341c1a18d2c80bf01e407380790ade0cac14382b9011e0cbc38d87211fae192c04e8c5b01f6017c18d409d8ade0a1c15c8cfb0b8215c42e185bf04da) (ReplayFast.packedGroup 6 0x5d44bf406f82ae02ec2c5810d09ee3edc7e8800100de054408185b11aca058c65a826904da04541fc815f02f60f741ef802f131e056445e8d4502b6137c15a8e9882b7015c0e48d6682af04347e88001132502ee2c5810d1f6e3f44000806f11de14e438485c513263fec3f48fdf01750456086858b00de144c00081510b620a6c53e873b02ca0882041c0830a0a162c0868fd102a200740818157022a16b42f4868502b605d44a686f113ed056e01f86f1104d055e086800103623f4400f815702ea27820abc10302a200742d6815712ca0b2c537415782a200742d685050e5618542f78637090201bc2c5836f02ba2fbc88089a30a2e0e3a086c151003a16b42c5810303aa006418e80110a0a020c0ad80f7021a1cac2a6861502ae07c48e68f8682b7162c00c831d0022020c08a85050206075461380ae80df0c740374159803e00fc4128563109d055e0c281150221020e2c5808280df162c03780838a26078a037c15700de004408181d502a200742d6808282af3f4412841518b1611ba0a5c1d10de9020e0e88082800f0004003413f81de06d208ac1a7207a19c4335862720da09540e9410f9d3e380c1008eac8207071c2d382af165903fe1b784b5003902a61d6802e814b00d404cc16f013902562938530810b05ac0bb408388ca3acc26c80c880bf144c467404f814a00ba019c16f014500b600c80270022013c14d85130a0a00b4019805d82ea00ea019c4810a0a16ac0cb812502f2064c2bf846304f643bc12a8eb30d6a147406680331f06067c153815107820efc1d780fe805b0a6c00c85ab023202640738194804f04dc0034019812a056400c802d026e009a016c1810022023c02f809502b202a4285802d02b6040c08a402d812a05bc0ac4027805a0674042802d004e007409f807a805b055c02f80a9034647c400d814a804f055c013809502b2006402f80a9087606ac04a815900ba043c01682a1022900b602f80a90356068c63d8181019a020c069847907a646e2013c05f015210ec0d58157012a056408a82a10302052c013802c803305bc0ad40118032004205bc019016d001e00c80068143006405041eb803248ea005c019001500ee00c803a8013006400441e180320c4a0ecc01905b5075e00c88b280c3006403041d580320a520e8c0190d4d073e00c81ee839700641b841c5803249020ddc0190e0506e600c8c2c8367006461441ad803230320d5c0191f1d068e00c91ce833b00648cf419780321ea20cac0191515064e00c8a50831f00645a74185803228620c1c01916a9060600c8b6e82f300645644177803223020b9c019122d058600c88d282b700644a2415980322bfa0abc0191715052e00c8ba2829300644ef4147803228820a2c01913f504d600c8a3e824b0064581411f80322dca08dc0191551046600c8ba4822f00645c7411580322a92088c01914e503de00c89ee81eb006454040f18032238a064c01912e5031600c8948817b00644d340b58032289a058c019138102be00c895c815300645e440a780322612051c0191255027e00c89b4813b00644914095967e023e00c8a3b011e00440d38c291d662a92047c0191746021402f8bc9026e1444013919f02f1021600c86630075020e00c805f1792473c00e8f8f0301017e18e805e80db135c017405f8032276c036801100be2bfc03d8aa5207a19c430b86f10bea0a5203dc0191991017e00c9079003231c4552825500f62bfc18e805f00220a7408685a714760a5453e808516de2e2c5d18027034501ee00c807b0106013c5c5407b803201ec5c5808380322a9412a803b226a2e8a03dc019233e28ec5528137026a004202fc0190262017c037817314fa2e8c6648b6f003a2e2c22f80f702b501be00c831d1851017e00c87351d6628ec18e81a7002100e6092801c80470f0c00e4019804600640378b3f065e1c6c7eb8039033240f45538a5f0bd90066011805f00f60cbc38d8fd70032020a03dc0230b1e017c197871b1fae01ec09b80391d4210e2041c0391d42297a03dc3cf0b1e023c42d405f83f6008e037808300be008c188809502d601ea04ac05f223a0d2a041c023065e1c6c3688bbf1b4e2da202fc32f0e3601bc02f81990dca008c04180bc80bf017c0378023022e0cbc38d8095153602745364095865e1c6c0118095151a2bca04ec50701790256197871b00461b442f68b0b065e1c6c3278fd70536023c150836d003a115c07a4083811e008c04e90c516322a6a037c31d016202bc197871b0106008c53e806f151a008c197871b1fae05bc064406f8046020c624405f865e029c38d402380460cbc38e805f00de0f0c685801c80df0254066806f065e1c6c7eb80230a16069484a877f0f5a25a204ac05f045a025413e832f0e361b9404780230a164a1417290870a7a150c5ed406f80de008a04ac0230a16023c197871b0dca066465b408998660072011c0950112017c011809f0232013c0478acb157e2b1484e87191ee6118c9398ac6809f013c303409f811e09f40cc832f0e361b9482f809f14e10256044805f0046020c53e809f148502260448095011e017c0118a6914fa15ec13e822d0332338c5384089812a022453a40958112027c04a8b570af607444d4409f84fa122c1974095804629f402f4089811e427438c8f730e361b9402f80890a0a)) (q (ReplayFast.packedGroup 6 0xdc003800b003a2f3c022811501c1007601b800711ce144404683290016033401881a303aa007403a80b500ce060a03ac15d084e01d40e584371d7901d603a813500f602a423d86db0dba3f5c343905104c101d600e80678a1e23fa00ec0af029202c405e81c50a1e013a005c01d006e00c400381a300ea024c1808307059e12240fa80670015007601b80070062068c03a809306020c1c0c690c10102002e01b8007006214440d1807501260c0408692250336001c2888f270106053c011801d0226254c0054093800e14447938faf01122f84041c01902b6078c3548f6101423c4203ac1d5000e045404980831f5e410c0448199179e159c01583ed049204a40ce8007007601d48344083800e0b9418080828127001c08a872d0d223ebc47382e5010706040a5406d804601b201bc03103462cfc0d9801903aa004404181d509b206ec01b80b08123053c01180ea80f7118c05a4007800e01ec59f8093012203d2049c09301aa00ea049c0310346001c59f807b03b1014e1618d64800f024c04e8099000e01ec2d7872b20da32fc344825500623acc04f811700a6051a04fc07b1d6616bc2f7863b0e5641b465f868904aa00c4072811900a602d204ec007006201ec07a811b01e6027204cc07b000e0264079803a8133024c07a80b30149024e01881250b5200d4003807b01720edc2c840078062024c04c8145024a16a401a807b02f21cac30a8006813300c404981250b5201ec0c9866f246a029a049c0310126026407a811704aa0a84059809f028d02ce0188117054201ec39a409f8dce027a04cc0310126068c03d80990a260a6c39586150166001e28982e500620bc4008906f0956075447e8019037207c400340b38346047c0738110813301ec01881a323e20b9404c8d1b1d6602dc04ec01b032902660cc8faf03a1024e018807b0126026408180b3013a41a40b781a102ed02762d48547013a05240628407095d02ce018807b016616a48f8816f0146006c062409d8b520462049c03100f6068c049811701ea03a404e40938062068c03d85e90d76024c0998c6d0329024e03d90ef0062068c289807b0166035c15081ad012501ee0ce810900f6001e149800700722fec086410982e20424088417182e204240c7417184aa333401d409181223aca0abd235034205c2075c0eb003b055c1cf801c816702cc08b41ef9d1e3d8c21e8f5e82e7352c733819f1cb9052e0e281fa81ff36e421e8dbc80eb006403a80ff22c104e690080ae826703c406b80f48213141c00c408b817a04440458eb281430dbc05041019ada040473940e3857e46d2068c3b51f4a008a059c0d7018902460a381a1013d00f601e88bc80eb03440b940439b8630446b1403d835600bc071402d869200bc1d4400980120004004802d0b0a00f402184591a123f7c1cb80b300ea415418686f9020901d633c8c5080e734f40cf8072808f20b412388208087002401685851fbe00248cb839500860e640364043808635440944043801200b42c280310d523f9c1ca8059072e342401e830d0166041201ec009005a161417280150606012401e8047008600c468483970732465c1ca806d1fa202cc047812900b201d405f847d0856024410d823b021205944574109924a237449e82ad11e102462d68a13115a1bd44c9408f802a04bc80e40759a76067c69f406d829e0242004c2e5005a01b403a835906060d340048031011600440d1801900f604e2045c1a50021002601883ab029202f42d48009167e02bc692808b02ed0026053800901170b1417d407580da00440b2808b002202f4285870d0062029c0a485a907560b940048133072604c422c819903a201d40d6859f0a260424112408b80da2cfc0e8801102ca0b9459f80af0a1a00c40a485a90dea1204047406d805a484c0868bcd0a223f9c1ca808b04e500b603681d5005a00c40a481bb03020c04008402d80da0754016814b030207bc151810d03aa06042d483ab05ca07ee05e80af1a4a05da0a5c5a900da07541728301002211fc0fd81b3029507ee180802d00da075400884d903df2cfc05340bb857e091a016c06d03aa16a41d582e5005a0a8c0c080bd021a05dc6928027015d00b603685cd03aa0b94180801109b202f40998009005a0742004c2b3001101b60f780011fa205ec0368181017507be7e881ef130207ce0ba803e83df409c2168fd102ca000444c817515e107b6011814f07d5078e230845f0231075e1958318805f0cd401741d3866e00ba0e3c33f005d015602a802e83570d1c017419f867600ba0cbc339005d015e02b802e8303137c017416589ca00ba0b1c33d005d0586198802e82bf0d0c017415d862e00ba0adc43b06f504ae21d812a825f10ec097401d889a00720acc44f0039055e228801c82a3115c00e414f88aa007209bc5b3003902561d98094822b000409b410f8062046c0d781eb037222940eb410d8062053a039c10f00e6384c0ff8e1c80e701cc3fa410382c205bc0a24083802211fc0e8910280df0bb401740318206054400e810d00023f44037808300621fda041c5ad010604540ba803f10520b2c45041158cca260c4fc8af9149e1bc467c92348107226c0ba8af2806305442c585b1022a29f4018406f821a3f44000808300de40340d88115132501be041810d1fa2000403780bb901a) (ReplayFast.packedGroup 6 0x4a142b384a50362003c01980191d9235cc0af8eba800b1164011801700d61aa402c804107ce0f7c06f90cd0286005c035802b00461aa402c80010756116420280a7029a0a6c00581530152047400789cd000a00cc28b804680570e5c000c01700d6116401186a9005e00041f380dd025e00aa000c001005e1164011869b065202f4006802d02fa0312016c52b025e031c12e929c8003002c00b806b01960f741f3802d005e116401186a9014e04fc00080390a5601340e080cd020a00da01cc6a900e6010c0838018806f032c047830c805f01ac011839d01960b540ad4023802e029c09b802300c600dc01e807700da14ac1ce80cb07ce00bc026801f0b5e00ec032803900de01140e080cd019e02fc02b876105420244038809280cb00f4036807700c600dc1ce80cb024e002c6a8403d806e02e41d38536805f00f40178c7880af015c23b8f4101863cea02bcf391e7e067c6cf403d807a31e200ec06903e6029c03f8405001601a428c85a90112060403280571136007443940658a2e146403480a700fe1014044806b030203446da806502ba033c6d082a1151102260058061011213640ba889a811305d444d888110e606a4445406980d2146404440698a320234034807502ba060428b805701a201ac6da40d1872e19dc29b8513015101a628c80a70016018403f803500ea101403490090d7a1ae430b91550a061bc40504069801616a4048809309b23002013c02700d1033e1348068819b099c03440cb86c603f2064c5a921d6035400d886a818b02a42fc4001800200be062802f03563522062cd4f03a6397a061c02f033e36f2039c04301863d8c0cf8f54800b01cc00240c38086074c0d58f531eb210f4746402b80560562003c151000d009e133813c801f003c01381c880fb009c03e40bd804e0ac205cc027052d02de01384e8816b009c19340b3804e1fda058c0271325001e6288006815f009c45740ad804e1fba054c02704a1029e2c38006814b161400340a3804e2b2a050c02715e5027e01388f8806b009c01a409d804e25da04cc027158902560138ac28127009c4234091804e213a046c02710a1022e01388548113009c4c14087804e2bc2042c02713e90206013881880bf009c57b4049804e2c0200ac02715f9000e0138a4a8003009c0008e67009200c4010808504a2394a000c027000e021c00a8c3700d2000428985390a6202540018297074a399472e83f31cc6166c0614049804e001c043804900d202041db82d71f6e10141eb86b90db6462a001c027010e005402f8513052e14c41d28002810f021c01381f30171021e7338085000e00040188027017205d4444888f034a0362042c1df03b6352c63f8e488093001c0bd80159cce0214043800b0cda352c3748015009239240ee80f918f200fa043ce5d02e6065c0b08e631fde396a042ce5b02be01ac6a54083880a01fa040c027006a01ec040808304f221e2041c2a1003d02060138175006901fe7db800680f744340034075804e02e2034cc61000d00ee01d8066806f0e6401b4067804e1fea01dc007007601a40f6842d001602247f7802100ea015c0ba806680eb227c43b807182ca3002037c007026e23540a7844303da02247f7842d09ee095c20d807f04320c346b28267020901a6003814f026e314406f80cd00d20c6c4168fb50ba221da034c061000e0084034805702ea0004033c027004227f40d081b115ee05946ba4021807e009c01040638cda34dc044406182f6001a02ec0270195014e08580da8087010c02e802f00a501766d98daf087a357a020c041000d01165e780ef036d00de1ca806c80673294080815f02c235ba016c02d033500ae0158033006e01140af805381fe3582022cf47087a3a2201bc1ab02c60552019c0330356058c6d440339b7a057c7a5402b808635a40e381ee804f3f44003401988c2486200bd027000d0046236800680170004003c00b0022009c003400b8016005c0bc800b002e051400380b90022143c0188125022a00640158036802f0114018800b00c2005c022802b00a60674027803280a7002c0228017005602a40f0402b800e053c008925111ce02440154045800e04540084017833a005a00cc00b03c2011401881e303aa28cc00c4045835e004200bc0170022001c02280310232078c08a83bd09c60312022c0310235005e008810f0b5a004400382a10d46005c08a80a280230174008401d8a16007201dc1370c0d004600580b900620494231817903260044285857f0b52315c35a864d207a06940e740378152013a00bc5b70ca217a47da80ec801700c40338b3f03a201bc0228037001608ec00c81a30116131c7be81e901e1002e0038b3f0016068c037806703a206c401b808700e200ec00880170556018c0a780230272014c6b289cd04ce04ea031c1e30d523b2475a8d7303be021200bc00703ce018c81b8017011207e40f186a91c123ad41008ea680e307dc043807080df019c022808b000e2cfc03381d10022116400c8131008a00dc159806f0346001c03a8195023607ac2bf827b24021ad483480d10a3a02b203ad23504aa07a4338902902ae189c1c28a5680df068c00381390192033c011406780162cfc0d74045967e067201bcb3f001604d40d78b3f002216a40c28c570c9a074481e80f6803b01bc952400b967e))) (q (q (ReplayFast.packedGroup 5 0x3ea435b86b90d9245547b480a306de0122009c00100ea0024018803505e201f420391550d724024049400d800201d40048031006a02dc00682f100fa101c064400f800200d40018015080e0792006caa7000200d4079800c801302440008003010e028401a80a50106035413880948007000400780350006002400580a70062024402f8513010603040008035028201d2007c175001600c4007800300121fcc44f889b000e108c437400f801e00c4005800902ea227a007c00100ba035c0078fd70d7209842a68020801f00742be873d0bb20a840b4801e8007002400180310016227c0ba805e8007003c00180a7007e020c06a800b051a0012001c00b0006002400780130542007c0ba8002802700742be80970bb2090439e873f104a3f5c34680d504c209942a581db0399000e0058009010a0074001809b0141003e004800f00020024005817e801f000401a801d0afa3f140058a7a80130004004800f0a0a142c5a6400f801e004c26c85a908cd004e0008009001e266c000850b003a09ec4d5400f8012003c0008031136d003e00084d9034a00c40098b508013002401880d5002e21dc00781a509b2004a00bc00901aa003c0d284d90b5232f488288728027142c0094009801e005c01881a5051213640d2905708fe16d4682800904ca0ba4179866b0ce618ec00c8c6d111d008603d83d680331cf4377857d003a175c25d801900420edc635401984b20eec2f14017801e029c0188083002e13640d29057030e11fc00c849d05d20bcc69882650ce618ec80483d707762d5c010c6ef003a12ec25e8051037a03ec0eb40198dd61bb431d864d226d005e26c847f021605b2007c03f014e020c0188021001e0bc42858c4d205d003e01f81750139001e09b8006801b02040d38190801305940294005a1d615142a38cce800300c40308017080a008c3548001000a00340578009001602c40b281a51e9e3b240e381211b85003622f8461024601d2004c0ad00ce0ef405d804f183a13b40594005802e008c00080050d5210141f3866d001a0eac5e68009015a019c22f82790176013c7188dc31ec2038c11c8387004a012c357400d802e0f8c33683dd0046000400286a9001e062c05e83a5001a275401381bf036a0704057400f8d5202b422f812b00e50016354840506d600143368395015a019c22f83bd0802307406181d3038500161ce800500d6032a002c36b080a0eac8d080ac800300041ca800100d604c401186a9079e0014295800f0052002445e803f0032370c7408e6b00aa04b40558716801f0374097400588b2008c03586a900b2010414d85c700560014069905500b6) (ReplayFast.packedGroup 2 0x2212002c00110f9000e0008009006200d40018075000e003405b800501320bc40074005800200d40088405016a0012006c00700ea00c42898013001e0044202800100ea00d47d486b922aa027c0b5808a800f000403a8009006200d4001800d0a26001c0098017013201e400a4017800201d401a8011080a)) (q (ReplayFast.packedGroup 1 0x22a40c4887680030004002800b0036140c0a088490d7208fa002c00b1112222c0b3873110d5000600580050002059c759801e800300045c840078002) (ReplayFast.packedGroup 0 0x3d800b000605d400580310002227c447800702ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27696 : (runProg 6 (evenMask 217) (s27696,get4 s27696 0) p27696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h93 h102 h103 h107 h112 h116 h117 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s27696 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4755 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨Z3353,(R Z6949 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4864 u76 76) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1391 91),(R Z5549 u93 93),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2512 57),(R Z6362 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R Z7290 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z551 16),Z4996,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1752,(R Z5649 u117 117),Z1752,Z1752⟩,⟨Z2745,Z6602,Z2745,Z2745⟩,⟨Z3808,(R Z7641 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u1 Z823 1),(R Z5122 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3032 57),Z6815,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4223⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4775 u76 76) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,Z5275,Z1126,Z1126⟩,⟨Z2256,Z6108,Z2256,Z2256⟩,⟨Z3422,Z6988,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4894 u76 76) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1557,(R Z5579 u93 93),Z1557,Z1557⟩,⟨Z2596,(R Z6412 u28 28),Z2596,Z2596⟩,⟨Z3658,Z7506,Z3658,Z3658⟩⟩,⟨⟨Z623,(R Z5017 u117 117),Z623,Z623⟩,⟨(R Z1791 u39 39),(R Z5672 u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2849 u39 39) u56 56),(R Z6668 u116 116),(R (R Z2849 u39 39) u56 56),(R (R Z2849 u39 39) u56 56)⟩,⟨Z3862,(R (R Z7752 u28 28) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5142 u84 84) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5810 u107 107),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z3120 u128 128),(R Z6854 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4429⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4824 u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z5509 u93 93),Z1193,Z1193⟩,⟨(R Z2316 u46 46),Z6172,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3498,Z7061,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R Z4919 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5600 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2655,Z6472,Z2655,Z2655⟩,⟨Z3715,Z7554,Z3715,Z3715⟩⟩,⟨⟨Z687,Z5049,Z687,Z687⟩,⟨Z1832,Z5700,Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3884,(R Z7794 u116 116),Z3884,Z3884⟩⟩,⟨⟨Z940,(R (R Z5163 u84 84) u107 107),Z940,Z940⟩,⟨(R u57 Z2099 57),Z5862,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),(R Z6879 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4583⟩⟩,⟨⟨⟨Z166,(R Z4844 u76 76),Z166,Z166⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5528 u93 93) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2404 48),Z6240,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3545,Z7158,Z3545,Z3545⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z6550 u28 28),Z2680,Z2680⟩,⟨Z3763,(R Z7593 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5102 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1865 u116 116),(R Z5731 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2958 121),Z6774,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4121 u84 84),(R Z7840 u116 116),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨(R Z995 u28 28),(R Z5222 u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨(R Z3260 u128 128),Z6898,(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R Z5254 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,(R Z6064 u28 28),Z2244,Z2244⟩,⟨Z3372,Z6956,Z3372,Z3372⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4870 u76 76) u107 107),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1459,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1459,Z1459⟩,⟨(R u121 Z2542 121),Z6376,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z7372,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z559 16),Z5001,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R Z1759 u102 102),(R Z5655 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2781 62),Z6620,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7665 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5127 u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1936,Z5782,Z1936,Z1936⟩,⟨(R u121 Z3055 121),Z6821,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4251⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4780 u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z5286,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2261 48),(R Z6130 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3430,Z7016,Z3430,Z3430⟩⟩,⟨⟨Z387,(R (R Z4900 u76 76) u117 117),Z387,Z387⟩,⟨(R Z1574 u27 27),(R Z5586 u93 93),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2611,Z6428,Z2611,Z2611⟩,⟨Z3672,(R Z7510 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5025 u107 107) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5678 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u120 (R u103 Z2859 103) 120),(R Z6684 u116 116),(R u120 (R u103 Z2859 103) 120),(R u120 (R u103 Z2859 103) 120)⟩,⟨Z3868,(R (R Z7757 u28 28) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5147 u84 84) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u103 Z2024 103),(R Z5824 u117 117),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6860,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4461⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4828 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u56 56),(R Z5513 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2334,Z6192,Z2334,Z2334⟩,⟨Z3506,Z7090,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z5606 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),Z6492,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z7564 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z700 u80 80),Z5056,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1838,Z5707,Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z3977 u76 76) u84 84),(R Z7806 u116 116),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩,⟨⟨(R u91 Z958 91),(R Z5170 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2126 121),(R Z5871 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6885,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4627⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4849 u76 76) u102 102),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1372 91),(R (R (R Z5533 u93 93) u102 102) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2413,(R Z6254 u28 28),Z2413,Z2413⟩,⟨Z3550,(R Z7168 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z491 u90 90),(R Z4980 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1720,Z5627,Z1720,Z1720⟩,⟨(R Z2689 u56 56),(R Z6556 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3780,Z7605,Z3780,Z3780⟩⟩,⟨⟨(R u16 Z770 16),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R Z1870 u116 116),(R Z5742 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2962 121),Z6795,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4151 u84 84)⟩,⟨⟨Z1032,(R (R Z5226 u93 93) u107 107),Z1032,Z1032⟩,⟨Z2183,Z6010,Z2183,Z2183⟩,⟨Z3319,Z6905,Z3319,Z3319⟩,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z5260 u102 102),Z1108,Z1108⟩,⟨(R u48 Z2248 48),Z6078,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3380,(R Z6972 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z314 7),(R Z4877 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1470 u30 30),(R Z5561 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2560,Z6392,Z2560,Z2560⟩,⟨Z3633,Z7490,Z3633,Z3633⟩⟩,⟨⟨Z602,(R Z5006 u102 102),Z602,Z602⟩,⟨(R Z1763 u102 102),(R Z5662 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6636,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3837,(R Z7685 u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),(R Z5132 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),(R Z5790 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3079,(R Z6829 u28 28),Z3079,Z3079⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4814 u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z5298,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6144,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3446,(R Z7034 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z396 1),(R Z4909 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),Z5590,(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨Z2619,(R Z6444 u116 116),Z2619,Z2619⟩,⟨Z3690,Z7517,Z3690,Z3690⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨Z1821,(R Z5683 u117 117),Z1821,Z1821⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6704 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3876,(R Z7767 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5152 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5831,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6864,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4834 u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5519 u93 93),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2346,Z6208,Z2346,Z2346⟩,⟨Z3522,Z7114,Z3522,Z3522⟩⟩,⟨⟨(R u26 Z452 26),(R Z4933 u117 117),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u1 Z1678 1),Z5611,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2664 u116 116),Z6516,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3739,(R Z7578 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5062 u84 84) u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1848,(R Z5716 u102 102),Z1848,Z1848⟩,⟨(R u121 Z2949 121),Z6753,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7817 u116 116),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨Z3229,Z6890,Z3229,Z3229⟩,Z4647⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4854 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1377 91),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6268,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3568,Z7204,Z3568,Z3568⟩⟩,⟨⟨(R Z514 u27 27),Z4985,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1729,Z5638,Z1729,Z1729⟩,⟨Z2729,(R Z6568 u28 28),Z2729,Z2729⟩,⟨Z3787,(R Z7628 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1888,(R (R Z5749 u102 102) u117 117),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6801,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4171 u84 84)⟩,⟨⟨Z1047,Z5237,Z1047,Z1047⟩,⟨Z2188,Z6020,Z2188,Z2188⟩,⟨Z3324,Z6920,Z3324,Z3324⟩,(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4771 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z5266 u102 102),Z1118,Z1118⟩,⟨Z2252,Z6090,Z2252,Z2252⟩,⟨Z3386,(R Z6980 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),(R Z4889 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1542 126),(R Z5572 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2581 u58 58),Z6404,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3647,(R Z7499 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z615,(R Z5011 u102 102),Z615,Z615⟩,⟨(R Z1787 u39 39),Z5667,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2836,Z6652,Z2836,Z2836⟩,⟨Z3858,(R Z7738 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z864,(R Z5137 u84 84),Z864,Z864⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5802 u107 107),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4818 u76 76) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6155,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z415 65),(R Z4913 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1637,Z5596,Z1637,Z1637⟩,⟨Z2632,(R Z6456 u28 28),Z2632,Z2632⟩,⟨Z3708,(R (R Z7529 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u16 Z663 16),(R Z5043 u117 117),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1826,(R Z5694 u117 117),Z1826,Z1826⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6713,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3880,Z7777,Z3880,Z3880⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5157 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5853 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6869,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨Z162,(R Z4839 u76 76),Z162,Z162⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5523 u93 93) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u126 Z2393 126),Z6224,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,(R (R Z7135 u28 28) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4970 u93 93) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1695 65),Z5616,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2670,(R Z6536 u28 28),Z2670,Z2670⟩,⟨Z3758,(R Z7589 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5067 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1855,(R Z5726 u102 102),Z1855,Z1855⟩,⟨(R u121 Z2954 121),Z6760,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4043 u76 76),(R Z7830 u116 116),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z982,(R Z5186 u84 84),Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),Z5984,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),Z6894,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4691⟩⟩,⟨⟨⟨Z268,(R (R Z4859 u76 76) u107 107),Z268,Z268⟩,⟨(R u91 Z1384 91),(R Z5543 u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z6288 u116 116),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3591,Z7227,Z3591,Z3591⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z4990,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1736,(R Z5643 u117 117),Z1736,Z1736⟩,⟨Z2740,Z6592,Z2740,Z2740⟩,⟨Z3801,(R Z7633 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u16 Z779 16),(R Z5117 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1897 u39 39),(R Z5756 u107 107),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4207⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5243 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨Z3337,Z6928,Z3337,Z3337⟩,(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4756 u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z5249 u107 107),Z1082,Z1082⟩,⟨Z2212,Z6056,Z2212,Z2212⟩,⟨Z3355,Z6952,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4866 u76 76),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1393 91),(R Z5550 u93 93),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2518 57),(R Z6364 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u16 Z553 16),Z4997,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1753,Z5652,Z1753,Z1753⟩,⟨Z2772,Z6604,Z2772,Z2772⟩,⟨Z3818,(R Z7648 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5123 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1930,Z5766,Z1930,Z1930⟩,⟨(R u121 Z3045 121),(R Z6816 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4231⟩⟩,⟨⟨⟨Z35,(R Z4776 u76 76),Z35,Z35⟩,⟨Z1127,(R Z5277 u107 107),Z1127,Z1127⟩,⟨Z2258,Z6116,Z2258,Z2258⟩,⟨Z3424,(R Z6990 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4896 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1563,(R Z5580 u93 93),Z1563,Z1563⟩,⟨Z2605,Z6416,Z2605,Z2605⟩,⟨Z3661,Z7507,Z3661,Z3661⟩⟩,⟨⟨Z625,Z5019,Z625,Z625⟩,⟨Z1794,(R Z5674 u107 107),Z1794,Z1794⟩,⟨(R (R Z2850 u39 39) u56 56),Z6672,(R (R Z2850 u39 39) u56 56),(R (R Z2850 u39 39) u56 56)⟩,⟨Z3863,(R Z7753 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z877,(R (R Z5143 u84 84) u102 102),Z877,Z877⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5812 u107 107) u117 117),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R Z3121 u116 116),Z6856,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4825 u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R (R Z5510 u93 93) u102 102),Z1194,Z1194⟩,⟨(R Z2318 u46 46),Z6180,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3501,Z7064,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4920 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5602 u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2657,Z6476,Z2657,Z2657⟩,⟨Z3716,Z7558,Z3716,Z3716⟩⟩,⟨⟨Z695,Z5050,Z695,Z695⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨(R u57 Z2942 57),Z6732,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3885,Z7798,Z3885,Z3885⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5164 u84 84) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2115 121),(R Z5864 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R Z6881 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4587⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4845 u76 76) u117 117),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5530 u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u48 Z2407 48),Z6244,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3546,Z7163,Z3546,Z3546⟩⟩,⟨⟨(R Z488 u76 76),(R Z4977 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,(R Z5623 u107 107),Z1706,Z1706⟩,⟨Z2681,(R Z6552 u28 28),Z2681,Z2681⟩,⟨Z3775,(R Z7594 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5103 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1867 u116 116),(R Z5738 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2959 121),(R Z6777 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4123 u84 84),(R Z7846 u116 116),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z1023,(R Z5223 u93 93),Z1023,Z1023⟩,⟨Z2173,Z5998,Z2173,Z2173⟩,⟨Z3263,(R Z6899 u116 116),Z3263,Z3263⟩,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4760 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),Z5256,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2245,Z6068,Z2245,Z2245⟩,⟨Z3373,(R Z6957 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1461,(R (R Z5557 u93 93) u107 107),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7375 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z561,(R Z5002 u102 102),Z561,Z561⟩,⟨(R Z1760 u102 102),(R Z5657 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2789 62),(R Z6622 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3825,(R Z7671 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z845 65),(R Z5128 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5784 u117 117),Z1937,Z1937⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6822,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4782 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z5287,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,(R Z6132 u28 28),Z2262,Z2262⟩,⟨Z3441,(R Z7025 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),(R Z4903 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1578 u27 27),(R Z5587 u102 102),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2612 u116 116),Z6432,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3675,(R Z7512 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5027 u107 107),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1818,(R Z5679 u107 107),Z1818,Z1818⟩,⟨(R u120 Z2908 120),Z6688,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3873,(R (R Z7761 u28 28) u116 116),Z3873,Z3873⟩⟩,⟨⟨Z897,(R (R Z5148 u84 84) u107 107),Z897,Z897⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6861 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4463⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4829 u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5515 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2342,(R Z6194 u28 28),Z2342,Z2342⟩,⟨Z3512,Z7091,Z3512,Z3512⟩⟩,⟨⟨Z436,Z4929,Z436,Z436⟩,⟨(R u1 Z1672 1),(R Z5607 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z6500,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,(R Z7566 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5059 u84 84) u93 93),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1839,(R (R Z5708 u102 102) u107 107),Z1839,Z1839⟩,⟨(R u57 Z2946 57),Z6743,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7809,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5171 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z5956,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6887,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u91 Z1373 91),(R (R Z5534 u93 93) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2417,(R Z6256 u28 28),Z2417,Z2417⟩,⟨Z3563,(R Z7170 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4981,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1723,(R Z5628 u117 117),Z1723,Z1723⟩,⟨(R Z2691 u56 56),(R Z6560 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3782,Z7615,Z3782,Z3782⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R (R Z5107 u84 84) u93 93),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1871,(R Z5745 u102 102),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨Z1038,(R Z5227 u93 93),Z1038,Z1038⟩,⟨Z2185,Z6012,Z2185,Z2185⟩,⟨Z3321,Z6906,Z3321,Z3321⟩,(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4766 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R Z5262 u102 102),Z1112,Z1112⟩,⟨(R u48 Z2249 48),Z6080,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3382,Z6975,Z3382,Z3382⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4879 u76 76) u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1471 u30 30),(R (R Z5562 u93 93) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2572,(R Z6394 u116 116),Z2572,Z2572⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z606,(R Z5007 u102 102),Z606,Z606⟩,⟨(R Z1764 u102 102),(R Z5663 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6644,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3839,(R (R Z7695 u28 28) u116 116),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z853 65),(R Z5133 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u46 46),(R Z5791 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6832,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R Z5299 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6148,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3447,Z7042,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4910 u84 84) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2620,Z6446,Z2620,Z2620⟩,⟨Z3691,Z7518,Z3691,Z3691⟩⟩,⟨⟨(R u16 Z653 16),(R Z5032 u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6708,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3877,(R (R Z7768 u28 28) u116 116),Z3877,Z3877⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5153 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5833 u117 117),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6866,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4836 u76 76),Z141,Z141⟩,⟨Z1235,(R Z5520 u93 93),Z1235,Z1235⟩,⟨Z2347,Z6212,Z2347,Z2347⟩,⟨Z3525,Z7123,Z3525,Z3525⟩⟩,⟨⟨Z453,Z4935,Z453,Z453⟩,⟨(R u65 Z1689 65),Z5612,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6518,Z2665,Z2665⟩,⟨Z3741,Z7581,Z3741,Z3741⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5063 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1849,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1849,Z1849⟩,⟨(R u121 Z2950 121),(R Z6754 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3999 u76 76),(R Z7821 u116 116),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨Z976,(R Z5182 u84 84),Z976,Z976⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨Z3230,(R Z6891 u28 28),Z3230,Z3230⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1378 91),(R (R Z5540 u93 93) u102 102),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2459 48),Z6272,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3569,Z7207,Z3569,Z3569⟩⟩,⟨⟨Z515,Z4986,Z515,Z515⟩,⟨Z1732,(R Z5639 u117 117),Z1732,Z1732⟩,⟨Z2731,Z6576,Z2731,Z2731⟩,⟨Z3789,(R Z7630 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R (R Z5113 u84 84) u93 93),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨(R Z1893 u39 39),(R Z5752 u102 102),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6803,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4187 u84 84)⟩,⟨⟨Z1049,(R Z5238 u107 107),Z1049,Z1049⟩,⟨Z2194,(R Z6022 u116 116),Z2194,Z2194⟩,⟨Z3326,Z6923,Z3326,Z3326⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4772 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R Z5267 u102 102),Z1123,Z1123⟩,⟨(R u48 Z2253 48),Z6092,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3388,(R Z6982 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4890 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1546 126),(R (R Z5573 u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2582 u58 58),Z6408,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3649,Z7500,Z3649,Z3649⟩⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨(R Z1788 u39 39),(R Z5668 u117 117),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2838,Z6656,Z2838,Z2838⟩,⟨Z3859,(R Z7744 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5138 u84 84) u102 102),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5805 u107 107),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z3107,Z6848,Z3107,Z3107⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4820 u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,(R Z5308 u117 117),Z1182,Z1182⟩,⟨Z2295,(R Z6162 u116 116),Z2295,Z2295⟩,⟨Z3469,(R Z7051 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R Z4915 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1643,Z5597,Z1643,Z1643⟩,⟨Z2634,Z6460,Z2634,Z2634⟩,⟨Z3710,Z7543,Z3710,Z3710⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5045,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨(R u57 Z2938 57),Z6715,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,Z7779,Z3881,Z3881⟩⟩,⟨⟨Z917,(R (R Z5159 u84 84) u107 107),Z917,Z917⟩,⟨(R u57 Z2093 57),Z5855,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3198 126),(R Z6872 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨Z163,(R (R Z4840 u76 76) u107 107),Z163,Z163⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5524 u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6226 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3531,Z7147,Z3531,Z3531⟩⟩,⟨⟨Z462,(R Z4971 u93 93),Z462,Z462⟩,⟨(R u65 Z1700 65),(R Z5617 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z6538 u28 28),Z2674,Z2674⟩,⟨Z3759,(R Z7590 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5069 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,(R Z5727 u102 102),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R Z6762 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4067 u93 93),Z7831,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z983,(R (R Z5188 u84 84) u117 117),Z983,Z983⟩,⟨(R (R Z2162 u46 46) u58 58),Z5988,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),Z6895,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z4860 u76 76),Z269,Z269⟩,⟨(R u91 Z1386 91),(R Z5545 u93 93),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6292,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3593,(R Z7253 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u16 Z547 16),(R Z4991 u102 102),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1740,Z5645,Z1740,Z1740⟩,⟨Z2741,(R Z6594 u116 116),Z2741,Z2741⟩,⟨Z3803,Z7636,Z3803,Z3803⟩⟩,⟨⟨Z811,(R (R Z5118 u84 84) u107 107),Z811,Z811⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R Z5757 u107 107) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3021 57),(R Z6808 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4211 u102 102)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5245,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2204,Z6031,Z2204,Z2204⟩,⟨Z3341,Z6929,Z3341,Z3341⟩,(R Z4750 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,Z5250,Z1088,Z1088⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3357,Z6953,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4867 u76 76),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1427 91),(R (R Z5551 u93 93) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2535 121),Z6370,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩,⟨⟨Z555,(R Z4998 u117 117),Z555,Z555⟩,⟨Z1754,(R Z5653 u102 102),Z1754,Z1754⟩,⟨(R u62 Z2777 62),Z6610,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3821,(R Z7649 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z830 1),(R Z5125 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u121 Z3046 121),Z6817,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4778 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z5280 u107 107),Z1128,Z1128⟩,⟨(R u48 Z2259 48),Z6120,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3425,(R Z6997 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4897 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1568,(R (R Z5582 u93 93) u117 117),Z1568,Z1568⟩,⟨(R Z2607 u116 116),Z6422,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,Z7508,Z3663,Z3663⟩⟩,⟨⟨Z632,(R Z5023 u107 107),Z632,Z632⟩,⟨(R u103 Z1797 103),(R Z5675 u107 107),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u120 Z2856 120),Z6680,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3864,(R Z7755 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5816 u107 107),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6857,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4826 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,(R Z5511 u93 93),Z1196,Z1196⟩,⟨(R Z2319 u46 46),Z6184,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3503,Z7083,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),Z4925,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z5603 u102 102),Z1659,Z1659⟩,⟨Z2658,Z6484,Z2658,Z2658⟩,⟨Z3719,(R Z7559 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z696,(R Z5052 u117 117),Z696,Z696⟩,⟨Z1835,(R Z5703 u117 117),Z1835,Z1835⟩,⟨(R u57 Z2943 57),Z6737,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3886,(R Z7801 u116 116),Z3886,Z3886⟩⟩,⟨⟨(R Z942 u27 27),(R Z5167 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2117 121),(R Z5865 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z6883 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4847 u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5531 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2408 48),Z6248,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3547,Z7164,Z3547,Z3547⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4978 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1712,(R Z5624 u107 107),Z1712,Z1712⟩,⟨Z2682,(R Z6554 u28 28),Z2682,Z2682⟩,⟨Z3776,(R (R Z7595 u28 28) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5104 u84 84) u93 93) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1868 u116 116),(R (R Z5739 u102 102) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2960 121),Z6793,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4139 u84 84),(R Z7849 u116 116),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z1024,(R (R Z5224 u93 93) u102 102),Z1024,Z1024⟩,⟨Z2175,Z6004,Z2175,Z2175⟩,⟨Z3317,Z6900,Z3317,Z3317⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4762 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z5257,Z1103,Z1103⟩,⟨Z2246,Z6070,Z2246,Z2246⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4874 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1464,(R (R Z5558 u93 93) u107 107),Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z6384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7381 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z5003 u102 102) u107 107),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R Z1761 u102 102),(R (R Z5659 u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2790 62),Z6632,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,Z7675,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5129 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u46 46),(R Z5785 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6823,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4783 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5288 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2282,Z6136,Z2282,Z2282⟩,⟨Z3443,Z7026,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R Z4904 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1579 u27 27),Z5588,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3677,Z7515,Z3677,Z3677⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5028 u107 107),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1819,Z5681,Z1819,Z1819⟩,⟨(R u120 Z2914 120),(R Z6694 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3874,(R Z7763 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z909,(R Z5149 u84 84),Z909,Z909⟩,⟨(R u48 Z2041 48),(R Z5828 u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6862,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5516 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2344,(R Z6196 u28 28),Z2344,Z2344⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨(R u1 Z1674 1),(R Z5608 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2662 u116 116),Z6508,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z702 u80 80),(R Z5060 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1845,(R (R Z5713 u102 102) u117 117),Z1845,Z1845⟩,⟨(R u57 Z2947 57),Z6744,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3983 u76 76),(R Z7810 u116 116),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨(R Z2131 u107 107),Z5960,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3211,Z6888,Z3211,Z3211⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4851 u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1375 91),(R (R Z5536 u93 93) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2427 u39 39),Z6260,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3564,Z7175,Z3564,Z3564⟩⟩,⟨⟨Z493,(R Z4982 u107 107),Z493,Z493⟩,⟨Z1724,Z5630,Z1724,Z1724⟩,⟨Z2722,(R (R Z6562 u28 28) u116 116),Z2722,Z2722⟩,⟨Z3783,(R Z7616 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u48 (R u16 Z773 16) 48),(R (R Z5109 u84 84) u93 93),(R u48 (R u16 Z773 16) 48),(R u48 (R u16 Z773 16) 48)⟩,⟨Z1876,(R Z5746 u102 102),Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6798,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4159 u84 84)⟩,⟨⟨Z1044,(R (R Z5231 u93 93) u117 117),Z1044,Z1044⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨Z3322,Z6918,Z3322,Z3322⟩,(R (R Z4740 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4767 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R Z5263 u102 102),Z1113,Z1113⟩,⟨Z2250,Z6082,Z2250,Z2250⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),(R Z4881 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1472 u30 30),(R Z5564 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,Z6398,Z2576,Z2576⟩,⟨Z3644,Z7496,Z3644,Z3644⟩⟩,⟨⟨Z609,(R (R Z5008 u102 102) u117 117),Z609,Z609⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6646 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,(R Z7716 u116 116),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5134 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5792 u107 107) u117 117),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6837 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4816 u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6150,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3452,(R Z7043 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z404 1),(R Z4911 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u16 Z1614 16),Z5593,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2623,Z6448,Z2623,Z2623⟩,⟨Z3696,Z7519,Z3696,Z3696⟩⟩,⟨⟨(R u16 Z654 16),Z5034,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1824,Z5686,Z1824,Z1824⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6710 u116 116),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3878,Z7769,Z3878,Z3878⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5155 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,(R Z5834 u117 117),Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R Z6867 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨Z157,(R Z4837 u76 76),Z157,Z157⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5521 u93 93) u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u126 Z2380 126),Z6216,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z7124,Z3527,Z3527⟩⟩,⟨⟨(R u26 Z456 26),(R Z4966 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1692 65),(R Z5613 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6524,Z2668,Z2668⟩,⟨Z3754,(R Z7586 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5064 u84 84) u107 107),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1851,(R (R Z5723 u102 102) u107 107),Z1851,Z1851⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4035 u76 76) u117 117),Z7824,(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨Z977,(R (R Z5183 u84 84) u117 117),Z977,Z977⟩,⟨(R (R Z2157 u46 46) u58 58),Z5976,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z6892,Z3231,Z3231⟩,Z4685⟩⟩,⟨⟨⟨Z247,(R (R Z4857 u76 76) u102 102),Z247,Z247⟩,⟨(R u91 Z1379 91),(R (R Z5541 u93 93) u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6276,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3570,(R Z7213 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z518 u27 27),(R Z4987 u117 117),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1734,Z5641,Z1734,Z1734⟩,⟨Z2735,Z6580,Z2735,Z2735⟩,⟨Z3795,Z7631,Z3795,Z3795⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z5115 u84 84),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R Z1894 u39 39),(R Z5753 u107 107),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3018,(R Z6804 u116 116),Z3018,Z3018⟩,(R Z4199 u93 93)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5241,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2196,(R Z6024 u116 116),Z2196,Z2196⟩,⟨Z3328,Z6925,Z3328,Z3328⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4773 u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,Z5271,Z1124,Z1124⟩,⟨(R u48 Z2254 48),Z6100,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3390,Z6985,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4892 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1553,(R Z5575 u93 93),Z1553,Z1553⟩,⟨(R Z2584 u58 58),(R Z6410 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,(R Z7502 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z620,Z5015,Z620,Z620⟩,⟨Z1789,Z5670,Z1789,Z1789⟩,⟨Z2840,Z6660,Z2840,Z2840⟩,⟨Z3860,(R (R Z7746 u28 28) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u26 Z869 26),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5806 u107 107),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6849,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4821 u76 76) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1183,(R Z5309 u117 117),Z1183,Z1183⟩,⟨Z2310,(R Z6164 u116 116),Z2310,Z2310⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),(R Z4916 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1654 u128 128),(R Z5598 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2635,Z6464,Z2635,Z2635⟩,⟨Z3712,Z7548,Z3712,Z3712⟩⟩,⟨⟨Z683,Z5046,Z683,Z683⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R u57 Z2939 57),Z6717,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3882,(R Z7780 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z921,(R (R Z5160 u84 84) u107 107),Z921,Z921⟩,⟨(R u57 Z2095 57),(R Z5858 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6875,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4567⟩⟩,⟨⟨⟨Z164,(R Z4841 u76 76),Z164,Z164⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5526 u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2401,(R Z6228 u116 116),Z2401,Z2401⟩,⟨Z3533,Z7153,Z3533,Z3533⟩⟩,⟨⟨Z473,(R Z4973 u93 93),Z473,Z473⟩,⟨(R u65 Z1701 65),(R Z5619 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,(R Z6544 u28 28),Z2675,Z2675⟩,⟨Z3760,(R Z7591 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1859,(R (R Z5728 u102 102) u117 117),Z1859,Z1859⟩,⟨(R u121 Z2956 121),Z6771,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4071,(R Z7832 u116 116),Z4071,Z4071⟩⟩,⟨⟨Z986,(R (R Z5189 u84 84) u117 117),Z986,Z986⟩,⟨Z2164,(R Z5990 u28 28),Z2164,Z2164⟩,⟨(R Z3258 u128 128),Z6896,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z270,(R Z4862 u76 76),Z270,Z270⟩,⟨(R u91 Z1389 91),(R Z5546 u93 93),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3594,(R (R Z7255 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z548,(R Z4993 u107 107),Z548,Z548⟩,⟨Z1741,Z5646,Z1741,Z1741⟩,⟨Z2743,(R Z6596 u116 116),Z2743,Z2743⟩,⟨Z3805,Z7637,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z814 1),(R Z5119 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R Z5759 u107 107),Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z6811,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4215⟩,⟨⟨Z1076,Z5246,Z1076,Z1076⟩,⟨Z2206,Z6032,Z2206,Z2206⟩,⟨Z3351,Z6931,Z3351,Z3351⟩,(R (R Z4751 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4758 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),Z5252,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2243 48),(R Z6062 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,Z6955,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4868 u76 76) u107 107),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5553 u93 93) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z6374,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R (R Z7360 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z557 16),Z5000,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1758,(R (R Z5654 u102 102) u107 107),Z1758,Z1758⟩,⟨(R u62 Z2780 62),Z6614,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R (R Z7650 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R Z5126 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1934,Z5781,Z1934,Z1934⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6818,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4779 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5283 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2260 48),Z6124,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3427,(R (R Z6999 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4899 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1569,(R (R Z5583 u93 93) u117 117),Z1569,Z1569⟩,⟨(R Z2608 u116 116),Z6424,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3666,Z7509,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5024 u107 107),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u103 Z1803 103),(R (R Z5676 u107 107) u117 117),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u120 (R u103 Z2857 103) 120),(R Z6682 u116 116),(R u120 (R u103 Z2857 103) 120),(R u120 (R u103 Z2857 103) 120)⟩,⟨Z3866,(R Z7756 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5146 u84 84) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5823,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z3124,Z6858,Z3124,Z3124⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4827 u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R (R Z5512 u93 93) u107 107),Z1203,Z1203⟩,⟨(R Z2320 u46 46),Z6188,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3505,Z7084,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R Z4926 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R (R Z5604 u102 102) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6486 u116 116),Z2659,Z2659⟩,⟨Z3722,(R Z7562 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R Z699 u80 80),(R Z5053 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1837,(R Z5704 u117 117),Z1837,Z1837⟩,⟨(R u57 Z2944 57),(R Z6738 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3975 u76 76),Z7803,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5168 u84 84) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2119 121),Z5868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z6884,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4848 u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u91 Z1369 91),(R (R Z5532 u93 93) u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2411 48),Z6252,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3548,(R Z7165 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4979,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1717,Z5626,Z1717,Z1717⟩,⟨Z2686,(R Z6555 u28 28),Z2686,Z2686⟩,⟨Z3778,(R Z7596 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u48 (R u16 Z762 16) 48),(R (R Z5105 u84 84) u93 93),(R u48 (R u16 Z762 16) 48),(R u48 (R u16 Z762 16) 48)⟩,⟨(R Z1869 u116 116),(R Z5741 u102 102),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2961 121),Z6794,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4147 u84 84) u102 102),(R Z7852 u116 116),(R (R Z4147 u84 84) u102 102),(R (R Z4147 u84 84) u102 102)⟩⟩,⟨⟨Z1027,(R Z5225 u93 93),Z1027,Z1027⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨Z3318,Z6903,Z3318,Z3318⟩,(R (R Z4737 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4763 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z5258 u102 102),Z1105,Z1105⟩,⟨(R u48 Z2247 48),Z6076,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3376,Z6965,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4875 u76 76) u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1469 u30 30),(R Z5560 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2556 u117 117),Z6386,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,(R Z7390 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z599,(R Z5004 u102 102),Z599,Z599⟩,⟨Z1762,(R Z5661 u102 102),Z1762,Z1762⟩,⟨(R u62 Z2792 62),Z6634,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,(R Z7676 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z849 65),(R Z5130 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),Z5788,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3071,(R Z6827 u116 116),Z3071,Z3071⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4813 u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6138,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3445,(R Z7032 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z395 1),(R Z4908 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1586 91),(R Z5589 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,(R Z6442 u116 116),Z2618,Z2618⟩,⟨Z3689,Z7516,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5030,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1820,Z5682,Z1820,Z1820⟩,⟨(R u120 Z2920 120),Z6700,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3875,(R (R Z7764 u28 28) u116 116),Z3875,Z3875⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5151 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u48 Z2045 48),Z5830,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6863,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4515 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5517 u93 93) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2345,Z6200,Z2345,Z2345⟩,⟨Z3521,Z7107,Z3521,Z3521⟩⟩,⟨⟨(R u26 Z450 26),Z4932,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1677 1),Z5609,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2663 u116 116),Z6512,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,(R Z7576 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z703,(R Z5061 u84 84),Z703,Z703⟩,⟨Z1846,(R Z5715 u102 102),Z1846,Z1846⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6746 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R (R Z3993 u76 76) u93 93),(R Z7815 u116 116),(R (R Z3993 u76 76) u93 93),(R (R Z3993 u76 76) u93 93)⟩⟩,⟨⟨Z973,(R (R Z5179 u84 84) u117 117),Z973,Z973⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨Z3228,Z6889,Z3228,Z3228⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4853 u76 76) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1376 91),(R (R Z5537 u93 93) u102 102),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u103 Z2441 103),Z6264,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3566,Z7203,Z3566,Z3566⟩⟩,⟨⟨Z500,Z4983,Z500,Z500⟩,⟨Z1726,Z5631,Z1726,Z1726⟩,⟨Z2723,(R (R Z6564 u28 28) u116 116),Z2723,Z2723⟩,⟨Z3786,(R Z7625 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R (R Z5110 u84 84) u93 93),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1879,(R (R Z5748 u102 102) u117 117),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6799,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1046,(R Z5233 u93 93),Z1046,Z1046⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨Z3323,Z6919,Z3323,Z3323⟩,(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4770 u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5264 u102 102) u117 117),Z1114,Z1114⟩,⟨Z2251,Z6084,Z2251,Z2251⟩,⟨Z3385,Z6978,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4882 u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u126 Z1541 126),(R Z5565 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2579,Z6400,Z2579,Z2579⟩,⟨Z3645,Z7498,Z3645,Z3645⟩⟩,⟨⟨Z612,(R Z5010 u102 102),Z612,Z612⟩,⟨Z1773,Z5666,Z1773,Z1773⟩,⟨Z2825,Z6650,Z2825,Z2825⟩,⟨Z3854,(R Z7728 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),(R Z5136 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5795 u107 107),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6844 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z5302,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6152,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3456,Z7048,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4912 u84 84) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5594 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6452,Z2625,Z2625⟩,⟨Z3707,(R Z7520 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z657,Z5035,Z657,Z657⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6712 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3879,(R Z7774 u116 116),Z3879,Z3879⟩⟩,⟨⟨(R Z915 u90 90),(R Z5156 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),Z5837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6868,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R (R Z4539 u102 102) u117 117)⟩⟩,⟨⟨⟨Z161,(R (R Z4838 u76 76) u102 102),Z161,Z161⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5522 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u126 Z2384 126),Z6220,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,(R Z7133 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4968 u93 93) u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1694 65),Z5615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6532,Z2669,Z2669⟩,⟨Z3756,(R Z7588 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5065 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1853,(R (R Z5724 u102 102) u107 107),Z1853,Z1853⟩,⟨(R u121 Z2953 121),Z6759,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4041 u76 76),(R Z7825 u116 116),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨Z980,(R Z5185 u84 84),Z980,Z980⟩,⟨(R (R Z2159 u46 46) u58 58),Z5980,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),Z6893,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4687⟩⟩,⟨⟨⟨Z267,(R (R Z4858 u76 76) u102 102),Z267,Z267⟩,⟨(R u91 Z1381 91),(R (R Z5542 u93 93) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6284,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3589,(R Z7217 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z519 u27 27),Z4989,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1735,Z5642,Z1735,Z1735⟩,⟨Z2738,Z6584,Z2738,Z2738⟩,⟨Z3799,(R Z7632 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R Z5116 u84 84) u102 102),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R Z1895 u39 39),(R Z5755 u107 107),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z3019 57),Z6805,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4203⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5242,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2198,Z6028,Z2198,Z2198⟩,⟨Z3333,Z6926,Z3333,Z3333⟩,(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4774 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5273 u117 117),Z1125,Z1125⟩,⟨(R u48 Z2255 48),Z6104,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3413,Z6986,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R Z4893 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1556,(R (R Z5577 u93 93) u117 117),Z1556,Z1556⟩,⟨(R Z2585 u58 58),(R Z6411 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3656,Z7505,Z3656,Z3656⟩⟩,⟨⟨Z621,Z5016,Z621,Z621⟩,⟨(R Z1790 u39 39),Z5671,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2848 u39 39) u56 56),Z6664,(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩,⟨Z3861,(R Z7750 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5140 u84 84) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5809 u107 107),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6851,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,Z5312,Z1184,Z1184⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4917 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5599 u102 102) u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2652,Z6468,Z2652,Z2652⟩,⟨Z3713,(R Z7550 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z686,(R Z5047 u117 117),Z686,Z686⟩,⟨Z1831,(R Z5698 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2940 57),Z6719,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3883,(R Z7789 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2097 57),(R Z5859 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),(R Z6876 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨Z165,(R Z4843 u76 76),Z165,Z165⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5527 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2402 48),Z6232,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3534,(R Z7156 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z484,(R Z4974 u93 93),Z484,Z484⟩,⟨(R u65 Z1703 65),(R Z5620 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2676,(R Z6548 u28 28),Z2676,Z2676⟩,⟨Z3762,(R Z7592 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z720 7),(R Z5072 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1862,(R Z5730 u102 102),Z1862,Z1862⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4115,(R Z7835 u116 116),Z4115,Z4115⟩⟩,⟨⟨Z989,(R Z5192 u84 84),Z989,Z989⟩,⟨Z2166,(R Z5992 u28 28),Z2166,Z2166⟩,⟨(R Z3259 u128 128),Z6897,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4719 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z4863 u76 76),Z290,Z290⟩,⟨(R u91 Z1390 91),(R (R Z5547 u93 93) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7288 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z550,Z4994,Z550,Z550⟩,⟨Z1746,(R Z5648 u117 117),Z1746,Z1746⟩,⟨Z2744,Z6600,Z2744,Z2744⟩,⟨Z3806,Z7639,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,Z5762,Z1927,Z1927⟩,⟨(R u57 Z3030 57),Z6813,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4219 u107 107)⟩,⟨⟨Z1077,(R Z5247 u102 102),Z1077,Z1077⟩,⟨Z2207,Z6040,Z2207,Z2207⟩,⟨Z3352,Z6947,Z3352,Z3352⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27696 ok27696)
