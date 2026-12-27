import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s33549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794070) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 900825484362317888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 1130507971080994852) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905573990584) (lf 7453340366678639755276) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1138699) (lf 8043645193033766928412) (lf 1138699) (lf 1138699)) (node (lf 7046733833) (lf 123159530176596) (lf 7046733833) (lf 7046733833)) (node (lf 7449731147) (lf 1130514569895690302) (lf 7449731147) (lf 7449731147)) (node (lf 3211559) (lf 7969849206241004863510) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 125359359361120) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1130512367248523272) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930389) (lf 828747002958528520) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490139) (lf 7969786164642314584102) (lf 3490139) (lf 3490139))) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (node (lf 864795044787617948) (lf 1130496975025029142) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1071983720075411622) (lf 909801898499457032) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 9060401204) (lf 909831585313407038) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 1138823) (lf 1117012562409111563) (lf 1138823) (lf 1138823)) (node (lf 12953329809) (lf 125357211172928) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821732469624815622) (lf 1103490771497566246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 3252619) (lf 7010456383720266088468) (lf 3252619) (lf 3252619))) (node (node (lf 774704907479523466) (lf 1035913683047989276) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292645) (lf 126459138850902) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843345) (lf 1130534361642156102) (lf 1843345) (lf 1843345)) (node (lf 3424565) (lf 7010510430214329516058) (lf 3424565) (lf 3424565))) (node (node (lf 954848892909928580) (lf 105558888153140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 1103472078054785036) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241050) (lf 6493992579054663139336) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3391859) (lf 891803992664358950) (lf 3391859) (lf 3391859))) (node (node (lf 15944730714125) (lf 1035927976699150390) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 1103512760656707606) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1949872) (lf 7969660049559096819724) (lf 1949872) (lf 1949872)) (lf 864793392365174842))) (node (node (node (lf 1409392645) (lf 16644137080) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1130514568553513002) (lf 57729259986953) (lf 57729259986953)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 116559775957044) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 15302656096) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 6124949611188743929864) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3440961) (lf 747685506053357600) (lf 3440961) (lf 3440961))) (node (node (lf 12416458903) (lf 14227767348) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 137998105378828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745503) (lf 8781397851398063046664) (lf 745503) (lf 745503)) (node (lf 3441023) (lf 855780693203468336) (lf 3441023) (lf 3441023))) (node (node (lf 103914654638221) (lf 7379562422871689527354) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 1103500666297057306) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056403) (lf 7453178237092054122508) (lf 2056403) (lf 2056403)) (lf 105562176667712))) (node (node (node (lf 7231862348606289805445) (lf 10469408796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360931) (lf 15302459464) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270217) (lf 1130534360165761072) (lf 14564270217) (lf 14564270217)) (node (lf 3277079) (lf 972858890352525332) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 12886310976) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 1103469878763061256) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 3244363) (lf 7969786163542802956324) (lf 3244363) (lf 3244363))) (node (node (lf 972865490509791368) (lf 16643981364) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414162721943142426) (lf 1130507970007253012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 134155788370116) (lf 101164197412872) (lf 134155788370116) (lf 134155788370116)) (node (lf 11543150603) (lf 1071964475802632260) (lf 11543150603) (lf 11543150603))) (node (node (lf 4228112411) (lf 981886979388653626) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1130511269347491872) (lf 13356277955) (lf 13356277955)) (node (lf 974903) (lf 828753600296828940) (lf 974903) (lf 974903)) (lf 125357747929099)))) (node (node (node (node (lf 155659) (lf 126453166162006) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 8486403099391829803072) (lf 10805829789) (lf 10805829789)) (node (lf 954873085387358340) (lf 1130514568150859812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056381) (lf 891789699013197836) (lf 2056381) (lf 2056381))) (node (node (lf 614411) (lf 8265042150715703230492) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 1117018066141511764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695947) (lf 138001460822078) (lf 1695947) (lf 1695947)) (node (lf 3457321) (lf 972859989864153110) (lf 3457321) (lf 3457321))) (node (node (lf 14161240211) (lf 136354744074360) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1130522262853320712) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 7969687068957837836296) (lf 16711885013) (lf 16711885013)) (node (lf 3342687) (lf 891813892429758502) (lf 3342687) (lf 3342687))) (node (node (lf 102815008776339) (lf 1026930678417653814) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592311) (lf 138001058545686) (lf 4362592311) (lf 4362592311)) (node (lf 66527500755017) (lf 5534689831825006821388) (lf 66527500755017) (lf 66527500755017)) (node (lf 1105972) (lf 891820485338775620) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1204363) (lf 15033524320) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 8265123235300205346880) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1103500667102363686) (lf 127007486189767) (lf 127007486189767)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935))) (node (node (lf 253963) (lf 1026940572277620764) (lf 253963) (lf 253963)) (node (lf 103915728511141) (lf 1117019159478976598) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 138002266128458) (lf 6107603027) (lf 6107603027)) (node (lf 3408183) (lf 882806692369694746) (lf 3408183) (lf 3408183))) (node (node (lf 10256777044239291965446) (lf 12885426228) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091735) (lf 1130496974353940492) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 7453223270889304653832) (lf 15101305051) (lf 15101305051)) (node (lf 3408249) (lf 972868785957175334) (lf 3408249) (lf 3408249))) (node (node (lf 1279038238836817932) (lf 1026940574022451254) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 860289795624386718) (lf 1103472078994309146) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 679987) (lf 6124994649384040972300) (lf 679987) (lf 679987)) (lf 102260353220619))) (node (node (node (lf 4630683653) (lf 954857689472204828) (lf 4630683653) (lf 4630683653)) (node (lf 3557072901) (lf 125357748043848) (lf 3557072901) (lf 3557072901)) (node (lf 57730333745161) (lf 1130534359763107882) (lf 57730333745161) (lf 57730333745161)) (node (lf 3162383) (lf 747678908983590932) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 136350985551924) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 7305541231908302716936) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162439) (lf 101165808025632) (lf 3162439) (lf 3162439))) (node (node (lf 14564139159) (lf 15301525556) (lf 14564139159) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 1103466581033435156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556769312) (lf 7010555456314998652936) (lf 193520556769312) (lf 193520556769312)) (node (lf 837755296490422283) (lf 8781623053369664536624) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 6936696433977169445004) (lf 8265006138411358617658) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288670369) (lf 1130534358689366042) (lf 106115288670369) (lf 106115288670369)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691)) (lf 981890281211904064))) (node (node (node (lf 319495) (lf 819740899860201500) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 981901273039814740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 134703463465030) (lf 120410416439491) (lf 120410416439491)) (node (lf 3195163) (lf 7010483406417541988374) (lf 3195163) (lf 3195163))) (node (node (lf 1187977) (lf 13423181896) (lf 1187977) (lf 1187977)) (node (lf 4362477585) (lf 1103473177297993736) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348809) (lf 5903633718300100444168) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375445) (lf 882806693040783396) (lf 3375445) (lf 3375445))) (node (node (lf 972878685320413320) (lf 8043618185729653817398) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911211163) (lf 134700107366420) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 7453340364479616499720) (lf 1892455) (lf 1892455)) (node (lf 11543429131) (lf 1071965575314260038) (lf 11543429131) (lf 11543429131))) (node (node (lf 516127) (lf 8265123232001670463546) (lf 516127) (lf 516127)) (node (lf 13624729795) (lf 1103500666699710496) (lf 13624729795) (lf 13624729795)) (node (lf 16712130791) (lf 747674510937079820) (lf 16712130791) (lf 16712130791)) (lf 1117002667811340360)))) (node (node (node (node (lf 548883) (lf 136348502523990) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 8043735284817523802176) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276696404100) (lf 1103512761596231716) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 137455329837244) (lf 972854492306014220) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1663115) (lf 9150485866255372320796) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 125358956036182) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 134703328591940) (lf 16040714443) (lf 16040714443)) (node (lf 3260715) (lf 6272613645666841002010) (lf 3260715) (lf 3260715))) (node (node (lf 10182981046450943836164) (lf 125356539822132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856916) (lf 1130534357481406472) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711885001) (lf 6272613635771236352008) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 954863182332723254) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 1130511268676403222) (lf 106115691405495) (lf 106115691405495)) (node (lf 1621361843598311496) (lf 6124985642184786214924) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 837769595577647158) (lf 8781560015069509140550) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 1597587) (lf 1867915) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 1130534359494672422) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 8486511165991677591580) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 123159932829786) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 1130534362850115672) (lf 14295916691) (lf 14295916691)) (node (lf 3391803) (lf 855768598575562778) (lf 3391803) (lf 3391803))) (node (node (lf 12282224791) (lf 125357747929140) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669463) (lf 1103486371706159116) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 6494001586253917896712) (lf 15101304989) (lf 15101304989)) (node (lf 3506553) (lf 891806191687614506) (lf 3506553) (lf 3506553))) (node (node (lf 121506840682651) (lf 8486511180285328752694) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028256) (lf 1130496975293464602) (lf 175926223028256) (lf 175926223028256)) (node (lf 2007267) (lf 675616916899020812) (lf 2007267) (lf 2007267)) (lf 981886982677020730))) (node (node (node (lf 11074084997) (lf 125355869569052) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642914) (lf 8265123239698251857992) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125765) (lf 1103489672657010736) (lf 119310502125765) (lf 119310502125765)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 981886984891613242) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 5534689829625983565832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293511) (lf 891800694129475616) (lf 3293511) (lf 3293511))) (node (node (lf 12416360585) (lf 14630469684) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 1103472078591655956) (lf 16711688377) (lf 16711688377)) (node (lf 123709823844512) (lf 7969786148149640167432) (lf 123709823844512) (lf 123709823844512)) (node (lf 85767678558219) (lf 909831590682116158) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 8117414155484147122316) (lf 7822320309438543102010) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194036617376) (lf 1130494776672829472) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2007253) (lf 7010483400919983849484) (lf 2007253) (lf 2007253)) (lf 1035933476740448320))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (node (lf 3288653861) (lf 14227783764) (lf 3288653861) (lf 3288653861)) (node (lf 119860392116362) (lf 134704671424600) (lf 119860392116362) (lf 119860392116362)) (node (lf 3391773) (lf 7010510428015306260502) (lf 3391773) (lf 3391773))) (node (node (lf 1204243) (lf 119858310889558) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 1130500272620437512) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 7305586267904576503816) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490133) (lf 972867686445547556) (lf 3490133) (lf 3490133))) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 1103466581167652886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 61029808136231) (lf 7305793433487435923464) (lf 61029808136231) (lf 61029808136231)) (node (lf 15302230027) (lf 1071975470918910040) (lf 15302230027) (lf 15302230027))) (node (node (lf 10671579287) (lf 8486511182484352008250) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1130534359092019232) (lf 15235375299) (lf 15235375299)) (node (lf 2039929) (lf 8781415867995595816972) (lf 2039929) (lf 2039929)) (lf 981901276328181844)))) (node (node (node (node (lf 1138821) (lf 125358956437594) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 116561118134336) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 134702523793446) (lf 56630687899719) (lf 56630687899719)) (node (lf 3162371) (lf 6051225691885624573972) (lf 3162371) (lf 3162371))) (node (node (lf 95118293049477) (lf 9150539909450900865052) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 125359358738518) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843407) (lf 1103500669249847366) (lf 1843407) (lf 1843407)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569))) (node (node (lf 10537312389) (lf 125356808290356) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1130485979237498892) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 7305631303900850290696) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 855775195645329446) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539877081226) (lf 116560447045686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 1103500666028621846) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055)) (node (lf 981884780365135883) (lf 972888577166475338) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 954873077937373256) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 1103489672254357546) (lf 57729259987013) (lf 57729259987013)) (node (lf 3227913) (lf 720657311219318804) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 15302098972) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 126458467762266) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 5534653800828964536328) (lf 1744981) (lf 1744981)) (node (lf 3277119) (lf 6494001599448057430048) (lf 3277119) (lf 3277119))) (node (node (lf 10134659209) (lf 116554004594740) (lf 10134659209) (lf 10134659209)) (node (lf 105015642742935) (lf 1103492968776024076) (lf 105015642742935) (lf 105015642742935)) (node (lf 794715) (lf 7305658325498614562824) (lf 794715) (lf 794715)) (node (lf 3416479) (lf 891813893100847152) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230797) (lf 15302311990) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 1130507970409906202) (lf 106115691421873) (lf 106115691421873)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651)) (lf 12483387450))) (node (node (node (lf 13221601413) (lf 954848888547082268) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 8486511190180933402696) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1103500667773452336) (lf 119310502125705) (lf 119310502125705)) (node (lf 3227925) (lf 7969876226739257507860) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 1116994973712973882) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1130484879457419272) (lf 11745452199) (lf 11745452199)) (node (lf 5973401671) (lf 6493920521460625080328) (lf 5973401671) (lf 5973401671)) (node (lf 3457353) (lf 7969741127546529169444) (lf 3457353) (lf 3457353))) (node (node (lf 14563942537) (lf 1117015860944044084) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 1103475377126588436) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 882806691161735176) (lf 15369789603) (lf 15369789603)) (node (lf 10469212171) (lf 891820490707484740) (lf 10469212171) (lf 10469212171))) (node (node (lf 2214846487) (lf 9150485882748046737466) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 138001058627616) (lf 5033730115) (lf 5033730115)) (node (lf 8121147479) (lf 7969714092754625363980) (lf 8121147479) (lf 8121147479)) (lf 1116998270033264704))) (node (node (node (lf 9740205138888510980100) (lf 8043618171436002656284) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046832167) (lf 119860995244116) (lf 7046832167) (lf 7046832167)) (node (lf 614413) (lf 138004682702958) (lf 614413) (lf 614413)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 1409110) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1130507969201946632) (lf 12953460881) (lf 12953460881)) (node (lf 12691792317210438565960) (lf 8781325793804024987656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277145) (lf 7453250308979743342630) (lf 3277145) (lf 3277145))) (node (node (lf 85232590957989897477251082) (lf 8043645207327418089526) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107357) (lf 1103472078725873686) (lf 12685107357) (lf 12685107357)) (node (lf 135805726941351) (lf 7453376393276635529224) (lf 135805726941351) (lf 135805726941351)) (node (lf 136350985707640) (lf 882809987549134910) (lf 136350985707640) (lf 136350985707640))) (node (node (lf 1318945) (lf 1117018064396681274) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1130500274499485732) (lf 117111478853827) (lf 117111478853827)) (node (lf 206716307046488) (lf 855785093665898508) (lf 206716307046488) (lf 206716307046488)) (lf 14228217940))))) (node (node (node (node (node (lf 155653) (lf 123151745466379) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 8043681241621995257920) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571875973) (lf 1103489671851704356) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056411) (lf 855760901994168332) (lf 2056411) (lf 2056411))) (node (node (lf 106507) (lf 8486367050803601473564) (lf 106507) (lf 106507)) (node (lf 7046832137) (lf 9150593983432754987092) (lf 7046832137) (lf 7046832137)) (node (lf 647239) (lf 1103500668712976446) (lf 647239) (lf 647239)) (node (lf 3227943) (lf 855766399552307222) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 15033794656) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1103492968507588616) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 7010456377123196321800) (lf 15101272277) (lf 15101272277)) (node (lf 3211615) (lf 792724800862027814) (lf 3211615) (lf 3211615))) (node (node (lf 102814874558611) (lf 7822320307239519846454) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1103478675795738646) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 972852293282758664) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 5771788299) (lf 972881980096708670) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 1204359) (lf 1117012563684425818) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 1035933474257289280) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 1130512369261789222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3260675) (lf 7231817312605183361044) (lf 3260675) (lf 3260675))) (node (node (lf 253969) (lf 10469687324) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 1867862) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159128375440) (lf 1103500669518282826) (lf 123159128375440) (lf 123159128375440)) (node (lf 3506485) (lf 7305658335394219212826) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 981890277923356724) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1103473177566429196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820175514) (lf 828752500516749320) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3506547) (lf 8781541983078813581350) (lf 3506547) (lf 3506547))) (node (node (lf 18143888187405) (lf 12214517814) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 1130534358420930582) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 974931) (lf 666609717644263436) (lf 974931) (lf 974931)) (lf 900822189384204346))) (node (node (node (lf 2483134469) (lf 94568469397532) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 9150539933640156676168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 1103500667370799146) (lf 57730333745221) (lf 57730333745221)) (node (lf 3244301) (lf 7010510426915794632724) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 11543429172) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1117018066946818144) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 6493884492663606050824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506497) (lf 7010555469509138186272) (lf 3506497) (lf 3506497))) (node (node (lf 14563942551) (lf 1117009263874179124) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 1103512759985618956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153246644708950046) (lf 6494019600652427411464) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3539327) (lf 7969885249331675054128) (lf 3539327) (lf 3539327))) (node (node (lf 121506840682637) (lf 7822284280641524072506) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171377) (lf 1130522264061280282) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056371) (lf 7969687071156861091852) (lf 2056371) (lf 2056371)) (lf 105558888153099))) (node (node (node (lf 1105927) (lf 6863008536317934354460) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 1117018065336205384) (lf 127005875298467) (lf 127005875298467)) (node (lf 972888033719779464) (lf 134702926594110) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3293463) (lf 5903651740395191353366) (lf 3293463) (lf 3293463))) (node (node (lf 1187981) (lf 109962706206792) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 1130491476527284232) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 7969660047360073564168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260747) (lf 792723701350400036) (lf 3260747) (lf 3260747))) (node (node (lf 972878685320429716) (lf 7379535399074901999670) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105016045559963) (lf 1103489670777962516) (lf 105016045559963) (lf 105016045559963)) (node (lf 134155788370084) (lf 1071957875511640072) (lf 134155788370084) (lf 134155788370084)) (node (lf 100067101294603) (lf 909835988728627270) (lf 100067101294603) (lf 100067101294603))) (node (node (lf 253979) (lf 1008908577555529786) (lf 253979) (lf 253979)) (node (lf 13624713411) (lf 1130512368859136032) (lf 13624713411) (lf 13624713411)) (node (lf 7986798679) (lf 7010510422517748121612) (lf 7986798679) (lf 7986798679)) (lf 1035937874518523976)))) (node (node (node (node (lf 286731) (lf 1106006) (lf 286731) (lf 286731)) (node (lf 106113677910173) (lf 109964048269376) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026930679425286276) (lf 1103500666968145956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007261) (lf 7969903243938975268876) (lf 2007261) (lf 2007261))) (node (node (lf 1155211) (lf 1026930676672823324) (lf 1155211) (lf 1155211)) (node (lf 1342097980609806346) (lf 126458065109076) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1695943) (lf 1130534361105285182) (lf 1695943) (lf 1695943)) (node (lf 3162411) (lf 8781623039076013375510) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 15436447846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 134699302060040) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 693629116385280008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408225) (lf 909828290939273254) (lf 3408225) (lf 3408225))) (node (node (lf 120407194820755) (lf 8486403093894271664182) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592303) (lf 1103486372377247766) (lf 4362592303) (lf 4362592303)) (node (lf 8121032807) (lf 5682263784414951669772) (lf 8121032807) (lf 8121032807)) (node (lf 1138740) (lf 8781541999571487998020) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1335435) (lf 1117015862219309152) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 134701315325990) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3416479) (lf 6125039689778361270292) (lf 3416479) (lf 3416479))) (node (node (lf 385035) (lf 119857237147676) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 16643981398) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1103512764146368586) (lf 6107619411) (lf 6107619411)) (node (lf 3424567) (lf 891813891624452122) (lf 3424567) (lf 3424567))) (node (node (lf 84023517546408279781031942) (lf 954873077803057204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 1130500272888872972) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853205) (lf 7969732104954111623176) (lf 14832853205) (lf 14832853205)) (node (lf 3424633) (lf 1071947978162110502) (lf 3424633) (lf 3424633))) (node (node (lf 88521223397525) (lf 8486484158687564480566) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1130493676758532122) (lf 1581121) (lf 1581121)) (node (lf 1666396739890462770) (lf 6272568601973985820684) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102263910219834))) (node (node (node (lf 4630814725) (lf 94568469676060) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 1035937872303800392) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098123534404) (lf 134702523875376) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 3211535) (lf 7305703368091958116372) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 981884785868357686) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 15436906598) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7453115184498247565320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211591) (lf 855771897110446112) (lf 3211591) (lf 3211591))) (node (node (lf 10805747849) (lf 704564) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 1130488178797658132) (lf 12953526455) (lf 12953526455)) (node (lf 15101305049) (lf 7231916385199915925512) (lf 15101305049) (lf 15101305049)) (node (lf 837755301926486044) (lf 1071953475720249392) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 8117288054694580748428) (lf 1026926280639512634) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118384) (lf 1103472079396962336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224480056518695862450) (lf 6125039685380314759180) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008911876090232843))) (node (node (node (lf 581639) (lf 8264961085922410414108) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 1008922871206690900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 138001998348358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3244315) (lf 720658410730946582) (lf 3244315) (lf 3244315))) (node (node (lf 11879587985) (lf 125358554054740) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381430800) (lf 1130494775062216712) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526963769431) (lf 6272568599774962565128) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391829) (lf 891813892295540772) (lf 3391829) (lf 3391829))) (node (node (lf 1269787) (lf 8264979114614571089974) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 137998642249748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029942616135) (lf 7969849198544423469064) (lf 61029942616135) (lf 61029942616135)) (node (lf 11543863382) (lf 972888582535184458) (lf 11543863382) (lf 11543863382))) (node (node (lf 10805829787) (lf 8486484160886587736122) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1130522264463933472) (lf 14161600707) (lf 14161600707)) (node (lf 16712130743) (lf 7010528436916257636364) (lf 16712130743) (lf 16712130743)) (lf 1117002668079775816)))) (node (node (node (node (lf 548899) (lf 136348770959446) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 8265096213702441074752) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 1130534359360454692) (lf 1630279) (lf 1630279)) (node (lf 974959) (lf 1071933684510949388) (lf 974959) (lf 974959))) (node (node (lf 1155085) (lf 954848888681562140) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 1035947767908483158) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1103512763743715396) (lf 16040714439) (lf 16040714439)) (node (lf 3309867) (lf 828750302701420570) (lf 3309867) (lf 3309867))) (node (node (lf 10537312403) (lf 12214255668) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 1103463281961631756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454554312) (lf 6493974564656153624584) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457383) (lf 7305766428382346068006) (lf 3457383) (lf 3457383))) (node (node (lf 8043492070650799079562) (lf 8265096208204882935862) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 1103490770423824406) (lf 106115691405487) (lf 106115691405487)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999)) (node (lf 864791193073483830) (lf 972886378143219782) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 1597603) (lf 136354743648267) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 9150593972437638709312) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1130500274902138922) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3383707) (lf 7231844334202947633172) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 123155772080156) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 9150593986731289870426) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 134706147213416) (lf 14698569923) (lf 14698569923)) (node (lf 3440955) (lf 972862188887408666) (lf 3440955) (lf 3440955))) (node (node (lf 100615985488019) (lf 1035937872303685684) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 1130507969470382092) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803997) (lf 828753600028393480) (lf 14832803997) (lf 14832803997)) (node (lf 3539321) (lf 909820590197129258) (lf 3539321) (lf 3539321))) (node (node (lf 86322065875085) (lf 123157516910646) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 1130500273828397082) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251)) (lf 125356808953914))) (node (node (node (lf 13221568645) (lf 1035922482765021212) (lf 13221568645) (lf 13221568645)) (node (lf 125355399856260) (lf 119860189937736) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1103490772168654896) (lf 110514274869385) (lf 110514274869385)) (node (lf 3326223) (lf 101165002719252) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 125356809224250) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1103458883646619656) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 5682263782215928414216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663))) (node (node (lf 14563844233) (lf 1117012562409111604) (lf 14563844233) (lf 14563844233)) (node (lf 136352328261814) (lf 1130493676355878932) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 792708308187611144) (lf 1859683) (lf 1859683)) (node (lf 1008892084880637963) (lf 972881985465417790) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 8117414157133615890572) (lf 900822185827434554) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869298094524989600) (lf 1130496975696117792) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543)) (lf 12885426183))) (node (node (node (lf 1630343) (lf 9150404801462079504412) (lf 1630343) (lf 1630343)) (node (lf 2617548809) (lf 1117009263874195540) (lf 2617548809) (lf 2617548809)) (node (lf 981897982089117834) (lf 16443179112) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3440925) (lf 7305658333195195957270) (lf 3440925) (lf 3440925))) (node (node (lf 1543675923) (lf 123156845822038) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 134702523547656) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 7453160220494521352200) (lf 66526426865737) (lf 66526426865737)) (node (lf 3539285) (lf 1071946878650482724) (lf 3539285) (lf 3539285))) (node (node (lf 50031738707987) (lf 7379562420672666271798) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 1130488178931875862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 7453367386077380771848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 15302230155) (lf 130854232637544) (lf 15302230155) (lf 15302230155))) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1103473179177041956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1693419988264484952) (lf 7305703363693911605260) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1008922873824018516)))) (node (node (node (node (lf 1204357) (lf 1035947770391609434) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 9150539929242110165056) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687948871) (lf 138001058676774) (lf 56630687948871) (lf 56630687948871)) (node (lf 3187075) (lf 6125012668180596998164) (lf 3187075) (lf 3187075))) (node (node (lf 6346382602072256233604) (lf 981870486714236956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837765199746654346) (lf 1035951066443415638) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1843401) (lf 134703462809670) (lf 1843401) (lf 1843401)) (node (lf 3309873) (lf 7969714100451206758426) (lf 3309873) (lf 3309873))) (node (node (lf 14295474325) (lf 12482723892) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 1130488178260787212) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 7453205256490795139080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3342703) (lf 8781505954281794551846) (lf 3342703) (lf 3342703))) (node (node (lf 1286173) (lf 981884780365398070) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 1130522263792844822) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023)) (node (lf 981884783653765174) (lf 1071967769371410506) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 8265096218100487585864) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1130511270018580522) (lf 40136939708425) (lf 40136939708425)) (node (lf 3260681) (lf 7010501419716539875348) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 1117018062383415324) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 9150621008329054142554) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 5682227753418909384712) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 981901273039798324) (lf 12416376981) (lf 12416376981)) (node (lf 135802505322647) (lf 1130514566540247052) (lf 135802505322647) (lf 135802505322647)) (node (lf 794711) (lf 7453232278088559411208) (lf 794711) (lf 794711)) (node (lf 3359103) (lf 972878686393663536) (lf 3359103) (lf 3359103))) (node (node (lf 88521223348365) (lf 126456051843126) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 1103489671180615706) (lf 106115691421857) (lf 106115691421857)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635)) (lf 1116994971498381370))) (node (node (node (lf 11074183301) (lf 85767678754844) (lf 11074183301) (lf 11074183301)) (node (lf 6912598055) (lf 123158724870216) (lf 6912598055) (lf 6912598055)) (node (lf 14564270277) (lf 1130522265537675312) (lf 14564270277) (lf 14564270277)) (node (lf 3162391) (lf 882786897804951572) (lf 3162391) (lf 3162391))) (node (node (lf 3288604689) (lf 105564659695680) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1103464381204840456) (lf 12819226795) (lf 12819226795)) (node (lf 5973401623) (lf 828743704423596040) (lf 5973401623) (lf 5973401623)) (node (lf 3490121) (lf 747687705076613156) (lf 3490121) (lf 3490121))) (node (node (lf 14564139169) (lf 1867828) (lf 14564139169) (lf 14564139169)) (node (lf 1414164371814629418) (lf 1103478675661520916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 891813890416492552) (lf 15504007363) (lf 15504007363)) (node (lf 10470121500) (lf 909834889216999492) (lf 10470121500) (lf 10470121500))) (node (node (lf 4228128799) (lf 954865381355978810) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1103486373048336416) (lf 5033746499) (lf 5033746499)) (node (lf 8121147447) (lf 6125057699778824273932) (lf 8121147447) (lf 8121147447)) (lf 109960223178824))) (node (node (node (lf 13490004101) (lf 1026922980091314204) (lf 13490004101) (lf 13490004101)) (node (lf 7046750217) (lf 9150566961834990714964) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 1103489673596534846) (lf 1695823) (lf 1695823)) (node (lf 3211553) (lf 972878684648833046) (lf 3211553) (lf 3211553))) (node (node (lf 10403094675) (lf 136350985551958) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1103489669972656136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900403601495457864) (lf 5903651732698609958920) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3342681) (lf 828759099599880230) (lf 3342681) (lf 3342681))) (node (node (lf 85232590957989897410068490) (lf 8265006136212335362102) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 1130493676490096662) (lf 12953559213) (lf 12953559213)) (node (lf 131407143297191) (lf 7969885227341442498568) (lf 131407143297191) (lf 131407143297191)) (node (lf 102258474123275) (lf 7969885257028256448574) (lf 102258474123275) (lf 102258474123275))) (node (node (lf 53330676293663) (lf 126456320278586) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571876035) (lf 134702523777060) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905708437720) (lf 972878683977744396) (lf 136905708437720) (lf 136905708437720)) (lf 119855827861590))))) (node (node (node (node (node (lf 286725) (lf 123154631229526) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 8265042170506912530496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 1103490771363348516) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056379) (lf 882782499758440460) (lf 2056379) (lf 2056379))) (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 1333122667527847972) (lf 1035953272848695380) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449731143) (lf 1130522266477199422) (lf 7449731143) (lf 7449731143)) (node (lf 3260711) (lf 891795196571336726) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 126459139424358) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1130514566271811592) (lf 12550856883) (lf 12550856883)) (node (lf 136903762026697) (lf 7305604282303086018568) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277151) (lf 855785095410728998) (lf 3277151) (lf 3277151))) (node (node (lf 120407060603027) (lf 900819986804178998) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1130500273559961622) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720617126) (lf 8781623031379431981064) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 119852807651339) (lf 1071961172301643838) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 12885606464) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 1103492970520854566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3285391) (lf 7305604288900155785236) (lf 3285391) (lf 3285391))) (node (node (lf 385041) (lf 1116978477548617756) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 136354743648342) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1130522267282505802) (lf 1728595) (lf 1728595)) (node (lf 3522869) (lf 7453232287984164061210) (lf 3522869) (lf 3522869))) (node (node (lf 10256632915856606773254) (lf 1008911876090232884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 1130494775330652172) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 7010501413119470108680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 909818391173873702) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 1116992771199778870) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 1103469879971020826) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899)) (lf 954865381221548043))) (node (node (node (lf 4630618117) (lf 837764099160358940) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 981894675970048072) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 134701583761450) (lf 48933166948361) (lf 48933166948361)) (node (lf 3260685) (lf 7305658332095684329492) (lf 3260685) (lf 3260685))) (node (node (lf 1695879) (lf 119858310889524) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 7010393326728413020168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522881) (lf 792721502327144480) (lf 3522881) (lf 3522881))) (node (node (lf 12416376969) (lf 119852807929908) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1130534357749841932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 7453250292487068925960) (lf 1843297) (lf 1843297)) (node (lf 116557292929035) (lf 891809490222497840) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 103914386137229) (lf 864793388808405050) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 134700510019610) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859795) (lf 693631315408535564) (lf 1859795) (lf 1859795)) (lf 105562445103168))) (node (node (node (lf 73735) (lf 7084369465202851627036) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 126457259802696) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 138001461477438) (lf 1663051) (lf 1663051)) (node (lf 3326231) (lf 6125012669280108625942) (lf 3326231) (lf 3326231))) (node (node (lf 10805715081) (lf 1008916279237279816) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1103472077786349576) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 666607518621007880) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293515) (lf 8781442902787499622436) (lf 3293515) (lf 3293515))) (node (node (lf 972878684649324680) (lf 7822257256844736544822) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276715) (lf 1103492969312894996) (lf 105015911276715) (lf 105015911276715)) (node (lf 1099004218327990436) (lf 7231979435594699227144) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 102266124582923) (lf 972886383511928902) (lf 102266124582923) (lf 102266124582923))) (node (node (lf 4228112407) (lf 125356808519738) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1103492970118201376) (lf 14161584323) (lf 14161584323)) (node (lf 7986798647) (lf 7305658327697637818380) (lf 7986798647) (lf 7986798647)) (lf 13422878792)))) (node (node (node (node (lf 548875) (lf 704523) (lf 548875) (lf 548875)) (node (lf 123705863954589) (lf 9150485886046581620800) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 134701181108260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007229) (lf 909804097522712588) (lf 2007229) (lf 2007229))) (node (node (lf 1269899) (lf 8486403079600620503068) (lf 1269899) (lf 1269899)) (node (lf 1342104577880973322) (lf 136353669906516) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1958095) (lf 1103490773510832196) (lf 1958095) (lf 1958095)) (node (lf 3195179) (lf 6051252716781923729434) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 1117019162968784998) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 137997836943368) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 6051252706886319079432) (lf 15101272265) (lf 15101272265)) (node (lf 3440993) (lf 972878685722574886) (lf 3440993) (lf 3440993))) (node (node (lf 120409073901723) (lf 109963377180726) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 1130507970141470742) (lf 4228341815) (lf 4228341815)) (node (lf 7047274569) (lf 5903624713299868942348) (lf 7047274569) (lf 7047274569)) (node (lf 136348770959412) (lf 972885278631592004) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1597579) (lf 126459139154022) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1026943873228472384) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 137999850209318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3449251) (lf 6272613642368306118676) (lf 3449251) (lf 3449251))) (node (node (lf 647199) (lf 9150566931048665137180) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 1026943874973302874) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 1130534361910591562) (lf 14698586323) (lf 14698586323)) (node (lf 3522871) (lf 972878684917268506) (lf 3522871) (lf 3522871))) (node (node (lf 10671546515) (lf 109956934729780) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 134702523580428) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 738665112659066888) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 855785095679164458) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 119858981978166) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 1103473178505953306) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023669) (lf 7231799293808627335180) (lf 2023669) (lf 2023669)) (lf 981886982408585274))) (node (node (node (lf 9463472261) (lf 981879287236476956) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 13422477384) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123534344) (lf 138001058758704) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 3244303) (lf 7969786154746709934100) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 125356540788790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1117019166726881382) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 7969624018563054534664) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227975) (lf 7305793446681575456800) (lf 3227975) (lf 3227975))) (node (node (lf 12416458901) (lf 136347495612468) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 1103469879568367636) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304993) (lf 7305703361494888349704) (lf 15101304993) (lf 15101304993)) (node (lf 954848891969896476) (lf 882809992917844030) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 8117414157133615939732) (lf 8486367067296275890234) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 1130493677161185312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2040053) (lf 6272613637970259607564) (lf 2040053) (lf 2040053)) (lf 125357210992651))) (node (node (node (lf 1122439) (lf 1026920781068025884) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 125358553350228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263322349706) (lf 134703731900490) (lf 113263322349706) (lf 113263322349706)) (node (lf 3277083) (lf 738672809240461334) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 14228488276) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 1103475376321282056) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 6493929528659879837704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424597) (lf 972878685588357156) (lf 3424597) (lf 3424597))) (node (node (lf 32437539397651) (lf 1026922981836144694) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 1103512760522489876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616103) (lf 855758702970912776) (lf 61029942616103) (lf 61029942616103)) (node (lf 119858311290970) (lf 111063023288394) (lf 119858311290970) (lf 119858311290970))) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 134700912672800) (lf 15235342531) (lf 15235342531)) (node (lf 16577781943) (lf 7305676342096147333132) (lf 16577781943) (lf 16577781943)) (lf 116557292945492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926169741606923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1026937276158607424) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 1130496976098770982) (lf 47834058006599) (lf 47834058006599)) (node (lf 909375) (lf 5682272796012252938260) (lf 909375) (lf 909375))) (node (node (lf 9887580933094851559428) (lf 8043735265026314502172) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816082649251) (lf 14630469718) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101190345) (lf 1130534361507938372) (lf 15101190345) (lf 15101190345)) (node (lf 3326251) (lf 7010483408616565243930) (lf 3326251) (lf 3326251))) (node (node (lf 14295408787) (lf 102260353220660) (lf 14295408787) (lf 14295408787)) (node (lf 169328347742228) (lf 1130484879725854732) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 7010483398720960593928) (lf 1794139) (lf 1794139)) (node (lf 3539303) (lf 7453340380972290916390) (lf 3539303) (lf 3539303))) (node (node (lf 8043618172539944263818) (lf 1026937275487518774) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 1130512368188047382) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759)) (node (lf 900819990092513334) (lf 8781623065464292442182) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 7158066364012550996100) (lf 136354743804024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 15302393920) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 138001058709546) (lf 1646665) (lf 1646665)) (node (lf 3178761) (lf 7305631310497920057364) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 9150593952646429409308) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 15302606938) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 138004682096744) (lf 14698569875) (lf 14698569875)) (node (lf 3506491) (lf 6125057710773940551712) (lf 3506491) (lf 3506491))) (node (node (lf 819742003734659206) (lf 13422362676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1103489670241091596) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008927827197329564) (lf 7010510420318724866056) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 972870984980430890) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 9150593966940080570422) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 134702523695130) (lf 175926222913568) (lf 175926222913568)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219)) (lf 1035930178205564986))) (node (node (node (lf 10000375941) (lf 11544002588) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 9150566955237920948296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 1130512369932877872) (lf 14564270279) (lf 14564270279)) (node (lf 3178773) (lf 855765300040679444) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 1035930180420157498) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1130480481410842632) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 5903624711100845686792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408201) (lf 828753601907441700) (lf 3408201) (lf 3408201))) (node (node (lf 14564139157) (lf 125359358738484) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 1103473178103300116) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8781442887394336833544) (lf 15504023779) (lf 15504023779)) (node (lf 125354795687964) (lf 104465953521726) (lf 125354795687964) (lf 125354795687964))) (node (node (lf 1302559) (lf 8043681238323460374586) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1130500274231050272) (lf 1597507) (lf 1597507)) (node (lf 991351) (lf 7305631306099873546252) (lf 991351) (lf 991351)) (lf 12885426187))) (node (node (node (lf 1122313) (lf 7084387479601361141788) (lf 1122313) (lf 1122313)) (node (lf 7046750245) (lf 8265123246295321624660) (lf 7046750245) (lf 7046750245)) (node (lf 614469) (lf 16845832296) (lf 614469) (lf 614469)) (node (lf 3490077) (lf 7969741119849947774998) (lf 3490077) (lf 3490077))) (node (node (lf 1812111379) (lf 15302230102) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 138001058430984) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 7969669054559328321544) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178841) (lf 828755801064947750) (lf 3178841) (lf 3178841))) (node (node (lf 85231410240267290920763402) (lf 7822284278442500816950) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 1103469879702585366) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798886) (lf 7969876220142187741192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 126455381057638) (lf 7305793463174249873470) (lf 126455381057638) (lf 126455381057638))) (node (node (lf 12819095703) (lf 9150593969139103825978) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1130494776941264932) (lf 1613893) (lf 1613893)) (node (lf 206716307161192) (lf 7453277316283856453644) (lf 206716307161192) (lf 206716307161192)) (lf 125358553751636)))) (node (node (node (node (lf 1335429) (lf 14630469643) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 981890277923536960) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 1130507971215212582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139))) (node (node (lf 702640716170477700) (lf 1008892084881113116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837764100167843978) (lf 15033172054) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101141137) (lf 138001997692998) (lf 15101141137) (lf 15101141137)) (node (lf 3375413) (lf 6272640667264605274138) (lf 3375413) (lf 3375413))) (node (node (lf 14295408773) (lf 900825483422728244) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 1103469879031496716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 720650714149552136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 7453376409769309945894) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 1008906378532274230) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 134700241584150) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678)) (node (lf 125356540518454) (lf 1071975465952804952) (lf 125356540518454) (lf 125356540518454)))) (node (node (node (lf 2483101701) (lf 1117019160754192486) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 1026937276695478344) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1130512369530224682) (lf 57730333745223) (lf 57730333745223)) (node (lf 3326217) (lf 738671709728833556) (lf 3326217) (lf 3326217))) (node (node (lf 1433739) (lf 126454307012636) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 5903588682303826657288) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375425) (lf 7010510433512864399392) (lf 3375425) (lf 3375425))) (node (node (lf 14563860629) (lf 1008922871206674484) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 1103500665357533196) (lf 135801968320663) (lf 135801968320663)) (node (lf 745559) (lf 7969741112153366380552) (lf 745559) (lf 745559)) (node (lf 3383707) (lf 101166881767472) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638229) (lf 9150620988537844842550) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389105) (lf 1130512368456482842) (lf 106115691389105) (lf 106115691389105)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603)) (lf 900825487919087680))) (node (node (node (lf 13221666949) (lf 981870486713958428) (lf 13221666949) (lf 13221666949)) (node (lf 6912663591) (lf 9150593976835685220424) (lf 6912663591) (lf 6912663591)) (node (lf 13490495625) (lf 134701986414640) (lf 13490495625) (lf 13490495625)) (node (lf 3211543) (lf 7969885233938512265236) (lf 3211543) (lf 3211543))) (node (node (lf 9731940489) (lf 981890283426496576) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1130485978969063432) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 7010429355525432049672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162443) (lf 8781397866791225835556) (lf 3162443) (lf 3162443))) (node (node (lf 14564139145) (lf 136354743648308) (lf 14564139145) (lf 14564139145)) (node (lf 1414164371814629402) (lf 134702523645972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 909828288926007304) (lf 15504007331) (lf 15504007331)) (node (lf 1116978478555529244) (lf 972885284000301124) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 270367) (lf 1026937275755954234) (lf 270367) (lf 270367)) (node (lf 5570650179) (lf 1130507970812559392) (lf 5570650179) (lf 5570650179)) (node (lf 974951) (lf 738667311682322444) (lf 974951) (lf 974951)) (lf 1008916274136809483))) (node (node (node (lf 13490069641) (lf 8486340029205837201436) (lf 13490069641) (lf 13490069641)) (node (lf 3288637449) (lf 1026943874570649684) (lf 3288637449) (lf 3288637449)) (node (lf 5302214727) (lf 1130511271360757822) (lf 5302214727) (lf 5302214727)) (node (lf 3244321) (lf 101165136936982) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 14631141466) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 6272586614173472079880) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3359067) (lf 7010555472807673069606) (lf 3359067) (lf 3359067))) (node (node (lf 87421711769747) (lf 1026926280371077174) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559197) (lf 1103473178237517846) (lf 12953559197) (lf 12953559197)) (node (lf 1108016365720846534) (lf 891787499989942280) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 102263909990452) (lf 891817186803892286) (lf 102263909990452) (lf 102263909990452))) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 138001058660388) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905708437688) (lf 101164465848332) (lf 136905708437688) (lf 136905708437688)) (lf 119852807929867))))) (node (node (node (node (node (lf 548869) (lf 126452897726550) (lf 548869) (lf 548869)) (node (lf 10625756967207516225552) (lf 1026930679088742464) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276696404162) (lf 1103492970386636836) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2056413) (lf 7453376395475658784780) (lf 2056413) (lf 2056413))) (node (node (lf 352267) (lf 8043681221830785957916) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 15302557780) (lf 1400875) (lf 1400875)) (node (lf 909391) (lf 134702925938750) (lf 909391) (lf 909391)) (node (lf 3309863) (lf 8781541974282720559126) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 1867948) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1103500665089097736) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 7453178234893030866952) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 8265042165009354391606) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592315) (lf 134702523662358) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 1071931485487693832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 119856096297012) (lf 7969885260326791331908) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 1597575) (lf 15033171979) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1116998268757917760) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007083520195) (lf 1130514568285077542) (lf 127007083520195) (lf 127007083520195)) (node (lf 3318163) (lf 7969687075554907602964) (lf 3318163) (lf 3318163))) (node (node (lf 647185) (lf 8265123215508996046876) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 15435874390) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 134703731245130) (lf 5839167571) (lf 5839167571)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031))) (node (node (lf 10256777031044682629126) (lf 1035933474257109044) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 1103475376589717516) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020317460381850) (lf 7305649318299359805448) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375481) (lf 8781559997477323096102) (lf 3375481) (lf 3375481))) (node (node (lf 1279039888305635340) (lf 8265123229802647207990) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 1130491477735243802) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091)) (lf 954865384912748602))) (node (node (node (lf 2483200005) (lf 900814493943660572) (lf 2483200005) (lf 2483200005)) (node (lf 3557072931) (lf 1008916274136924232) (lf 3557072931) (lf 3557072931)) (node (lf 57729259970569) (lf 138000118644778) (lf 57729259970569) (lf 57729259970569)) (node (lf 3293453) (lf 7969741118750436147220) (lf 3293453) (lf 3293453))) (node (node (lf 1433759) (lf 1409076) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 9150621011627589025888) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 7231754255613330292744) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 972878685319921696) (lf 3547567) (lf 3547567))) (node (node (lf 14563860617) (lf 123151745466420) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 1103464382010146836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288929) (lf 828759097586614280) (lf 6510288929) (lf 6510288929)) (node (lf 9060401163) (lf 972874283515314224) (lf 9060401163) (lf 9060401163))) (node (node (lf 121506572181645) (lf 8043645209526441345082) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557105825) (lf 137999044902938) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763)) (lf 981890277923356683))) (node (node (node (lf 188423) (lf 7379517370382741323804) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 136352864600136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 134703329247300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3162395) (lf 7010456384819777716246) (lf 3162395) (lf 3162395))) (node (node (lf 11879456905) (lf 1035937877001551944) (lf 11879456905) (lf 11879456905)) (node (lf 4362477615) (lf 1130493675550572552) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882133) (lf 5682272789415183171592) (lf 66526426882133) (lf 66526426882133)) (node (lf 3342667) (lf 855785095276511268) (lf 3342667) (lf 3342667))) (node (node (lf 972878685320429704) (lf 837769592020877366) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911276699) (lf 1103500665894404116) (lf 105015911276699) (lf 105015911276699)) (node (lf 134155788124324) (lf 7305766411889671651336) (lf 134155788124324) (lf 134155788124324)) (node (lf 116559775957003) (lf 108864000032838) (lf 116559775957003) (lf 116559775957003))) (node (node (lf 253975) (lf 12482953274) (lf 253975) (lf 253975)) (node (lf 15235326147) (lf 1130514567882424352) (lf 15235326147) (lf 15235326147)) (node (lf 7986667575) (lf 7453232280287582666764) (lf 7986667575) (lf 7986667575)) (lf 13422911560)))) (node (node (node (node (lf 286739) (lf 1138774) (lf 286739) (lf 286739)) (node (lf 12953329823) (lf 954868679890862144) (lf 12953329823) (lf 12953329823)) (node (lf 1026937276495052932) (lf 137999715991588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1810621) (lf 8781559983183671934988) (lf 1810621) (lf 1810621))) (node (node (lf 1400971) (lf 109961632350236) (lf 1400971) (lf 1400971)) (node (lf 10994520702000933650442) (lf 1008926169741606998) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 1103500669115629636) (lf 13893198023) (lf 13893198023)) (node (lf 3244331) (lf 6125039693076896153626) (lf 3244331) (lf 3244331))) (node (node (lf 46732801187861) (lf 16644407416) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 1103512759717183496) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950553) (lf 6125039683181291503624) (lf 16711950553) (lf 16711950553)) (node (lf 3490145) (lf 101166210678822) (lf 3490145) (lf 3490145))) (node (node (lf 120409073868947) (lf 9150485880549023481910) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1103489670912180246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032777) (lf 6051198665889813790732) (lf 8121032777) (lf 8121032777)) (node (lf 837769595309211702) (lf 909835983359918150) (lf 837769595309211702) (lf 837769595309211702)))) (node (node (node (lf 1335443) (lf 1867787) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 8486511185782886891584) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 1103512761730449446) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3514795) (lf 828750302298767380) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590002182) (lf 1026943870812553244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 8486511200076538052698) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 134704670769240) (lf 14295916739) (lf 14295916739)) (node (lf 3359035) (lf 101165405372442) (lf 3359035) (lf 3359035))) (node (node (lf 12282159251) (lf 1008916274136809524) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 138001058463756) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 8781388844198808289288) (lf 15101305045) (lf 15101305045)) (node (lf 3473785) (lf 101166479114282) (lf 3473785) (lf 3473785))) (node (node (lf 103914654638235) (lf 1026943872557383734) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028272) (lf 1130494776270176282) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056437) (lf 7453160222693544607756) (lf 2056437) (lf 2056437)) (lf 981886979388424203))) (node (node (node (lf 10000343173) (lf 1008900885000749084) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 1117002666804428872) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 1130507971886301232) (lf 13490512069) (lf 13490512069)) (node (lf 3260687) (lf 792714905257377812) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 12215222326) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 16644866168) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 630578721601978376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260743) (lf 882793494874718240) (lf 3260743) (lf 3260743))) (node (node (lf 14563942549) (lf 125358956036148) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 1130491477332590612) (lf 16711622839) (lf 16711622839)) (node (lf 15101272225) (lf 7453277314084833198088) (lf 15101272225) (lf 15101272225)) (node (lf 85770967367708) (lf 891817192172601406) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 8117414157133615939724) (lf 105565599039546) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305052832) (lf 1103473178908606496) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2007269) (lf 828750301761896460) (lf 2007269) (lf 2007269)) (lf 125357211607104))) (node (node (node (lf 1237127) (lf 8486322014807327686684) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1035944469373567060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516682) (lf 138002266783818) (lf 119860593516682) (lf 119860593516682)) (node (lf 3293467) (lf 828753600967917590) (lf 3293467) (lf 3293467))) (node (node (lf 1450129) (lf 1117009267364134996) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 1130496974085505032) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 7010438362724686807048) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473749) (lf 101166076461092) (lf 3473749) (lf 3473749))) (node (node (lf 50029725442067) (lf 8486340043499488362550) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 1130534358286712852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 8781505937789120135176) (lf 57731273252903) (lf 57731273252903)) (node (lf 123156845821963) (lf 118759604682840) (lf 123156845821963) (lf 123156845821963))) (node (node (lf 12819112095) (lf 1026943872825819194) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 137999447556128) (lf 14161633475) (lf 14161633475)) (node (lf 136356019617974) (lf 7453250294686092181516) (lf 136356019617974) (lf 136356019617974)) (lf 116554004594699)))) (node (node (node (node (lf 1106053) (lf 1008926172627337306) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 8486457142587358347328) (lf 12953329821) (lf 12953329821)) (node (lf 56630151028807) (lf 1130500274633703462) (lf 56630151028807) (lf 56630151028807)) (node (lf 210014640652350) (lf 675621314945531924) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1117012562409111638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695945) (lf 1130514570432561222) (lf 1695945) (lf 1695945)) (node (lf 3178801) (lf 7231844337501482516506) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670547) (lf 981886979388424244) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1103464381473275916) (lf 1499191) (lf 1499191)) (node (lf 6107521051) (lf 7231844327605877866504) (lf 6107521051) (lf 6107521051)) (node (lf 3309929) (lf 7969849215037097885734) (lf 3309929) (lf 3309929))) (node (node (lf 8043618171440365453450) (lf 8486457137089800208438) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372719) (lf 1130514567211335702) (lf 106115691372719) (lf 106115691372719)) (node (lf 1648378493358686254) (lf 828743704692031500) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 100064618528822) (lf 1071965570348154950) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1130507971483648042) (lf 48933166964805) (lf 48933166964805)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 1035953269090598940) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 1117018066544164954) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 981901281160872082) (lf 5460866824533992112136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244351) (lf 738678306798600224) (lf 3244351) (lf 3244351))) (node (node (lf 10805764245) (lf 1117002666804314164) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 1103490769752735756) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305367) (lf 7231871349203642138632) (lf 6510305367) (lf 6510305367)) (node (lf 3219847) (lf 855785096081817648) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 1035953270835429430) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421881) (lf 138001058578458) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439)) (lf 12482723851))) (node (node (node (lf 11074117765) (lf 1116987276057837596) (lf 11074117765) (lf 11074117765)) (node (lf 125355869642884) (lf 1026943873765343304) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512009) (lf 1130514568956166192) (lf 13490512009) (lf 13490512009)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 12483657786) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1103463281693196296) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 6124985639985762959368) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3424585) (lf 7010510435711887654948) (lf 3424585) (lf 3424585))) (node (node (lf 12416458889) (lf 15033172020) (lf 12416458889) (lf 12416458889)) (node (lf 34638576050203) (lf 1130494775867523092) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 855785093397463048) (lf 15369789635) (lf 15369789635)) (node (lf 1035913685531148316) (lf 1071961177267748926) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 2214846491) (lf 109963645616186) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 134702523744288) (lf 4765294659) (lf 4765294659)) (node (lf 8121147495) (lf 7453205258689818394636) (lf 8121147495) (lf 8121147495)) (lf 12886040640))) (node (node (node (lf 4899086345) (lf 837755298369716252) (lf 4899086345) (lf 4899086345)) (node (lf 3288653833) (lf 1026940576035717204) (lf 3288653833) (lf 3288653833)) (node (lf 5033730061) (lf 134706147819630) (lf 5033730061) (lf 5033730061)) (node (lf 3522845) (lf 747680008495218710) (lf 3522845) (lf 3522845))) (node (node (lf 1812127763) (lf 126455380754518) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1103486371437723656) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584173128) (lf 675614717875765256) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3227993) (lf 7010528451209908797478) (lf 3227993) (lf 3227993))) (node (node (lf 85232590831888008332066826) (lf 864791189785149494) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 1130491477466808342) (lf 12685107373) (lf 12685107373)) (node (lf 131407143526567) (lf 882780300735184904) (lf 131407143526567) (lf 131407143526567)) (node (lf 1409163) (lf 7969876249829001691198) (lf 1409163) (lf 1409163))) (node (node (lf 855771900802187414) (lf 15302344762) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5704851525) (lf 1103475378200330276) (lf 5704851525) (lf 5704851525)) (node (lf 206716307161176) (lf 792710507210866700) (lf 206716307161176) (lf 206716307161176)) (lf 1035944471856726100)))) (node (node (node (node (lf 1597573) (lf 14630871130) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 1008911876090413120) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1103489671985922086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3219847) (lf 828747003763834900) (lf 3219847) (lf 3219847))) (node (node (lf 774698310208405636) (lf 125354795253788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 837765199679471754) (lf 1117015860944044118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1646737) (lf 1103512763877933126) (lf 1646737) (lf 1646737)) (node (lf 3391797) (lf 828753601236353050) (lf 3391797) (lf 3391797))) (node (node (lf 117108525670533) (lf 954868679756480564) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 1130491476795719692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020867820241098) (lf 6125057697579801018376) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3359091) (lf 7969885243834116915238) (lf 3359091) (lf 3359091))) (node (node (lf 18143888236557) (lf 125356540084278) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084410014100092207262) (lf 137998776467478) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1958065) (lf 7453151215494289850380) (lf 1958065) (lf 1958065)) (lf 1116992772475125814))) (node (node (node (lf 4630585349) (lf 16643981323) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8486457146985404858440) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103492970789290026) (lf 48933166964745) (lf 48933166964745)) (node (lf 3178765) (lf 6494001592850987663380) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 136349911810076) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 1035953273654001760) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 6051162634893771505672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3408193) (lf 7305658338692754096160) (lf 3408193) (lf 3408193))) (node (node (lf 10805764233) (lf 125358553333812) (lf 10805764233) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 134699570495500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745551) (lf 747672311913824264) (lf 745551) (lf 745551)) (node (lf 3408255) (lf 7969849220534656024624) (lf 3408255) (lf 3408255))) (node (node (lf 121506840682645) (lf 136351656640566) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 1130514567479771162) (lf 106115691389089) (lf 106115691389089)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419)) (lf 954868683447631936))) (node (node (node (lf 13221798021) (lf 1035913683047710748) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1035953272043389000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 138000521297968) (lf 119310502109321) (lf 119310502109321)) (node (lf 3227927) (lf 891794097059708948) (lf 3227927) (lf 3227927))) (node (node (lf 10805715085) (lf 125357211877440) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 1130488177992351752) (lf 12819226791) (lf 12819226791)) (node (lf 5839052823) (lf 7231790284410349322248) (lf 5839052823) (lf 5839052823)) (node (lf 3195211) (lf 828759099465662500) (lf 3195211) (lf 3195211))) (node (node (lf 828750302433935496) (lf 15435874356) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1414164371814563866) (lf 1103486372243030036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 972878683709308936) (lf 125909316706469) (lf 125909316706469)) (node (lf 1116978478823964700) (lf 107764488405060) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 1103489671583268896) (lf 6644392003) (lf 6644392003)) (node (lf 974935) (lf 6494001588452941152268) (lf 974935) (lf 974935)) (lf 125357748445256))) (node (node (node (lf 900799099506311300) (lf 102265050841116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046832165) (lf 8486511196778003169364) (lf 7046832165) (lf 7046832165)) (node (lf 647243) (lf 1130512370872401982) (lf 647243) (lf 647243)) (node (lf 3277089) (lf 7305766419586253045782) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 1117012565899018330) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1103490769484300296) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493385) (lf 6493947543058389352456) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391835) (lf 7305703377987562766374) (lf 3391835) (lf 3391835))) (node (node (lf 102815008792731) (lf 8486367065097252634678) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 8781541966586139164680) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 109960223064116) (lf 8781541996272953114686) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 53330676293649) (lf 7822320312737077985344) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377215173) (lf 1103486373316771876) (lf 125908377215173) (lf 125908377215173)) (node (lf 1121531563521802424) (lf 7305766414088694906892) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 119856096297046))))))
set_option maxRecDepth 524288 in
private def p33549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31246308087057a23dc0ea81f503e607bc5d18bc917e240f403380db015e408c5b78c30a0ab0eac18b83a096df036c13b8b1118f22dbc82b48f7a09e23dc0cd805720aa411e045809c96df055c0a88bf1033a2dba811c07105be08c4811826691ef413c1d182ab18c2411c58888f704ee408c618507383be0492828c1ad20c923de47b8bf10c0a41441d0504791ee2fc40ab8c7891ef413c1d182ab18c2411c06d907305be30c4034907b1622420418b8c79065205745d18cb111ee049432d861b0cf2151c1015081a0e60b7c6188069209e0e8c1558c6101b6411c1538c49057a021c30283a10756080433c861b0c9240f4057507ba09e0e8c83982df18620aac13b8c60a0e707e482783a30556182430283a9074a0d2c1e9504fa0e602ec8275073968a0e8c83c906f17e2034c16a808320f63124839904f018207d40f98ba31792067c07b8067207a411c82b80af058a30c41338317024a196c32e861b0c3e19e433482030a7205da827c3a320f20b54302904ea0e70e8c83c82d50c0a41cc827d04f074941ce5a283a320f241bc5f8802f20a62f240cf907b1892182415b823118620b14034803301a6411c0418603019207d42398ba3195a40f407b851720e541fe39b8668a0f72d141d1907920de2fc4069904705aa020c302860305420a7c609802f0066010c8298bc9033e025431f861b0cce41ec1d280c903ea11cc5d18cad01ee41f628b8176a0f70e8c82790798c12181415a82b9011e0b6c83a50558746182430280b1016a02dc1d282f320aa0ad483bc2b920eb08cc14f50558746181405a80b7074a0bcc63090370c12037c06e83d320aa2c42364c7350d9141ce0bb80af0cd241c639b864aa0df07bc30282d520db0f041d2506b8cf2080a82bc0f700ce415a834c201015e419e8218678a0cb18143019063811a0652830c6090c0a0e8482fc3a905aa0f4a81cc5c30b6e01bc03883452071417605a82faa0b718140f783bf0749416607b80af20af1924325864d0c36187c31086790cd2197c10181770a6e049a82ac32704ee30c2829c1f3204d412e33087190d09410632d87350c6923c639b86568747412c63c83bd18c223c41d1860504a2304c1388c3120820c9c1d4504b91e2181482083a491e3412c478504187460b7c16a8c3118c209c41288c1291e3180c3b680b503ea07cc0f78ba3208232b47ef8ca109be23c2828c3bf18f1413e1de8c7884af1814047825691ef03c407b88f6a09b189c343504b8c0602ec06481f31792145c2378caca08b1814301904484af0b6c14d425184a2007412b50498c0a0ca41df83a0a08f0754302860303ae07645e48ba3109f023482243a3874640e4427504582020662821c7350c9141065e48bf12082182430386030a2e21340e781cd00aa027a820c19b033a067c5b78b45207f015404d503d8c06120c23f903b99423f7c65650398c0a030406183a8909f213c16a85a0909f0e8c30283a1075207cc0f7884f162231e41de8c6104ee09f461890311825213e63c8bf117921824303815d02a232c42a88b6f039a151c0ce884ea06f181481ac0b5016e0ea2819c07105be40c611882668bf70f4c1d243a3874616fc2d785630ac217ec22d88e88bf7017c8188cb50b7e16dc2208ca11f86408c2bf43a3874617ea818cfc1162140be03983e1085d40b600f902b8066093a814c0531f8123de8138bc88bf716dc2d785fb121d0e8e1d188f6a04f18143019025811a066247bd023196216fc2db8ba3196a15fc26d858b11ed3ee62ea8fb8a0470c9c63c43a3865231e21d0c3a3018e0e82356c60505c6167406483a48c6712342ce46318c621ab2315c35d0d5e1ac4319862b0d3a1c9c354830f0bea09d418e5001a0021aba810c23b047a172a80fc5cd0a0a17ea317c62f0e6140762e886109ffb3ff4357501b8e52406639c869e8c5b1cac31686c1075d405e17283aea02b03b411350138bd640462e6834f0bf9403e2e6834f0bfd40362f585cd069a17fa805c2370069402631986bca00f1af4353c73d0d4d40162888ffaa007046c0e646a18d420ec431686c08e771cec800c73d0d393ffe33986ed8e5a1bb2380c7010e221ad237ec6e90e7a1bf27fec73d0e4d3fee2e685fa9ff318141b6836f06160a627fbc72d0d413fd617c82f101993fce1be86109fe30b6c14b4fef85b20a62386c72b0e5a1c327f6c5cf0ac13fae2f0838906393fa62728fe7894e12fa7f2c01b006210227f1c23504663f727f0c36d1fba023c11982db05313f7e048848f07d211ca1b8c60506ee0dc27eec60506e13f6e1bd86109fb301cc2154fd78d9e3f5638c86609fa702fc0628034846f08d411b85ca9fa301cc247842a9f9f01cc2fd85e908653f3601881208c0317343004fcb818e089a7e4c06d01ce01fa7e3c54d0c213f1628b8b0488d702441f1846a9f87122c039844f07c210b27e0c06d01d2117403f4fbf80da122c22b842c88d712242354fbd8916115c2154fbb86fe184224ec495093a03327dcc5f51f6f185c7dac7271f671cf439d4fb18212064a7d7c5c50b76160c2be82e104cd3eb62c784f50bf13eae2ed85f6895f12bc25880349f5317dc2d2830e9f4f0c0c1c2835a9f3f13a47cf4fa59f4a13ac2768a049f4b280427a8a1e9f473e8c4c284f513393e8e27584ed130d3e865138a3309d228327cfc4190895) (ReplayFast.packedGroup 6 0x1cf434e86bd061e0ebc13f8c88a1ff1cb439550fd97721db45c650fba0de41e287cc7390dd543de1808310a13f0a7c61b4c758756181484f8c74a1eb181446b838711c143c65d78bb90b8616dc3028b7306920c6c4b8909f871a0e1c4c05045a0120d7232bc65720130ebc80486ae98eb0e244b848dd86020c3a46dcc810902322a421c1f307511db60f890448ed70234301860501f606cc0cb465786060e341ae46338cae1cdc31b425785ca095c30f8843183609e463a42e99f8a2b7a12bc60505c6095c1d28843207218cc30482e507a619442cc80e50c0603343b6853d0ed5095e171884304ae0b943048605019207540f981f503de167484383d3213e15ec1d0831711b631ac24182e705d22e245db84df01ee435a46dc60311ba14f446d50d9891a0332859c48308fe436281fc60503ea0ca41d44b4181ba42ca46cc0fb20a5210e17288d90c360b8c82d83830c12181c87790ed03e6210c0e6811902a20b9430d8b41207e09f4586503f985a0b8c87680c1064e099c1188c0e968309fc1418aeb15ce08c412748438b2618145a08843108a215c1808fb90baa09fc30b873b061d2d0605a80bb21e2054481f8b4121ea067c571828317dd43d656f90f385062f1a5a0cad505062d0281fc0b5017640fa878c0a121d343a48788b15033a2c6a878c1a3033e2d2a874cb4f174e068458f48d98706182430390e10b260b8c82d90e902a243bc87681f3039a236487950ed8c0a43b246cc5930706180c302827121e223fc46c88c902e243aa879c85721e309e47dc50ef8c0a0d441a783a0a1db0ea41a583a4a1d70c0480050e984ee09e458650e7a1862dcc0eb8b76a1cb049407b80f316951656034864f0d0a02bc2ca825ea0e30a2c05790710d19438e39a868aa1c30b942d050df8c0631047ef8c3ca1bb08bc2b8825ea1ab036406a8ad4a09309c413b8ae696af19f431cc7250c7118863018b051fbe2c0230dc3a30586187c30290db0c42424c30d81f5208a0ca48248baf07422f441d581d7028a04ec5758b5700ca0674834461b8c3e424c3108b7f03ce186a849c605010202140438baf182a07cc849462181b643545e8461b8c3e2dfc86980670746436c1618605015e1924326861b0c4219e432f90dd17a20efc1d083170249437686980670c0a0494093831707420eac29d8206a1b7180c240848521b3309c7ef8c22a1af019c05790950255435606c815715d5434e07880f721a54006187900106b932762b685711939434e8298baea1a303241d450cf8c064336048846ea197036c06c8ae2a1930c3c863d01b0be94316045809ea18707640ef8ba6a183136c54a50bf8c0a170c2db81ef20b60d141d450bd984e15c464b50bb8e6e190285cc05701351a0634090b78e6e1a3285ac21f07a542ce045804d013542c63048607027e42be09c81cca15b1824303804d009e0742851c489214542ae2408485192d18a636980af0c52194a854c64d015d429e39286cc8d0f1a1c38386d0a14b01a40358c22a147022c850c60308dd427e30486050b8616dc1a283d30741427662a909787b6137c2125093a04e0b6c848c02f053d42363018481090a315c7ef8c54a09f0f6c28b8466a08b0234822461fa09e41e412b83a30c3e30d41d1904f0c3e0b7c3048605010e423484983d307420e9418b833903aa07cc8485093a11a0e8c827861f20f20b7c30281ef074a0ea419c8b2f171201c484981df00ce03541d582c9010e1ddc07680cd08f6189a849cbb7042e4192846c3a3209e187c62650838122213624480cc8c3f41e412b82df00e2182430386050c060c9c82d83a904ce02ec06481d503e600cc11481cf08e6420c30f8bd517662cac4268c568c3f019c843908d0c3e0b0c5f38b3b177e036c0cf848720b142363048607039e180c5948bb117a63104426c19f0a2e2132841c0bb2105413e16f8071209e08c484682df07461824302909303aa07d40f981ef07a60e8418b9096a137425405746258c4a02ba84cc7250cbd425e04588f7210e3134848c2c317122f645db806701ee036c0929091212b197c392864c8c4b189432746518ca22bd2849c2df0bf6413c118808b00e20334134869b8b7e16dc245857c8ca30a0c63a4627815e194417586270d35422e0f181e716e5421e04280871761413e8279086a1131cd432d508785be18141d4832721120134843504fa09e182416f808b11ee0ac403883a30c0e16fc2db80b503aa07d40f981ef2116021c164909304ce09a41939085009a01fc04d81cd022600d4213857ca1272fe45bd8bab179a036c24390590116066c0ce809b00aa2d4a82cc06720b1410e05790430c6942465c48067090e02ba847c2df00e242361938266a1170b7c0388267064e30d2336c7190cd9187e16480870c06120447e828b0d1a187c32580af01b6145c5d350898c120b7c04588f7056218141d283a9064e17ec1e982170135421e5fe9085989a09f457a5083805e414c0198603019207d42398b73172e145c47e504f8c120b7c04588f70562413a2fdc6090c0a02d406f85faa09f00745b7c08b01c6027a47bc60521090e8e30486050746413c04588f716de0b7c84182b1210b08e414f508396de408c63c50818ad2109283dc6c90cf1408e30283bd064e0e825b7c8f7182630c413a8cb48c4b1894330812491ef413c1d182a70556)) (q (ReplayFast.packedGroup 6 0xa8414e508f85c21682842c2f505694026118908e97870194068809500f218e43214b7b81ee04925a9c35705111a26075868896971814375472b80e24472375c1f305aa0e92344c1eb204e008c017876d011a170c2db906f16f60d22142c0870511065603a85c30b6e18ac345876d210a44ac5a9910f223243cc5a5834b0d120a141a481f3222e065434fc27b182d0a1631590850d1644ac5a9910f223243cc03a8b4b06961a2486182530b5e16fc2b085d50eda0234302825900e20a142c7869f0bee13840b080fb006a0fec4eb8a0b178624d234fc7290e561ce4396869f0dd61b0489683af07ea18141c3891b13ae0c3c18a83ff0b52043480489de850b195c142911b0e5d1a261418277185a195c5f783270e52322439c83ad0d3e44b20cac68b16a618ac8878075225644645a5876d0b8616dc88b81950692442c8764195a2562d4c315868b210a443c88c8609011a180c30281950c0e409c07d81d3054e03c403a8b4b069643cc32b87290e721a7c896872f0e3a1a243b6831700ca0964193828501b20b9c84d8b7717a62f7404381e5070e0494881828ca1370eb487e8c371f7207640928087090e426a896c605139e237449451198eda023430485c30b6e07ac8139051004643ec1a490f1056a03ac5bdc2d3019a09a434dc5990d352d4e895868b011a2d4c0f5902720a200bc88c4b53a10a1a2c3b68b7b22560234315831700ca01d430485c30b6e43cc5a58bcd0baa035c0ec912d0692096487882b705621dac172816116a6138401d80f30bee0494397865b0e3a1cd43448635050a163c03c512d8c1207cc87682db05aa0ac2895d0850d1618ac03a912b225a2d2c1a5912f064e07cc8768bf505aa09dc5fc5131a04e03ec0e9512d8d164214895808d0c56180c30281eb032a2ff410b912d225f43d4600512da0de0c9c5fc827717e944ae345862b2186093c887c76d0b8616dc017823120a60d22861c08d0c12181c30186050036016c02b8197033207ac0e95085a21e42148615125870e0eba842c68b011a09140f59051204e00bc88c860500ea18ac3b69085118e235c5e1834b11c1443e122868b0eda023431580750c0a43cc0f5902720a200bc842910f2232235c4878bc3069a238288cc6090c0a0ae415b82d1053d42162e185b7068641bc84250f38d1618ac03a90f316960d3c4b050f38c561a2c03a8b4b069e0d2c3028a3713fa2f0e1c38bc2a1870a04315868b00ea2d2c32b872b0e5a1b0413e8245069616bc2df860521860ebc1c3856313ed43c63029124a1cb16fc2d78562a18716bc2df85631469402625f84e102c12f0e18090eb06ba09f48044b4b8eda170c2db815f11b20d0a358c7390d611a5e03280d703b2080409290990cf91a2e34b8b4b0d162f0c56f468b8d1643cc5d9468b8d2e2d2c3458bc382a6052c09c8bc3174e2dcc822c60722311a2e56f868b0d2e2d2c0aa8bb68d172f0c822868a975701cc24583e108551a2e3458bc68c8f1a4c383864696372eac47bc0e105560bea345c0650d2e2d2c3158317050209ec5db8bab175e016c118832d064e093c5b98bb9029a0aac15090c3174e2c6c5d8908701ae00e416380790c6a1cd432d868b024a003c14546978c560c5c0868bb706961a5c0a0815702b62dcc56f8bc300ce00ec47b8bb921e20794872865b0e6a18d48798bb301d60b4c17d904500f2034458d82ab17560a045e3504588922f1a47bc32720de448a34bcbb70c562e9c34b81db21ce0ca45dc46978d2e2ecc3048607021a07345db862b0696411487490b91756022c18b912d177244bc19682d316e623dc03390e51762421c33082c7045a1c64895512f8c562edc1a58baf21e209cc0a28adea25b1a5c5d986090c0e04340e68bb70c560d2c82290e921722eac0708317064e0ca416a8baf16e60bec034822b21ca0a8c3308bb1210e1c64162912b8d220a2a822c60510c2221443f8301070e411234bc6090c0e04340e68ba70c562edc1a586050d2e2184442887f075a43ac5dc8271064e2eba34bcba70c12181c08681cd0c562edc1a585af0b8243a4045869709a244ac1d68bb90652058402680dd013944ae89589288d2f04345d380db0c562edc18b814902ba2dcc8738adf00ce439413b865b175e1cd4193869717720b041d682eaa257043c50c50b98116038415590b8a253085c0e65127a1fe1b02892c23905b20a7a891cbaf04ee2eca890c6151745447e1698266a2371c743445061803601340e981968c5718ac88d838d20c118be31786f0a23b0b4c818462b8c56446e3018605220b44144f651158c0a0ef41d051058a7a279a315c62b20c3180c88289aca003268c29d89b28caf17542fa462b8cae0c0c88a82450c564004494462ba22a18ac6329061176e07bc837905320a200bc00d9079049d418683081f3176d442e17185a08c5717843018351221618ac3575117811a180c3028199032a1824303802f003603ec88b824ea233151c26d85511539445e15581d28c37186c60b46ff8e721bfa88ac5af0b7e158c3019113956a444629e8aa2a21f180c357c9510a7a252a315c3030c55195e30283ab07421abc181835d0d661cb435586571fd6443613c8c88a217180c884cabd0a7a2aaa883c5db0bea0c7413c83aea20b14f44d15103a1321a3a880c5930b411abe30283ab0742244c180835d0d5e) (ReplayFast.packedGroup 6 0x421c16081d500ca02bc32587370cd203245de8c3d172a0d5c07b817b0a2e433c64b5031819202ec301848308fe452264acbf905ce0324063859d0af615a4818913921e6421c0ea8065192a2f4c5ee8bef17c60af40fa844109062ddc05784df223532565fc82e70192031c2ce857b0ad244e4879908703aa01940f681ef171a304c6448c7f0882137c241862908452fe617390f30c3e304c8189139210e075406480bb00ca180c5fc908117922fc489681ed174603dc81e80af0c96193439b87250cd21b340bd8517195a3f7c2398ca107aa0f8c26f841d08763252840c06522720b9c818861f21e6304c30a8bf9a1e6421c0ea8bdd177230dc0f68bf9171a02bc07b864b0e6e1a3436f90810a2e434e2338013051542060ea8bf9015e193439286cd0c0632048408fdf062e31fc26f90d6a17f0b9c8798c372272421c116828aa15742ac650847d1959424e32480aea0fb428c640503183f2303a609d14f058230da607c2e7227201d4607865120620cb419381f685cf304c8aa859f05cd304e173827704f6167c62f4bf98c0611fc2418c810d233f7c63f42e785ce07d43488ba7974e0b341678c1c974f30c41658c8a8d232e9c17381f5018e02ec30286911862322c5fc8c49053e08cc1398c1297f344e45e4808503aa019481e80af0c961cdc3468bcd86ae08bc144469185ce07d43488bcd2126031c13b827317f12f4628b8c56979b1a4489c907d22451a460ca82e703da41f43488bd104e62f32348c487174e07540328085015e41f432487350c7e0b9c0fa8615010a031c61b91190d222cca849c615183941f62438ba703aa019404280af0c961cdc34682e703ea021430a8c1d20fa0a2a4b3c6030c0a259c5ee4ba785ce07b40fa9139018e180c30280d701b203445d38bdd17aa2c7c88c90a317a6259e5f386b986ae1a1628b89ec85cf0b9c3428b7e8d6f03642cf8b848d0b09ec5cf438f818e02ec3028229045e0a7c5c042e78b8616dc09182e70d0a424c85f838306920e3a2cac61518910e3e89c827b178e09ec139827706360b2c0ea80c9018e0194042896717aa44f45e6822f06ae0e3c35b86b90e4a1c64341859504be455c5f8496784e609dc18d80c712ce0d5c5fc90d3079225e40b8853910ca08344bd50d3986a426c5fe49678c0618144b38968a127424c85fc68505ce048c063827b191242fc5f750b38e721c842d550938d0a048c2e185b707060d2418d9141070e259e302853d12cd1a1617381232272032406380bb0c06170c2db8605175e2f4485f8349183a1a145928517184e3f7c2398c230066137c14f8c1506ae2fd61c48966964b0e248a0468585ce2f4485980c7024642fc60e85c30b6e0d2489c8baf010a075406480bb00ca180c3028685182a0a7c14d803308e6309c28b897905ea305c06c82c10c4d25e6301860512f20e344e3468585ce2f440638123217e307489c8baf0c0618141ab86850d2f271c29e89c48d0b031c09182e717a242fc60e82c721661a1460b83c918351a1689c8baf010a075403280d90c4d0b9e5fa868522b20b9c18b911518350b9e8ac82e717ea1a1485990d3212644e45d780d703aa031c0328b7b0d2e19840cf8719164a193c88c80af182a0b242cf8c30a2b32fd43429155a13e305a850c3e109961022342c68504ee415e13d8c5e8d0b1a1418b911520ae09cc5fe5057a2722edc04280d703aa032405d806521362cbc61a9057058a02bc23f90a118dd44fe17a83cea13f0a0c61642e78c0a0eac173831707422fd283ec0c701761814114822f213d2fd60fc8123227207da58dc5450945196e0ce819f16c22ccc02a809c85cf035c89c81d500ca2c6c3428baf010a2dec32d86610e6a1c6431f864f216602bc1738bf5050230b2173d139175e021406b82e7182e42e4592869180724552342d1390d0a09ec5e3468583aa09dc06b8065010a2dec33087190c9e1a14348827320f91a46348913ea2af15a42ce513f84e609ec89f5155833e02528a9cc492136304a348c06503aa2dec33087190d22021411782c5051541f60ea80c9018e2fe411782c5015e097c84685690b3a318258dc3ab03f244e43048607039e454c58d80850c12181c0fc9139039e01940ea8b1b16f6197c392866b01ee066c83e9154963744e4063827704e62c6a8aac1f922a92c6e58d8bb2a2ab18243039139039e031c13b827322aa302447b8c56a2ab032405d90a0a2a744e40cd81d5019202ec0328603175e021407b8b7b0cbe1c9433581770a2e11bc6135151810e020c0448b29214631028a7c2c7057a313a8a6c57b0b39452e032803f088e01e2859c603216545262378c96a28f0b3c62450818192031c06080bb0c0632047ef847318fe00cc1ea84df210209ba818c0c7018240c2607c27d0506303a8a2c56904d1450e243903ca283180c302838712d144fe607909b188d2f365e9909b179944f606b8beea27709ec6445067815e419c103513982d6065289bc47f015d44d630282d5108544ce84c866a98eb31d44e750758e0e1a4a5fcc60517f230cc0479074a25f0ca488a512da25a2f2284dc233213544b61ab8c48a25708cc15a511b8ca6108c369c6bb0da54466045860505460a6a88bc057054e443e119824ea217192c057510398660d5c62750f3811e43c2861d12707692cbe0cd819f21722cba84dc605011e))) (q (q (ReplayFast.packedGroup 6 0x5bc237c091091211ba30dc61b1835303e0488603181d31ae24490ce981f12240778c0f08e5311e1d18c8a82df145c0b78c4719020b7c16a8c6a988f145c62386b682df311c28b8cad02de3104164914303c60214032903b015e035c06c8be718ae41bc30a8c80a077311c28b81e302da0194302864d0e4a197c35b8c8107520e9418b904f2076309a0b7c5170c0a05ba827c27718de0ef462b503d8922433a81dc33916f6325a811c28319112cae06c80d1165531ae62b8277184d311e28b848d219e167c62b8283195130ee1418c4697471814047829f004a1824302808f05360a7c0668233174505be04790f102dd303e01380cc9747038c15c42e78c0a023c16e829f0066180c2488472851f12342df85b7011e43c416e81798b0616720b7c29f184e08cc1398c0882db06540bc86030c0a27b40b6817902de07bc0f6860306ae2e3414790c119090a3e0b781ef01920a3c0b68357174631fa0b6c0c701920b9c0b680d9051e2e440b781ef17a343cc5fc4b91a29a167c62a417982da0344147816f03de03640b9817917212e8e05a84550cb7153c251428f82de07bc0f682e721e6180c302828f0cb62fe44b38b9f86ae27b258fc4df1745259e30191228cb70a3c0b781ef02da034432d89670a2e1ada4b3c61521462d1235bc6151959196e599851720f90a3e0b781ed03de05b406c82e721e6180c30286b7051e167c881842b89be2782147c16d01b203440bcc59f1656428c5e8416f82da036406b82e717aa05bc8118bd882df05b406b80d1163e428c17390f312ce2f4a0b6c19502da2e7c89c82e721e6421c0ea80c9018e01940b7817903da07bc61d9031015e192c39b86690d1a1b7c215914d0c0610ac7ef8bf9051e03dc0bd835721a63202215cb95187a31fc07b835702f50a3e5c68b97051e119a0bcc2e721e605e460780c7019205b461d83a305922e7c8118c3482f3303c1738b9f02da40c40b7913921e6421c0ea8065015e05e4811865b0c063f7c89c82e721e6421c0ea8065015e192c39b86df0c921cd431a816f0856119c637442b8192030403283d5000e10ac21a80788cb705b463541798c961cdc36f868d0cd2421c0ea86030cb605e40bb801117f20d5c63f8fdf08ce320232dc1d5016a02ec0cd8bf92076185432d8bdca077322c144c35702f6003c1444bf98b2a30da329c653015d05be0b6816f03de2fe264bc517172d2e2628b8b88992b2e8c2408b96987730ec16382c918fe45346454c3ba1e630dc61e914d192d0a3664b8c9482df0a3417390f302da05bc89c8c3b03ee40ec1d182c9173e40c484381d50c06145c81e8fdf17ce41645cb503d82da44e417390f3210e07545f1905917290a360b8913905ce43cc8438b9f02da40c40ea806502de30ec0fb903b07460b24057864b0e6e1a34146503b973e0b9c89c81f7204605b406480c7229a31aa61dc16d187540c62cf9142987707d45fccc0f02e62e4628b86151713180c81d41738c0631fc7ef8517190105be28b90de82db0654301817302da18144f68173209e120c607913905ce43cc84381d500ca07dc1d1816f015e0b2461d80f7170105be0b78173172105be0b9904f0906303c0b78c3b171105ce82790310c0607bc8408b8d09be320428b8a9482db05b48278483181e44e417390f3210e0754032817317f202bc30181f722360e8a5fcd04f20622e7c89c82e721e6421c0ea864b0e6e19a40bb80f717f22e320b9c16d209e120c607913905ce43cc84381d500ca05cc5c88c3b015d325661b82c9191530ee17390f32272075406480bb00ca180c0fb83a305922e0426f8517207a310433084730e320f541f186cf083a10ec61d4b918c9a1c9432f86490e6a19e48278b9f05ce44e40ea80650c0a07dc8118bd91722080482a8b7a9723413c24182e70192031c06080bb0c06145c5cb8473192a0f8c5c8504fa062120c607913905ce43cc84381d500ca07d461b8c8b059202bc32587370dbe42048278c80a10344e417390f3210e120c0ea80652062303c6458c37059202bc06480c7018202ec3018473192a0f8c63e416da062180c0b8816d210207b40f79123a17e2e32840cc0f21020e8c0fa82e721e6180c5c4911b85922e0485fc4df15292e2684081f5173e0b9c8118483227243cc84381d500ca02bc32687250cbe2e2426f903ca103066c8188483181e2e7c89c82e721e6421c0ea8065186e322c5ee82c9033e02bc599864b21721cdc600868d217d0a3689c82e721e6421c146503d80ca049a59dc0c9016a02ec301846f013a145c59d503185ce43cc6078595181e065489c82e721e6421c24181d500ca325c057864b0e6e1a341ab8289181e0b9c20980c7018208a42df85b70afa09a264bc2c7228d325632687250d9a0f5401980650876451420f4c0f8b3e2e7a5fcd02317112e7e173913903aa03240638065173e2ecc5fc8c4f03ea187c5c2859d229a03dc2b48c5f18aa110424184df024e3f5c2114bf985ce2e7c06480c70176180c5fc908d18c2453462a847d08de315a5fcc2e721e62e7c61982c722722ecc1ab908703aa0194057864b0e6e1a34146428f858e0d5c009828e973f44e417390f3210e075406480c7017601943018bf90b3a15a42bd8c950582303c0f69031015e193439286cd192e0a0c5cf909709be32a421283d508e5325e89c82e721e6) (ReplayFast.packedGroup 6 0x2cac07385b71666170c1a4801d1336145c03f849d071a30da4cdc5b70b7e161c301899b1862308c61685170ad626aa4cdc6030a2e26ac4cd8c9d163e3282599c59f0c0a1a1404782d1053e21d4595c16d13d718545884875805e00942e185b7028a0d0409a468582da167c3458b7b10ea1a1457c80e718ca055c0b9c16d15f2104c039860302e6115c03f804f009a42b487488aa8d0b1adc1ab86030c0a1a1243ac59f0d1621d464087ad8a2e1eb243ac5b70b3e16fc2c38b7b0d16170c59583490c0a0d5c43a8c27172e32b485e831b12dd21d65bd859f13d61a2a431c863071221d24b4c5c30b6e0d240b686030c0a2bac56e8af905d225a2595cb7b0d162e4409f8b7b0b3e1a2c5d184131722180c5c48bdd02e6115c8588b2b1156067c5994b898d1618541ab84130c0618145f88b8908ae42c45958879168b067c5a24ba3972204fc2db85bf0b0e2e4430486070c0a2e8c60e8c7f188e44f42b889fb02e242bc45e4ba38d6e27ae30a85b70b7e161c650851713d52e7e0a28c6e93d7180c30283570c2a434c4f54b9182da180c3028af906ae0ba44f64b7b8b3e2fe25a5d0af01392cae02680e700de01fa592c51718dd271e5a59135077a0d124bcc47b08fa415463f4691875a08020cad14f182630ca0b6c16d032919462458bbc8c370c6c31243a38d9218d2144c08d212206620b7cc41213630220b6c16d0512033c06b80d902de0e8c5958bd50116125430f9057182d1256171848d20b642021d1c16f0512035c5d3416f851203641d18651010a05bc14480a7092a05b434882d300e22ff488c8c0f1902450437087250d9a035c4b383db17ba019403b841d0286136464244958c360d5c0b6816f0512033c34886050c061ec483e828902de180c302807713aa125461b46918d22446a3d6cc1d188e180c2df85b70b0e31fc2b88ab88d2318541d18c31074609ec65a466982820d2230dc28901b20e8c30d8651989e1854630461b85120344867828901a20e8c30a8c4887470a2406c80cf02de05b43018605091a167c30d8b2b189e022c1ab87ad019a0b8460b828901b2415a146d07f0d950a2614682890cd219441d1861f0d2209dc86d46518ca219a6144866922851a361d689c68cd31a34144847b0cd2415481e897918fe11f4640497982de180c3028b9e8d3f2c944bc468d85121a348a14691a11a3182346c289051a05b4346848308fe437a346c47b2075186e81d8c3285130a3434f82890d1a187c30d468d8512194634f816d00ea181417183a90cd20c9c32846698d3e427c13b869e8513078c04280650d3e0a3434890f3182602bc32587370d1a19a45bd902302de02141444b7ba1e630ea348c691051a1682348c1e30d3e0a34348914f17211a46246869f051a2dec3484b9182de021403280af0c961cdc334868d04ee0a2460e469f851a05bc0b686030c0a2f6434f861f182e2e4462a848b174630cc4f6835904f609cc62690ef12a22af41878c158baa431a5d1c2db17452e4630f8c172276318234fcbd9051a12341718c5f182a2e4434f4c1582da0b8c246859d0c0a0ea42df85b70826160c1938c4c97b30a342d0828d091a05bc0b686030c0a40ec88189ec92d30d5c18d89688c3709dc30d4b7b82da40ea348c27718290a360b682e50d220b4c146847b16f62e448a14b7b85a6104c607859f21550a360f1869105a643cc038816f02da180c302828d225a0ea418b833917b202140328c3d217e0b24057864d0e4a197c2458b7aa25b0a3434882d300e205bc0b6912d17f91b7e30186050dbd44b685f86152233122c63f50bf891a122c6504c3d891630f2146c16f051a167c1d190bf051a1a440b682d30c0a0ea419c90f302de02140328b81181e0b245cb80af228244b432550bf8c0642fa146c69105a643cc0b7808502da01942cf828c8dbf0d5c3d88bcc851b0a34057864b0e6e1b7c88c8c0f2282320288cc16f0c0618145cf911896f72dec5ca514187b6119a89cc603152940e655890318a762a5261bc6030c0a27a429d89e0965f0bd404f4691a0621a440b78b2f0c0a0b540b683a5077a40e45fec60317b303bc40f80cc979b03bc0664b2f83c62cba5d3c16d05aa18141d283bd20de2f62597c48d0d220e8c30282d502da0e941de8c1b02da1a4416a8605074a0ef41d5906f010a019416680af0c9209cc39a8bd917fa19e459782008d2305bc3018bcd174e167c46d913d0d212e9e5e680ef183a05bc042816d00ca078c89c859f174e02bc32587370d1a44f463f8073228203341688c37045e0a2a8a0c603103d44f66238c1d2277180c2df85b7082615c42c38ab8a2732f3460e808500ca1224245848d190231fc5d38c4707b615c4057864d0e4a1b3420f844119112f36818859f2272167c5d386151799413e0779122979b07840428065015e192c39b868d179a413a89cc615186144b639b86dea247023c16880cca23744ec60e51198c2a413a878c2f70199434e618856f1969433e5998c8b186d42560579095024d001e05786490c9a1cd439286350d9a01e4003841ca1830ce41d450a38c0611ce0488472a10340e4066507d80e20b4c0664c499892322c5a241798b7e16dc0bc505585c245320bcc2d702f1413e624808f21e230c41399152851f413c1478c3ca09f104c23e828f188140ee16e8ba299170b4488c416f8c06)) (q (ReplayFast.packedGroup 6 0x1c404686070c061814832819903a603c406e807f086a197c326869f0d6f049c33087190d9e3f0422b8be117c60f6420e469f89b62faa32fc07108f6033417084572155193604f9065033605bc879819502f2079403380890c9a036c1d690688c9b05bc8228c5a82f302240b790f3032a18241e7809f0eda2ddc5c283ad0fa61adc23e8c9502f22e52324c0890eda05b457890cb15ba2b8c03381e5075a1b7c56c80f308fe02bc324864d0e6a1c9433c865f040e049409383170a6e1a7a36fc6090ed60ad487a46cd89b6425235bc76d16ee2e140ed80db075a02bc32487350cf2081c2a38b9a8d1303cc092416f893a01c404f808d0c0618140b781eb033200bc344911e82df027c0b78c6502da2be45ee816b21fa05748228c8482df027c3b6816b0b8616dc0b78697868618aa0b7c49d02de039c04f842b00e2057403f876d0b3e115c89085bf0b6e15f434b904509b62f8c5f78bf10ad62a9a34bc615196119a6018840e8ca300c400d845d081915860b68af4893b027c3b685c30b6e0d240b5862a8857013c04686090c0e180c302906082e7019c0348b7e82df05b42cf89ea813f1a2c0b78c6502de19a404f416f813e05bc0b98157027e170c2db8343164a1a7a0b9c09f02de1274599416f82e60d5c24e816f21e605b430486030c0a2cac2b088d115ea0ac4118842a8ac305b47e2442b82da05e458082e100e2180c3028267065a2b74174842a893b027c2e185b70b3e05cc595813f02ae0d0c24e816f013e167c8798b2b0c12158432882b7009a03ac04582170139194607582d30ca20bea2b0c1570ac119461e480eb05a601c42e185b7027e0d0c107911f04da00ac34d907c8b5f07b406645958066103a2b0c0710b8616dc88e813f068505ce0b7809f02da43cc57781571869027e0b790f3210e05cc04f8c810b42313c5ee80db03ae05b457c90f3032a0b840bc897918fe01ac1ed80af0c9a1c94366848d0b3a15a4644841f087240a463e409f8c1205cc1e7816f21e6027c62b8be718820eb434b409f82de05cc30483cf0ca216543d6808b0d6e0d5c36f80e921e618242d785bf1f82158404f823104a52206097810a8f5b43cc3d64595a1e61652328c16f02e618241e786510d6d1b7e302804f009a42b4874887e8ca30b8424680e90c120f3c87980710f5a022c06681f70262194235bd0f302da18145778af113562b8a342c56b09ba2a820b9c16d0d0a2be464080e70a2e05cc63f8967028e321426c91388d0b1a142cf86b68d0b05bc2cf8b2b0d0a220416980710a2e1a7c19681f717a21b7c1ab8499186d220630a8c788d0b43cc3048607079a22040e786849103039c16980710b7e16dc026807f0696115c2be826c82f3124c82a416f82de05e45d78bb304f22f1a334c16d02ae2be20bcc17902de19a460e487585ba1672346c06d00a201fa334d10d189d1276302835718e905e643a817902da1a320bcc49d10ea05bc2e185b70a2e05e4334869e893b05bc30483cb093a21d40ab8b2a90eb127443a86b68d2f0d5c34b487582de127430483cf11022caa14dc08f0c12181483b829a893b05b443a849d0d1b26ec582449d82de1a3443a8b1f093a181416e808f053e08cc5bd48758d1a181416e808f053e08cc0b78875184e315c1388c0890eb05bc346808f05ba181414f8233004a00742df85b710ea02d4064859d168a25a45bd4b45806600940b685bf0b6e2bc47de858290eb182404782dd0c0a0a6c14f8233057200945a2887516f705b48248aea968b05b457880dd21b125a62c1845700fd1a360b7816d0d1a2c144b489bb82ae31ba4b4cc4106ae315c30483cf17ce0eb434bc6030c0a1a5a346c16f0d1a26ec24e8968966718240ab83ca92d305bc0b6896905d205040bc4b1f82da127457849bb8a2e05e40b6815715dd26ae1ab83ad139d027e158809e91b7193c057468d8c1205bc1e788810d1921d628b8609079e170c2db88749103170c2db851710eb05e434f814506911eb63048607056a073c3d683570a2e180c30288d08f5b180c6198b2917a6067c1d6851711011a360b686030c0a2bbc5788ae305d20d5c346449d8a2e055c0bcc6090b8616dc1a083cb0d3d05be345816f093a05e43d680b503da05ca3d6c1f702da2be40ab8c6482df170c2db87ad184e21d41a48b970636236c0b78ca891b718141ab897090eb1eb40b68b9f16091eb62e185b710ea167c0bc849d018e02ec30281ed1656115c85887ad003a013414f86848f5b02d4060807e8d0b180c302859506ae145c30a8879168a2fc20b7c27502dd05e624e8685190203240bc87ac8d0b127434280c902f21ada342c5c30b6e1a1443ac349093a07dc28b820f0d3d1a162db849d019205e430485c303da2cac0a28341079a194628b869e893b05b43028685011e0b4414f8025093a2b7c07380cd10ea104c3284875893a167c5e48baf1772170c2df85b70b0e2ef42b8887506922dcc18d89ba90eb12740b68adf028a2eda24ec6050d0a023c168829f004a266c3428287093a433c84d8c0100863074034859f11b6311c64080850c0a023c168829f045231fc1ed857110ea2e3407b80150c3a1cdc365909690eb05b443a8af8893b1814342808f05a20a7c012849d133703bc24580cc90eb1a14047860505a221d414f449d8b3e1adc3028685011e0b4414f80250b3e) (q (ReplayFast.packedGroup 6 0x10225bfc2d501d60f0417d4b7b80de07d40664b77877a0bea1e1c3c30c212dce1d283a706f22cca5b0c2d705f516be03785ae96a70bec5a7c0cb09452d2e0758fc709452d1600b9046967701548234b2581c2015c5924b33860a3f72597c37f056d2cae1ca80cc964b0aac8624b1f87ae107258cc0f902692c4602f8408839707d403781ca961b42ec33d4b0980261072582c33b066a172a580c6590c851db631c865921321db403c435b86020d6a57ec05d21412be62458fd895eb0c3c80c86bf075d2bc60938fd500292bbe24584a295d7071430842af855e1842573c0e3038e411a571c3e11fb12b7e1f0840895bb00cc2054ad98b9a184256ac127211219524f5c4df0255271e36e906a937712f408849ab804a093a4cdc355073d25e602b904692d3188c34e4967891602ba0e0c04d208d026e02b80df055e070404d48d180ae1f4e07190468f5b0f84206476d82221394093476b8382070c30843e787ce0f942e5473da0821b3239cc19b208d1cde353869c8e6b03b4251434789520fdc25f409d80aa06ec04e433f867e16f41a346878d0e107a0bcc1e902f11cb60f190588e4b01747e64723810e2d4a390c089228112560f784948e3f01ac86e471d88fe425a38dc08317851c662e68fce8e2f18147f047139f4a3e82344c1d90d111c46039899a85d305b4174470f80b6093a2fdc0b70bf501e6032807882eb02140ba428b810e0a2a0bbc08502ed05ee042817a884301ac210441f80d6107a04ac08301291076035841c884b01ac212442380d6108a12fc06904bd04ae033812a824f019c093412980ce04a2092c0670249119e04484668daf1cb436b46ab8e5a1aaa338c7390ce11bde39286f68cb31c9432c46dd8e6a424a30cc7350c311b1e39a86dc8d8b1b1c36246a58d8e1a9233bc6c70ced1c26388870e8de31c4437846db8e221b6a33ac7110ce91c1e38e87128db31c7436c46238e7a188a35dc6bb0e351c1635d87088df71aec37d46f98e0e1c5a373c7190e091b7e38c86f88cff1c6433f461d8e6e18722d5c7230b55188e38f85aa802b188c00a461d8c3a005230cc61900291b3607b806720e50a3e14790aa8d6f01c488f469f811e3fba34bc08f1fe11a4e0398fbc8ac7173c2b1426780e2099a236c09108d911c6048847084df01c4137426b80e209aa134c07104d109b6038826c853f023c14f4297811e0a5a14cc08f05310a76047829c86db18141b644d18ba21342290c6030a41148e30185228a4b180c292451f8c06147a216c073085904d603781348137022c04d40a1811602822b3c5cf0acd15962e7856489af174426b44d38ba2134a267c5d1099d13562e884d480ff01b403f45fd8b9a17f22ffc5cd0bfd0dce302837286df18141b7436b8c0a0daa345c08d1f61064e0468192832302340c84197811a065a293c6030a4d10be039842e886301cc218404388ca010a310c16d0c411a0e2f48ffa8ccf0fa47e8466180a23f2232fc16d1621193e0b68b088c9b05b4582464b82da2c02324c16d15f919060b68af08a7f05b4577449d82da2baa219c16d15c510ae0b68adc87bf05b456c43dd82da2b7a1c7c16d15f10d660b68b0c83970b8c86c41c986f60ac20ccc1cb0c1e072204ec08b01be02720bcc53d0a7e435a057c0730865010e04f85c30b6e010c3b689c68087010c0bc809f222a02bc2b041798d16027c83786090c0e180c0e781790a2e22ac87481530aa240e20bcc16d05d205e2057c04d013e0b5430283a901760e8481b8b2e808702bc04f85b70b86010c1a2835920de1a2c3048607039e180c09c819886b316dc2e18345013e039c045804d20de18243038b4a832b1aec37340af8ac2010e18b809f20de022430486070c0644bc87380af0d16065484d8c8b039e010c0a88199a1d2145c45541958c0a027c16a83bd074a02d405d906f0c12181c0ca8199009a05440e6809c8333181404f82d5077a0e9405a82fb0d1641bc30486070c06073c15b805102a243a445584791675065604f82d5077a41bc0b68aeb05d205e40b688f715ce09d4586417982da2b8c34586090c0e180c0e78ad5033e22aa021c16d15be2b8c1748ae715aa03dc021819f01a602540bb863f02df1cd433340af813e181416a83bd074a44bc0b982e501120e0c3018b7f16e60e3c64b847f015e2e041628a2b051627b4347869306b20ebc39287070d7e1a0c372873904be119c39085dd07ba0f7c2d540af813e44bc64584791631027e04f80af02d6170c2db876d0d2d02be0b7809f02da02bc0ab8b0515f202240f590650356066c828876d02da2bc456e90d515aa2b64160806703ca010404a86410e6e192c89b40af82de027c0b5816d093a43cc0ca80af21fa2be46408bdd189e019c0ec81510112036c5b080f302ba321423f86cc815f18240b783cf013e1db40b68607015e2c1462b8be7172e0eb40ae8ca50aa2136c2a38a1e815f05bc24e90f3032a01c430483cf013e1924215815102ba05e403381e50332031c05a807f086a11fc0578b4f17d603cc26d86b6815f181c2a881e521e6192432680db075a019c044808d0c0618140578197033641a2326c60518b6136c2a38a1f070e278a057c067011201c401780f104ce09a418b8569024a198438c864f0d9e02bc06d84572139066604f816f0c120f3c87981950c9205e40f280670856) (ReplayFast.packedGroup 6 0x33d469e913309be201a8aec06d09b210f440085471a39456e039806d1f13356c6af843d1ac13e1e8ad8f8708923e228adc445088e3e4a7c6c43b088210fc7c65159886a05342a89114a2af34646bd854719e2136c4004d779afa10dc6bb51558166005c82a8610a2a7431c84d514f804e005c2e885cf081945360a68550a2930314038806d004e428c021c0430c991fd60c3830506d91f7e3ef87f49ab3358421c8d58a28f009c00b85030811451636790a71faa42a40048126a28715542b14d539aa634fa36dc6db0e612f765ee86348b0b406418a45818b0a16e42c0513da27a11248a0c43f1ecd44f67b284411edd44ee89d844708763d9a89dcf5908823d7a5a2c0b316893a6628f81929b7f36fc74c81a11ba936fe0d1819d1b7d44e62e78610a08b0314013846c99f7077c8224cd58e5240641874cd3997a335465b819f19a532f689c8cbd034233ea89cc1a3033a32ea580cb01022144de1bd82f507a544d62f5834d0bf92bd617f8af4976f0f5c5db4d5184e209cc6a8513380e601b46c285711af544be1c1834886330d3c3cb878104ee09cc18d831915e904ae12f904b02551d0e1d786c50e85354e1388d52a25b18442998408a24309e4690511f9a1e09e46894eb984f60a0c75c4e4f8a5a184266cce4f19b209ec71f511d84ee09cc76f511b80e601c488cc5550b053ce6039806d1ab609dc79c5115818a02cc2514e918c1a3a42886c37706d9440e1eb8437083943f600f8027005a00cc25784d29d8b3b1413b8ec0a1830b7c860466f817202dc2ce464787c611ca322c0f5034205da0bad02104cd00161ab800502ea000c0078646800b19bc33690750c8a1c8c0028094a1eb145c0bd4647857a191a878c1df01ee04aa877c3f10b951aee162825e8d2b037403f459785161a5435d859698ff0dd463f50e980de01b41118160a12718141ba86108b4b259c23145a38b46169484950df8aaa3fb2624c5631fda017c62450dd87f6100c01a4669803619a286dc38907613d862818c369ac73d846b1843b1ed1434e6998f0708763c22867c25d1e1d42fe28485fe900b1ffc29c8804a17b0244046852d0a4542c62f485fca15f02f4856c02b04cd42ae048808d0b76149a850c50f0bfd427e29485229c5f088c1e945ab8b561bc425f4e1f9c5e387c0cf8d969c4338c43bb4dcd81160064047802b04a60ada6d3cdcd1c420d5c6d3509d89fe133a718c37b1c61426e17f8310a12f022c046853302360742716ce29033e363a6d3c08b011a369c7104e1d8e52406446e4dcd811e38746e6819f034238b26e6ce1d0116023c6c9819d1b99425625484c0a10f0244046852b210d424e26090918622423635286f2a10f12b429250818116023c15b4e15803200ac1274da7a1020c6c70a8e630346369a842c0bb005204d2840c08b011a3a3c70d81a31b693a465e182b69c3b022c047808d1b6e3a440d18e1ca0ef0adc832c0190056094a718c08b011e4212710c08b011a374671090651c6206846e850738d621aa2710ce211d2941ae3fc84f1105141a610b83cc8c5f18bc260477d821e1df2710ce21034636ea832c19d033e36626ecc1a11bb1418616c823904d1416e1699056a0b308fc12085caa0af08c4134505596de0dfc823505181d60f2417d50498ae2108a822c0f7195140f6044847f0db940ee1418f0ea0470b2c0f490a89fe3035406d8cbc9fdf07cc1b481909fc303ac7e8c1ef01993f3e24984309f9b0b4414c4fc985a20a8411982969f531afc360901921fe3ea27e2cfb1019a02347ee47df87ee1f7a5d9cbb308391bee37d863c9d0f3a14743856d1ce5191e04a864705093f060ef80f702e93ef616a82fa937701244dd4fb1811e0b6c0664fa585be099a7d0c52d03a132d625e84f88c67111425e863300f132c607980f71b1518ce3198110995b041c8124ca980ce4252652c1df02ea44cc0934ca180be00d264ec55b192f17b42e54c95890a15ac20f4c8b819602e4134801d00fd32260f88101026932160f9836905b60e7a34bc3690d2d32067fb86c098ff0e44182836a98fb143c3004c79894e138c2604c758a1e14c42a84c6f8a5e1842632c52f099d318607d81908e1719c43854c5b8b8a3fb262bc2db074d315625684ce882317347dd4407880e007c2084c4f8b7e1842626c05918930f8c2044c479ff631062dc8562987b1a941874c3b83f2154261bc52b095a134261ac4ad09a90d7e1c3835e9867061c0e84c3187fe135a616c2ff07120c7a613c5c50ac63fb402f83e50811308e2738c0f098130762968c17830e1482609c3ff1fd9303e37887310bed30262ea85f698030b6c1d24bfd8e5217da5fcc5590aae00d25f8c4ad0a3d2fbe17790f097d70ddc308421da24e0ec2106c21d041a03320d4c10f03510d86180836097cf021404181a783fa069a5f1d0ff0bed2f86254851890870b6c1b4884297bb022424086dc961b006c127420184022c3404a4bd980b2411a5eac1e303d2079c7334bd380ce137c38e8fd702552f46020806701a62f1c34490890c7d2f1e0d180949787173c1294bb98a62074a5dbc03f0876107c5d9c3a300f12e9e29481930036411a5d1c1f1020206425cfc095161a080a5cdc1e5063604925cbc19120c6042428f4b9580b243125c8c5330c212e361f683eb0b952e260e19046970b412c0924b8187ce))))) (q (q (q (ReplayFast.packedGroup 6 0x352c15f84df1a2e1f7e0ec80db19511d3630780c10046005c01287df0e9a39341b1851f032217141bf8cbd849e15923a6c10d00da32f40cc83f70e991f0632d81790e0a10d406280b309461f042a585030c2201b42e787df15f5331e2e885cd0a251f0606180c121da027a3a2c0c500da009c0448745214619323a2c7c1086a0314059806d0946140c6b8874507ee2bea3e0c08300da331c21c8cce8f2f02cc00b9054882b197420a910a8cf319f433c90990dba105620a81268e731c140bc865b02221ce4403475d8346080606982008e8f0ef41d34739886a0314059873900da10d43cb815b0e8e452406280b30c221d7428784a28ebb4524036879707863414060806d00460dfc156837706a6064418b8cbd17a21d742c78cce8f2f2c2c21c8afa8e8f01b468b84391a391c160bc8e590e0a0444220843b02f2196c0ad8ece8e73152c25147058222110421d880702f210d406280b30946035c0798027002e151428187050812076407989ab213219f410181a31c091c162a281d901ae02cc00b89ab213219f439c8202871743e425f4179900e0434037806d02f2058218cc1a3033a370a0bcc807021a456c87481f90a8a0444666843f088203cc32d81e70906137c4d583190e8e1f0433287050bf2150c39986c507620ed41c4838b01b205e218cc0c3018201c426f88110f820d3c3cb8389074e0c6478b4ccd900e3334088843d09ba0434038806f19c607e48ad854d21d208643e0874f1cae204427987ed09a216ec2e48f3907620e0c1a483890f2d3ce636090ff0cad395e26e810d0f02043c3f684d11be716ec7fd4ce3821a395a666c807021a01bc03681610222201c21a80c50166333425146c3876a152438486c2999b03cc06080b300da008c00b854503ce120c26f89ab0cca0864382874f0a8614540c98d090342411c6664cc98c9e18423b6c5610c21196e3b68435018a02cc32d806d100e043403781649357079c32cc4df024d04460888659086a338a088c80700de0444036810d02c9044632c8111100e01cc4d58cc91be63d0c2248f449be73324088807300e237cc2248dff84ee3c826f9c07300e209dc78f4d599eb211aa664c15b0cb126ae664807300da192c0868435018a02cc013801702b63e1c2518b4b0812102c2a684d10b8a158c15489aa999310d4039914f19362d162238c8c8cb3044432c807100e63afc13d8ed08edb201c086806f00da057a32cc1dd086a031405984a30222201c5a2867d1992196406b803b00e601b4325807100de35647398c2101e61db46b88f1e9ab301cc036864b021a01bc1398d5902c235c62a591549ab301cc00b802517863012664c111100e035c01d867b21762f1c66449ab802e26aa682c0c301660f0c17d4cc980e601c46f2827b1c112d162a28111100e035c06180c1016601cc0118203040e066c0d183ab0cb236fc0c88b4506ee0d8c6ff83ad05f637ca5a2c0c10336008c03988070cb236fc0c98529034601cc59b91588cb3066c5a2411180e601b4325880700de2bfc6ad8cf101e635640888d7b0cb234640ec8127213219f48ad854b1a0a034c6644d058a961514036807300de33c40ec8aff0c96080c0d18cc9a2aa332256ac087045e187232cc07300da04440ad8d7a822301b40398435004e005c08884b9097a10246b8411180da01cc0869027022233240598017208e01b4039806f02223324270810d02c201b40398aff0c961daa088c06d00e601bc67880f3022234140ef8ad51e710446020806d00e601bc67880f30182008c0c9819b0222195432c90890c86049c0518094a04f138461b87ec9eb330dc2044f39808206840884d798cb219aa6acd15b00da01cc57f864b100e043421a80c5004e005c6ac854b0a0610248aa8d71199211b423b8d789cbb16ec2684d599ab2395e036806f02c13566036807300de33c42a784db1af533862e284d499bf167c2c048079cae3974039806d100e35646ad48079cae201c039806d19be05546704e5b857e396a3efc4350fbd337e72e8e5719be201a3fdc0c5018201bc03680270046180c21590a3204e137c17487fa9cb70b146a14cdf9cb601b421c8cde9cb701b40aa8ce499bf055466f4e579cae111c72d8f591e7201cc72f4f599cba01cc89d4e579cb6397440380731eb2055472b4e5b888210ec72e880700e644ec0aa8e5aa27b01bc03681dd03ce33a288ac6c5075d3e260d690469e7305544034e5d900e396621a914722b539360608023204a391e1bc819299c7153c88a4807900e10d40138023002e456c298852f0812391c0908ce29c9717642fb4e478046005c090807300da391c67084451cad391e21f843719bd338e039806d19c6397421d8e58900f392c4038f891e72456c21f8e47229a09dc7264e4780e245347234e4b9e72456c03980711c9645347224e4b900e3ce48ad8073227a4534725513d84ee3e2280dc5f520360c4279ccf89100e01c479c8f3b9e1a09dc79d4f3980e601c421f8f391e113e26039806d1f1244f48adc435222944f68a6913ca2b301b43258610a2af10f42218d70a27b01cc036913ca26718441e28550900f01cc0368807226644f66708ce3087a3392899c8072266110421f8e60a26701cc72e84491cbd201e039880722b244f2403c07300de01b48ad814d0aa2167c8ab807100e61604037806d22ba) (ReplayFast.packedGroup 6 0xdc41b5816b0706069c1d9809305ca0ad28d6cac1232e41541bb8acf117228d4278895b234f469c17291af234309141585197a32e0a4c8d691a10542158c1f88d10a36313c48aac5d522a9469e08784f10b46469a8d7c10f0b4616128d6d1ad006234428d6c5550ac63fb412691ab87c63f4c23651a98a522faa8d3c4f103fa45c28d2c39123470d2c1e551a18b42122443a43118622130a8cbd197150d467e27684eb1482126c540519d8a762a028cbc3770c0a465c56c852923372a8c8ccc53b1581465e4ad9055232d45be8b78ac2a32f2b3c5518c2311713f067e08956a32b18141828c9c92ab255429d8948a3270fa4247846ca3231724886518f89d629f28c6c4f122b9462e5558ac8a0ab14b40c39054a313173c5f5518786a6057a8c2c2ff19a916162c285f6a30717445f5c60517d5460606483a697c714ec54846b38d6617545f1517f86f62b628bec4f509da2a7210ec38504391fa603187e8a2f70e2410e47e580c61f928bcc02f00620a7c0658472a2cb031c0649164a2ef07cc1d2517581d201fa8b9c2ff062545c686185f6a2df138c552516d8b520c3a8b5c5e10712185a7fec20901990d6e1c386571ffa0d6a380c70117c1305660a90f6a2d3124416e9164a2cf0fc41f18fec848309041198562a2cb0a7c0198472a2c7139c2798a4ca2c313c48afc4f314b545762738a9c92d30bfc4b4909aa2b70fd47f6515983e204040c951558bee36b6394901921f236b28a7d08d09814536350909aa28f15548a351498a7a2a7275cceb90981451e2f4857c94d314e429d8a689e933d2430a8f3e947313ac27a8a388b0b16143944c81821e320237ec4a917c21bf425f513d8a7a2a6a89dc05f04a532060fe909b19020ed2885c3b5224e17d2611c4a7184543d600f8252a1d316b430850cf89e213123e0c7c102cd15ce20c8572a183043c63c509d8de21cc42fc4c23821e308a82ac5210b66180c5f54c238bb2308a824c6f30d4a426a555c53b1555087610e8faaa08b09342b2502796be18545b6502383d603327f8c4e315553f861c390ea8eff018c3bf4fc18a76252a7c6c16308be057a7c3c10f1d8b131475cd08d06293a6e53684e91479069608781a49cb301fc0af470b85ba16820d2c1fd0a921c2c0d24e5784720b6414f4e4d88aa1602702c0fb0241293e27784f109c6293a6ecc1eb044d370e1c183ce9b5b1304188c5a90621360627884e3129935c61a98c70800b0b040024b9f81a62e7a6a7ceb91d89352e2c590ce9a8701a48114d3b81ae080a5e9c1e717a5201e075880695ab01a456a4d379f1a3e1a694c1e321e931d610c8c749a4312148244d1385aa3f82652c0f719492e9e2988ba6978f01045e34723858e1c8a5e4c48108cd1c8623e8720892b03b424a471f85921c7a38ec06b0e391c6e01c871a977f14bc84e4bbd8a5a344a5d8c1f521812ebe07190549713037c5c4468980ce1a222fdc0e10bf5161e042860301122efc7ef8bbd010e2ec48798baf05ce2f242df85b70b0d33363018605032e00c483180c908e607cc04f47fb80da01cc3fd864a8d2b013434a4ae780aa2b9a60bcccd1a36431214ed0cd08da00cc1f78c170539346e00e801f1a2b0a64065846c9a27061c2914d11891211b2682c18719c714842e48fdc86c302140438360999b02dc05c8299006611b22c3c5710b0e20e2665c4ad1767046c26a4b1b8462099a58cc3050681222e28c84ab0f050036169826c800f00bc00d82528003001c000800d1765201e1e48226900308c413547f38b8e160a3efd04100f110861eb84208f832c640b4479781c6028235dc22f0d751d3602d812086330c646ec8e9a8e8b14bc26847398bda15542be47059fba0a8438b469f926228f4087888a838303740e046978a5219e625685208abb172c1f3855d0069196e1d483a706ea3f7230dc2390d3d10562988fba867b16042be833d0269081e118826e82230b4c13440b381661fcc27587ec816713c4273880080c702cc031811100de081c21f84411d11081e037806d19ea10f467b40b3a2b6018c0888807086a105421d80b3040e152c037806d08561842103c06f229e2e3a059c4410a9e02cc0ee806f1cd502ce220854f00de39ac21d8435040e02cc037801720aa451c6d6420781ae00ec2a28206882b01bc036806308562b6c0628797197201bc03680630a9e44f46748545100e010414bc0d3040f068c5cf4179895212fa031c1791cb2411403140c58a961842031c11102f21c143a287390cb6056c40380f300e201b40318297082a11f41ed80c51a6e345c6a58d65057e076406d861a818b03cc038806d00c601240628d0f1a26345415f81e517360c6c312865d1fe2187456a822b1a22445c68640c5809203cc038806d00c607640628d491a622e6c18d82cb0cba189430e8ad501a608ac6a18cc3222e3482062c1d901e610d406280b300e201b403180db0d2e34d41d682c10cf22c6c103469781e60afc26f87de882b01b46b984391b010a5e08881790e0a1d1439c865b02b6201c07980c300e201b403180250e9a346c69d8d731a9e07641eb804901b60afc20a907f2176187456a822b1a8a34a43e08697052e341c1aa819d1f811f061538bc719951d3632d811102f21c1439c88070166005c23e87c120aa1d140ad80f3086a0314059807100da128c281874d1a6e)) (q (ReplayFast.packedGroup 6 0x24362c6890ca3c70c1c8f140c380e2030c92346ad8d5a1842896d12d24eb01645b7527386a6498e09781609387498c4e1512da25a49c624491d89f3b3e7430a8f82a3c70c2401a512da25a0aac04b837f0b9e478c7db4f419e8235b413b8f18a4df353426f8cec99ef33dc26f8d7ca4db0b8413451e3a47a1684356c6ad013d3ede251848d0b4129d62ea8fb6925f478c4974a6994d229d2935cf0d1dda09cc6af47e38b161f8a934c17d0399499e20485570ac544b602c912ca4cb12fc0bc84a7151d498e13e82711a6549860c08209039944b61bf85cf0ac616fc2ab912ca4bf358479e82771e1d49760be811324b708240cc5259833205840f8812f2049495e09881609a8f08240fb4bf5870e2fd2527c4f112c9286e5278a0d143613bc5194a4f949e13cc2788a0493a713cc4e94a7594d614f453a49c39df644746a3400180d600024bac9c3071a25d292ac6ab0e8103fe2988ad881fb03f407f85caa4a714cc268815b03a5494610a807e9ffb08547fe524f83de0e92920d2411df609ec6a3524d839e053c0e8524ba04a0662924c52d0a3d1e4e70e86568e771cec8b5478f80de3d547878e7d06361e3c1c38792924b09747f54923924a14e44914ac784ba2b1a923c06f01820e9419f5245896a1482921c9230a7a2482920c279050634ca91fc10d033148f62988610a47707d491cc51302c148de1bf817f0372033416b82b496570e4c5955235802e009c0368073081e118a919c4ed11f148c6276894aa2c7458c52084ed14e148be4ff84ed141d48b605b80b5074d3f1624c84a11f8948ae16a83a6a4530e241d74a1d8952129c50e4c3d987a1bca913c50f0d05489684681788a1717a4285519f8952467a911c53b11e9488629d8a9697fb176c5fe51d7a11a130a11fd1d7047e2b02373c8db0dce150a90fc53d133948761c489a6a36b46d45de521b82d60732834c35120d108fe11f91d7238148662f49010a42f14ec51251c98a66472426392148e771cec68252158236142426851d38a72474a11fc18706f230742e48fdd0a5a061c11f8522a42714ec536457584ba15d2908c49107de11ca907cb8d015d05d61708174a41b3fb402f824e9f6f3edc2fb520b8192128a904c4191f25481e29d8944a40b23c43654957a3c6255a901c511238948062968ad8a3ff43747f651fd8ac63fb4815c05f20561022818c5392061315e7ee8c5706d947ee1188582a3af47ac29691d6a3f30fdc7f451f785c2099a7e6c2331f9947d629c8902a3df176c8f751f382d606628f8c3f50acd47be6078178a3db00740198408992f173c2aa8c96a3d7240c8f4c53911f947962c5858f147d265e2ed85d7132d29ce17f85db0639293e50984f513fd28ee046802123c128e651d8a4f147229ca8afd1dd06d50a560128243052a033251dca3b22be479251dca6b150613b451d51e79fb216028f2ca5d09ca2a7a539ca7309d2290a8f1c53b0a7225128f0c36d06de023c8ee51df811a023c1b751dd86160c3401a51db811a022c0e851d987c611b28e4c5332391475e1bc85cf0c0a18428eac5330236141c26b51d38a762872263c5bb098e3fea3a1c7430c2d47462c1857f0927124c7ec51cfa2d60e243a150c9848a432211bc237049d472628491c8a39b15542b251cba36a11ba8a4d1491561472608d84d6a38f14248e2c3510c0146d60d285d10a562fac8da8906a38713ac27a8a4ca38314e45f151bf85a616828dec53d0a722a7a8ddc533176546e67ee836d05b60a62885c1fd221546de1f1805d081546d65f58b3291cb239427688f2a30714ac8c151ad8a0e13422aec5ed0ab946a629584ad00be016c26a51a78b9a181418285eb0b9518b631685f4a3430c141b94af587122bd28cfc4ab14e5465e2538a9697fb0bfc8598bfca30b14f454c41a5834a11ba8bdc5ad0b6215f2848d0910989457600e86b6a29f1394253914ea1df0bfc2f28622a093412463c5017a02e168282ac4a7229e426a7fcd1851f55142e2858ffa9fe33f9c4a54d1b8b2645aa682c2ff061d32f629683791a0906960d28b33034a241a1f7c3ef21dd305e27384f115312cce6888033003e2cca234c5a105a60a7607782fa847f32f468d8c170c36024414e8379030e073c06580c908d23f4c29081d11ff208fc2dd8137029a085c1a283a69a2b0dd4182839106d9338e11185508e170a64168870a997b00bc0188d1496670fc41f18cbc946f043c8aa41a586ee181482a9197034a2b6428d836f1fba171c1858305146e46dc8da83a6946f02d4064846d003e0f8c82382b707673fb412941a5834a0ddc82a9197236a25045468897143217541da85f70e662a1c1d985cf23522a021dad19f14e10ece35286c506ee07f41d983b505fa0b948d0830e8fb70b9415841a5a32e41540d287db116646a42e788b88fb741541bb91b7146e14a48d48ce30b6a173c0c6836b12b6043c3ed8ace946f2b244ab810f22ba45523edd15509ce13cc244849b09421f6c7e249bf89ce251a0d2c37720aa465c8da8545235a069429d88a2834b41541bb91b5034a24a451b8677821e46c20d2c1fd166625840878677137e0c147f8837102d60692599c1fd06ee13c48d383770b9e45ec5f589130a362cca8dbc0b701960bbc23682b5003e411a8dac2f523670ac48a6c8d1056919de1c4914c876719dc36281fd06ee) (ReplayFast.packedGroup 6 0x243648781191996173c873817318121ccc36287290d622434470912911ad44c612b8640a2531a040fc88c7182a0c0408691f32185445e18090c2a1cf18141bc923c9997445c873861f199647aa88bd0e724e249e48f550f3811a023c7ee50d5821a4352175c09105d5414e304809f0c9e414c92650e796c22d4e5a98ab2921b243447350d583f20662861c38706b942963208257013d41760e7814d03a140fe05880bd05f5400e2368557189131360fc90c3181106160c2924496df184489881ce851f032c147461f8a6614c430f8ab316c3437c815914296a704642194b0d80a6494256ac0b524152ace7db88d98cde1682387c05f1fd9197e063905c8c3f0464298843381de2d4a173c66f16c10a3e05c82fa823305cc2e7837d023214c410f923d039e074c14788d9227d04661be83ab02e6173c08c853321261844301843305ea070c83c82b5049a092c04f83cf21e60a7c173917924a211947ef9165214a0aec32f90250c820e3c31084850b0e43540f48626886714cc10b828f8b9e0df430885bf212614fc219856482330df40b985cf051e046484986110c3e0bd483c8217079d187e10b843386fa073c0e992990e1d08d62e382352419046610b828f02e6187c08c837d05ea0ad4125843293eb07cc8124119851e27d408c824f006615642048fec93eb14b430f828f02e6066434c9025016a1a340f892388d3300bc586461f86fa08fc17a83cf14720bd41c1852d237a17ee2ea8c090e4e3ecc8808616851f0df40b985cf051e424c30885bf0aca085c29fc7fb039e074c046929901f6236402e809f05d70f8c01a428f842e05cc147853f228619bc29685630ace3edc2ab8fe505e21024175859c8a7f05cc147852d0ac6159c2d085571fca03bc251840905d7032402e924a851f05cc1be81c3047d0816079812683870bd415c41738c3e173c0b990930386081489b9294840b187c1be81730b9e424c0e181b9040a0a3c1de8605247a14fc11f428f86da0f3c2e382f501c22e542b2420582e6187c2e79093037234540e181c70a660df4302923d0d2a445c7ee836f072a48e4186813482e7187c1be86950b9e081429986110b7e180c175856500b211bc04f8173043e0a3c10f853306fa0ef43208257092a4a6480141738c3e173c1be82050a66184430182eb08de027c34a8173077e15820b9c61f0b9e0df42998611013e16fc2b2805902e60a3e89b85fb218905ce30f85cf06fa14cc30886950c9a022404f85bf0aca0ff48a183ab077a19048658257012e0ac424a8b4f050e418494c903f093a439c0b9842f057e0a3c31342eb8c3e173c1be82050a66184434c821f05d62acc2fd89f49567187c2e7837d0a6618442df85b70b820ef4804811b09aa0ff48e88a838b42126494249f580ae44dc86246998c3e173c1be82050a66184434a856105d60ef41df900300ae4a64127853f812e3eda175c5cf06fa14cc308860308de027a102c61f06fa0bac10281c30ace0164204803324ea125617a82b108670f3c1eec2db053d08161be83ab0d2a066c2e786110b7e15842b28c4d013e0ef41df86410866432c24a81cd07ba04ec0eb842b01ee14fc2a282050cf641fc1748176892b313404f8fe520a50bae30f837d0d2a173c1758531247a12542df8fec85d7015c30f82eb081200cc127809705ea3eda24ac49524e90bae30f837d0d2a173c17581c70c22158429fc1551472193a175c61f06fa1a5417581c316de025c17a83cf169e44dc1a5923b07510f7e541895914ba2acc4fa83f7244a2372175d11700ae0df41d585cf0c22180c32485610a7e0f7c0249129049e0bd42378641013e193415e9009077e0f6424e81cd2196414c17580f115aa1a62894c37d22524a66019802f0c06409482980c9251f428c04f4b6f80ae2dba5d9c4af176546f68de8a97952e14ec559472da51e0d4a30fc72d0c3e4a6494a46a18d420c3a94cc099012e18142e78379247a3fb42b385c70aae1564153837103064a32939c11324e54a5e931816100de00d279dcf3b1abd4a5630285cf06f248f411f529384321542948c341251f05241a4528985be09a2942c2e30b3949a61a4835299f7044c0854c2d8bc230b2356c4df19f5187e94480570c3e2dba340c3870761187e39690df0d2a173c1bf928524d214c491e85bf0c06159423882a705561ab404f853f0c82197c1d0861f057a10bc18b849d0c9608bc38f8681051549a604b872d24d2159a946cfd309454a2e21c8d7aa5131cb42b34f719ea618547b8519f896a465e29692490a4211b40c28fd294f7467c8cb8a7aa50f341439b8c2ca50b155c3968feca507060429049cf8e52406446e89cea50316f488d91dc91cf162c473527f8c0a0d4c182851307ce0cc40b0526985563eda896c60506a60c141f3832b06d508260bf839d041204c40fb472d80b21a5404585cf225a450c93f853124ea0dfc04b824b05560abc24a85a10ff61a6c1fe859b006a0334106811724d1125662680590116066c2e78097054e0aac15784091fca1684326809f0a7e414c32083e10112072c24a83dd21960af4325842b086611f4396527fa4ea44b48a18097049644742cc84a2a4fb17b493dd1e30b95447625180cb0916160439c826692c70e1c4b149c39386348c88e8ed4a4f312b49245277816e02d41d2490d8b1e2432923c51302d1))) (q (q (ReplayFast.packedGroup 6 0x426a906c533023646b28c4c30106b9209629d8824a2c30c0c18e51458a0e3c32001c003024d44b68b592551fd5447626f8f088c470c04311462f8c5e17ca87dc303070a0c72850c2f50b414176604872921f23f9a670cce10ac9414e1ff90de9f9315ec9364fbb8a6648525e3c0d3178d0616296818498ab14ac62a4f6b8c0a4a6279dc5eb069e4282312c0670c49360e03391449aeb07641024ce380a2402a664d0e7047d0bb617982ed0199313614382b29767043c87b4b4f80ba1022586c0ed21b12b2628187449477140c6714a1ba2c229043f4c4f515011f8e15c82b705da0a7a3cacc7f07220a841e7477f9a6e35d49458d828edb0cac2e5461f825e0d122bcc5bb0b7a042a29fc379011a023c05d80bd16e628ea06ec0dd218908562ab83fd1fd9001606a8004841b499c2b34201a0de027a0e8c5c70b720d0a0b9d07f0c6d04660ed8200818715e42e540c18912128a031c5ed0b05009e01380c121be0ff4299820d06fe05cc2e7876d0a7e05cc08c820d06fe009c06090df080a450c12590970c3e1db41fe85550a66173c08d81d3161a158403180c30bda12bc93d40638182437c0138533041a0dfc0b9811b03a62c340e88119080a450c12590970c3e0914644816509c208543bf87e900c63fe43ca4215804e14cc106837f02e6046c0e99097018208542cc859b1ff9085601380c10a6608341bf81730236074c8a1824b042a447230fc353023617b430f925281831f94106817306fe1db4060923b0496009c84b824d0a662eca060c76d004e14cc106837f02e6173c1fe80c10a7f48f4301853f21f61e3e238809e81831db40138533041a0dfc08c81730f1e1f8c01180c10186417408d9025095a494a3f1c119041a0dfc013909702e614cc1fe8923080a1db42578035022e07440e9810124a61f8c06587348fc745dc134833e8f1f0464106837f004e425c491876d06a60e841358a1b0fd2018c3f1878e943708340b9837f0a660ff44918405006a045c0e98b0d0ac214cc2e78fbb0419248e2ac824b0ac51db601385332449157672b82eb0afd0906120829e85d7166c14f402785d6155462490df041a450c126840907c2009c0168c271fca092c1bf811902e6173c2ae9189249a286c15a86610eda2b2451c90528abb0bac2aa90df041a450c126840907c2009c0168c271fca092c1bf811902e6173c303853112462d3c17786611592337c395855d0e720cdc2cc8ffd0a26059a564c3530bda15741918582924714c4013802d06fe46541a98923056a3edc148821501d248b413385830b7a0db428981b702d1248e1bf82f705421cac2c185810b7a166491b870487bf07ac81242eb841a0dfc0b985cf05d60ad415c823307be248c9268fc895570c24812492387be08340b9837f05d60ad483089230b9e439c2898a391e76061c8de43df8a622acc175c20d06fe05cc2e782eb07be2aac8c4924d0cc208341bf8cc89557173c5f5923a87bf248c2968531155609141ef820d1556092c12682eb12461fa41bf8fed0b8e155c879920c9557159c175c9230fd208341bf85cf1fca2b24126824b0cc2416c17580430c22248c106837f0b9e2b2482d86610fd2092c7f2824d05d6010c91e811908120a84122852d189a0f7e51c8aab07bd31362e7912d0a2628e46264ac9841a0dfc0b985cf15922fac7b54ac98a62181c106817306fe0adc83089230b9e158c2e385b91702014c2898a3914ce2b2429d8c570b1a2aa2917c1ef033133262e785131472332279dc1d1039e41740a58f3a924708341bf81730b9e248c9179245249b086491e8bb9039e2dbc301811313ea0324925d0cd013d49160b9820d06fe248c9178f6b0496173c2898a391f920ad43308cc89f933f245a7522f924648968c4820c989b3dbc6af827b1e19248e106837f02e6066c2988923189a144c51c8dfb1ed6092c5a786611abe1c6c2c78f6e9ed70adc15c922f0ac53d762ac8562989b248c2988173189a06942898a391bf63dac23b8f5ca41b477401a81830e09446e01a818323c13136491853102e6066c88d855707c2144c51c8dfb1eca158c5598f6f0cc2357c220871a942309ec6ab492394224894106817306fe2844906923b0496093412281190a6214b4491851314722d3c17282f70cc23134939928c969f0ad450dc29f139f02dc5a749239436248c4e78c08a4770adc15c8565245f0bbc2ac829ea41b284490692258aae3fb2906c20d02320d4c508853106fe159c126824b0a262acc18290f30e0a19840db81b1252d482e0c191f382262202508d1f314220fd408c83530a6214b4106837f02e6446c0198a1315660b9433085131472302439490f9189a496408684c514d147ce08c820d0b9e446c1a983050a62181c1bf83e706560db40db81b1205249fa88dc20d07ea14c4296837f02e610241268053056e418451c851318121ca487c8c5723ca3bc625f8179094e2a5262bcef11b0609cc7944a11823214c450d8a111811284e15b82b905de0a7a508c1190a62286c29683f5142228745344a118e5243e425f8a130a7228425a9c219225124360f78c568c3f446c257420d841a187c48684e125262d4a8f3cc3b076140ae2c58a4a940348bc27384f31401332e03f8160921b2434106d0df228640ac1fe805f049e08c4012802b0c3e332c24c91e70b360834894c5030aa1) (ReplayFast.packedGroup 6 0xac137879f0fb21eec41e83851f1d1b866df8dce8c8b210400780bf017a19142ce85a0832b02f405f859d005609bc0ca92d08c8b02f432241958ade0652322c5550bd2160c58d9142801f003c32286e110691b8e2de87f28dc302fc05e80bb004202c40148019011e023403f90ad200a144490181350b7a18041d3837302a2055c045808d03321e743aa8da70f65191600788350bd602c400c807f0a22403a007c645001e02f405d86e10dc620f43da9135074a1f441c380bd003200ac13482531a6a09d469246e38dc219140078d270ade02f405d802b106a1ecc89a83a50f9e0e1c1348d348dc31914047808d060a0dc43b9466da242347a322c00f1a4e06542b7882c832b02f405f859d03290cce1ab87a107121e420cac0bd005609bc6a0856b1075003e05e80bb011e023400781950b7a17b432d4195832a003c69380bd0176023c04683330b8e196c80884df10250cce00780bd0056160c1998583001e4b4c2fe8834884b067c1014195801e0244047808d032a33f46a28ceb0a2e10920cac195001e02ec01481350bda0ca42fe8840884b02ec0148135012202342f683290672018c2e285270bfa208a0cacd27032a0b2415e8cf90b3e33b20cac09119e60f6c0468ce70906145c0458cb90ad2020423381e3090601ac37086e3032a429c3368653084a191406984d919a233a40a78cf4801f349c048808f011a20d490c908519de1c746738ceb19e6145c39083570dca1b8c83a866d1a52003c391471da432421467785e90ad2024401680190906137c38e8cbb084a108c1eb84351ae610348438e1b100932ee04680911a0e03dc3678fd513551c762b4808b011a1c74365907f19fe337c65d835701ee34a267fc71d0d9e3f5426f808f011a33f407b90f1071a4b3a66fc5690e3a429c24181e500d6020404682c7247642a406a8cff215e337a677c569012202346b48d0319de48ee0ef80f709be48ec38e52d5811e02341bb836ea59f023c0468cfd19d60a3638e828d1a51349e9678d2710814b4e05e80bb011e0234193865a9a4f17a42fe834f017a00ac1338d390032349a415c82b0a76204a968cd7f0ada34e2967c0bd003200ac1348d391a4f09d41298d26a59b02fc05e86830b394b2e420914710754b261bb92c90526457a964c035031e4782822c40520893e5615b80e1208d3e2e7c58f9708863e525a0c2a316813f261188fc8a4d3050c1a151db8b5e0592075c60b0c1a201c07591db079316b42da85cd1a260f2483e9268a58f17342e88a38a58b176c8638d04a5870d4c639471585560942318c6310e294b062e7805104a608cc128860d0d2a198415a52bf8d921bd253ec5cf0ba229f21d1c3a324a14af610f85509177173c2e6895d021e22ea408c60b04221542059c5cd0ba2033405988108f5b014c3d652bb8b9e17443d651618f02173c2e68aa50b9e13cc2788a99093629227d3c4570d293c0e2cd8b0c8fdb166c2d047818b9e1744536474f8ba21fb43a7810f0f0115d62f285749dc74a4c00685a08fb70e147d383af050e1f6a04bc09705712e462e8837f17213b6e149837095bb007456e43338666099a6a9c25d22c134b676d8d531a593b6e76d827704e63b8a76dcedb04fa3c0a678c06500ce01ac6784025806600ac012801d06f2457a95cc5d10c0614ac308528f8c1e0ad206ec04d01b947be94783e3013d43ee27891ee9d2701742674db9a1f63a4c6dc52b78a66135295ac08f05ba2c3287dc1a31b713e6e0d1819d1b693e3e7a7856f1e0927364e6838d12fd3c9e16e829e9e4b179412e90fa9e3b122c2184edf9d2e3bbc79e82711e1d3a5e74b827f04ea3bea74bcedf04f23b5271bc0ed0aa1386e2808ffa9ba7374c7928f8f0ae23e6a6e9cdd31e3a15ac7934dd38ade15b47c84dbd9b7a06840ce8dd29b7b36f40d18e969b9f386c6ce47a79b9e36423bec77d0f4d38ae57c8e27803e01fa712cda11c4e067c71b4e1b9c6a067c7124dcf9c36067c7154db99b9e06746dc4e9383423a4a959c051046d42b685680cca56309dc6f452af807a01e2956c26d04d20cbc81052ab81ee049a954c0f702ed397e26f8e5e9ccf112421f8e849a17076c7334d099a1210fc21e8d0a9a1334242208eb285970b2c36e52a789ba13e2952c44f17554a8e01c8078a54314bc894529f80364a7a1aec30306b9095602f803507fa09526dbc087010a36da94fc03108150ece02883b2a53b08e416c8266a5372afc54284f115994a6624783e9015d4a5e077929588ae01fa949c2e104d94a36244851e840f0b84103425580be095239bc7371a094a2e02f91d104c6093a84ec4a709ce427426052018b8a1482381c6032401150e2a1817720fe1c0a943c20f07320f4289fc37b227d4176273905ca4ff01bc8f08101006949ee2f09286a4f3145c74f52758ae215b47b3484d83d60234076884ca4e707ac0c8526787b2012c00a506d83de41b20b9c03b01ea067406b817702e601e292cc1e709b6081292ac4832205494e04782d90199494623e83db0839493607a81d702ed49162a381dd1a7518ce01d863287770eec30849eb83ce27aa6d8c0e30912411c00f84729b5336c465c827b1b5119e629586788dab43e436a4825a1ee423463c47df81ae1a2401d87de90172094405523b8d9e3f5409352379ede3d942b78f0ca44b11b42935215821e)) (q (ReplayFast.packedGroup 6 0x138c2758a88881b173c63b8c71170e31a460c84dd0ae22a8200ac2f7081a0bd417780148ca30544085459197263264025c4db22c1005600d807f0b9e001c0118029005e16c42d685d10b3e115c328849b092e11842be80cd04d2075409680151922300c13a8c1e802b16b42d8857d0b9e001c07885cd0ba200546068c0b0c264a6a00ac5b10b5a15f40258591103632cc5ce8c9b18560c5c033812507ae08ac2b88fd5107200522c8c5910c27184c2b6856f193d184e617856b184116462e785cd0ba24a6c13a8c28881b0bd417b85cf000e03c401782ef15ca205c18b812f15b6167c3c68b0b0c262b840ec81250cc61be4206849b0b2209a413a8ae88b232c2c2e785b10b5a17442b4857d0b2211545838c17231e1e02206c0f105ea0bdc00d8817025e2b6c18b82ef0f1a184c57081d9024a3f54585859f00ce173c0038ae5006216c42d685cd0ba2103457d893114c61f84123858b24ce297c58186670af9184e2cf8b0f102e173c2e685d105ca07e43f88a0714c628f43099171103f139c52447f1825e008c01485ad0b6a125c6898ffd068605343f848178b9a0d4c579480582aa2bca3ffc12d02151fc62da85b30c8a07b40f5810a8fcf16b42da813106911e3617a87ff0f1a1fc421a85b10b5a16d4306859f0afa1f9c6488c8d087a11046478afb02ba1a540a387f906891f9e21a87e68ff3418482d82b68fe317341a9881b18d2319c220902915e51e363ff84350b6216b42e682ef05ea167c3f8835318ce4aec7e1801d0f191fc63fc87ff086a1fc45d58afa8fe30c5c414881f05de003c388848b0ffe10d417b8b7b03e620143f888170d9a2eea414c59f0ffe10d44148bab192520a62e785d1080e185463d481f8ffe10d42e785d1080e32423ffc2f5103e01d403284450876111c6578c9b10360c5c414814902aa056c3ff8b6917da03cc3448bd11faa2cfc15182ab188a30348c98087045a499c6534829903e111c6394823891604c47ec802d0e21207e21a85b10b5a16d430682f5103e2c2c40d859f25821a543fc857d056e326c8308437195e05740a38344903f173c2e6858f159d206e2e692c2903300cc00f8e90902f032457148058b9e17442038b8e8fe310d440b880505561fc41408c02902f112432e90bb0b9e17342e880d1007202540cd858f0502257454488bb1d8920162e785d1080e2cd23ffcadb088e2e723fcc43505ee38aa3fbc01f15f11fce0ae8c728fe3016495d47e78b9e174420347d9802210723e8c7d11dde3c3c1398d608fa31f4413d82751a451f4676a82811a651f3e1b881f306d51f262a687348f7f1efc3e48cc304f233023e4c27b0506377a3dfcdf72562333a3ded24124bd1eee6a7911f1a391ed61a487b3846a09423d1c27504f634ba3b9c7731d6a09ec6864773850209d46874757870e0e244b5475599b21d5467282771c911d563d9827919ad19b669687570eaa19b23adc38912c51d5e696827f050209d469846a381ce130e029807e801f388400787730f7202f405d8721074e4b52007c00f0b1e38843d188310eae022c04687d70fce20ec8a190df0f1609141fa83ff06023f8446e87f9070e05c435184a90d421d6c37890d509851e763e887bd20a61efa3b9c0190056093c3b9426f803200ac137879c8f47162c0074791870e1e8a3c3c44f1fd91d5e3ab87910f0e006401490bd02411e1e3ab8791021a003c3c387bb048a0c5435186f10f92419486f87b48f931fc4086802d07ea433c40b849b169d1eee40c800f22861ed62c5881a8f23421c40f47578eae207c3c88777017602c4718822706fe022c0468fa08eaf207c418878b0f6a003c045808d0332421c3ab87bb021e4554273880e8f77003c2c587f68eaf003c2c587568f6b022c04681992286091400790870eb61fe433b91af105213cc24d87e68eeb129c27384c086330c6471244ff8a5e13fc6184773801e162c3b991430ee91e86045808f165d1e6e0168029096d003e007879b105502fe048808d0a45003e00780bf005a1e8405747b384f60a0c71f47a1817e00b40078fd90bd240123cfc08b005200640468121029a073a3cdc00f017e00b43cd8fd90a1602ba3cec37521e51e6e40987910a7a208a3c8c091011a427a3c6c2670afd00862de85c70af9003e0078021108118a67168e188667372474681a11c5100868098021017602fc05880bd215a388400c802b074e0ccc96a82fb049e1d52199c091011a0ccc85585230a5202c405f900509450cce7108021017602fc05880bd215a09ec1d38091011e02341998e9d1df23bdc28b87b10f920e143cd43339c42008405d80bf016202f4856827b210a02341d38bd500ca0244045808106663a947518db51cca3a8423f844101a2137c163862924a10cce8428e21017a02ec1d3827b004202fc05890ad01220ccc78a8e711e26145c26f87fe8eab09ec14182811da51cde18290f2801f003c80988408e43023c046830506e11b962cf8f108c8b126c11341958342372a007c00f032a02fc05e80bb004202c485691190bd22102137c24f0b8e158a0cac00f0c8a09bc05f80bd0b3a0654965426f8dca02c400c802b00fe38c41378511200a311c2dc871da0520eca137c08b011e1e7c41e83530f1a179412e826f05fe4b541bb8383056e0c7412287368dcb02f40588e2105f509be05e80bb073e) (q (ReplayFast.packedGroup 6 0xa045e241cf81a2020c032859f05022fb46598541190d053e1408b3e816700f4305860d0b9a066c0e7871b163a035c03c86350c76422433f80b31662076c1018b2d0a8a0d4c0aa813b062e2cf458b86f9025102ce0f983690749005e047814f029a04dc30981ef002e066c10c871b167a1be43f880b2802f174409080170b29184e2d685b506864a7441d459583de18647d840eb8f1a18340098245056e019400a85b505ee0bbc17a80eb1626167c04180d10e364a8c5b6819b0c6a16545a684870c262d240f186dd059e0b345af8b5503de41b40388fc5044d184e7f790268b2b066c041819f16923fbc5af854183b60b3c24386dc81d71e343068013048a0adc03a860b0b9a0bdc17a854106a603ac0e985950262495c34f860b0c1a074c2ca83170b3e1e34009803d048a01d42d885ad05ee116c22a8061106a15f403c87f90c6a1f9c84481f3050220c22cac59f0c1a004c12282b7011e16c42d682ef0e2215f43fc828104e630aa075c2f50b9a0d4c2cf808f0b6216b430682ef02b605042ca87110afa1fe40758613173a32bc64d84dd22c103ae2e785d10936125c91a80ea8b2b16d40f581ef221a395c3f34541965a1c6c0cd81a303421a7c5eb8bb503d619120d2c49108d9004e3348595054220642e785d1105219a43c68013034a167c2438b42834b1e3400980150b2a19a41508819034a167c2a084871955150624084771925004e33485950d0e004c2cf8b430b622cfc2e790650b5a0bbc2a08711166e15f42b5905b106e184c24b822a8a832d0c0f786151661004e06886690b2a0a8440c85cf20ca01941778013164e2cd42cf8087007e2cfc5a18d1105922ce41ec80790c6a1b2436e8c9503aa1c4459b40138cd2165415088190d0e005417b82f5034a1c7c23b8c390b3e324c16480390106019403c863521c61b1c36e828b002615045e4471f8072020c03285d1187e167c65582c900f21c6c31a819b0dba1d340ea8b65044e126c34f41a58c1617442d981a503361c6a0d2c46d08e203240d281910a411656334868700ca183417b82ef056e2c84047808301a200e43c680790c6a167c2ca8c11180611dc2438c07091216bc5bc81e70dba0b3c1668bff17e607bc0388fb08d970154090469f8b9e174434f46b980b2173c2e8871e8cd30aac1518bf70d0e0bbc2cf85950f1a3044164866905560a8c5fb808b0c1616d430685b300e6122c38891931a2607ac3e78c070a3e2ffc35c8ba88cd3300c2cf8c11181a16c42d68c050afa0f5c64a86690d9609a485b8229050a0d5430a906d17fd1a1e17782f50d0e035c0688bcb11ee2c72414c05f081d1cf602e81208e3f0f8c207468785de0bd42ca868717962f7c47b82a1163a2064688847717c91a1e2ca878d0b3e16c42d682ef05ea1a1c2bf857d00e2122c115871f08aa1cf460188f704622f0c59a805b0e36068c5b1473d83aa019401f873d05460aac5fb8c110592464c6038bdd00f11cf601f80750e7a08c43958bc300b6495a39ec1d50c1a302c15b929d00f20c5c31a908902622de426d81288e3f173c53046878f1a167c03285cf05de1a1c038905b04d241846068c11006608a45fb871f085e30142b58a5e8e3f167c60882c9010e125c688822b180e075424090708d0f16543c6859f05de0bd433488f70542206439e842f0c26324440d8cb31856311464d831707ae121438f85710d0d184e2e7861314bd1cf62ca866905420bd417788f71032125c236873d19222cfc23b8ca68e7b09ec60f8b2308ee30922cac59f0b9e16c42d685d105de101c227857d0b2a09a489d8669981a09ec5f945958b9e174400e85948457173c30682f717de448c0459076802b173c2e682f705ea006c0038015105203e407d822b06a6053408983170cd22de45d48bcb0d9a035c7ea863b0f1a4a8c8238b208cd3173c2e88669002a08ac4148113029a006c17b88350e7a0a04648483581ae03448238b1c8e7b0bd42e6822b06a60c5c41480fb01f2005441a873c907b0a045ce4835850220d239ec2f50b9a08ac1a983171052055407d80f9002a2f043c68b990e7a4aba41ac445255e18d48448831973a1b345e2422b905203e400a82f505ee08ac011802917de20d403a883102cd20d608986198932089a115c0c9105203e45c380fb176a173c0038bfb002a008c014802f0c1616cc177883d1a2614845eb80d712ba319c41a86190c6a08ac8448c190d9a0c5c35b495d8b9e17443344619802a008c01482ef005e20a407c85cf000e2fec07d8bb5107a344c5eb80d7170e021401e806501e220d431a90890c3226ac1ec8c691fbe31b241ec5ad0b6a0d0c133883a9053005403a85cf000e03c42da85cd0b660bd441481d5025a042c0f5815f06a60c5c41e8b5116f22f2c01d812501ae24c67ea863b11771e3403c483d905216d42d9812d021607cc17a85cd002a01d40f5815f06a60c5c078859f0f1a20f431a92af01ae21061408bec907b07548448125174218545c5483b84e63062414c829004600a44188bee906b1e3495748318b9a174424b84990a2520a641480150b9e001c6058281195d20b60f2827319060c9c614482b8b9a35c2414c4e1002a01d4011802905ee0bbc3f880cd0b6a16cc096810b03d605823f8c5cd0ba2125c24c8a388fc3458437cc5cf0b9a1be453e84e715851be62e785cd0ba2) (ReplayFast.packedGroup 6 0x440c8148d9a8c270cb46cb4597a2ba01fa2cac27b0502364458d8d8e8b230b242cb4541864e365a216c1571b2d103e13c8da2881b05746cb43c9828a365a145cdb91c3d08b6115897d071a272a115c389070e25b20e7c9cd07120e1c4b740eb81d60e1c3ab8389149d03ae4ba84f100e725ec1c689c880df0ddc3e7403d83461c6a00ac52d2505004e0098015007a2b84037815b02822c1c0258ada80df004c579803d802a00f40ab815d028a2fa40258b74807b00545eb803d02b231c201ec01517ae458409f84db170d005600982f705ea005418b8817007a013c09c807f02a620ac2e68353170e173c2d885ad0b3e115c40d8c7718d215f4342403d85ea004c00a8317102e17341a981f90c1618345ae803d03a62cb45e38643214e167c814878d103631dc633869f08ae31a4023c3d7192900f617a8015062e004c40b869509361f84230882a802b005401e80130b6216b417782f50b3e011c037857d04da051c1968af280df11540e78823102d011e2cf8015007a004c023806f00e64a5c587861515ed01be00982f500de01ce22a87f680df4a5c40b832715e5011e3c6859f002a00f400985b10b5a16d430682f705de15f482d87f920c209a4136801d0452011c1a1806f093601fc5858b0f15b62bfc2b584df1495011e0ae815515b62bfc6788ae515da2b5c023808701e61a2432e861d07ae0f6c57d86b9160501be1938cc708c22bca00ac03d03f200542d885ad0c1a174417780eb00de167c0398163009e048494b857d0ff209a40d980331a222e1c5da8c7718d231b407b8bd30ad631ca039c59f00e216c42d682ef00e608b4963849708ae08ac2be813104d908b62cf8071002a16c417782f5105632bc098800f04561c4424b833d191501be0fc806f02cd03ae075801303f22c1c2e785cd045a182c2e685d10aa228e2075c03d0b6216b430680eb0b3e0a2c3fc81cf0af90a2e0a883c916cd08b624d86f90f02305c55240eb82a2173417a803d06a60c9c196840d173203ac641868905460aac32e8c43181642dc11682c7051510362d885ad0c1a167c0e7857d0ff20f2634a849b0fc1073e349801f252d00f6009803d15d2073c6148c19028a012c5be41cf82ba306201ec013007a073c037814915e501be03782f50026205c098822b0fe22c1a0e7c1f9007a051c0398145024b1f8463840738c16154201ec03d024a01cc0e7815d170e2f440a9815d16b9073e0ae8b2c80e7049401e82f500e6073a121c1d909ba04a20e7c5ad0b6a20ac0758151068901ce0398591029f13648b0412580e600f400985ad0b6a0bd440b8adb15fe2b4c1a281d917a22b5c0aa8b0709ba04a433286d30b3e1e346908b0e80e700f4009860b0c1a17441778073024a2b6c5698bd115ae1e7c0aa8b070b6216b42cf8711161615fc58788110ada136c2a38a9a824b16b42d882f70b3e122c22b857f00fe007c21640eb967a2e645e88b6680e7004c2d685b505ee0bd41a28817165a2e1c5e88b5d009e4a5201ec03d0556004c0758fa700e503ae5728b790d2a11640258c0a807b167c2d685b10b0616d415582a30486004c0758695007a118420640eb95ca01ce13a8b0a807b022c00a860b0b6218342d982f700da013434a8151205200d424b83f30456411c93090cc802f03cc312401380e6035c07582f50b9a0d4c01e8329064e0c5c00b8013002a1e349578635211209cc2e88b7d0d121b345aa8bad03661b2a039c0eb05ea17341a9803d064e01cc0098273179d00f60398013108203ac0928149007a20f4009403d802603ac0928155007a0a045b4403d81ae004c17a85cd01d60d4c18b803d12621a22092c0170546004c09282811889049600b80750b9a0bd4075807300260d4c09281cf02c2174400a86cb03660c5c116814f01ae0f220a7cbdb16ea053c5d243c98b9a0bd4075801306a604940e783c90502321a1e4c013045a005c03a85cd05ea03ac03981610ba2005436581b306a60c5c1e48b991782053e0a786cc8793004c116801700ea01cc0b085d1002a1b2c0d9803d07922dc4391868f0c7222ea1e4c1db002e01d42e682f501d601cc0b085d1002a1b2c0d9819b06a60c5c00983c91a7619f4140909910610f260ed801305ea17340758353062e00f42a286f9126204a20e7c13b065a103a092c07305ea17340758353002601d4086816124ae01bc196822b0fe209cc614407385ea17340758353002e0a8c0458013002a16b42da82f705de05340ad8141024a084410c81cf00e60dc48368349093241f2039c60b0b6a18342d9927303260dac9468327079201cc3a7827316fa308426e8c28839f16d43068b59168e073c5a492730a820daa0e7c22d062e1b3432e90b70e461652092c0eb0b9a0bd40a0815b029a0d4c18b80170546004c17b812516ce2d645a386f9045a073c0cd81ad169232941ab859596be1506193840f84e62d520e7c8071bb207540f78b4902522d7c0a7c65d216e1c8a092c0eb0b9a0bd40a0815b06a60c5c00b82a3002600f403282f70fc2310c5cc8087045a03cc41681250cba42dc30e814f100e37640f78bc10e46320a0a7c3d50b9e174404c840f191e0f5c1ec8c992326328a075c013050231ca059c1d90251005e3c6860d0026091415b801505ee0bbc17a80eb002e02cc0a780d10e364a8c31a81cf1fde15040cf88408a83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c3888d9d0882029c05181050162108c038856f1b2104163678fd502520c5c2ca40cf996e08e46ca82d30c3102c600080cf001e08e46ca84211b4a1c440668d9d091202c41ed8d9e8163110464a407d83ba40f2033c0ef0841008e03e8d9d090600bc0118d9100ce0b7c22c80231b22019c16f81051b12079c03e8d9d09be05ec6c580b101e204ac86b80870f02364a095c02f0519019e0118d91005e3664095806704723654169828d8c2615a413440679b3201f46ce80f1020a362409589eb2132008c6c881e709be019c05890d70e3e364c16c828d0fc104ae0118d91062e00bc3a74023820a3624095831b00463662095c40f1b2a01f46ce82bf1b4a15c416881051b12079c26f80b101e2184c09590d680470b1c6c6840f1b2a01f46ce82bf1b4a15c4168817b1b1604146c480b101e2006c011802900020c5c6cb83bd190a364c0438491019e035c0668cb7092e01fa248c1e709be32a2168c07d1b3a04146c480f105a20b546c98d9906361c744f542c7885a1a7a15fc40f1b2a04146c481e700fa367426f80b101e20b5c15f8ca9051b05ec6c58031005e021c0448d931b3e124414f818f08e505ee03e8d9d020a3624058808502f6365411c84830d5905ee0bd8da5004600a400082d7179a05ec2468da482f705ec6c882c7051a01f46ce817b1b2204146c482d105aa364c6cc822f06361502146c07d1b3a05ec6c88571020a362407880230052000430e8625019e08e430980cd1b2a0c6c2448d991b2e367c1de899b051918960bd8d91058e04146c4817b1b2218946cb831b1b32187400087468c4b01f43318d9c8c3b01f46ce848502f636442b881051b12077c04280b101e20c5c312861380fa36740828d8901e2008c0148001019e03342448bd31b3d05ee017817b0c2608e40888d948c2705ec343802f0c261872343c07d0d7105ee0bd8da28cc7121430ec1051b1202140ef80f1016218920bdc16b00fa0414011802900021874170866308f605ec0664663820a01f40b5861d05c20afc6c481df010a367403380b101e2236c7ea868713d518762bc80210afa1714085407d8c3a364403e869e8c3b01f465b8663062e00bc35b86cc80fb198c18b81051b1200bc03e878d1b3101f630e8723004600a4000842900fa368c06682d505be36543e7c2791b211876018801b0c391e3618d8d910e9f1f9c13347238062259a331c48b00623f6422b8cb70cc61b363c68d948d3f1a7c65b4663820a362407886cd05ae0b4c16a82d11b4a36446cc8d931b4615b435d904d0cc62e6a38ed04b0d751b3601480010e211a1e01784588c270c5c13542c7881e3652082c1050c26365416982c68c270f243cf45778a2a11ca082c105058f364434f8686857f008c0148001019e4362082c613020905ee07780e91b2a0a0c65b4105805e099a058c2bf057600bc13382bf01623694167817a8163123415f82bb004600a40178001019a041414f8d93058e3664058874e820b00a415d8023057e00c400d802f162a2c4c8ee810504d2030e2bb80c2820b00c41aa82bf057603c408284b5021236242398d8b1b3e16742b4857b051a367232cd10d0c360dca15fcd9100460b346d28001091a0afa2a0c2cd09be15c4391442185ae4362121c0d700f1075613a82791b1e19846ca40018002364405a8659196e10b46c68da304ea365c6c7815d0d1a05146d08457084236246ce86cf1faa00046c8824303aa1502343c3c9196d10866d18659196e00046c8843508c2115c22e8da11b3a366c2b784d9084119666d180010c3309ec6c845418636366211cc0db01b236342168cb683ab07540fa81f31b1232c432c417b8a823662000c17b1b120f24000417b847205ec0004239818e099c1188d8f0472368c13f87ce8473031c13380b5000209b46d28239102d05ee0bd82631b461fdc6ca827f1b1e014412985550e3905ee2168d8d016a031c82b826904da363c18b8da304fe365c6ca815d06960bec6d086871b3a137412186650da618642cf84851b4900066d18cb703aa031c58a8b1305020a0c6c78d971b2a2c6c196832706460c5c1978d891b3200046c681eb20a2362c65882a10d9a364c32e835720fe34a40bd86151b3e14549088da490333f5c094481188aa199a211c4df0845000665b8d99102e36941408d8f102200046ce48178c2a3662408c0c70af6415a000c0d703aa110426f848300020b3c1608da50f9f167c6ca4459862e099a11cc23105be00cc015801d085a01fc11c8d9d08b210a46d18b7b02c61a1c5bb86848473007403f84350472364c6d282c904c600bc0158569090a1f3c21188110ff23622408c6cf1faa10b46c681d91b06049c06d8cb11b2a07cc403c49720f91f3e01787cf0ff307d409a47f79b2e0c9c6cc859f0fc112de03883370b960f9c08284af096d1fc622b8e271f7d1f9e17087e18c2a3692095c009001604aa391c25f209643c2334c1d903b6362419c8d988163368c05c80b5016e02c43f08cb70e4619a23f0c2811b451f3e26f8d888f3f32dc3c6c2831b451e061b48e568e9f365c8048d8e8e4701b407380cc8e3f021c16390a8857f0afc1628d95209e364a35cc4831b391a7e13d8da28d1f0fa4349468987ce3282343c23904620acc00e92968d0b363c334c27f1b2919160738d9504fe368a22cc4590c3b3f6405c807e8c33) (ReplayFast.packedGroup 6 0x18be31783b092fb05c41ae497786ba41cc792496f89e242524b5c0e50d19259e1c3895a92c709fc89241a78126069a4b0c35302c5257e418868692bb0b8c1d2495b9e720ec2159c26920c20b4c159494b92963fb24a8c031003e04824a5cbf9049a159a432c92323fd218e4328862928306840024865870e219249acfe50e7921961c6886486bb0e141ae493183fa1a02494c5c70c89246e5f785a08d671acc88b46d18da2302248cc58910fe043c4ef4913833a1a02189d08d0625236e1a987bc90f724644ee89ef10f619dc4fc410382061fe22aec5c70b7a170c2e490590ab922ee2a08524822b045408e8034884b075c21246af8a561aba34bc0ed0d2d05ce0eb8172890b00fc24244238906108a415c02f105500160f0800490c309dc81d43f18b620fc22cbc0e70b2d213e83c91309083034495141c985ea072241ec4d924a920ee0ce924c80e301c4929483986964a1a29fc02d0a7d20de2958bf0906b020c6db47fb83e2213a12bc1ef01da1fec34b800f20de317c304808b256a0ad412b483181c62f62036c06d19c50a561858294905b0de488d47e386f61f8a415c01b233d208e2988b528f2b0dec3ca453f803214fa0e1c37b0385206e522853b14a1205e1ba91e0900f09441298233251d200606f8bd88fef113c57747f181be3e223f3c05b2015109606984248fc3077c95547d383e63ec23e7c3b90c21011e21c804687e316e42e385bf07e10b7e16f826c8b1316247e047a38c260ae23cfc3f51f3d1e3625285c522b612fa361c1fd0d851e262848ffa863b1aac18e47818bca354a3a7c26920b63d723a3c5a10e561c8e95285808e3f0bd430981c28e3b17a48a3911922860b8458d46f19e7604d235dc10d24351ae629892bc8d5f31549388bf0868f13cc1a34697891a033a2c4c49b0d2e258435784e10b12009c4ad46af8d2e258438e849b126a154410c92310b111a5e31889410a1e1a0c4af8f3b1226126c49a894b09ca09742c68ee31e5118c6287852f0aa218c470d814d1cb9162646386bb0d7216244a086af0d2e31847b045898b12126c49a91f91295162635d87890f161bc439885f909322fbc2c4471d893624d429785291282254427983f702f21bc43988c088def14bc51d46b98c0a0ddc35c89410d9b174463746b986ee18142ea86cd0026184491e85f70a52218439489510d7243e437f8179212a067423a8be08d9b1aec2c485f90e5243e43668ff08b131e243c5849b0b4224d425084990b1203342cd895e8d730b9417a86b88da3449c34046bb8d76250429785d1225217540fc8213125217dc463873317d61b14340891a8d771aec366c3f7093624d235dd05d12951ae68b889288d5b163412e8f20851b0dec146469f821e1312083c305020e49ca344c3790e051a1e15c82b306ee3c9a342c08720e119a62a787348cc71a643a64653a53a09b416f836a8c8b0d0c1a282df025518ce1d08f528c631404300462fa00e0c72181c3032165189670e8c088c3b13ac72546199fea02c2309c2512256094a2cac4a70bb218ba2bac1d90405156e2e38309060e47fa2a0c51f032d02b65c68fd8814f13e437a86f70d9219f420e80ad014e080a248c4830a8e136420e92bf09f11216222924516ae090a22cc0f50c6510b66a986310ae9108643a928506d5107e1bd92b8881f03ec0c9440d80aa1f4a1f8cb8d085d0fb65fa897687930fc4238435786ae3cac77982731b0d0d5e3d18d4105023b7219ec37f03990cbe7aa8f2f06ae3aba16cce4706d50b46549853b155d0b1e1ba83cc857f0c14555428d85ea0f2a11ccd850c2a35aa0eac3ff18b6134a0bdc4db063d04a62e385b90681033e1718fd081630df41e7402383e648ba000c001004603bc6ca40018002008e067879e800336546d180010ad204a2000c0cf196e000403886188003003c0678cb70046000458a8b1304f60a046c88d8f1b2e41f43958231065e0cb423d832301621a246cd848b176e3672095d02104d104a60678cb704f60a046c8905b1b1d033e000806d1b46003c0678da5025603a40948d9505ae1664066412981d2033c6d28da3001e01b4000848d025104ae6d1812b019e3694007806d000205ec0338d9482f7103c6c8412b819e36946d1800f00da000417090571b1e191486c4129819a0b843e740cf9b46033c2b4856b1b3a041607487f0819f033c6ce84851b4640a46cd843907ae107c368904d020a04a46c8812b01d2003c0368001081e36541e48d890636366416a8497019904ae0748da300da000435d82791b26365424b9122825304a441c8105019e36742428da32052366c21c83d7083e1b4c074806b001e10b46c6800120c2364c164812b0cd2194c11c88071b2904ae6d1800d10021a12094c0cf1b3a12146d190291b3610e41eb841f214e01ac2c9800f085a36340368023000216040948051046200d42ad857d067a17b46c4872b253a40cc0ec8d951b26366411c871e8253164c06785811b460414074800f0002201c34241059b46033c6ce90291b3610e42068da101d21a3426c8a4b239a2922067c48b1b46003c0368023019e365413c827f1b22363c0288231006a0f841f683b2819f368c007800101ce41f46c8845703a902c600782391b2a000403a80cf0e22367406b8d8d1b1202c426e8da102b6365a058cd89001e08e46ca800100ea)) (q (ReplayFast.packedGroup 6 0x2c8494443378be2060401390df2286017c2aa85ed001e0cdc10a91d1171a098c1938035095e04546668880866f017c2aa85ed0b9e003c8f68409184e144c51c83e122320ecc3278c970e4a0cdc191816497e302e45f7c0c9044d2f6e5618526979314a4308418197b60604550cbc90a762a825f2c48d0b3e127c58b83ce97b7060424d8a5e97af03242ce4aa18b162a825e4c58b157d29ae10583cc94bf163c52f418183020d2c0078bc90b3e166c41c8b0d14d52f3e027917497930604850890694d744dc48349e9a386296a292c4ad0a5622ec07d852493c7003c5ba87ed0199258e6ab82811dcd1c7e1bd871e90f70e641cb81f6909f010c42746599442157629d8a3086530584194816883032f740c085070d5e126c214d1c122910ce600f846c864f17442578ba883ef125c24f80cc830307dc0c08bdd0852003c24d8497093e2f8432c41f797ba126c0fb818106720c9c1318265085217b40078497093e2f848bb8383001e29d42ae85930a5a48045e784550af91b8e28f860b0b950c1e44e8a6b146e251a0c0cbdd0852126c24b81f704ca003c24f80cd02620c1c2ae81810cb346642ea85f70e661b145108be50b2621ec2e4d0e1224906060c08d468abb17542fb87330d8a15744ab853d0a7627a44b18a288abb17dc39986c5144247044f18963128d0c1e5ee849703ee0994007849f019a126c214830504120c1c0c68658860f29a45ed895683ef07dc1c183070b2629d45ee842989362fa2183c5ed001e2f74214849f03ee2f8424d8e4d0afe16042e28457232608e418385a116f20b5417d8b7724ae04344ab915514d10c1e60b8a688473149c37585a083ef2f7424f84290bda003c0fb85810dc6166c5e4834883ef2f7424f8429093617540078457232608e42e485b5060a0c2418386d50aba166c2cf80cd02622fbc0fb851f0c1e2aac48341f78bee1cc4384890715560dfc0cb81f703f215245eb8a3097df305c534851f0c1e2aac128866c84732f742f6845508ae127c214849b001e0d2409880cd0b362fa411c8b77120d2fa660b8a8697cb288453a838713c908e611c82831e912f861cd839d01992f7e1828341068a0e6c5bd44b3896612d423692730a4521e643b853d10f12aae1588aab0569207e2c7881e97bb163c5304bdba2aa043c4598539115521ee2f8887a97af17c4368887a97ab004c32f4bd39d2613423f3c7e709a910a62cc84290b0102b624580ac858f0e441634bcfa2ee493c0b3852100f62b0a30fc3090c3d258e4b18624979b143435c4af7822e2bda5e5cfa9075d13061cc80cc8627129c087831309812f2609880cc978b0bfc8644a4796562e6251ec10d21361622340cc3b0d01207e40f8a3c9037206c29c853d148d27064c3853b130925ce10f80b08eb71d6c4b9875b071a27025e1d15906912f065c8823e94bf162c52f4bbb816e3f2a472cf270569238e4fa80b08fcb239427588e28143038405043378fca0cda57bc7e515ed2c5e3f28b1695c71f945714ac38fca2b0a572c7e515c91f9e3f287e692371f9448d41158fca04524a5c7e51295205e3f288168edb1f943b648658fca219234bc7e50d2d1f4e3f287d28ab71f942ad46198fca18625dac7e52105019e3f28066819f1f940674bad8fca4b225d4c7e524f92e963f28bf884ab1f9412a4ba18fca3c0a5cdc7e525692e663f2915e85db1f941764b0d8fca2c32426c7e5109920b63f2882c97271f947fe4b2b8fca2caa5c7c7e51f892e363f291e297171f948ee4b878fca47825bec7e521b92de63f28d1296ef1f945f74b758fca3fd2066c7e5019900d63f28034895f1f942574b718fca3eba5b6ce5f1c2d2d962c4888f146e299a5b1c7e5208a4b225afcc270a3d2d761bc8c3296b31f9465e8c1d05262b0a5aac36920c52d4e17f810d20352d461be90b4969b043c8244b49882a43125a3c52b18692d0e70d85010b761d123b9c7731d6e34741398ec0967f1eec0d187be8feb0de43fa4b3d9f0a3c6c2b78f7e839b07345d781989673028c03c480ba0821f823f2c7e510152cde0ee82028fcb126c3f24b3589be3a2a598c27d1a792b365768e808d1712b434545c3959a163453141758b8e16f42e185c90b0605d40104b2f8b261cea072c0e502b2130c26b4b2d8b72304a593c509188d2c8e28381d49643156411885628c530c0480c88dd216609142a9856286670ccc3144b1d914e14f444e4b17811a408a199c333034606746d94005833e001258ac199047e409240cc69f021e0c4a19bc33715c612da211c1e709be20642114b13810602246e04b0f86ee0daa1d9c2310766044693681110b412c0e0438083011237ba57bc4af09a92bb626f84db1ef52ba625e849095cb04542694ae38c06172c561c4b515852b4e10c853106792b0e2598034876740a4118805104a615541d94aaf869e17ac85f4aab80ae094a0f2c4190dc107860f081df03b2079474a41e19556075c0f08e689557342c73142d985b20dca552c18f152712d40854a7d89b61f82528ce1d0be5293e7d58fb522d529168e5883694773ba413a8f0693f307740f38e6a93df3dcc93a8f0e8edb478c3b649eb810e020c6f649dd81ae03446ea494b9296248c86e49cd89b2136c73f46d58b7a171c2bf444b89ca3fa436a844a9397091446e49c986fe22fa456c8ad0a7a22924cdc3091101) (ReplayFast.packedGroup 6 0x3fb42dc8ba5250a04bc5fc41339246257c2b3413180da126425082090be20604013826505aa248c08885cf001e0b945bb8131049a1a34154900300862d2c0628431066e04cc49a9256826706040078fed0b8e16e45d28133225e0bea19bd1e50b1e139c81542fb98121dfc3999115141504c60368499001e08245bb82e5094217c40c0802704ca479416a89230222159c2b1820d07ea40a42e385b90aae344402e813104220d2492b838317c21bac270854b0a463024394873321f21b1425f83af14390b561a58bf284cb060461389230b9e003c2f690df228615547f2893500be09945258c4907c2465488c873905d60ecc2cc82d5094220c4066928f056a22ec30484b7192e0c8c108815e85ab060486f83e10b3e1ce2104c181066e060403685f1004e2d845258559022216e42e382fb001e08242d084a103960d042df842f05aa157c814866c85ab060461385cf0ace09149599163068508260c085f1004e0b541fa91630716082446388ed094e043c42542d5830201b42f8802716c2292c17d842f0ace0914330916305aa0d0e0a4834285ab06040368b6114960bec2ac8111001e04a416a8345894212645bd43438efe10ac46388ed021e211a17dc559022216e42e3834306922a0c1de82d509420bea19bc033003e093c1064209868a1ca460441af801e03f65be8ba51fd901b60368337030203f41ff91d481fb06bc122806d01fa060419b800f0ab6252c491824d006220ac2c28209105a0e6c0fb4585860e255c31285850b1627c22c2c53912ae14ec31289e08ab70c1c11f88c70c4a162c46a442b8baa16144634345a1f2131447641af83020cdc07e806d0ace0ffc18385d50856158c2ac85c5001e156c0978113021617dc39887090306116c22e834503f206bc0d685491426240a234c5a105de07da215c00f0ace3d745be406d866e0604036842387fe141c603406d81fa01b4183c30710ca13ac43c430789e2139c2c58a9a80db0cdc24b806c847317dc39986c50e5243e480c864f1fce16a4183830f10b62484498891480db060419b80fd00da08e41228423001e156c4a584690baa0fd409785af021a10ac4228a93103121161fa800f108a062c5bb85a110ea214e41882b4908b175440cc6510d3f219443c853714f110ae15485a108ba116c5f792628473060419b800f0ab603f4036894b08d210ac1fa812f0062248c21185cf0ac617142df85b908da21141a4869f0ac61714007894b103208e40854845a55a49b48df48198baa17dc39490f9021a1314432853b10f110ae2348337001e0604036894b025e006c491842301fa156c21583430baa158c2dd824510320ddc2d7810d02163e346088aa50312200419f8b5516ee0ad240cc2450302248c40c810d0baa16ba40ccf8d18222eec40c45af8b0a1622234c337001e0604036894b025e00c4491842301fa156c2e78fed0b8a16fc2dc8bf708da11a408585af069208e434fc49f17c108e694281f30472418a2d7c00f255a49b4063891a88d305540a885a480db060419b80fd001e156c23485af00da0fd420185d50d3e09142fb872920320e2c2d48b108d3f17dc39490f90302003c2b18ba5025e23b4331c179098a3f9c0868aa5128a28dc44d406d8c0a003c2e78fed0ace17142dc85570d3201b42d28149093e2f845fc45af81fa16bc1fa85d50bee1ca487c88c711da1a7c2c588528b5f06042b382450baa17dc39488c711da40648d788dd108911a62118181066e03f40078469080610ac2b186630b5d21e62c58a7e90cb162c53748199f1a493c19f45af893e117422d816902ca2eec2d7446981fa060400783370baa108c7f685670b8a16e42ab855917ee11b4122849f103211a45ef48199746149c2fb8729118e406446e8879235e23b2211c337092e060419b80fd0696108c201842b0ac62fec40c800f16ea11743de46518c9e12a42538651128920661a5839902620cfa328c5a90952129c40c889a8c9f303c25f442b801e2fdc0978ba48847003c2ad8fed0b72156443d8bfe81fb0cdc0c0855504ca437c2f691430856125c007842301fa2e4c1a28c2516f90d16089926284cb17b42cd82650afd03f619b8c2f01fa46341a2442b88a60ecc88c43458bda0604007855b0b9e155486f840312462b8c8298a6881fb060419b90df001e156c2f685cf0aaa100c617892315c6414c432812f0846450c1fd80fd08562ea466686510c9d03f609783450766193c07e8164985f060419b914321be100c2f6824f184b2c84227911888bf240c27888ec87173024394838b11d9108e19b818120a6437c20185550bda15a4007855b086a173c18b84e108be114488c826316fa2b8c0978423192e10ae25283f518121ca41c58a68884710ac211864a984307f42a44b11861e231a525cfed1622158a19bc3370b1e292a4aec1f312b92fbe5dd866f17de167260fcad52029305e4bc82b4982309a41d98bbb02bd2fe62e38bf88bf70e0c1de85fa980f08540078fed0b8a15645724bf78b8e2fda525c58b14b214ec5254c05801e159c2b18c03880a2e9211ac5c7046911a6936846897ff0d04134926d05e216825fdcb2124da42841274bf98ab20d24936905b0b412fde2dc8342846b08d42b1496b82ca25ac0b14bf3a26e003c392d0a10d2e0a321a1c3450e4a0d0a5c6c5590229220616992ac8e4b))) (q (q (ReplayFast.packedGroup 6 0x4b46a34175a53a099c11d806e81d703ac1c5836500da003c24f84970c3a252c49181752142085c089913f16564a1417183a9039607cc2aa82670af20cda0bac36509360e2c30e806d0be20d4c0ba8625060e0d94036838b124609ac007894b0b3e0d942f8806d06a6125c24f838b001e4a140c4858b0f7a073c2308f528c4b0e2c30e892300da0d94075800f1296125c2f8835302ea09ac2d082ef16ee189447b925c8c4b159c81487d082eb248449185cf00da155486f91430f0e40a40ba8b710c4a167c06187bc8c4b01b43a3461d86ca126c075838b0c3a2fcc10b913f17d217ea30ec36509362a842f8806d06a60d9424b849b0716003c30e8b770b3e2fa4312872b1c9a1b540f786328c4b0e2c2f8806d06a60d9431288d50742251c31946258042115422b8d5f05023bb230ec365093e125c007838b01d616842cd80cd0b26126c30e862517d21962331cf271555196646a8a748c4b0dfc0bf8fe31556094c153805b24b518762f8806d06a60e2c075837f05624a7474b45f789ce2672075c365093e03ac24b83648b0b06345ed44b786f6305c0e441ef96ee0a8403740eb8baa0e2c1b2800f03de252c2c280eb093612dc0c492850bee16820c4c3770062006c5cc8b870522062406645f7860e003c1b2838b0bee1ca487c894b0062006c5c58b770c4a04b42b3861d07ea198c34f44b786ca126c183806d06ca0e2c24d85f106a60e84007894b006202bc491826b096e29d47c7859305a2168430ec00f1296006c4918ac300622ddc0c59224896f01b42c581ce81d70d9424d81ef2286091486f83650716003c4a5803108da006c82385f100da16141a985d501d60ddc9408625056a4a7414888e7019a164c0968189221a0e0c0678f8d021a29d430b918d0e7e1d0480c90f921fe0c5425b861d127118961bb8b7703121c12075d143048a437c1fa862505ca03aa312c7ed0be20d4c86f892304ce08e681487bc81d70e842f88353047203ac6fc84791ea108e62ea8c0904721ccc36286251ff248a448f4585801e252c018801b12460dec17a90a1208e0ad443a8f2713c62cac0c4881683df0d940f7849b154107be1b2849b0b0a0d941c5895f001e19640f78b77019a0a4440f41ef86ca0e2c4af85850cb201b42f88be906a620ac4b18845115e3dc40f981f503de3ab40b38ec7033e01ec8238dfa908b0d5403685f106a63dc40f981f503de14ec7568e7b1d8e28840fe8ca490570e2c2ea8be90bee1c9c7d9859310562a6430b853d07062ab48e5818d2322149a415c5d517d217dc3938fb30a7628848b5882b108a21ea4b1c65900da0e2c1b284550041148e8e585228cb32fa42f8806d06a60e2c1b288d50c6629d42c9865905ca393494e82b104622aaa32cc8d517d217542fb87330d8a0ebc32c458586ca0e2c4af849b17d216124afc06d0be20dec1bb849b06a623541d08be914ea3d4c2c985a10552251e23089628f4f16d40ba40218042160494e806e8c6701b446a8632832b1e9c7cd81951d1d0b461688539227924be1868aa487170e2c2c5890a924316fc2b090291fd90e2e1b2838b20a6241a48dc5cf1fe50e2e1b2849b08be241c8a190df048a0fd41c548e78aaa1e1c2c048d580da08b243dc06d10d921e68fd8b7090cb0dd4523484580da28dc488482b80da26521b2c58b0b1e0d94532481f982e0ac2389c10f21210d9640f8bdd0aaa0d94491800f208a12bc10a82d5103e2f74036882b0b1e0d942aa8923001e08542b188450be20d4c2aa9045006a09141bb898d0e260e0c5b18b8724fe03ec4978ff909c225aa422c58f105601b45ee85550ac609144c6875b0e2716242f882ff1a0a3fe434e86a520321c4c35387330d7e441a415c3650b1e207c5ee800f1246155410a9045095e0b5420f881a81bf037c15a47e78fce3eda40fc58f11d120662928c368fff10f46b347e781c60ad23bacf650882357a328c1890ffd193e34c81928b5f175430b43658b5e01b48a1824506ca19442c789ff130624ac32782ff0eea2bd2328c5af06ca450c12290df00da194427984e70e8e28044c28b2f12591dd613c87398d3a1a9c7f546518b5e17c4013858f16c918964c9853b13210e2e31285a9071518966048cd5118d0d961b286248c9f260c682892a86cb16bc86f85f1004e173c036837b05ea428481485990b3620c415a824117d61f247f28935227e1fe41ca836502c22e3c289462596c216be40f806d0baa241c2c78a491312189450385f70e661b142d74625801e42845f9859b0bf614ec89f8a5704262c32076c0ed162d16be527859321c248a22c2c00f21422fcc17a859b0bf60f3c1078b0c84c7155400782151fda474413181808ab70dfc89c44b7928e1dd449e4209a0c20822215c05700b6074a1cdc55522320f848e8418187fa06021a1c55322b50d069248ba2866f1e1c88c4327a05205a2132c0b717b1082613482d3056106062aa8405064d04c6245848d0e7101b6036849b00da060400781310a5e0854132820912460bee25782d5822a2b22132c01b080a09946024209830204c4104858f11cd099610a85cf001e3fb42e285bf0b721f9a104c2150bda437c8a18555251504c603682090be2060401382651246309c2508499026216840998245049a25e416a83f51fca46ac2ea91e510ea0ad4947837711760cdc32842d5801e) (ReplayFast.packedGroup 6 0x3dd421e8f7686cb1d3c1b2477f88723d323a7c74f1aca11047ba474f888e10e46b347479f0610e47bd41e590c61d6c1c681e5039d1d0606591808e573e147bf84411add1c962b6856b1e250fce2dd85b907e50fb63018e4e863b178430b831d0e810e361f6838d17ea271236dc44d0db617ca386cf9505611c161fb8a888dc325d41c3838912c91a7e68885268cef180c5e44663801e3e7232ccac504ba26ca328c603249518ce669843f0dc106560ca8cd28abb1dfc69b91570ab918b67a38eb31e6a3e0c73089411c21067e59f875480031b84669843b1b7a0004316819f1c4518b6719843b1c690cce2ac8564832b0ccc13981948a0f141c7b7461d8c3a44da315c62b0ada15bc7b4462b9e1215ac788449389261c8a312c6251aa234ac13b8ee08c4b3c045988ed88c3b38c439245f781a6419a2c8c2a11f99162e01d80390001157669b8d768a0f45046b044ff8b8a16ec43c44f18196434223acf691e2215bc7b9444b93320974545431187ee112a08fc6030a5a44e2072c11f01ca26040b288710b12008432b872920321ac439986c506ba25c430290f90be2233c1bb86cd06a62664087831108ea16421aed117122643da10ec4f50a921c347d6416581ca047c01089a31046266427385f90e5243e48fc849b1319047e80080e58b120bfc01085db02ca406c086811f06ba08742f88855021e0394476411f82ca16242ed802109e217d4394872720321a9c08f821d06ba173c87344f182ca2382181c4ff06050d761ae81650b12176c01085f50e52406439386a7023e23821aec165043a16242ed80210bea0bfc80d810d0e5240646828245047e238439887091206215433b81fd11da141c47484f50b15087648381658bb600842fa8729203205942f88589258a091410e835d09e248547ae914306a609ac6a58a8a89e3059410e835d0042162496282450be23d748a1835304d6352c45e435d8bb600842fa8729203215742c4421d843a176c1ae80210bea1ca480c8589213604340b285f10ba214bc7b080e50bb600842fa87290d6222e45f589f712fa2ad210ec35d0042162496282450bb617d439490190be208742fb84f1242a2a048858f5d22860b941a9826b1dbd170e34a82b889e305942ed80210bea1ca42c485f7043a4b1412290f91166225c27885c3114517de10e85db06ba00842fa87292032162484d810d258a09140b2850700421624962824505fe176c2fa87270d4e17dc30e9143124a2b1230ec5db004217d4398870903fa470c2a445f78042162496282450bb617d439386a7114622cc8a18537117a22ac7928a4510fd141e28383ff0b8315942e284d2843b05942c485db004217d43949019043a157645c9215150d08760b2835d11722b0455181fd09d6087429b89f723062ad21aec337146a059444285db004217c42c482ff2036043408780e514310cde90b8a3082cb15742ed80210bea1ca43588165203228f4569816b06ba18ac87c837f0be212c44fb86cd0936061c5438a61068e2ad20b2d19b0b82176c2ae80210bea1ca419b8a9d09ce05942c443378bb600842fa8729203228f439986c521f21ac41bf84f10b124b1412287db0bee170c4f38a95101e0cda2e1c4a70b863f9a2e0d19b0b82184e540853b14e117061bf85f1212e17022aec5f1144a15742588a348bef13c425490fb0b872ff41fa84ff8aa6159226bc6951a6512c624d8026812f1e845bb809701990e164a580268687183c6704327864e13cc2768938864f24b4273892a8617274427689da81cb13fc1a980e482eb05d449c84eb127901be08d837721e601bc08a416585fe0d0a072c52f0a06135c0b280e5064d0596281874502d205942588211026901be18582931fba01bc2074343a1f2129c7f383432165047e01083850bb63414316827114e5045e08f8117174917062998027023a252c1ff8923049a2bda2c8d1cb1ed9162e2a489028af310bc1f584ce831300a40c4430d861a19422a1ca5f0b8514960428b1282070cd4081417b8bbe05ea216c5e5085912560f1854289030dec24a429580560a52213c2d30e9d108e8ef927e881b4b545d6438ba3be2e621c2c38511ad0d967be8d6d08763de219ec52508da03246308678866f14b45ae809916b10c1e08d8533067908ee11d85f7132508ee27884eb132105d627889be81d719dc45c402186ca03ac211836509360084550411d87fe159a010c365071603ac010837f0a6640742e0920c804300841b2849f01d60e2c829811d06f60bd48508663003a411c38f411d80420d94075838b20a615a403685f106a623541d0811d05de167c7ab81751e0a160422b8a1082eb4a741338f2d006608a46888f510902164208ec06d00420e2c1d080eb06ca414c46a85f106a6127c79b811d02ea183c2d085930cb2138411d8253046209e4782423b8802016c26b417592f2207c309929d00a21ef208ec06d00420e84075836520a623542f883531e6e09fc773402186ca125c24f849b01d60e2c302811d1782008208ec00f13c62cac107913e80430e2c1b2849701d601b42f8800f06a608ec177859f16ee00840ba842708aa4a9422b86d500de07bc1518293023a12bc572411d823a018211dc377092e127c829800f103e0a44149830704a6014402d823a860f003c24f8497057210340e0823b8a0e476c0b4412d82fa)) (q (ReplayFast.packedGroup 6 0x12ac31142b38566159a109c21313be1acc2c4426984d224642ca42b382520d0c1bb860f004201841a2812906860ddc2ea80210be61ccc36287290d62018410989df02523d7489282e5093620c481489350566313417843458baa0fd42f9872921f21ac425f8fe7042612942d482690a4205ac86143438ace00842ea85f30e52173c33b90f907ea0c0c19fca79067714f4538431f857212845ec430382f23f9c4a285a311350bc601086d106b60d7c0fc885902d60652134c8770b462452109c589110a168c50c41298ace0fd4109802108be04a2109c49b0042247c47381298baa17cc39490f9025223b47f38a37109504a64608fe7118501868a18060822f171408b92b680c3084c10b809d069601845e6837d0b9e158c18f849f0ace3d7409483ed02220cec2dc8b950732187c58a81390fa1084e8a18061023a02741788303077a0ee413483910ac60cec10985c50aae2e8c34f8534866717142df8928860701842b38f5d0222117433642f1a28602741a581298ac63d74088812884d3126c030416586960a32030c16505ea018210ec819186e31541f1833c80c3018411e86f711ce01820b2c5f1004e02740b291430439059603081650dee08f61a1890282cb17c40308a39013a018427083350446183c2a8406180c202862f8802680c3450c03082f5013a01840b286f70042159c1a5823d05f2028413483c7257247aa134c4c31ede132c4988854847b0dd41c88c7f1a2a4ae430d9159067d059603082f50ace059411e91ed126a018404e85f105f20bc42618269248e0f0419f814324d508f60b291ed00c202741788269047a0ee40948562847b0fd401085cf0cee12ea030d1430be20184225809d047a087610e834b06f60ac4146830306660f7210ec37b057208742dc88310ac908f60308b330dee20dc8f542138b9e313c2b140618be2009c04e806106f60ac41a58f5d051a0e441ee40618be202740b283450426144c01088390baa1e5c2f9872921f2211c0308fe5126a064418c82211f6d01862e785650b8a16fc2e385b90c8a2e8c1e5860f00c22ec41dd862502720c62030c5b90b9e16fc2e285c70c8a04bc1e88129027e04dc030823c87970f2c1e98bb1027e18921a2c37507220f2a19dcbf70ac5087663f829306ea0e44182820916320d240a0913e84270874109809d0b9e15942df85590b820cec1bd82b11fb60f742a683ce8677173c04e82130aca171c2dc85bf0b8a0594322812f042615942df85b90b9e171404e85c702ca19142ac855704460cec71783970c1e1e5c25083450cb204f42a84345868a01fa32cc0610eee00d22e0c37523490cd61a58e2e8427084c10ec37d0439084e8f6809d066a0dec158830303861f8c1098391079d0cee111834b07a10cd649a809d0942130c2e0846f214a0d2c2e7822307a2057c1cb833506762e041a2c019068917062618935013a173c1a5867706ea180c7f2822310720f440af8191072e0cd419d8b8100322dec244909e897717e439490f912250c0e1bd82b910020f4a0b2c34b013b02740b2831f119e02741818165063f450c18f81c88607027418185f108950c0e46386590b82027411f85db004217d48a9872911da235c22f90f912260fd425d83028cb3027429681650c06246a2e0c09d043a0df40b2444b823a009a18fd0a10477123443a421d8b9e439491e409d813a08ec4cc80212286027411d89970bea1c9c35380e50cb2070c2e0821d0f3e112c50d831f14e51e7e04e80e50f3e070c2e083268f3f027411d88c0843b039432c81c3038216240109143013a08ec4cb85f30e4e1a9c7ae826b05ea112c31289c314e6056c10e4659813a08ec47645c1893e15265ec85668477170427384f3013a15244c2849b047517062c48549004221c42d1c10f0b4636b42f945498b12450c7ae826b01ca00842ed82ff2036043c42a82f503860704336431f844608761c1913e8247043c8eb9214813b047410e80e506f624e4010858903860bd434a854909c202741e783831f4613842ed82ff0bea1c9c353831f02462d4c0b0409d900202742e0454981ca08740e4929d03861a5417a89c3083e16241bd89390c4a056c1e785491366268c29b89ac8a9300842fc87270d4e0e0c539825d2286196455385371571087610e893d068713d4474421d919e231c1a18939120623a48a1800d0042176c2f987292032426c050821d1216215412e81a31bd10d0e49c83430fca24e427a8902868723a446780210bf21cc4384872f0db2231c072893d0a9207e439386a72286176c8a9810d121609745398383079e23e43cf8342927b240c49cc6f701c908964a2817110b5084e2e7909306f620041098225077e15945d385c706d924c61458ba302bd24b61c6875b0832073a495cbc322191f8e3f1826584ca0a7a490c9d7111e282c4988a5a923f23a41fb88ec922723b40bc88fc91cf23a427988ec91ab14a429048959c8633741398e3a847b08f45d280bd04d121265d28ae2908f212442591f9108d224e6ec816090ff02dc17782db103d12ae43f889309562252457d16f151121fe25484a7113521ee0fe862e90f321e44d285e3137921e62f285e71551211607784a28d5b1064356482b826a058240bc15b02ba067a3f6c0c903211d5e3828a6280e71d5c03947dba43a28a214cc0c705320dac0f98fdc8e9f) (q (ReplayFast.packedGroup 6 0x92c12688488c9b38f467282731c91190604f884f20121582313c4a9021e25a230cd24b0c2115de850848d2509045e08b80268857087c298837d038610ac38f44f1939a2b32201c4d9086e20f436786df09f9099e2bb81768437100c464416d8c32086c06640cf80423ee2021c01f006200b401986050c0605b43288267093a01a4635809f0c9a010c1d0903709e20f744fa80890c820eac72d85a105c6033c5bd908b219611fc31342678d6e423c13346518c0a01fc05c90350ca10d36122809c858f17ac1a682c720191f9629d8a4c8fc715542f491d11636032c1708fd9228d1f6612280ea8f3f088414647318bda173c3028181060a2e02397c02125891c2626c84df1d111bae28486828dc709342064171941a295449b889113b205c47f0422186a6088489f46d988321a122c5c24d049600d2109c58b00f107462dc85c704260742366cb8b06e51aee1c087b306e51ace6b58f8305063cfa345c7bb033e1d543df804116022f1a342c6850d1635f413c8d388d170a0c6ff46859e8a353413d8efe8b5716ac7a146819e3e136c7394659a2ce3442322cf410c8a0a0c13d8efc8c8b352413c8d348c4b065442b40dfa27e0dec06f40c385c24ab406183230f4d188e035808908fa42a2310cec304f23af230fc05f0c37016450946139aba145c68045f3885e15722d4c5a90872111c68c45db8fa20aa43de45d78742027a1b3c3671959170684486c909be120c3ec89aa8b57136c26c8e788b533b342208d168b2b18141d0809f08ca0e3c496862087df0fbc6884585921a4432290cad50322149a14cc299032646e225fd0c7062912ee2418f08896f01b47dc44ab946614ec51344a59486000444c42c5895612945df422f845e0b14342411787fe045c7f644afa0c24a241b544ab8ab2092c2b244a58b8a411425740df81be207a17dc52f0a060bec25783fd099d103e345840f159112066098b23042a2e3211bc4ad0c0617448d4823688e30fc48178fec88bf13bc74d444b9806045a201c8ef021e215a1e9c3ef08e10f3e1be839914d50f2e27283ca858f0c141c89269058d0f2e25385e30b550f1e4ac8d8112850f0671b80cc86bb031c5eb435ba0be0f321a2c5b721d10d0e01990f4867f43dc35d9188867b094407543379bd215c470443279efa15c478c431385fe0c4a18fc03103250c0e2ed8bc5034f0c0c18f809d01d628d419388b9034e2b02193c09d2446240218fc31f0c0a02742c48aa3120e22e461183770d9a2a1a18fc5d506060c7c036809d0bea162445c830b861627da18fc0eb013a28d20bdc6a702f50c2e394873320321ac4362835c834f07f4010896713ee0c140fe83770baa195c4ad910b0e520e0c1728671221a0ae40b581a6860703ac07242f1965a407a131d05304c50b5617a84b6856702ec2c242b18c061b8a109c881069103ae010821301d60bd410b913f070644047dc40eb8426162415880eb083e027421440eb813a2b040758a868563084c0e18e31044644fc2508499208e2cac00e8480850f0dec17a8334842702744834209842e02c2097c0e91f6d047e00e826a822b0df41f640bf8616139c4e940a186fe047a04ed14300c3045405080bf0f42252c7ae856300c2027410985b90b8e17141bf8209025e47cc1a486eb050d084e2b185c70b8a1e84905894a817f028408e85670426028420183f5022a00842b18f5d0b8e16e405f845f097502fe2e781850a5a02fc42440a181420452143c3dd0561084e08a85f1096104a62ec85d71011045610981150252047410ed17d13d1084e03080210cae1ca439986c50d624064094811d022a173c29784e10b12084c5f5821d050e13b429e8a52850f0c0c5124213a46623a208ac0210baa17cc39986c50e521ac480c8129023a018417885570566045418f83f50b120cdc181853d20720cf45a3411585660bc42ab85590426027403080210baa17cc0948721050e045416a42878426027439082b305e2155c2ac8061004217542f98129080a0a1a178c56505660fd403080210baa17cc094811d05e20c7e39986c50e5e1b6439486b120321624490833706060c7c7cf89f306ba22ca178c565056604a41fe8213208a027403080210baa17cc39083770e1a0a4c143c035050e0b56398870905aa40e429e88a318422a72159c129042617542e7852f17d604a4297802100c20acc28182f0863f1ccc36287290d62406445e835d13f50c0e451835d13cd0bc62f987330d8a0b54340910485ab289429e8a2a8567140c10e421380c200842ea85f30e621c2409488e10ac60acc1094115822a2d1a159c5570ab217143bb82d48427240c29d8212850f063c33c42139096308447941298252084c134d18d14e213ac54042138252184c2ea80210bea1ca487c821323e23f9a109c5890b46228a094c5d50252018401085cf042617d439986c504d20a1c19f84e10a520acc340849b06150ace24d8a00850f0ddc33b833e84d3084c27385d5004201842fa87330d8a13840948269144a279c340860f0042449417282b109360a1c1ad832684d3084c273856702520ddc18f82e51eba08242e78677013a0c142ea8061004217d439986c5144a0ebc1c18c411255084e09485d500c200841a18377056609a453c821313be05c444b4269804217cc39490f9060609a41fa85650aa616242f987270b46) (ReplayFast.packedGroup 6 0x75c0ce848901de080c2a284a3086a116c03c81731e0e18d429b86c909762c7a06dce9f0912011407784610946152c09b8de1009a073482340d585ae0b8c77d80671e09028e1f1805308ba3562049c51508d501ae3478f0880cf036c3484041890612242a280451c8203bc049804102723aec2a781eb162e3c3415d84d900ce028c0f481e71e0a39bc16d81011dea01ac04a819b03220d5409f8d33087e084c31a90e30d922c24142406b9e1a190c853883d0295019e78680830912024403580d51df6019c5bc8f110c2a3c120a5d2711e0d01ae26c848300d642a437390a70a2a20f42358f068273020c241806b008a390407781dd01a6068c4e38203057619f45da909903e239bc26f8204826f011472080410a8a078c0d081371e1a153c5cf8eba826f011472080f50906136424a851508d63c1c093c83d240a26ea07cc0f3135503de26c84df109e3c3202ac1591a6501160938f09091604dc7ec81271e1203e407b8055008a0fac6328950826f126c022403f807e090a093c0f91e0e03dc78680450a8a10dc09384b9026e39bc95385c10de904de022812701f203dc62a8f071e1a10dc02a854501de04dc8ac8ebb1d3e04e4699803f01ae01e431d867f084a071a093c0ef00aa2cec6f08413029639bc25d8126829703dc78680f91e0e10dc09c8d33108218d4364883c824f015407b8f0d01f23c1c21b80450a8a137458f86cf1faa1b7c3f084fd1d3e069c07d874c824307cc78240f9a54a3c2407b8f0d205234cc21f80f7205234cc02a88311bc24a94784805d1e1a210431a863b21121b7c09384b9024203e407d8e6f1d3e13743f0412781ee3c34022854509b213e207bc12701ee052c57e8f068297052c6f08819024e03dc333414b81de015459d412781ee01540938f07099624d2093c0450a9e3aec0a98d3301ae3c2421d803f107201e207bc50d0089015660d8c19008a03dc6f080ef00aa2d2207ed0291a6503de07b8e9f036a059c75d814b1a6603f478380450a62306c0d58f0d0996116c09341ab83364a94784843f108218ec33f924481ef059c75d814b1a6603f478380450a8a109433e86392132210421a80f7108e3c3207bc4cb169e04f41f08e6f1e1203dc4d5416781fa3c1c0cd804503563a7c42c81df0a9e3c3453e865d20fe4aa428a851708d63c2a0a5c0fd1e0e03bc0a9845d0272052c0b34127a272101a07ec0fd01a2034c4388d3281fb011407e8f0d024e39bc0a9819b0a8a34cc2a78ebb0aea19f40d9c63902eb452c7874127837603f607e8e6f024e22cc74f80450a8a1114420863b0cfe109409b8eba824f03f4737819b03563aec09c83c681fb03f426e8f09008a11dc78581138936199a07ec0fd0d9e20f4784847723263c2a07ec19b008a15147ea867f0fc215d474f81ab1d75011620180451d7606fc0de8c1b18321842022c6cb1bc2100c0cd81c5086a011478681530e3634ca022c1271e0e0714201873909c2118c30087f7027239bc0ec8f0909ba013c0938f0707ae01ac3658de1008a020c20181b30122071460c8c1b022605d407e8af101ee3a7c0da81b70c2103f6114824701fa094c76a47398336115422b8f0d078f1214699417582ea0f1a365c6cb08071fdc0d989511a2106ee09e8f0c836706ec6f087f70366100c0dd8de10d972b9c60c8c1b15d5100e07c86ca8377049c40c8f06836739bc78581271e0e06ec78681b300aa230a0ddc1c5086a054c22a8d331e1206ec1d192511bc21b3c3de87d11faa100c85c41bb838a115488e41b39cde136c7378f0b024e3c1c0e284350376115c78492510d9e3f543f08e9f0e7206cc4614739824e3c1c23b81c11bc106ee7378f0b038a10d43fb8d330376107431a90890fc223ca20ecd3310821ef43e890b91bc106ee0938f07007e071421a84771bc206ec0d98ebb1d3e202c1214127838a10d422d845d089e3c346998f09024e39bc26e92711e160e8c9288de10d9e20c47ea84038366225a093d2711e1607142278f0908ba34cc22d8f0d086a049c4188de109b20e8a093c1c5026e3aec2278f091e161174699845b1e1a10d40cd84d911ce4912008c6c9211210740088126838f2cec6f041c5838a100c0a988c10fee254409e8e6f15f23c2486984df1499071639c8c1b0f8207140e38ad88f8323047838de101de11dc56a89cf176a3c2a39cc4030fee144a2ffc2ff0e72426a201cf0d0fee28e42f88f0d11823c1c07788cf1d76151c20186831e1210bc21885ff003e03242f5807f0f81233e0a581371a6639bc22284db14992306077805d119e3c2447c8f0d09b2230247cc1531a6604f473788cf1e123c3c26f8441149923ce7028e9e91cf41ec92848c1949a10fc46048cf8fee017456f41678986059a459c1391a651fde3fb8f0711663c2c077811b1676230e23b8de0916703bc24484a3228a1fdc2708c5508dd1fde07787f71186117426588b291934afc27d48b39166167c3de48c381de1fdc26584a3091a22ca460c07f1a6522ce78786010b0218ac0108ad0913710fc1d148978fc23a7a442c43f09ba0e8e1d1884091034a94784487182963aea430c1731d3d216609b8e6e90af1454323484f828e39ba425c4411e1d21262238f0e908f112478748398c6a170409e8e6e903311dc78540ef81de3bec07488611a65202659091f690032dac5b486108ca3))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc69981431e1a226c21f8de124a220c43678f070dbe12f427d8979034d013678480a500763aec024c143002100fe1b483dc802301147208e6f01e601047858f0908fa00fc78384771bc2004486980a6808f012458f86cf0da63f5431e8b39040900460228e4101e60104785847d00763aec02681c10fe205640cd8e9f1e1a077c21b84dd1376004432a403f9cde3c2401f8de103ce00ec75d80471a66056478684dd008a39040208f0b040a1994369806b24a1011e0208f0b008e2214786404780823c2c01d8ebb08b6153c023884b074500fe01d8ebb1832306c3b58830807707740208f0b008a390401d8f070092015401f807d086a118422a8d331e12035c03c86390c45028e5779047175e48f203ec05500763c1c0208f0b08fe077404480a31bc2035403e8d3300ca06cc85440d581ae135a051c03b1e0e010440c407d80823c2c34a84791bc100fe786803b1e0e010478580451c8201f474f803f01b203540518a4c807f0104785808900763c1c23f81dd00aa00fc69980451c8212f41ec843508ae124478440d583e2010460c8c1b09b23224784848b15f210c41f58c9d232a0d0415f407d81ea067428b89bb1af220ea02ac0ef00fa015469980d501ee38ac78440d588ae118478480a589b23c3202ac0a505760114720803b1e0e01240208f0b08fe015407e843500f218d406d80d51e11036e21a80451c8203bc22a848b1e1a3c3c92c800f1cde036c06640fd80763c1c424803b00ea0aec0228f0703f203bc07e8f0909162be401680cd01b6057a07ec0451c82012405280790c6a0104785847f082603565db85c11cde035477d859f0c563c3a06dc0411e1607c493c814a80fb029401d8f0700fa34cc06d88491499036e0228e4100763c1c02480411e1611fc21a80790c6a18ec36486df163e3c2422a8f0d0a8e32d203ec0411e1600ec78383d9008a390403e843508ae11847848ae91e1901f603e8e6f01aa3bec15d803b1e0e011472080db01ea3a7c04681f10e223c24526843701f9036e03e8e6f01aa3bec06d8ef505921b9206dc07d1cde035477d82bb00763c1c0228e41011e167c78882cf1e0a07d43888f0901b6049c07ec1471e19036e0228e410336068c5a08de081ab03bc16082bd05863c1477a8f11011e072a03ec0411e1600ec78380451c8235d402a8d3308f2378434a80451c8203cc0208f0b08fe10d422b80a71e1101567ea863b014a00ec0ba8f06807700ec8148d331e1e1104440403b81b603f478681131d3e023406a81f100aa0104785847f03ba011472080ef00ca00ec06b80790c6a18ec36486c700fa19fc15d8203019a122c78483db24a214dc23340d581fa3c3422d80d51499044e07e8f0d00823c2c0228e4101ea145c0b9883b1a6619ac84c81471cde26ac44040fd81b607740228e410a8e03f401d824316ae34ea06dc0451c82066c0d188311bc1036602281f902c5028e2218f0e80d710f4787403f80ca111406b9043007d019e07a8e9e80ab051c699404180aa3aec0358811008101560778c19183601546f084890ed6019a02ac06b014601540ac80da80ab020c03580451c82050c73780f303ce213415d80d91e1212ec26f8ca901a2015206cc81100d5029e4d584df0cca1b4c58f40a380d604dc244845b024101ae022806b1bc2036402680a3014e3c1c2298138814f044c0cd80a307d2123c0538e9f03c6011472080f51e1a26ec32a816f04cd044e0358de101b201340779046814701ac6f080d9009a03bc8238f0d1e1203640228e41014e3a7c07a819b024e028a06cc06b1bc23c342328c19183634cc08980d901ae3bec75d9193164a3c2421f876b09b201147208831034e3c1c25e88c91079029e0358de101de1224053819b00cd029e0b3851d00d6378478680a7002a07ac0e088311d7634cc2428f06814f059c28d8045186e306c077806b1bc23c3472080a7208e1e5c418897900363c1c0d38191097a22641bb8ad8814f01ac6f084891e1a06b475d846d0a8e011472083d507c60fa47838f09097a10dc26c80a682cf01ac6f084891e1a01147208db10c8e3f7c23981ad1e0e3c241ea8ebb097a10dc248406b82ce01ac75d416788ca059c34780450356028e0518f0683573c3409f8e6f1e1201147208177a4b23f5c41e406b88ca059c0228e411e1a034c0ee81a30a8e080c051867d1e0e429c41e806a82cf34cc068811382263c2a0a5c0451c8207b40f888611d75044e0228e411a6600ec07784890226128c21a80790c6a1b249388f0d1e0e20f48c98f088227122469991d91e1a0114720803b1e0e111403c86350d9220f40898f0882730f8c7ac8fde826f11443334121808219a475d40db808a390474f81a11a66034407a8f0708b23c3440890d3108218d40b781e302ee145423740d59cde4a9488e404781de2bbc88e40419e1212240778c191836036c0238d3308c2128c0208de1009a431420a81c0808f036c7848489008a390407780d7026e18d431d86c90cfe011c0cd81a31bc2019e19c9046808f03bc09c8f071e1e011c788859f03ba035477d8bb500ce048209cc48901de116c2518545166d04de06b80451c8200ec784884b00f1036e78481f9008a390474f80f5033a075c06d8d330076035c09b867d0cf618e483f807902ee024c869413783f23c2406d8d3301ae0114720803b1d3e) (ReplayFast.packedGroup 6 0x8342ac8557184e017c710803480bf042c0a4805ba26e093a02bc5550ab2171c04d850f0186019c00d805f0ace093402d8111096203f406c805706ea1c5a02bc0d900ce030c04d850f0b8e156400d805f0ace093402d85550222006402b84b101fa041c948854b0ab215540888567048a126c04d83f10b7e143c06180670b9e151424c81130786167c052828b1122219c6a5888c814b00046b188bf00420294090411387560f242ac870b160615540888567048a0fc42d083d10b3a052415d8cf103c2044c00088bf00421eec3df86850242105c2fb41138aaa0fc40a48cf1149a205c3dd87bf0d0a223420d85f6820f030c0338107076e0ee40af84a103961682083c09b0b7e173c06240d980ce030c04d850f0b8e156400d805f0ace093402d8555022216fc00c84b101fa1c2c2e780d90702031206cc0c300ce0dcc24c84a101b21fe48c340fda2b2065c0af829906c60dd4396405f8136143c24d80270136143c2aa805f013a2b4402c85570936140c5a7801b0186019c2a5809d0792309c2e780fd0a822fac48740fd813a15542ac8111032a22442c681128137026c07b85b91ff6026c07b849b003e15540338551003a14bc29880c301fa02742b38831169e05840b49159020e0d4c8ac832d032a22b2083c1c30222189207ec09b01ee126c00f8555085e030c126805f0aba23a207bc70f0ac5026e24d80670aa214bc29886070942030c2e7820d01363fb407e809b1fda019c2a8852f093610241f08fe523da08342508531208e030c34186011ff63cec0888351126a16f41278ccb0de245643fc835d221a049c083886301ee1cac7c18f170ada22f2093ca4d0eb6374429e888681fb10248f6824f126a05840b480fd06a60cc419283e6820f18cc18c409b80ce126c06185510a6214bc10685b90aae3fec2aa842f0abe157404d8a6681fb38c485081cb227d026e010809a8187126c03385cf0186158c2b385bf0b8e16e402992a11701030e24d8051094201fa05fc2751981029e6ee8de904e6333a04dc58922c629042d1888e80e30c1449540678a9e153432c807100ce026c2c9869705c6173c30483bb0706052c0538beb249d029e0078fb90ef1026e2a685cf0cb201c43048067077604dc25085a105523ef2038c5cf1f8e049c12b82010b41019e03880670446084410c860f093604e424c86590942052c09b85cf0d1a026c12682a917d6248c15285a1172e02fc061800f019a2e8405385da81870cbc4fe40bf80da0cbc7b68f6f1d5e02fc28b87b105f5026e06a809a80e3088c10882190c1e126c09c813700e216842c882a90137193c35d40718936019c25081370b3e1a3440487bc80cf183c24d813902c605340a08211078a04dc0ab860f0932126c04d8659013e12840a585cf01fa155486f839b00be4a9411880710afa093c40485930b3e166c5d080c317d62c5c007879b0c5a12e4083816710261eac03387c482cf33dc26d8e66820f15a4526879d0f2213c207ec16302820f1409b814b01fa416c15487b506a503f624d8f1d02c60f1409b8499029616842c9859d05c20d4c0a6814104320f140ab809b048a0d2408387b3060a03f20b1c14d042208641e2813702ae183c24c849b013619640a582450b7616f42dc851f0e8a3fb40b38fe500be4a942d081930812164c5cd8373005a0e041e08ba10bde029c07ec163149a05c403680fc82c71d543df868502c634240d088a110b6272443b858d0f25058e34287bf0eaa342420c81a115a201b4090414b826e173c0a58fed093612642a7854d0cb24a9434186011ff6055c2dd85b70bd60d1428f913302ce168443a928506ba081c0b1814117d605bc0e7838d0db21d6a0b7c4f10d6603dc52641638b7a058a0b3c5bd0b220aa432f8b7f02c71a6410c82d90701052e2dc854f1ff504de09b850f188d04de2a6854f093604dc09cc6af0cb22d7a09bc219026e084424d840f0326006c1064137813a0864884854d0932148c25988d4824f173c33b84990a9a1862090c87d0f26217a089c899114a01f418840fd82e2195c3938fb30b5e14f43ad8a0300ce275207bc0f7089210fc7be40f78ffe35b207ac24511ba1622079c4e101e61ca4604894d0a7a254a079c30505fa1384358924301e6430c112853d12a6217449d806d0da2067484e40f3922a14f448b40059eaa3abc7648f2f1e7a00146fe404586a60112077c62b13dd036e2708ffb147103665f091a081ab08cc38540a784c20442022c011008a2b42052c615064d028e02f840b0a0a20a203ec8a508322242035d0df22861c7402f8ade80cf0e1c25b405587121d0a026c04d00aa361c13e8ef280ab0a0c13f8d2e809b3d2c6aa82811dc901260248045a4ea11d2020cf8f1ea900ee3108eca802300440268f068023015421a80491a6600ec75d8c191836004431b884100d61072008c0451c82004478680491a6601047858f0f05023b5401d8ebb01de23c423b8de112f2066c0d680671375004602a84550021015600880551fb2007c0268f0700823c2c0778c19183611dc0518de080ab122c008404da54a0042024d0291e0e0104785801108ae1a54461401180763aec008813f00763aec699804d1e1210fc0248f0c809b015402680411e163c2401d8ebb1832306c1d1806b8ed6378202ac04d00763aec00880411e163c240228e4101de)) (q (ReplayFast.packedGroup 6 0x5b62968603082102c6058816c83c70e5c26041e18c0a175a0eac5330ba2107c17a909303a9077e1c5831f06dd075e89582b883ab0f7c47141cd8e1a099450940df85ea037a0e3c03517163b6a0e2c7df173906960d285888383003c047808d065e1ee2058c20b016102fe7c98f1f04f635ea053c53b16390136053804d197e09ec6ed404d850202fa006c357001a01320dfc90111a62094475406980d20b2a0dec42f205e43f2028c2b900a2201a0ddc37d20d106d623688ba825304a445841b39222043c43641ab836606ac37b81918356000455184ed0bb200842fa81b3035606d43eb8a0b11c2064451a41b5835606cc2c4852f0ba2000441188b9120e2fac18541b38366139c1da41b3954600040d5c269023700840d5810d023608740da8121036506d64078481154506ce2ec84bf0b1106ae0d981ab158106ce27081d5043906ae27a84eb149a2c8c0d541ad93e6069c122879283572a8c2758ac0834b23744f941a1a27e1c7c81a9046833f017c0cec001019d03662d480d883230ffc1624179861247ca0bac1f306cd05ce0aa881682e317b4131409786fe025a0b1c50f0d71036e1d0860300861e3a066ca610002270202dc00703250106066805b0082017e86f91430e3a0f843f1405b93e6162480285b90bd2158c039824500be2b12020c05b019a162402083531e3a036c4d88a9b145e058c2848b27048a0e84576927a82c726c454d85e7019a28bc4f985891502129c31486bf0e7e346c2e440db819a162402d80db0bc617944ce40db93e6296c78e892304d626cc1d0816301b6163419341638b4e18a4354878081b71634216405f91ba1a7435387811365016e066805b0ace3fb41268557070601cc0b483770715016e95280cd0b1201041a983f507060104491826b00e6036c2b18b27188e171c54084e1029214440ae815502b62c3c0b1816700be0e244c3899d0b1a19b41248b6d19ee0a8c02d416793620e2451741639f0e058c37986a51a0a26ca06dc07306ee0fd41c18245049a05a4587838b05fa16f41fd83fd1502036c7c38c3d02c701cc0bc8fe70fb61a2444e405f92f628143568a1e8083248c135801101ca058c30085fd0b7a16e42b18fed048a059c02f804100e605be5878169854208ec2d0405f87421d041bb842121e6017a020c0111eaa01044d88a2f04f22bd20b3c45108e1058e56389b4819b0334067814b8c3a0d440a582f5093e059a071c01b091a0bd41bd913f03122e2447240cfa142123439a8577227d033686f9029214220242cd8e31091a187406782f506f60d440b4913f02c6033487681f701c644e401388b5033e133449a41639c6242840b4913f0c3a0d448a1892305ea0dec1ca82eb056a234405091bc819f38c40b190a10b2605a489f8383019d05a61078ba082c717c417a814b02c6059e2bb820905ea4284099824d091a248c718837b11a23edc16a894b05ba00c4066829b034a083c89c913f0a6a1f4c5ed41638c3a17c42bb822082970bd471884811f6e15dc3cf41398696187209bc5e30b1a15ca094c10f1501049e0368656824309140d341138c360832085c683020f437c38e845107c21f8c8a1410386f60bd43f340fd866e384a079cc9b0876324206cced11d9e10ec68e40018936000429480a50cb2147a061cf811d0635b47018f7d110a3e0a052c4ad184d026e5958be101c9019e23f84871f21017e0f785a080b727e402d84df1c120a5c768405b9cda09cc0888e7680af0fdc52640018936026c00085b70a0616e47f691ed01ee0fd42b182450b9e093c20a805709c2016c2c488ab1f0e29e202dc4e1004217e439490f902f20cea02bc5cf000216dc2dc85630136140c24d8fed23da03dc12784150a1e0fd412284e10b1222fc7c38a8c800b16e48fe40018936026c28180670002158c7f680f723da10240028057226e40b202bc05f0696010a002c09b093600047f68563000a015c804839b0a0603dc20483e11892309c28780c30962016c1ac864b199a0ba424e80210ade2aea02dc5cf0b960c841a940578136140c24d8001000a312404f8c270b9e172c2a5809b0a1e0d4c19185630a06126c7f691ed01ee093c0138155048a173c89c82af0552015c40b89c880af0bf427080210bf21ca480c830f01e500160008fed0136140c24d80f71fca47b462485630a1e030c03385cf00ae027c013874d02be4564127805b22720abc15482a50516001401089c880b7152c04d405780023fb404d85030936158c613850f09363f9406180670b9e12c43a6856102be040c2e540018136140c24d85bf0ab2015c10680010a62156c12740018aaa1564088849b013616fc02b80c300b6019c000915902be017c2e785c70a1e0d4c94881f320c60d8c062405f8a0608342e7824f06f6031202dc09b0a06126c02b820d0ab2019c0aa805b0136055409e85cf00ae155402f833301c9017e04d810d0a06126c10682450a1e138453d85891d722a32000c09b0a06126c02b820d048a16fc2e785c7170215541f885590aae154c613850f09c2030c033805f014a00d44cd80e515a221e406c893711a2000445f40d981b2290c52a88910c4e263a06cc8d10002129443988a507ee0bfc1e540a58aaa0fc42e3800f014a04a42fc872920321e2c007808f0eee294418a83710efa1d2a052c08b0fd600043af405f8b8e) (q (ReplayFast.packedGroup 6 0x4081861d069603641df90a10142107c000806b02ea450c0e180df0d2a171425a85650ff201a20bac0d91086428420f8e31049a092c56180df0aaa312429340df81b2210c2938489250903661bd80a101be38c406c894b0cb2428425a82dd17ca149a06cc28d06960364035c41f00d6067206cc2f500021e7c7db40d18002040a032c00105ca07c412280650402249c511817512fe0c4c4414065848a000417281f101a201944d884e913410346122800105ca01944d886c310dd019657a85888073075c105800100721d6c344881a8073163447b81d704163c747718001033600262cf884501fa021423d81e900ca00e406880950c7e061c00482cf1e55019e0eb820b1e3a3b8c2b38fed11ee16fc2e385b90bfa3fec0ef814902b6183c678836b0cb21d6c1c681cf01b210642c6859f03b635f44ee80671e4208bc79842118e4a0c9a105cf1d1dc60004105852d05a2206c2c683270b3e1caa105c38f03bf156c17381de8413380c6f1827b198907ee17a8201124604440cd85630ace083462385b90aae014c01b85fd085e05246788773009a167c0ff81fb012a003431f8187059a0b3c76b8d3505023c620bcc3770c0a05e456c42078a8e3b2a101c34d11b90806100800114290806540853b141d048e4d88123116107d63568a0a83e3262c4468933147e29646408a0883bf0a742d040e1964a03845ca856683af19843518566825f158c0008661025d06e64638a5111ad06d642a85a311d901a639e92388013002403440178012005a0d0c0091a85061e00486dc82ef41943d04175942e13bc517416d86ea1ecc1b541598a72487a028c69500a104fe90a810f229d03fe49182411e4e0bbc2d040f9804217d439480a9a03223744f6405b80b63452044c37901fd021e07486951bfa01fc261804f1ebe394c0448f67010e190c0548f6f02b22f1c76440a987ae12f421b8177092239f409f8ec8811301fc00f8fd909863d7c34a8dfd091211dc7b64087a14e426441e8f6f028e03e473e40859a7e35f42b88d86810740b434c81b481032afc12e89ae80af3e0c78b82791e7d002e83181930036077a004c00900160eac0728085010e049c39486b106be1edc1828671105e173c0108081013a0004413853917ce20743ac81870fea06146648eaf06561942005c00900ae002c41780a902da05d40d081b903ae002404e800101060a9c0814083a396149400480210b9e424c04480830a3638320ebc0090042027404080850106127c4a58979031e37120dcc00905ea17c40408209004e06a61c9839503ed068639486ff0352002404e8245034106a6042808911161e120d0c6ff203202140448d050f3245b428c4179800214d20bac009239605d406a809c82eb00240108089010e3cca0b6c009013a032e1c88c7f06ea16448d140a98b9e1ca433880850106032c00089f30ef61d941bd85390f5e045495c80a881971ca435883610b1102a63d281a90e91002e00580010f99015e0108656801302a402b87610012015c065876f17ce19cc376883f02da1d8c557876721821da20b6c0570012032c3b78be70ce63fdc41f8d05242a09143b38b270ee1032e02b80010ee1015e02b881d0a7a2032055c52915b1015e02b8085010e02ac00487b70faa0d7c35a867517ce209c000882e801300243ac40ab86ee20fc00481d715b214a40fa88268153015c3ea4009801220fa04fc1850709002602b8c75001100fe0c1817880171f2c29d87c2801300240f8876e8013032c04f81750a4a020c04480871bde00fc0048e0124ee1f4a004c08902ea020c04f80090c2a383a004c09f010602240ba803f0a4a2574700816d0ff636bc0dc84df09b6381c70580090a223f3a004c0830112002c00480a9015615a42bd8de706362e1412f40cb82da00fc04f81750a4a022404180871bde032c064828882eb00fc0b6809f034205d441a8083010e25746f58087010620d43fd8dab1fbe27ac26f81b882eb027c41a8083010e2ca401f816d0b9a08041d081750bd60f4a100c083013e021c6f886151bd5068601f816d22d2080460081a1013e02140418dc70c2a36ea100c03f02da459201fd1cb0112020c04f80871bde0a4c292803f1c02080404480830c2a12347074201813e020c0448525010e37bc1b48e0102fe18140b6837f01022b645bb81b11bea375c1d687c70a721f2a0dcc7c3070e1ea204fc09f037220bc2c38b9101320214044808723963a9c1538c47041a116c2b341b986fe1c0c04f8587172206e429c881c8373021404480870f9620544f98a810e020d7a04fc1b9013e10420d0d16522f2409204fc5871ed6180c3029151007e0a7c04f80cb2199015e02b81a103db143c8e241d7999a161a0d0c057000220ca02bc1a103ae015c29c882080af015c29d87fc80af4714284851109c20214044853d0fde015c37e41d78342205429e880283430214041883f0b9a47140d085890a22142440187dd150204543a981a91ffe47e20d0c1a10b9a075c08a853b0ea1075e1ba92b903ae07b429d87ee83db471427080850106043c0d486730dda131463c851100ad075e29d8782834307b441382010c06241c17a917f06f644d485082031e4e00740eb8b890341080e17a837b229a0722100c1f105ea4284491865902663c9c4688b0283eb14ec40641f18a761da20f6c5cd0229) (ReplayFast.packedGroup 6 0x127c2938ba301f6224a022c001014a31247f285208073002c01480010a6a01a401490130072002406d8ad88073401402283448017002c1a2878880173fb426486830052002417884cd037a3fec2f58069106203fc1d092b90002307c56a800b03ca002403483a1000237444ab80a700a900a60048fed00d6404c034804112460e8432c806f0d06044401c807100ee00a404a8468812f14ec1c64095874240a42cf807d8a760e3432240779fda0fec3418069074203dc0208923129606bc7e9813501164b3405786632052030c1c684e30dc101c605d812d129500e6341803880df404c288810700733fb481480690742158c0008ab305de00e40e7820a80d7131c7dd40598aae248c2c580350c3e159a020c0090002010202ac00100b20154020d013008101660348a2480ab013418088a303fa0e1c1d886a10d7e091480c8bb3164e29c2026c009000201344f9403d8be200fc000809d048a002401b81270e5240640d28021007a046c2ea858914a2013629d89e6807f00048c5403d824e027439482452032162446e8919062900de034800101ca462a00bc69f22ce149a004c069006e158c7f6803f009a00241cd85bd0bd217b45d5835306ee43cc2c0859903de08e2004c037007e01347f6856301ee472c1bb892300d20004238805901ca01ac8ef806f042a01c40b4902915660dac1b782ef11ee16f464485fd1ff605540ad803d00aa00e40bc82b316ee11ec00b8f191c923b040048de8802f097412d80cd13f201f403b82091caa3b2c069801680fb39ac7428e171b5210640d1886880ef01dc6728ccf17a2347203bc9f900ee068400b90991c722db405940558002015201ec001239600f402ac065177a0b4201ec8f705ca163452680cd04ba07d402a8ebf1c8a34e401e8de480ab178c2b5805480e30d4c2898a39246e2b42037c37701ee158c0b4838a80d701a402c803f245a1d0400084a280b300fc01b8fed0ac6181400085cf060a0164035821507ca0f9c8d38b050656009c289895112d501ae1ce83050e4203dc7f6856306ee181403480010b9e162c03583710306042408080fb0eda033c17b885280d705a42b14059860a00dc0b78562809b0ddc491804d04d60c14257404d81ee3fb41bb8923009a3e9494e836b07160f843d3404d81ee3fb449187210e6100fe01b8fed07f603dc2b191cb06ee248c034803f009a1b8c159887f03ee1cdc1d3404d807e00dc0008c1300d500fe01b856306ee3fb41fd80f700d214fc5c5894b03063f74153829124ba07da01bc5c70aaa00fc58781690b72155c01f80370c0a173c2aa85c50b8e2c3c148804d025601c4886837721e6252c0c78001023a05e48de404d8b8e155401f803700de16e42ab86050b9e17145878291025601c402c90130bfa3fec0ae842f221a05a42b3815b02aa14241bb90f3000205e45598831031a2ddc006c07d0fca1dcc246804d001901f629d8aa6809b01342c682110c9a00260d1800880e301a407280710dc6027202cc069085e0ddc0008ad1012a09342b38053080a0164255851314720ae417286c300fa02fa04ac40d237901be2ab8555085e00dc2e3803f161e0a441bb85b90b8a181449180690002173c095806f08460d2407280951ff605a4284820c812b2b4452e8a9f0d5a26d2037c001049a159c04e8053080a01bc7fd8ad114ba28e42c68c5680df00041268567080a2a0400d873d00a60fd42c48513202601bc55384a7024501be27080010b1201bc087871305fe03342c6864c80df222444e86ad10d500de2e3803f161e0a44886837721e615542ab85b90aa61714302892300d200042e7819b183a20b40bf8183006e093404c894b0896159c04b812b057210bc01383f515b22d3c029847b20263fec0d88c8909c233c403780950b12059c54092650fb61ba425490ef02b1025604d847b0ee601340ed81ff012a123431f800d059e061a04dc77302320132037c00109c20b942b383f5004e01a403781fb013622543b9804d03ba1d7204dc3af0d7e43e4778406f9502499437786f30e0e1b141d78a2f140a287c1088136808b00041788534807f01a4022874101720ddc2e390f30aae17148e59013007e01bc293818f06d2162c2a482b6807f0ddc2e390f30b8a009c01f894a80df173c5f583770b8e43cc000806f090214d2037c5cf008a01a43a0901317d602e41c1800100de138428984c91f6e159c172824512ae46f45e591d3146101be06480690172000411385cf17d61d042ab85c7091a16840eb832900de14d2022c5c70aaa16e430285cf241e15541bb85c7084243cc2dc80690002168417b842716ee2f8404d8ad5200a0112067c68d044e057a058c37717762fc458b82270b0a0e741b6406b8b9e14d45f54069827201ac0cf85cf06f602c485082dd05ea01ac0138133054e0a6c308848d101200040348e31019e14d43e484a321be12e410a84cd01d2162c078868a81630344035ce311296127c49190a1003600c4246806b03920b5443280b103960b8c1d4928502fa15543c387a709fe33ea058c48d00d20dec2e780e30c3101ae850848d1c62252c00d8923093e01a417a837b00020b7403580b116560bac0a5406b85ba00042e790470536184429a90530b3901a617a837b1c62028406c887f00d2252c24f81f71246428425a881f07320e5417580de80d3)))) (q (q (ReplayFast.packedGroup 6 0x1ccc009812701c900560d392208027016c0258013008e00540938729203217540d38245061e03e417e837518fe08cc34c829880b72314025c013009601ac68a8047002a069c3ca81eb0002016a025c04b00d2253a035c06b0b12004c023801500da05941c881ac80d747a429d80691521012e02380150baa048407c4047a26a004a00ac8ff00260a1c54b4013802a162400989a900420c0a009c01500262ada00ac015002601a447f40158b1201a40d3824500424b144654013a38a143c0099207000a004c00a8a9113522d344544015a38e001453b4013a38e480c02f8589114e269c540813f151d00360388047009600342e7806f02ae05743058551076601ac2e685d108ae0054009400d80de011c2308075195e003403a8c5904fe302a03ad16100de126c37c4013985232bc2d885ad0b9a32642c1801280df011c006860d00ea170c0374075a582011a037c0470d2a011c025815102ba01bc035860b0c1a074c02f85cd0ba223bc10d8b6709ca23ea037c04b02ae011a035c04b008e055c035804700de118422b8075195e053c64d4075809601d42e88593008e00342e7860d0b9a01b40a28be912c2370c53a407582a2011a037c06b008e03a424684a280d7012c023860b02ba1542025c047009601ac230812480d731cc02585cd00be17440358c69087a01ba035c04b0b9a017c2e8806b18ce110c037c51318e101ae02385cf0ba21eb2025c5cf0b9a174424d805f18e6101c63380210e09011e02385cf0ba2101c023804b00d6017c223843b001a01bc2d08c9b04ee09f46158fc9181901be0068c5c80d7003462882831921011e035804b00de116c22a84350292055403a82830c16183464d8c91173a011c4004075801a31446298b8316b6011e24184df008d01c600685a080df126c2e785cd0ba201bc00a8cae80df126c00685cf0b9a1744037801518b101be141804a80d7012c0068c4b050631ca025c06f15b601ac0258b0680d701bc56d81e700d610d422a845b15fe2bec26f8483163e1b3c7ea8205100a2b5a035c5cd0ba2144c03585d10b9a173c2038afb0eae017c27084130baa008436d406b8b9e174424d805f080e01ac585406f95e6182c2e685d10292050409d8b0715c2154456b854722c22a0426c84bd14722bfc2278afa80cb06cc4ca4033991203b40b040138ade2b42006c59f0066003402f85cf0b9a004c2a18b0b01ce1a8c03f8c91003e10bc64d84370fe632ba009c033001a173c2e6917b00ca2c2c0108013121101960738e2a806701bc032800d0b9e16c42d68af91e3a122c01980130b3e15fc16986b7053a0cf4041406f801a017c2e785d1080e01d4079806b80d62d1457f406b8872110457d40658032023c015808b1d2240fc2e7906501d6019200acbe9115d003603b84350c161834006831700da01f4639807102ba056c0aa814916162fb40e28800801b126c2e7800d00262402006c5d10b9e2fa42d885ad0b6a16cc042806f0562122429d8949146e227c47a8015001a01aa042c5d10b9e484a041c60d0696019417982ed03c6083c1e6407d869631ca03bc01300c901c60c88021195d01be2e7842880d7004c5ea85cd06a6173c46f88cd24560e2463140658b9e1734484404383c2010c34d90a280bf019402f40678c0a022411f4065800a298202fc8e914ce298401b81270e52406400485890406275a02cc96703f20e1c19f4055800a29b2026c4f30fd101160ae80868083139490440399f32145c7594025855603aa00bc00701d500360bb82ec801714ac256869901061fb433c4005801a471c005920306a20012006d0130002002c006843302163b8c006800b0cbe48ac81f828f0a2240140708659188e16f42dc902d0d3203dc7f682e701aa1c645be813508ba00a400b838d039e374c01c804109b22cd200bcc47205a0094366836b0c1e005a020c5710ad63ca407e80850e12226a01cc6151afe3c8c13d8f96805313c4553821116790036006800b0b42404c085848d000208d443a823f250a0d7433791cb08420dcc30780170a223eda00bcc471ff61a642dd8e98801b002c809810b001a0d448e39203000b00142fe400da0260e842d088090002005c80285b9001a3fb200bc5a1091a000401c400d88ba191404b8072801700040348009001600342df85b90aaa17f407f834f200a011456a89cf0abe0e7c0338ab2801b002c2dc8ffb0bfa056c00080690082002c2df85b91ff617f402680170a6a002456c815d12461554088802905ee0bbc15482ad0ace4a9422d815515aa404c251839f001900a60008069001616e47fd85fd001205744918555022219b446890130a222b544e7839f0051013600585b90f1101162b3892306fe2e4408940178142011400480171246159c30f81cc802f0284022800b0b7e173c95c800901fe46cc2dc8ffb0bfa057417782e509c215542e2804100d209142af804d002e02340b58ba322ee01640e8818b200a1c4403280550d8625dc43183650199015604b836521d62472022c00b0b7e16e42e385c50b9e183c1f7851e805317f47fd901302e6218c322400b8052158c00582a920261684246800100be00e64e7859c8053158c00582a91fda40a400480690082248c22d86831ff604442f583a100f9002e0348fed001200a40058039008a4014855894b0cb216ec000845b2052) (ReplayFast.packedGroup 6 0x24bc03b829500ad01de32f85a080eb3fec2dd860f0702472c28f91ea80c318040a8803b00d204140129013000a055c0a2819902d608fc1d0822d09e228944f28977133d0106074901300d20114024860102a240a401d8105004a3fec2dd84d3000a018402f858d00820e24466406180be01847de85a0808308040208a2480930414074846102ba01fc08f804880d31a0c0ae90b080c301dc7c18f7d086e3de2022c025000a241201dd013205203a48e2846102ba017c03f868d21620074082826b008a004451d827508723baa012c0250c3a05748e24025a052404c012846102ba42c40828ee301d21a3401d83770d2a0ae42cf860500c2128c3a080ef00ea022c553405182521622012c0e90c0205448148ffb0b76134c80986831dc6041401d801506ee1814002814500d2017c03f8051003e0b942cf808309461d040149111002600940468a25113e2a6422f86c2811b017c3418ee3011610647438f8b0d02136c2b68f92811714ec0b340838156444a034d0130c0203a43418ffb0b7a054481485bb00760ddc8798105092e01ec03480830842168491581f3061a071a041cffb0d06041481491cb07e501a61bb85bd21e60dac0c4829300af472c1f98034807701a42308601028a055c24d90130d063b8c22b83a1000a020c11684f10116015c2a3803a8117001454c408380d21184300814508ae404c2cf86831dc60e84002822d005101a68099029000a03a403f868d0d2a007400f869300d2167c2cb80830b020e84022815d00ea18ac0e740838b2e0e84300822d028a160401440778e9e110c3a3407580be01140ae877f1e9d01a634385a080b321b412e88b6807f01a4015402d805a00aa004c00911f500f60048ad08073002427b4037801213ea016c009007d00ae0048ace80433ac428b8f80803312b40094017913e043c536400b91d6043c4284009802e002403480170baa02740d582450042162452888d70012002c00b8037013a09bc06a81a902d9002e2c48017001201a409387292032027412280cb11ba235a004c0170032002407281270e52406401e802a8013006402c80170012002c46389032362043c42a400b802e002402c88ed001647aa00cc059002e0064004823e8033005c2f880e5024e1ca480c8019005a0dfc03a809d01ea277a016c777022e23b200cc01701ca049c3949019003200ae04e88d71396231a00cc01700b200642f880e5024e1ca480c809f013a004c12285390349006625c80e5024e1ca487c901900420234015808f003200b40458091017602f48358b73013a1e341229197034a004c0e0896f0072056c91f4075a12e045a038c5f300bd016600080168017005c04e800b007a421c256818523760ff42c5400b802e421c2f881170015009668892488017005c04e8a450015005e483919b002e0ddc0419112802f009454380171172008432b8729203227dc5d98588804b005c2978015034e091404a401780e227dc03a802500ea005c03b809706fe049c39486b1203214c4010858900b228d204bc0130a7a23d203bc0750c0601dc483407180e201d200bc0750936005a03ac075158214e48da801280eb2b0403a890701d627dc0728a35024e1ca4358901906fe008429c80130a5a01642c44075848a01d4093872920320694483853900fb01f40094095804216243c989f680fb0dfc03e407581ca01d45604025804a0cf2044c51f0025021e02f858f0b1a2b442aa856300de009c2c080870882167c342408780be163c2c68ad10b02004469c843d11a2167c69e8173117d01be1fe8492804b087c298837d02c61bdc5e68069010e1d5c00b834b066a0f3c012806e810f01a45e686f7080e01dc21586950c9102167ad85171d51003600680ac8107003433b407d801a0fb203bc00d082901c600690e680df00345b74061801a031202dc3a1005201361c6853700e500de00b85f1006e016c013805f0002162402680210369016e00b85f100de009c000823500b615548a190df01ee039401082451c2a1a6412a910f046217540d587230b3616648ec84a3016a20dc0c9865b02da06e202dc01700de0004030805b0b7208dc8f5405b802e01bc03080e500e2035410a842f004209142ea80011fda04bc1ac8fb700b605b411e81b880b700341de87cf00b613247b7407185f22362037c0170be200da02dc01700be1384037805a802f039419e858900be01dc00b81a7048a01c427a872f135d01c60d3824518121ca480c8071235e34144d78995083e40c2038c1a7048a3fe4436401780be01dc00b807d009a01c203ec21703aa0c1a038c00d00be01dc604872921f201d408a8071150101de00680770a62424c03b821f06f601f40868bb9004a2d444b986b909c217ea03ec0210cae1ca480c8589182a25b43ec917280ef162401081a7048a4b144dc4075801a0df429c83ed002501c61a3801280df0274074868c80db00042a1405b8a0e1dd421e84491ab5004e02d800500264704556401380b631d4009406b85fe0e24350405b80b62af407288fd156a2af409387290002027412280090152255a02dcab500d223f2025c38920321afc8f3404784ba17fa009c013156900560068bea8027000400980050851004e00a801314550056558801517c627b400488fc802b005442e895303fa00844b34015802a091455e88dd0d4a)) (q (ReplayFast.packedGroup 6 0x3c2dd8001099d0046026806900ce012400385bb099e000c02f8001001e020404380451f25003e1038f828007000c03992a1000601cc02a801c8007006401180030036017c78e8a9900aa01dc00b8bcf000235b47c180751ef9000e02f801b00c6001c25c80690b7646b4267800f0022000422e8f831d0635b4765803901ae076437a80372112000a00dc05f004a018c003802f001e006a017c063000e01a42dd84cf089e0004017402580be013400380690b76019c26784d100920004012402f80763df2012cf7d001e00ea00bcbcf002d0036026801c801700c4012806700da002c0178593001a017429d804e801b25541c4806705fe168417283af0d821aac7f582590b021b540064031803e2b2a017c01f005b26dc012807e803f00cc00f8021803226e200fc58905fe164c00f8389124a1aac3609016803f0064030401d8022001c00dc02f09a1003e09d800e802705440074011829a003e019801b00a600d4007801b0042051c041813d0096013400e8019002200fc028801300f209443e84011806a003c00d8021002232240a1813d028e012c0268019005a0664028801f00c900b63e887150f79007621784310062032409a400f806a006c029802d003a010400c80470ac201ec128834300f21ef4009801b0032021417b842f0182003c0d881b702bd01ee01680410fa2011e4e7826c803b006c0268019005a00d400e8065000a006c2708589008e41240444047809e011c5534065803613840028589011214ec4cf401d811600d4016810d003a0146008806504ba2a9c29d8050803b00b4136826b016e01ec00e8e588117014c00d4089935e415454c4043800e1342005c00b0085021e005892c805b31f40164085814600b2041c00b0b2901ce00580728103002c1c6407b80162eea03cc411005901de5a1802c80e30bc4016406f801608b2036d005005901ae63a802c80d33fec01640678bd200b2031c505005901860058a3480bf002c1d0405d801628b202dc00b11bd0156280802c80a71444016404f8016289201bc0790df600da026c5090059012e287802c8093001c8178578807b18c4016402f9be600b2011c6eb00590016011800523390096913802c800b00b401e802d00460124002800b005a080429e802505fe0e242ef850f0096154468281f921b618bc01786c10d7a097413986ab0dae05ec5428c2d0a16137c02f4049805a00cc00289948067404c016402380aa00b2005c02d06a200b400280230c3a00b42c481ed0066240447a88eb001641240df82c71199002e2c48033001500fe66d8e5100d2394a011c02d226a06ec30e800521620b7c12887d1005a0df410b81bb226a187401f91c50d2a054c011806706b500fe901802c807b001449f4035a16200b2019d1c70059003e0078084805f178417f838900d609d4317402184da09ac063802f0269007e12e803c802f005c00f8d6700c23dea00fc04900ee35aa00bcf771aca01d47ba400f8c2601dc01f4007805a005c01680531ff616ec027801f099a183c0028dcd001e18042f585e91dc600a429785bd0a6647144188497093e000404992a50f460bbc2cf803300b600d40b0800703de1fe4026802080b700b48e281410162016a029c02d1ff616ec027800f003e0014299852f238a2b741298c1f0069013e014852f23e9010600b802c806b007c418802d0c1e0ae45578005003e13342978035253e1a8c0b08ad5026900d600f83f9092e00b430782b9155e003c38690810d06007c26691c516ee010401a830d14250106014885720c21334017829300820e84814800100420654431401f899e319400c80290a722b0200dc6010059003e016801f001e1a0c20084d3009e1692007c00f09a6013c02e400f805a2f4c299852f00361334029800f15aa3fec2f5882a80bb00b400f805d0d0601c200cc0050059002600c800880af097418e403f9d56145c7b1403d8a7a2a9a015c0250029009e29c8900801f471c60f400180021bac01e400980520222000c02b000200f482989cf15aa450c8148009001e01bc2c0859f004d003e202803d001e08c458d8731026206041d291ee804f155403188da801300f482980271062000456a9143080a40a401f824f0d3208c4043927104f209ec320817100de1c8c09a859f24de002201ec06d007a015c03683ff005501b6045845b203e174c8e284c7000a020c03691c900f628945538a991292227c1c4825d05fe21ea03dc3170a7628b42c480810bfe4614086807a811701b40028057154e14ec55f4083955e01b4002807f933e14ec4d7407b80521342036c49b0c6201b203cc43500f100e621a8038806f10d401b405f889a017a03bc43b00bd01d621f805e80d3110402f4061888a017a02bc58d00bd012621b805e808b13a402f40418a2a065a009c52d002500a62958012804b14a40094017800a0094034890500d2404c00b92930b3e03a4014846102ba1a3476f40298052009400288f480773e0c26e8e828053005c8098069020a4a4c30081450b3e00a4384856f09be136473a402980523e4c26d8e84805316ac13c8680802f01a480980450092010401280dd1ff616ec814849b092e03a4300815109a600ec034810520260014030807b028a01d402b83a1045a00a42788259144a267c4a480170bfd015e00282510b7a43cc32984290b72) (q (ReplayFast.packedGroup 3 0x6016801900c20064000800300d622e2001c033000216242b4800300b221b417f801f2259000e0198589000e007c001807d0a7226ba000c001000a16240049019242a00cc0104009803e177400c80070e7e45ac30b80330456267c8b580190a7614f401589ae800f006400380331199001e00f858905fe0974896801900b5000e17f838900ad0006011803d0006000402680130085000600480010032001c00a8026800f0134003400980124a64006806308c60fe4688400d801200a40068003001e0134267400f803246da006c00324e21352001c5bb009a01a2000c033001a0044038800300be01bc031800700d2) (ReplayFast.packedGroup 0 0xc80330b12000417f80610016473c39d82712259)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33549 : (runProg 6 (evenMask 217) (s33549,get4 s33549 0) p33549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have good : Claims4 f s33549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4594 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z5589 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,Z6368,Z1753,Z1753⟩,⟨(R (R Z3123 u116 116) u128 128),Z7003,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z194,Z4983,Z194,Z194⟩,⟨(R u20 Z986 20),(R (R Z5770 u53 53) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1993 7),Z6580,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3500,Z7261,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5292 u22 22) u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z6004,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2280,(R Z6769 u28 28),Z2280,Z2280⟩,⟨Z3739,Z7584,Z3739,Z3739⟩⟩,⟨⟨Z629,(R (R Z5439 u53 53) u117 117),Z629,Z629⟩,⟨(R Z1547 u90 90),Z6188,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2662 u116 116),(R Z6872 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7785 u116 116),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4643,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z801 76),(R (R Z5619 u50 50) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1789,Z6422,Z1789,Z1789⟩,⟨Z3322,Z7059,Z3322,Z3322⟩⟩,⟨⟨(R Z297 u102 102),(R Z5024 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1103,(R (R Z5802 u50 50) u107 107),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6652,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3566,Z7323,Z3566,Z3566⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5343 u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1368,Z6046,Z1368,Z1368⟩,⟨(R Z2344 u111 111),Z6795,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3835,(R Z7616 u116 116),Z3835,Z3835⟩⟩,⟨⟨Z657,(R Z5476 u107 107),Z657,Z657⟩,⟨(R Z1601 u127 127),Z6230,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6897,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,Z4372⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4716 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5668 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6472,Z1828,Z1828⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5198 u22 22) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6718,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3616,(R Z7421 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5378 u53 53) u90 90) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1389,(R Z6096 u116 116),Z1389,Z1389⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6817,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3883,(R Z7703 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z692,Z5509,Z692,Z692⟩,⟨Z1640,Z6278,Z1640,Z1640⟩,⟨(R u121 Z2959 121),Z6926,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4948 u53 53) u90 90) u117 117),Z87,Z87⟩,⟨Z954,(R (R (R Z5694 u50 50) u53 53) u117 117),Z954,Z954⟩,⟨(R u104 Z1862 104),Z6532,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3427,(R Z7168 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5970,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6741,Z2242,Z2242⟩,⟨Z3665,Z7518,Z3665,Z3665⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6136,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨(R (R Z4191 u22 22) u90 90),(R Z7747 u28 28),(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5551 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6320,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6961 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4491 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4604 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z5593,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1760 u102 102),Z6380,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 Z3199 126),(R Z7020 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4995,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5777 u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6596 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3512,(R Z7288 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5301 u22 22) u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z6016,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z6775,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3757,(R Z7590 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z637,(R Z5448 u50 50),Z637,Z637⟩,⟨(R u63 Z1560 63),(R Z6196 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2674,Z6884,Z2674,Z2674⟩,⟨(R (R (R Z4298 u53 53) u90 90) u117 117),(R Z7801 u116 116),(R (R (R Z4298 u53 53) u90 90) u117 117),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4660 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z5625,Z811,Z811⟩,⟨Z1797,Z6434,Z1797,Z1797⟩,⟨Z3328,Z7068,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z308 7),(R Z5030 u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1113,(R Z5809 u107 107),Z1113,Z1113⟩,⟨(R u57 Z2089 57),(R Z6668 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3574,(R Z7354 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5348 u53 53) u90 90) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1373,Z6056,Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z6800,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3859,(R Z7628 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5482 u50 50),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),Z6238,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4927 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z878 20),(R (R Z5674 u50 50) u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1838,Z6492,Z1838,Z1838⟩,⟨Z3382,(R Z7105 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5206 u22 22) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5848 u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,Z6724,Z2173,Z2173⟩,⟨Z3642,(R (R Z7451 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1393,Z6106,Z1393,Z1393⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6830,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z4067,Z7729,Z4067,Z4067⟩⟩,⟨⟨Z699,Z5514,Z699,Z699⟩,⟨Z1649,Z6292,Z1649,Z1649⟩,⟨(R u121 Z2963 121),Z6932,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4957 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z5753 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,(R Z6542 u28 28),Z1908,Z1908⟩,⟨Z3443,Z7193,Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u20 Z1199 20),Z5978,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2247,Z6749,Z2247,Z2247⟩,⟨Z3707,(R Z7523 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z598 76),Z5423,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1487,(R Z6162 u116 116),Z1487,Z1487⟩,⟨Z2613,Z6850,Z2613,Z2613⟩,⟨(R (R Z4219 u22 22) u107 107),(R Z7753 u28 28),(R (R Z4219 u22 22) u107 107),(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5559,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u65 Z1698 65),Z6334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z3046 121),(R Z6969 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4614 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z791 76),Z5609,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1764 u102 102),Z6398,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7032 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5000,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R (R Z5790 u50 50) u107 107),Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z6622 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3522,Z7295,Z3522,Z3522⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5321 u50 50) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6028,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z6781,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3763,(R Z7596 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z646,(R Z5464 u107 107),Z646,Z646⟩,⟨Z1580,Z6204,Z1580,Z1580⟩,⟨(R (R Z2687 u50 50) u56 56),Z6888,(R (R Z2687 u50 50) u56 56),(R (R Z2687 u50 50) u56 56)⟩,⟨Z4316,Z7822,Z4316,Z4316⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5634 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z6448,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3339,Z7073,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),Z5037,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R (R Z5819 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),Z6700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3591,(R Z7368 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5357 u50 50) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1377,Z6066,Z1377,Z1377⟩,⟨(R u126 Z2390 126),Z6807,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3863,(R Z7671 u116 116),Z3863,Z3863⟩⟩,⟨⟨Z682,Z5489,Z682,Z682⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6248,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2951 121),(R Z6915 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4931 u22 22) u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5680,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,Z6502,Z1846,Z1846⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R Z5227 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5864 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,Z6731,Z2185,Z2185⟩,⟨Z3649,(R Z7472 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z6114,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6835,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨(R Z4087 u107 107),(R Z7735 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z703,Z5522,Z703,Z703⟩,⟨(R Z1657 u128 128),Z6300,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6937,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4962 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z971 20),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6554 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3452,Z7218,Z3452,Z3452⟩⟩,⟨⟨Z387,(R (R Z5277 u22 22) u107 107),Z387,Z387⟩,⟨(R u120 Z1217 120),Z5988,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,Z6757,Z2254,Z2254⟩,⟨Z3713,(R Z7562 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z609,(R (R Z5427 u53 53) u117 117),Z609,Z609⟩,⟨Z1498,Z6170,Z1498,Z1498⟩,⟨Z2632,Z6856,Z2632,Z2632⟩,⟨(R (R Z4231 u22 22) u50 50),(R Z7765 u28 28),(R (R Z4231 u22 22) u50 50),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨(R u71 Z742 71),Z5567,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z6348,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3071,Z6981,Z3071,Z3071⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4628 u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R (R Z5613 u53 53) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1773,(R Z6410 u28 28),Z1773,Z1773⟩,⟨Z3317,Z7054,Z3317,Z3317⟩⟩,⟨⟨Z290,Z5019,Z290,Z290⟩,⟨(R Z1072 u117 117),(R (R Z5796 u50 50) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6638,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5334 u50 50) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1355,Z6036,Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),Z6786,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3823,(R Z7603 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z651,(R (R Z5469 u53 53) u117 117),Z651,Z651⟩,⟨Z1585,Z6218,Z1585,Z1585⟩,⟨(R u120 Z2857 120),Z6892,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4339,(R Z7838 u116 116),Z4339,Z4339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4695 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5663 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z6462,Z1821,Z1821⟩,⟨Z3353,(R Z7080 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R (R Z5828 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,Z6714,Z2136,Z2136⟩,⟨Z3610,Z7412,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5373 u90 90) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1384,Z6078,Z1384,Z1384⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6811,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3875,(R Z7690 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z687,(R (R (R Z5495 u50 50) u53 53) u117 117),Z687,Z687⟩,⟨Z1634,Z6260,Z1634,Z1634⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4942 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5688,Z917,Z917⟩,⟨Z1853,Z6518,Z1853,Z1853⟩,⟨Z3415,Z7148,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),(R Z5233 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u47 Z2194 47),Z6737,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3656,Z7497,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z590 76),(R Z5401 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1464,Z6122,Z1464,Z1464⟩,⟨(R u121 Z2542 121),(R Z6840 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7741 u28 28),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨(R u7 Z710 7),Z5530,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6312 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3021 57),Z6942,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4464⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4971,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z977 20),(R (R Z5764 u53 53) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u54 (R u38 Z1934 38) 54),(R Z6568 u28 28),(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),Z5996,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2264 u12 12),Z6763,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3729,Z7572,Z3729,Z3729⟩⟩,⟨⟨Z623,Z5435,Z623,Z623⟩,⟨(R u126 Z1536 126),Z6178,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2657,Z6863,Z2657,Z2657⟩,⟨(R Z4248 u22 22),(R Z7774 u116 116),(R Z4248 u22 22),(R Z4248 u22 22)⟩⟩,⟨⟨Z758,(R Z5575 u50 50),Z758,Z758⟩,⟨Z1740,Z6360,Z1740,Z1740⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6992 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4576 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4595 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z5590,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1754,Z6370,Z1754,Z1754⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7007 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4986,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z989 20),Z5772,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6586,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3501,(R Z7263 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),Z6770,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3752,(R Z7586 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z631,Z5444,Z631,Z631⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,⟨(R Z2663 u116 116),(R Z6879 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z7792 u116 116),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z803 76),(R Z5620 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1790,Z6424,Z1790,Z1790⟩,⟨Z3323,Z7060,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1105,Z1105⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6658,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3569,Z7325,Z3569,Z3569⟩⟩,⟨⟨Z493,(R Z5344 u90 90),Z493,Z493⟩,⟨Z1369,Z6050,Z1369,Z1369⟩,⟨(R Z2345 u111 111),(R Z6796 u28 28),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3840,Z7617,Z3840,Z3840⟩⟩,⟨⟨Z663,(R (R (R Z5477 u53 53) u107 107) u117 117),Z663,Z663⟩,⟨(R Z1602 u127 127),Z6232,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2940 57),(R Z6899 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4376⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4921 u22 22) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z5670,Z859,Z859⟩,⟨Z1832,Z6478,Z1832,Z1832⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5841 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6720,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3618,Z7435,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z579 76),(R Z5380 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1390,Z6098,Z1390,Z1390⟩,⟨(R u47 Z2423 47),Z6818,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3886,Z7714,Z3886,Z3886⟩⟩,⟨⟨Z693,Z5511,Z693,Z693⟩,⟨Z1643,Z6280,Z1643,Z1643⟩,⟨(R u121 Z2960 121),Z6928,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨Z88,Z4952,Z88,Z88⟩,⟨Z958,(R Z5696 u50 50),Z958,Z958⟩,⟨(R Z1868 u116 116),(R Z6534 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3428,Z7173,Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5249 u22 22) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1175 71),Z5972,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z6744,Z2243,Z2243⟩,⟨Z3666,(R Z7520 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z595 76),Z5419,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1476,Z6138,Z1476,Z1476⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6847 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R Z4195 u22 22),(R Z7748 u28 28),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5552 u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1692 65),Z6324,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3032 57),Z6962,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4606 u53 53) u107 107) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,(R (R Z5594 u53 53) u117 117),Z787,Z787⟩,⟨(R Z1761 u102 102),Z6386,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z3205 126),Z7023,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4996 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5779 u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6600,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3517,Z7289,Z3517,Z3517⟩⟩,⟨⟨Z436,(R (R (R Z5303 u22 22) u53 53) u117 117),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z6022 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,(R Z6777 u116 116),Z2285,Z2285⟩,⟨Z3759,(R Z7591 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z638,Z5449,Z638,Z638⟩,⟨(R u63 Z1562 63),Z6198,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u20 Z2675 20),Z6885,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨(R (R (R Z4300 u53 53) u90 90) u117 117),Z7802,(R (R (R Z4300 u53 53) u90 90) u117 117),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5628 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R Z6442 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3331,Z7069,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5032 u53 53) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3575,(R Z7355 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z519,(R Z5353 u90 90),Z519,Z519⟩,⟨Z1374,Z6060,Z1374,Z1374⟩,⟨(R u126 Z2380 126),Z6802,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3860,(R Z7632 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z679,Z5483,Z679,Z679⟩,⟨Z1606,Z6240,Z1606,Z1606⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6905,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4928 u22 22) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z5675 u107 107),Z897,Z897⟩,⟨(R Z1839 u40 40),(R Z6494 u28 28),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3384,Z7121,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),(R Z5214 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6725,Z2177,Z2177⟩,⟨Z3644,(R Z7459 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z6108,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2491 104),Z6831,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z4068,(R Z7732 u116 116),Z4068,Z4068⟩⟩,⟨⟨Z700,(R Z5515 u50 50),Z700,Z700⟩,⟨(R Z1654 u128 128),Z6294,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2964 121),Z6933,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z5754 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R Z6544 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3445,(R Z7200 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5271 u22 22) u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1206 u22 22) u56 56),Z5980,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2248,Z6752,Z2248,Z2248⟩,⟨Z3708,(R Z7524 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z599,Z5424,Z599,Z599⟩,⟨Z1495,(R Z6164 u116 116),Z1495,Z1495⟩,⟨Z2619,Z6852,Z2619,Z2619⟩,⟨(R (R Z4220 u22 22) u107 107),(R Z7755 u28 28),(R (R Z4220 u22 22) u107 107),(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨(R u71 Z733 71),Z5561,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z6336,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z3048 121),Z6973,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4616 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,Z5610,Z794,Z794⟩,⟨Z1765,Z6400,Z1765,Z1765⟩,⟨(R u63 (R u47 Z3228 47) 63),(R Z7036 u116 116),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨Z247,(R Z5012 u107 107),Z247,Z247⟩,⟨Z1054,(R Z5791 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6626,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3524,(R Z7297 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6030,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2289 u107 107),Z6782,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3789,Z7598,Z3789,Z3789⟩⟩,⟨⟨Z647,Z5466,Z647,Z647⟩,⟨Z1581,Z6206,Z1581,Z1581⟩,⟨Z2825,Z6889,Z2825,Z2825⟩,⟨Z4318,(R Z7828 u116 116),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4687 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z6452,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3341,Z7074,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5038 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z5821,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),(R Z6710 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3593,(R Z7393 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z531,(R Z5358 u90 90),Z531,Z531⟩,⟨Z1378,Z6068,Z1378,Z1378⟩,⟨(R u126 Z2393 126),(R Z6808 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3864,(R Z7676 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z683,(R (R Z5490 u53 53) u117 117),Z683,Z683⟩,⟨(R (R Z1630 u30 30) u64 64),Z6252,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4400 u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4932 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5683 u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,Z6506,Z1848,Z1848⟩,⟨Z3390,(R (R Z7135 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5229 u22 22) u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,Z6732,Z2186,Z2186⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z587 76),(R Z5395 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6116,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,(R Z6837 u116 116),Z2507,Z2507⟩,⟨Z4095,(R Z7737 u28 28),Z4095,Z4095⟩⟩,⟨⟨Z704,(R Z5523 u107 107),Z704,Z704⟩,⟨(R Z1658 u128 128),Z6304,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z3018,Z6938,Z3018,Z3018⟩,(R (R Z4453 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z973 20),(R Z5759 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1923 u117 117),(R (R Z6562 u28 28) u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3454,Z7220,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5278 u22 22) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5990 u28 28),Z1222,Z1222⟩,⟨Z2256,Z6758,Z2256,Z2256⟩,⟨Z3715,(R Z7566 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z618,Z5431,Z618,Z618⟩,⟨Z1499,Z6172,Z1499,Z1499⟩,⟨Z2634,Z6857,Z2634,Z2634⟩,⟨(R (R Z4232 u22 22) u50 50),(R (R Z7768 u28 28) u116 116),(R (R Z4232 u22 22) u50 50),(R (R Z4232 u22 22) u50 50)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5568 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z6350,Z1706,Z1706⟩,⟨(R (R Z3092 u58 58) u64 64),Z6985,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z5615,Z798,Z798⟩,⟨Z1782,(R Z6412 u28 28),Z1782,Z1782⟩,⟨Z3318,Z7055,Z3318,Z3318⟩⟩,⟨⟨Z294,(R Z5021 u107 107),Z294,Z294⟩,⟨(R Z1073 u117 117),(R Z5797 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6646 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3550,Z7303,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,Z6040,Z1358,Z1358⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3825,Z7604,Z3825,Z3825⟩⟩,⟨⟨Z652,(R Z5473 u107 107),Z652,Z652⟩,⟨Z1590,Z6220,Z1590,Z1590⟩,⟨(R u120 Z2858 120),Z6893,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4340,(R Z7842 u116 116),Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4696 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z6464,Z1822,Z1822⟩,⟨Z3355,Z7086,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R Z5045 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5830,Z1129,Z1129⟩,⟨Z2145,Z6715,Z2145,Z2145⟩,⟨Z3613,(R Z7413 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z575 76),(R Z5374 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1386,Z6080,Z1386,Z1386⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6812,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3880,(R Z7693 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z689,(R (R Z5499 u53 53) u117 117),Z689,Z689⟩,⟨Z1635,Z6262,Z1635,Z1635⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4943 u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z924 20),(R (R Z5689 u53 53) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z1855 104),Z6520,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3422,(R Z7150 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5238 u22 22) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5962,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u47 Z2196 47),(R Z6738 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3658,(R Z7499 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6126,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6841 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4108 u53 53) u117 117),(R Z7742 u28 28),(R (R Z4108 u53 53) u117 117),(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5542 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3022 57),Z6946,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4973 u50 50),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z980 20),Z5766,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,Z6570,Z1977,Z1977⟩,⟨Z3470,(R Z7253 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5283 u22 22) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),Z5998,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2266 u12 12),Z6764,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3732,(R Z7578 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z625,Z5436,Z625,Z625⟩,⟨(R u126 Z1541 126),Z6180,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2658,Z6865,Z2658,Z2658⟩,⟨(R Z4259 u90 90),Z7778,(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩,⟨⟨Z768,(R (R Z5577 u53 53) u117 117),Z768,Z768⟩,⟨Z1741,(R Z6362 u28 28),Z1741,Z1741⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6997 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4590 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4596 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,Z5591,Z782,Z782⟩,⟨Z1758,Z6374,Z1758,Z1758⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7014 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4987 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5774 u50 50),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1996 7),Z6588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3503,(R Z7276 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5298 u22 22) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z6008,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2282,Z6772,Z2282,Z2282⟩,⟨Z3754,(R Z7588 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z632,(R Z5445 u107 107),Z632,Z632⟩,⟨Z1554,Z6192,Z1554,Z1554⟩,⟨(R Z2664 u116 116),Z6880,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4283 u90 90),(R Z7796 u116 116),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4658 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,(R (R (R Z5621 u53 53) u107 107) u117 117),Z804,Z804⟩,⟨Z1791,Z6426,Z1791,Z1791⟩,⟨Z3324,Z7061,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z305 7),(R Z5027 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5805 u50 50) u107 107),Z1107,Z1107⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨Z3570,Z7326,Z3570,Z3570⟩⟩,⟨⟨(R Z514 u12 12),(R Z5345 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1370,Z6052,Z1370,Z1370⟩,⟨Z2346,Z6797,Z2346,Z2346⟩,⟨Z3854,(R Z7621 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5479 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z6234,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4383⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4923 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z5672 u107 107),Z864,Z864⟩,⟨Z1833,(R Z6486 u116 116),Z1833,Z1833⟩,⟨Z3376,Z7100,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5200 u22 22) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5843 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6722,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3619,(R Z7442 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5382 u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1391,Z6100,Z1391,Z1391⟩,⟨Z2454,Z6823,Z2454,Z2454⟩,⟨Z3935,(R Z7716 u116 116),Z3935,Z3935⟩⟩,⟨⟨Z695,(R Z5512 u107 107),Z695,Z695⟩,⟨Z1644,(R Z6286 u116 116),Z1644,Z1644⟩,⟨(R u121 Z2961 121),(R Z6930 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4953,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R (R Z5698 u53 53) u117 117),Z961,Z961⟩,⟨Z1871,(R Z6536 u28 28),Z1871,Z1871⟩,⟨Z3430,Z7175,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z365 71),(R Z5251 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨Z2244,(R Z6746 u116 116),Z2244,Z2244⟩,⟨Z3668,Z7521,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z596 76),Z5421,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1484,Z6146,Z1484,Z1484⟩,⟨(R Z2611 u118 118),Z6848,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R Z4199 u22 22),(R Z7750 u28 28),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5553 u50 50) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6326,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3033 57),Z6964,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4498 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z788,Z5596,Z788,Z788⟩,⟨Z1762,(R Z6394 u116 116),Z1762,Z1762⟩,⟨(R u126 Z3206 126),(R Z7025 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4997,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5784 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6602,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3519,Z7293,Z3519,Z3519⟩⟩,⟨⟨Z440,(R Z5305 u22 22),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z6024 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z6779,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3760,(R Z7593 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z641,(R (R Z5450 u53 53) u117 117),Z641,Z641⟩,⟨(R u63 Z1566 63),Z6200,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u20 Z2676 20),Z6886,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨(R Z4308 u90 90),(R Z7813 u116 116),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4676 u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5632 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z6444 u116 116),Z1814,Z1814⟩,⟨Z3333,Z7070,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z315 7),Z5034,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,(R Z5817 u50 50),Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z6672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3579,(R Z7358 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5354 u90 90) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1375,(R Z6062 u28 28),Z1375,Z1375⟩,⟨(R u126 Z2384 126),(R Z6804 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3861,(R Z7643 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z680,(R (R Z5484 u53 53) u117 117),Z680,Z680⟩,⟨Z1614,Z6242,Z1614,Z1614⟩,⟨(R u121 Z2949 121),Z6909,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4929 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R (R (R Z5676 u53 53) u107 107) u117 117),Z909,Z909⟩,⟨(R Z1843 u40 40),(R Z6496 u28 28),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3385,Z7124,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5216 u22 22) u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5855 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z6727,Z2180,Z2180⟩,⟨Z3645,Z7461,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5388 u90 90) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,Z6110,Z1427,Z1427⟩,⟨(R u104 Z2495 104),Z6832,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z4082,(R Z7733 u28 28),Z4082,Z4082⟩⟩,⟨⟨Z701,Z5516,Z701,Z701⟩,⟨(R Z1655 u128 128),Z6296,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6934,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4960 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5755 u50 50) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6546 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3446,(R Z7213 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1210,Z5982,Z1210,Z1210⟩,⟨Z2250,Z6753,Z2250,Z2250⟩,⟨Z3710,(R Z7527 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z605,(R Z5425 u50 50),Z605,Z605⟩,⟨Z1496,Z6166,Z1496,Z1496⟩,⟨Z2620,(R Z6854 u116 116),Z2620,Z2620⟩,⟨(R Z4224 u22 22),(R (R Z7757 u28 28) u116 116),(R Z4224 u22 22),(R Z4224 u22 22)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5562 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R Z6342 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z3059 121),Z6975,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4623,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R Z5611 u50 50),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1770,Z6404,Z1770,Z1770⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7037,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R Z268 u22 22),Z5013,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1060,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1060,Z1060⟩,⟨(R u104 Z2061 104),Z6628,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3525,Z7298,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5331 u90 90) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6032,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6784,Z2295,Z2295⟩,⟨Z3792,Z7599,Z3792,Z3792⟩⟩,⟨⟨Z649,(R Z5467 u50 50),Z649,Z649⟩,⟨Z1582,Z6208,Z1582,Z1582⟩,⟨(R u63 Z2842 63),Z6890,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4322,Z7829,Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4688 u50 50),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z6456 u28 28),Z1818,Z1818⟩,⟨Z3351,Z7075,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),Z5040,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6712 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3595,Z7398,Z3595,Z3595⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5359 u53 53) u90 90) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,Z6070,Z1379,Z1379⟩,⟨(R Z2396 u102 102),Z6809,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3866,(R Z7683 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z684,Z5492,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6254 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),Z5685,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1849 104),Z6508,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3412,(R Z7143 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z337 7),(R Z5230 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5956,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,Z6733,Z2187,Z2187⟩,⟨Z3653,(R Z7491 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5397 u50 50) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z6838,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4100 u50 50),(R (R Z7739 u28 28) u116 116),(R Z4100 u50 50),(R Z4100 u50 50)⟩⟩,⟨⟨Z705,Z5524,Z705,Z705⟩,⟨Z1659,Z6308,Z1659,Z1659⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6939,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,Z4966,Z141,Z141⟩,⟨(R u20 Z974 20),Z5761,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u54 (R u38 Z1930 38) 54),(R (R Z6564 u28 28) u116 116),(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),(R Z5992 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2259,Z6760,Z2259,Z2259⟩,⟨Z3725,(R Z7568 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z620,Z5433,Z620,Z620⟩,⟨(R u126 Z1530 126),Z6174,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2635,Z6859,Z2635,Z2635⟩,⟨(R Z4236 u22 22),Z7769,(R Z4236 u22 22),(R Z4236 u22 22)⟩⟩,⟨⟨(R u71 Z748 71),Z5570,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6352,Z1712,Z1712⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6986,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4566 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4635 u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R Z5617 u107 107),Z799,Z799⟩,⟨Z1787,Z6416,Z1787,Z1787⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨(R Z295 u102 102),(R Z5022 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1074 u117 117),(R (R (R Z5798 u53 53) u107 107) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2074 104),(R Z6648 u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3563,Z7320,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z481 76),(R Z5340 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1363 u28 28),Z6042,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z6791 u116 116),Z2339,Z2339⟩,⟨Z3830,Z7612,Z3830,Z3830⟩⟩,⟨⟨Z653,(R Z5474 u107 107),Z653,Z653⟩,⟨Z1591,(R Z6226 u116 116),Z1591,Z1591⟩,⟨(R (R Z2877 u117 117) u127 127),Z6894,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4348 u50 50),(R Z7851 u116 116),(R Z4348 u50 50),(R Z4348 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4704,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5666 u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z6468,Z1826,Z1826⟩,⟨Z3359,(R Z7093 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5047 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5833 u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6716,Z2151,Z2151⟩,⟨Z3614,Z7414,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z576 76),(R Z5375 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1387,Z6086,Z1387,Z1387⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6814,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3881,(R (R Z7695 u28 28) u116 116),Z3881,Z3881⟩⟩,⟨⟨Z690,Z5501,Z690,Z690⟩,⟨Z1637,Z6268,Z1637,Z1637⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4944 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z926 20),Z5691,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1857 104),(R Z6526 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3424,Z7154,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z361 71),(R Z5239 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z6739,Z2198,Z2198⟩,⟨Z3661,Z7500,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5406 u50 50) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6130 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6842 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4114,(R Z7744 u28 28),Z4114,Z4114⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5545 u50 50),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u1 Z1677 1),Z6316,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6957 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4487⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4974,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z982 20),(R Z5768 u50 50),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1990 7),Z6572,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3471,(R (R Z7255 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z6000,Z1235,Z1235⟩,⟨(R Z2267 u12 12),Z6767,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3733,Z7579,Z3733,Z3733⟩⟩,⟨⟨Z626,(R Z5437 u50 50),Z626,Z626⟩,⟨(R u126 Z1542 126),Z6182,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2660 u116 116),(R Z6867 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4260 u90 90),(R Z7780 u116 116),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩,⟨⟨Z774,(R (R Z5582 u53 53) u117 117),Z774,Z774⟩,⟨Z1746,(R Z6364 u28 28),Z1746,Z1746⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4591 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4602 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),(R Z5592 u50 50),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1759 u102 102),Z6378,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 Z3198 126),Z7016,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4994,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1023,Z1023⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6594 u116 116),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3505,Z7277,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z6014,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),Z6773,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z635,Z5447,Z635,Z635⟩,⟨(R u63 Z1557 63),(R Z6194 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2665,(R Z6883 u116 116),Z2665,Z2665⟩,⟨(R Z4284 u90 90),Z7799,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4659 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R Z5623 u107 107),Z808,Z808⟩,⟨Z1794,Z6428,Z1794,Z1794⟩,⟨Z3326,Z7064,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z306 7),Z5029,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z6666 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩,⟨⟨(R Z515 u12 12),(R Z5347 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,Z6054,Z1372,Z1372⟩,⟨(R Z2347 u111 111),Z6799,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3858,Z7622,Z3858,Z3858⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5481,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z6236,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4925 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z866 20),(R Z5673 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1834,(R Z6488 u116 116),Z1834,Z1834⟩,⟨Z3378,Z7103,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5845,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6723,Z2164,Z2164⟩,⟨Z3620,(R Z7449 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5383 u90 90) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1392,Z6102,Z1392,Z1392⟩,⟨(R u47 Z2461 47),(R Z6829 u28 28),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3939 u107 107),(R Z7728 u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z696,Z5513,Z696,Z696⟩,⟨Z1646,(R Z6288 u116 116),Z1646,Z1646⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5703 u53 53) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u53 53),(R Z6538 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3441,Z7179,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z366 71),(R Z5253 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1187 20),Z5976,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2245,Z6748,Z2245,Z2245⟩,⟨Z3670,(R Z7522 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z597 76),(R Z5422 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1485,Z6154,Z1485,Z1485⟩,⟨(R (R Z2612 u116 116) u118 118),Z6849,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨(R Z4215 u22 22),(R (R Z7752 u28 28) u116 116),(R Z4215 u22 22),(R Z4215 u22 22)⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u65 Z1695 65),Z6328,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3034 57),Z6965,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4500 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z790 76),(R Z5608 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1763 u102 102),(R Z6396 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z3209 126),Z7026,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4998 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5789 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),Z6614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3521,Z7294,Z3521,Z3521⟩⟩,⟨⟨Z459,(R (R (R Z5308 u22 22) u53 53) u117 117),Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6026,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),Z6780,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3762,(R (R Z7595 u28 28) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z644,Z5452,Z644,Z644⟩,⟨Z1574,Z6202,Z1574,Z1574⟩,⟨(R u20 Z2686 20),Z6887,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4314,(R Z7821 u116 116),Z4314,Z4314⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z5633,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z6446,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3337,(R Z7072 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z317 7),(R Z5036 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,Z5818,Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R Z6694 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3589,(R (R Z7360 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z522 76),(R Z5356 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1376,(R Z6064 u28 28),Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z6805,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3862,(R (R Z7650 u28 28) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z681,(R Z5488 u50 50),Z681,Z681⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6244,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2950 121),Z6911,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4391⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4930 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5678 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z6500,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3386,(R Z7126 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z334,(R (R (R Z5218 u22 22) u53 53) u117 117),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R Z6729 u116 116),Z2183,Z2183⟩,⟨Z3647,(R Z7466 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5391 u50 50) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),Z6112,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2498 104),Z6833,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R Z4086 u107 107),(R Z7734 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z702,(R (R Z5517 u53 53) u117 117),Z702,Z702⟩,⟨(R Z1656 u128 128),Z6298,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4448 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5756 u107 107),Z969,Z969⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6548 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3447,(R Z7217 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5275 u22 22),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1212 120),Z5984,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,Z6755,Z2253,Z2253⟩,⟨Z3712,(R (R Z7529 u28 28) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z606,Z5426,Z606,Z606⟩,⟨Z1497,Z6168,Z1497,Z1497⟩,⟨Z2623,Z6855,Z2623,Z2623⟩,⟨(R Z4227 u22 22),(R (R Z7764 u28 28) u116 116),(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5566 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R Z6344 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6976,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),Z5612,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1771,Z6408,Z1771,Z1771⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7051 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z287,(R (R Z5017 u53 53) u117 117),Z287,Z287⟩,⟨Z1070,(R Z5794 u107 107),Z1070,Z1070⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6632,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3545,Z7299,Z3545,Z3545⟩⟩,⟨⟨Z473,(R Z5332 u90 90),Z473,Z473⟩,⟨Z1341,Z6034,Z1341,Z1341⟩,⟨(R u47 Z2310 47),Z6785,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3799,Z7601,Z3799,Z3799⟩⟩,⟨⟨Z650,Z5468,Z650,Z650⟩,⟨Z1584,Z6212,Z1584,Z1584⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6891 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨(R Z4334 u107 107),(R Z7832 u116 116),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4694 u53 53) u117 117),Z35,Z35⟩,⟨(R u65 Z847 65),(R (R Z5648 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R Z5042 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R Z5826 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2131 u107 107),Z6713,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3609,(R Z7409 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z573 76),(R Z5361 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,Z6074,Z1381,Z1381⟩,⟨(R u47 Z2402 47),Z6810,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3868,(R Z7688 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z685,(R Z5494 u50 50),Z685,Z685⟩,⟨Z1633,(R Z6256 u28 28),Z1633,Z1633⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4935 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5687 u50 50),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),Z6512,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5958,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z6735,Z2188,Z2188⟩,⟨Z3654,Z7492,Z3654,Z3654⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1461,Z6120,Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z6839 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4104,(R Z7740 u28 28),Z4104,Z4104⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5528 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z6310 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3020 57),Z6940,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4970 u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z976 20),(R Z5762 u50 50),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1931 38),(R Z6566 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3458,(R Z7225 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5280 u22 22) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),Z5994,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2263,(R Z6762 u116 116),Z2263,Z2263⟩,⟨Z3727,Z7569,Z3727,Z3727⟩⟩,⟨⟨Z621,(R Z5434 u107 107),Z621,Z621⟩,⟨(R u126 Z1535 126),Z6176,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2652,(R Z6861 u116 116),Z2652,Z2652⟩,⟨(R (R (R Z4240 u22 22) u53 53) u117 117),Z7772,(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u38 Z1723 38),Z6354,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6990 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4636 u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R Z5618 u107 107),Z800,Z800⟩,⟨Z1788,Z6418,Z1788,Z1788⟩,⟨Z3320,(R Z7058 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5023 u50 50) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1075 u117 117),(R Z5800 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6650,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3564,(R Z7322 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z484,(R Z5342 u90 90),Z484,Z484⟩,⟨(R Z1364 u28 28),Z6044,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u111 111),Z6793,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3833,Z7614,Z3833,Z3833⟩⟩,⟨⟨Z654,(R (R Z5475 u50 50) u107 107),Z654,Z654⟩,⟨Z1600,(R Z6228 u116 116),Z1600,Z1600⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6895,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4715 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5667,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6470,Z1827,Z1827⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5052 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5838 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6717,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3615,Z7416,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5376 u50 50) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1388,(R Z6094 u116 116),Z1388,Z1388⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z6816 u116 116),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3882,Z7701,Z3882,Z3882⟩⟩,⟨⟨Z691,(R (R Z5504 u53 53) u117 117),Z691,Z691⟩,⟨Z1638,Z6272,Z1638,Z1638⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4947 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z5693 u50 50),Z943,Z943⟩,⟨Z1859,(R Z6528 u116 116),Z1859,Z1859⟩,⟨Z3425,(R Z7156 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5241 u22 22) u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5968,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u47 Z2207 47),Z6740,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3663,(R Z7512 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6134,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,(R Z6844 u28 28),Z2596,Z2596⟩,⟨Z4116,(R (R Z7746 u28 28) u116 116),Z4116,Z4116⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5547 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),Z6318,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6960,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4975 u53 53) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z983 20),Z5769,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6576,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3472,Z7258,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R Z5290 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z6002,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2279,Z6768,Z2279,Z2279⟩,⟨Z3735,Z7581,Z3735,Z3735⟩⟩,⟨⟨Z628,Z5438,Z628,Z628⟩,⟨(R u126 Z1546 126),Z6184,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2661 u116 116),Z6868,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4266 u90 90),Z7781,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z778,Z5588,Z778,Z778⟩,⟨Z1752,Z6366,Z1752,Z1752⟩,⟨(R Z3120 u128 128),Z7002,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4592 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33549 ok33549)
