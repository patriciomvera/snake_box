import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295912) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 1103473177566429196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 66526426865689) (lf 3359031)) (node (node (lf 900803498022609030) (lf 9150404810258172526636) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11363716796102272647188) (lf 16443179096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 134155788370116) (lf 3408249)) (node (node (lf 3556941843) (lf 1117019159478976564) (lf 3556941843) (lf 3556941843)) (node (lf 15369576645) (lf 7453151215494289850380) (lf 15369576645) (lf 15369576645)) (lf 16040730801) (lf 1053942375476805639)) (node (node (lf 1008894837821472912) (lf 1035937872303685696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13960298692) (lf 96764003287088) (lf 13960298692) (lf 13960298692)) (lf 3187075) (lf 1008889885857480728))) (node (node (node (lf 1204359) (lf 1035927976698888232) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 1103473178103300116) (lf 103915728511141) (lf 103915728511141)) (lf 6510338127) (lf 3547567)) (node (node (lf 385041) (lf 8265096202707324796972) (lf 385041) (lf 385041)) (node (lf 12416630936) (lf 6124985639985762959368) (lf 12416630936) (lf 12416630936)) (lf 131407143297191) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 1116992771199598646) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13490512067) (lf 855785094202769428) (lf 13490512067) (lf 13490512067)) (lf 2007219) (lf 136347495383047)) (node (node (lf 55528894275619) (lf 8412670170690432434248) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448523) (lf 12348883032) (lf 14027448523) (lf 14027448523)) (lf 3195149) (lf 1026904284635496472))) (node (node (node (lf 4630814725) (lf 954873077803057192) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 16442523670) (lf 7449468971) (lf 7449468971)) (lf 123710025113761) (lf 3424597)) (node (node (lf 1433759) (lf 1053942375476805684) (lf 1433759) (lf 1433759)) (node (lf 4362592287) (lf 87970057879560) (lf 4362592287) (lf 4362592287)) (lf 66527500509225) (lf 100059182333963)) (node (node (lf 101165338624136) (lf 8486529194683838267446) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933166964745) (lf 101165405372442) (lf 48933166964745) (lf 48933166964745)) (lf 974951) (lf 1026930675263766600)) (node (node (lf 56628540137507) (lf 8486529211176512684116) (lf 56628540137507) (lf 56628540137507)) (lf 12396644407632502259728) (lf 3424537) (lf 1053925882802421784))) (node (node (node (lf 1122439) (lf 1053967664244621352) (lf 1122439) (lf 1122439)) (node (lf 35737416605737) (lf 1103496268921569316) (lf 35737416605737) (lf 35737416605737)) (lf 15772475619) (lf 3457381)) (node (node (lf 14026940553) (lf 1008916274136809524) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 891787498916200456) (lf 15235326147) (lf 15235326147)) (lf 1071985919098699946) (lf 109960223064116)) (node (node (lf 6375596059) (lf 1008922871206674490) (lf 6375596059) (lf 6375596059)) (node (lf 114362699792580) (lf 828759099465662500) (lf 114362699792580) (lf 114362699792580)) (lf 136905708437688) (lf 1117015860944044043)) (node (node (lf 26940786663433) (lf 1103475376321282056) (lf 26940786663433) (lf 26940786663433)) (lf 102762974726246480931749908) (lf 3326247) (lf 8486457120597125791768)))) (node (node (node (node (lf 155659) (lf 109955995041832) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 1103489670241091596) (lf 26941055131661) (lf 26941055131661)) (lf 66526426767385) (lf 3359035)) (node (node (lf 352267) (lf 1026915279751823404) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 134703328460868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892455) (lf 3506553)) (node (node (lf 5704687637) (lf 954863182198292534) (lf 5704687637) (lf 5704687637)) (node (lf 125907571875973) (lf 666609717644263436) (lf 125907571875973) (lf 125907571875973)) (lf 15973613744) (lf 9060220986)) (node (node (lf 2885984291) (lf 1026937269984591936) (lf 2885984291) (lf 2885984291)) (node (lf 13960249484) (lf 104465953521726) (lf 13960249484) (lf 13960249484)) (lf 3260675) (lf 1116976278524985368))) (node (node (node (lf 1597579) (lf 109955995090984) (lf 1597579) (lf 1597579)) (node (lf 846773498580123812) (lf 1103486372243030036) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101321423) (lf 3162439)) (node (node (lf 647215) (lf 8412724198492798189612) (lf 647215) (lf 647215)) (node (lf 136351858475160) (lf 666607517547266056) (lf 136351858475160) (lf 136351858475160)) (lf 1071983720075411622) (lf 3539327)) (node (node (lf 1253401) (lf 8486403093894271664182) (lf 1253401) (lf 1253401)) (node (lf 15503777987) (lf 891794095985967124) (lf 15503777987) (lf 15503777987)) (lf 135256306630834) (lf 109955995140107)) (node (node (lf 55528894341157) (lf 8412724213885960978504) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 936857581124190278) (lf 13893198023) (lf 13893198023)) (lf 3244303) (lf 819738699360550936))) (node (node (node (lf 13221568645) (lf 1053952271081603112) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 134700509888538) (lf 11879702699) (lf 11879702699)) (lf 140752589668512) (lf 3277145)) (node (node (lf 1187857) (lf 116553870164020) (lf 1187857) (lf 1187857)) (node (lf 12819284126) (lf 747672311913824264) (lf 12819284126) (lf 12819284126)) (lf 61030211084331) (lf 109960491499560)) (node (node (lf 10671579283) (lf 109955995140154) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 104465953980478) (lf 44535120437257) (lf 44535120437257)) (lf 2040055) (lf 1117002667811340360)) (node (node (lf 88859811120685952419553286) (lf 9150639019429028773972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 15101206729) (lf 3277083) (lf 1008889885857677336))) (node (node (node (lf 40133852209157) (lf 94561892728876) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879686289) (lf 1103512761596231716) (lf 11879686289) (lf 11879686289)) (lf 15772442787) (lf 3309929)) (node (node (lf 7674638256168252833928) (lf 1117002666804314164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1613893) (lf 74773770731528) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 125351036878859)) (node (node (lf 10805829787) (lf 1117009263874179130) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 2105589) (lf 1117018059967332363)) (node (node (lf 57727649128485) (lf 1103490769484300296) (lf 57727649128485) (lf 57727649128485)) (lf 134154714382484) (lf 3309867) (lf 9150593950447406153752)))) (node (node (node (node (lf 548883) (lf 126450682724392) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 134699570364428) (lf 59926672416781) (lf 59926672416781)) (lf 1818826) (lf 3244351)) (node (node (lf 1400971) (lf 1008900880973955116) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 134703462809670) (lf 135802102669479) (lf 135802102669479)) (lf 56631493189671) (lf 3375485)) (node (node (lf 83572884127876) (lf 1053942375476838454) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377182341) (lf 855785093665898508) (lf 125908377182341) (lf 125908377182341)) (lf 974947) (lf 116553870163975)) (node (node (lf 12013838499) (lf 1026943867054456896) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 108863999901766) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 8412490000317058220056))) (node (node (node (lf 7158066364012550996100) (lf 126450682773544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580074636) (lf 134700107235348) (lf 846773498580074636) (lf 846773498580074636)) (lf 1826975) (lf 3293511)) (node (node (lf 1302673) (lf 9150638997438796218412) (lf 1302673) (lf 1302673)) (node (lf 1414164371814629402) (lf 101164196741128) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 57731273498697) (lf 83572212269080)) (node (node (lf 48929945329673) (lf 8412670160794827784246) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120453701) (lf 10738139158) (lf 44535120453701) (lf 44535120453701)) (lf 958517) (lf 123154362794048)) (node (node (lf 125905692565637) (lf 8486529204579442917448) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 122052770775128) (lf 16040714439) (lf 16040714439)) (lf 3195157) (lf 8412535036313332006936))) (node (node (node (lf 11074183301) (lf 1035944469373550632) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 134704134357072) (lf 11745452199) (lf 11745452199)) (lf 6913040483) (lf 3318163)) (node (node (lf 3288473609) (lf 109955995140148) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 855785093397463048) (lf 175926223028272) (lf 175926223028272)) (lf 13355938164155175485482) (lf 126450682626059)) (node (node (lf 156132396138508) (lf 126450682822714) (lf 156132396138508) (lf 156132396138508)) (node (lf 57730333810761) (lf 12349341800) (lf 57730333810761) (lf 57730333810761)) (lf 2023607) (lf 1035944469373550603)) (node (node (lf 819750800901554310) (lf 9150639026026098540640) (lf 819750800901554310) (lf 819750800901554310)) (lf 15101206729) (lf 3440925) (lf 7822320290746845429784))) (node (node (node (lf 79791760605864921497911300) (lf 1008900880973856812) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959857203) (lf 1103512761730449446) (lf 3959857203) (lf 3959857203)) (lf 57731139018789) (lf 3539307)) (node (node (lf 1812127763) (lf 1053958868151468084) (lf 1812127763) (lf 1812127763)) (node (lf 97926681115941660810297348) (lf 6051198665889813790732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943847) (lf 136348502523956)) (node (node (lf 14966579355) (lf 1035953265466703930) (lf 14966579355) (lf 14966579355)) (node (lf 1695947) (lf 936849888703545382) (lf 1695947) (lf 1695947)) (lf 7449862207) (lf 1117021358502264843)) (node (node (lf 58827831877675) (lf 1103503963624030216) (lf 58827831877675) (lf 58827831877675)) (lf 2015454) (lf 3211569) (lf 94561490010152)))) (node (node (node (node (lf 1138821) (lf 900819985864507432) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 134700106694676) (lf 103915728511147) (lf 103915728511147)) (lf 6510321749) (lf 3408193)) (node (node (lf 11611021453) (lf 7822320301741961707564) (lf 11611021453) (lf 11611021453)) (node (lf 1107986675685277862) (lf 16442523736) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 131407143526599) (lf 3473789)) (node (node (lf 116558434312324) (lf 1008906378532094006) (lf 116558434312324) (lf 116558434312324)) (node (lf 98531217785703672605851654) (lf 101165808386068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 123154631229498)) (node (node (lf 15235080355) (lf 1117018059967332416) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 111063023288394) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 83567179104280))) (node (node (node (lf 4630585349) (lf 116553870213160) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 16442982422) (lf 4228259887) (lf 4228259887)) (lf 1585320401457348696) (lf 3178833)) (node (node (lf 1433739) (lf 954863182198259764) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 7305604282303086018568) (lf 1564735) (lf 1564735)) (lf 57731273269289) (lf 1008889888475185176)) (node (node (lf 101715094446217) (lf 8412724203990356328502) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933703852103) (lf 12348882966) (lf 48933703852103) (lf 48933703852103)) (lf 2023543) (lf 136348502523968)) (node (node (lf 1026915284114751620) (lf 8412724220483030745172) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1513262256791076936) (lf 3277079) (lf 954846689523875864))) (node (node (node (lf 73735) (lf 1035951066443415592) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 134702523777060) (lf 16040452263) (lf 16040452263)) (lf 15504023779) (lf 3490145)) (node (node (lf 10805715085) (lf 126450682822708) (lf 10805715085) (lf 10805715085)) (node (lf 5033730115) (lf 101164197412872) (lf 5033730115) (lf 5033730115)) (lf 130857656139978) (lf 100064618266676)) (node (node (lf 156136825323532) (lf 1008916274136809530) (lf 156136825323532) (lf 156136825323532)) (node (lf 114912455614661) (lf 108862389289030) (lf 114912455614661) (lf 114912455614661)) (lf 1693419988264583256) (lf 1035951068658057312)) (node (node (lf 8486322024707295297670) (lf 1103463281693196296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 51133264076869) (lf 3162407) (lf 8633977029991542095896))) (node (node (node (lf 684626317392527492) (lf 819749694476828716) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388643) (lf 134702926594110) (lf 12282388643) (lf 12282388643)) (lf 107598678058756990325784612) (lf 3482023)) (node (node (lf 12013707411) (lf 1053965465221333044) (lf 12013707411) (lf 12013707411)) (node (lf 14295802051) (lf 828743704692031500) (lf 14295802051) (lf 14295802051)) (lf 16040911023) (lf 100064618348598)) (node (node (lf 88521290481808) (lf 1117021358502264890) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027415749) (lf 1071957877524906022) (lf 14027415749) (lf 14027415749)) (lf 210014103650366) (lf 83566776352792)) (node (node (lf 90068884532267569981440010) (lf 1103463281961631756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 66526963769429) (lf 3391797) (lf 954857684640038952))))) (node (node (node (node (node (lf 155653) (lf 100059182432296) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 1103475376589717516) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526963769417) (lf 3408183)) (node (node (lf 1138699) (lf 94562295431212) (lf 1138699) (lf 1138699)) (node (lf 1387172460461588500) (lf 16443179112) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 134155788370084) (lf 3424633)) (node (node (lf 3556974613) (lf 1117021358502264884) (lf 3556974613) (lf 3556974613)) (node (lf 13490495621) (lf 7674512144379207122956) (lf 13490495621) (lf 13490495621)) (lf 17248690353) (lf 1053942375476805643)) (node (node (lf 123156108083344) (lf 1053952271081603136) (lf 123156108083344) (lf 123156108083344)) (node (lf 114362766885004) (lf 891817192172601406) (lf 114362766885004) (lf 114362766885004)) (lf 3195139) (lf 1026904284635398168))) (node (node (node (lf 1335431) (lf 1053942375476805672) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 1103475377126588436) (lf 97318390243469) (lf 97318390243469)) (lf 6510338079) (lf 3178821)) (node (node (lf 647185) (lf 8412670155297269645356) (lf 647185) (lf 647185)) (node (lf 16644513974) (lf 828743704423596040) (lf 16644513974) (lf 16644513974)) (lf 135805189808295) (lf 3408255)) (node (node (lf 10256632912558071889926) (lf 7822320307239519846454) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13893181639) (lf 891813891221798932) (lf 13893181639) (lf 13893181639)) (lf 2023651) (lf 136347495383051)) (node (node (lf 29140078370853) (lf 8486457146985404858440) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448519) (lf 122058139566174) (lf 14027448519) (lf 14027448519)) (lf 3244301) (lf 1035911484024455192))) (node (node (node (lf 9463472261) (lf 1008916274136809512) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 134702523695130) (lf 4228243495) (lf 4228243495)) (lf 141302345490593) (lf 3490133)) (node (node (lf 1695903) (lf 1116992771199516724) (lf 1695903) (lf 1695903)) (node (lf 4228341815) (lf 828752500516749320) (lf 4228341815) (lf 4228341815)) (lf 13282128667113555558440) (lf 3892641803)) (node (node (lf 101165808427144) (lf 8634103147273783115830) (lf 101165808427144) (lf 101165808427144)) (node (lf 57729259986953) (lf 101166076919844) (lf 57729259986953) (lf 57729259986953)) (lf 974903) (lf 1035937874518523976)) (node (node (lf 88858040197222780681601030) (lf 8634103163766457532500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1712335) (lf 3490073) (lf 1116976278525132824))) (node (node (node (lf 1368199) (lf 1117018059967332392) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 134701180977188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15504007363) (lf 3539301)) (node (node (lf 11879587985) (lf 1026930672914726964) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 891787499989942280) (lf 13624729795) (lf 13624729795)) (lf 7315742821) (lf 116557292929076)) (node (node (lf 4228112407) (lf 1026937269984591930) (lf 4228112407) (lf 4228112407)) (node (lf 936859236700815496) (lf 101166076461092) (lf 936859236700815496) (lf 936859236700815496)) (lf 140754200461496) (lf 1035953265466703883)) (node (node (lf 57727649128487) (lf 134702523547656) (lf 57727649128487) (lf 57727649128487)) (lf 102762974726248130400518164) (lf 3162411) (lf 9150539907251877609496)))) (node (node (node (node (lf 286731) (lf 116553870114856) (lf 286731) (lf 286731)) (node (lf 59926403964965) (lf 1103490769752735756) (lf 59926403964965) (lf 59926403964965)) (lf 12691792317210304249880) (lf 3391803)) (node (node (lf 614411) (lf 1116987273641410604) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 134703328591940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61029942616135) (lf 3539321)) (node (node (lf 83418980840614172431630340) (lf 1008906378532044854) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 15369674949) (lf 8781316788803793485836) (lf 15369674949) (lf 15369674949)) (lf 140753461969072) (lf 4295442443)) (node (node (lf 2886000675) (lf 1035944469373550656) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 1071961177267748926) (lf 1695823) (lf 1695823)) (lf 3318163) (lf 774702702281457688))) (node (node (node (lf 1335443) (lf 116553870164008) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 1103489670777962516) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101321423) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 9150593961442522431532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644513944) (lf 8191020976244990836744) (lf 16644513944) (lf 16644513944)) (lf 1108012517094375590) (lf 123154362793995)) (node (node (lf 13745439023113) (lf 8633977046484216512566) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843527) (lf 891794097059708948) (lf 15503843527) (lf 15503843527)) (lf 991349) (lf 109960491499584)) (node (node (lf 55528894275589) (lf 8486511190180933402696) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966972619) (lf 108858631192646) (lf 14966972619) (lf 14966972619)) (lf 3260687) (lf 7379517368183718068248))) (node (node (node (lf 10000375941) (lf 1117002666804314152) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 134701181567012) (lf 11879702695) (lf 11879702695)) (lf 1153045214564843680) (lf 3342681)) (node (node (lf 1140957193) (lf 123151745237044) (lf 1140957193) (lf 1140957193)) (node (lf 12819218590) (lf 6494019600652427411464) (lf 12819218590) (lf 12819218590)) (lf 61030076604459) (lf 116557292929064)) (node (node (lf 86871821664394) (lf 116553870213178) (lf 86871821664394) (lf 86871821664394)) (node (lf 57730333745221) (lf 107764488863812) (lf 57730333745221) (lf 57730333745221)) (lf 16712130743) (lf 1117002668079775816)) (node (node (lf 88859811120685952352403462) (lf 8486529217773582450784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1712329) (lf 3293467) (lf 1026904284635594776))) (node (node (node (lf 40134926082057) (lf 94562295382060) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318457409680) (lf 134702523793446) (lf 97318457409680) (lf 97318457409680)) (lf 8634112179769926238370) (lf 3342697)) (node (node (lf 1204243) (lf 1008922871206674484) (lf 1204243) (lf 1204243)) (node (lf 55530236715075) (lf 666609712141336588) (lf 55530236715075) (lf 55530236715075)) (lf 7449960551) (lf 126450682724363)) (node (node (lf 12819112095) (lf 1026943867054456890) (lf 12819112095) (lf 12819112095)) (node (lf 1486230763019452426) (lf 882806693175001126) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2105533) (lf 1053968765702455398)) (node (node (lf 57727112224777) (lf 1103492968507588616) (lf 57727112224777) (lf 57727112224777)) (lf 16577716423) (lf 3326251) (lf 8486529178191163850776)))) (node (node (node (node (lf 548899) (lf 136347495333928) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 1103503963892465676) (lf 59926403915789) (lf 59926403915789)) (lf 1818778) (lf 3309887)) (node (node (lf 1663115) (lf 1026915279751872556) (lf 1663115) (lf 1663115)) (node (lf 135802505322663) (lf 1103512763877933126) (lf 135802505322663) (lf 135802505322663)) (lf 61029808136231) (lf 3391869)) (node (node (lf 116558434312338) (lf 1116992771199549494) (lf 116558434312338) (lf 116558434312338)) (node (lf 8412670170696942895236) (lf 101164465848332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974931) (lf 116553870163979)) (node (node (lf 15235063971) (lf 1117015860944044096) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 999907981276201030) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 9150359763266782461976))) (node (node (node (lf 872488965) (lf 128649974464552) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1103503964429336596) (lf 1433647) (lf 1433647)) (lf 1843297) (lf 3342663)) (node (node (lf 1433745) (lf 100059450884148) (lf 1433745) (lf 1433745)) (node (lf 1414164371814563866) (lf 891787497707847688) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 57731273498665) (lf 83572212318232)) (node (node (lf 1261056275853246472) (lf 8486457137089800208438) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933166964805) (lf 101166210138134) (lf 48933166964805) (lf 48933166964805)) (lf 2040053) (lf 123151745286155)) (node (node (lf 94569074278532) (lf 9150611991234194735176) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 130849266532440) (lf 16040845519) (lf 16040845519)) (lf 3162391) (lf 8633895965198249279512))) (node (node (node (lf 13221666949) (lf 1053958868151468072) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 16442982488) (lf 12819226795) (lf 12819226795)) (lf 7181475939) (lf 3342687)) (node (node (lf 5435957257) (lf 116553870213172) (lf 5435957257) (lf 5435957257)) (node (lf 21475369022) (lf 891813890416492552) (lf 21475369022) (lf 21475369022)) (lf 131407411962027) (lf 136348770959400)) (node (node (lf 156136825372692) (lf 128649974513722) (lf 156136825372692) (lf 156136825372692)) (node (lf 48933703852041) (lf 130854233047150) (lf 48933703852041) (lf 48933703852041)) (lf 2039929) (lf 1117009264881107028)) (node (node (lf 1035923583015338118) (lf 9150621013826612281444) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123709085524113) (lf 3490077) (lf 8265042148516679974936))) (node (node (node (lf 79791760605869319544422404) (lf 1026915279751774252) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3557187619) (lf 134701583630378) (lf 3557187619) (lf 3557187619)) (lf 59930162274341) (lf 3285391)) (node (node (lf 3422740499) (lf 1117009263874179124) (lf 3422740499) (lf 3422740499)) (node (lf 11953940565910847266820) (lf 6124985642184786214924) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040943823) (lf 136347495333899)) (node (node (lf 14966841503) (lf 1053967664244621370) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 101166210547750) (lf 1663171) (lf 1663171)) (lf 210014640652382) (lf 1117021359777448042)) (node (node (lf 90067113590792198824411146) (lf 134699302060040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 2015430) (lf 3244337) (lf 819749693805658152)))) (node (node (node (node (lf 1204357) (lf 954863182198259752) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1103466581033435156) (lf 97318390292621) (lf 97318390292621)) (lf 794717) (lf 3440961)) (node (node (lf 11610988677) (lf 8265042159511796252716) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974287311014) (lf 5460866824533992112136) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 131407143526567) (lf 3506557)) (node (node (lf 30238247673875) (lf 1026920777310011446) (lf 30238247673875) (lf 30238247673875)) (node (lf 12027736542807803314182) (lf 87970863054868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13651122103079349665842) (lf 125351036928011)) (node (node (lf 12013887651) (lf 1117019159478976576) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 114361558040656) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 900803493190074392))) (node (node (node (lf 1409392645) (lf 125351036977192) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 16443179030) (lf 7449485359) (lf 7449485359)) (lf 1585320401457348688) (lf 3244369)) (node (node (lf 1695883) (lf 1008906378532012084) (lf 1695883) (lf 1695883)) (node (lf 35738356244535) (lf 101165808287752) (lf 35738356244535) (lf 35738356244535)) (lf 66527500738633) (lf 1035911486239457304)) (node (node (lf 101715631349897) (lf 8486511180285328752694) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729796874311) (lf 6980042774) (lf 57729796874311) (lf 57729796874311)) (lf 991351) (lf 136348770959424)) (node (node (lf 125355869642884) (lf 8486511196778003169364) (lf 125355869642884) (lf 125355869642884)) (lf 12396644407632502259728) (lf 3293463) (lf 1008889885857628184))) (node (node (node (lf 188423) (lf 1053965465221333032) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1103486373316771876) (lf 16040583343) (lf 16040583343)) (lf 15772459235) (lf 3514795)) (node (node (lf 11879456909) (lf 128649974513716) (lf 11879456909) (lf 11879456909)) (node (lf 5033746499) (lf 7305793433487435923464) (lf 5033746499) (lf 5033746499)) (lf 130857656139946) (lf 3892740107)) (node (node (lf 1302559) (lf 1026930672914726970) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 108862389420102) (lf 110514274869385) (lf 110514274869385)) (lf 1693419988130267224) (lf 1035951066443415563)) (node (node (lf 26940786663461) (lf 134699301388296) (lf 26940786663461) (lf 26940786663461)) (lf 48933972254741) (lf 3227943) (lf 9150485864056349065240))) (node (node (node (lf 7379382255801213173892) (lf 7379517379178834346028) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282388627) (lf 134703329247300) (lf 12282388627) (lf 12282388627)) (lf 107598678076771388835266596) (lf 3359091)) (node (node (lf 12013756563) (lf 1117015860944044084) (lf 12013756563) (lf 12013756563)) (node (lf 15369543875) (lf 7010429357724455305228) (lf 15369543875) (lf 15369543875)) (lf 1076488969238724782) (lf 900819990092513334)) (node (node (lf 1008894837821472912) (lf 954873077803057216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027415693) (lf 91266445148198) (lf 14027415693) (lf 14027415693)) (lf 2105593) (lf 83567179005976)) (node (node (lf 129204361732267) (lf 134699569823756) (lf 129204361732267) (lf 129204361732267)) (lf 53332287332377) (lf 3424565) (lf 1008900880973791272))))) (node (node (node (node (node (lf 286725) (lf 3892740136) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 134702523580428) (lf 1417261) (lf 1417261)) (lf 53332287234073) (lf 3424567)) (node (node (lf 106507) (lf 900814488306401324) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 134702925807678) (lf 1499191) (lf 1499191)) (lf 1099004218327990436) (lf 3449251)) (node (node (lf 5704458261) (lf 100059853570102) (lf 5704458261) (lf 5704458261)) (node (lf 125908377215173) (lf 666609716570521612) (lf 125908377215173) (lf 125908377215173)) (lf 17181819088) (lf 1116992772206690358)) (node (node (lf 1335331) (lf 1117002666804314176) (lf 1335331) (lf 1335331)) (node (lf 13960298636) (lf 936853188446388286) (lf 13960298636) (lf 13960298636)) (lf 3227907) (lf 1035911484024356888))) (node (node (node (lf 1204363) (lf 1116992771199516712) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 1103478675661520916) (lf 103915728511117) (lf 103915728511117)) (lf 1576312652513787934) (lf 3195205)) (node (node (lf 385055) (lf 8634031084182186917932) (lf 385055) (lf 385055)) (node (lf 136351858475160) (lf 7305577260705321746440) (lf 136351858475160) (lf 136351858475160)) (lf 1108016365720846534) (lf 3441023)) (node (node (lf 10256632915856673923078) (lf 8265042165009354391606) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 127007486189767) (lf 101165002588180) (lf 127007486189767) (lf 127007486189767)) (lf 2023603) (lf 136348770959418)) (node (node (lf 55528357437477) (lf 8634031099575349706824) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966989007) (lf 107759119564868) (lf 14966989007) (lf 14966989007)) (lf 3162383) (lf 1116976278525083672))) (node (node (node (lf 10000343173) (lf 1026930672914726952) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1103489671180615706) (lf 7449468967) (lf 7449468967)) (lf 141302345375905) (lf 3539285)) (node (node (lf 1695919) (lf 4295442484) (lf 1695919) (lf 1695919)) (node (lf 96111964126363120197550110) (lf 828753600028393480) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13282196222757367775272) (lf 4295294987)) (node (node (lf 1269787) (lf 9150620988537844842550) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 90170691747876) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 1035937872303685643)) (node (node (lf 88859811084653856798556166) (lf 9150611997831264501844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027448521) (lf 3195163) (lf 900803493190172696))) (node (node (node (lf 1630343) (lf 1117019159478976552) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681310224) (lf 1103503965503078436) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15504007331) (lf 3359079)) (node (node (lf 14027071633) (lf 1035937872303685684) (lf 14027071633) (lf 14027071633)) (node (lf 15235342531) (lf 936823495189987336) (lf 15235342531) (lf 15235342531)) (lf 7315742765) (lf 116553870114827)) (node (node (lf 6375596055) (lf 1035944469373550650) (lf 6375596055) (lf 6375596055)) (node (lf 114362699792520) (lf 828755801064947750) (lf 114362699792520) (lf 114362699792520)) (lf 893021) (lf 1035953267949748324)) (node (node (lf 57727112241161) (lf 1103486371437723656) (lf 57727112241161) (lf 57727112241161)) (lf 16376307908) (lf 3195179) (lf 8412724187497681911832)))) (node (node (node (node (lf 548875) (lf 123151745187880) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 1103492968776024076) (lf 26941055082509) (lf 26941055082509)) (lf 12691900403601361141784) (lf 3440955)) (node (node (lf 1155211) (lf 900814488306450476) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 1103496271203270726) (lf 101717107957927) (lf 101717107957927)) (lf 61029942616103) (lf 3187075)) (node (node (lf 117108257235091) (lf 1026920777309962294) (lf 117108257235091) (lf 117108257235091)) (node (lf 14295801989) (lf 891800696545394700) (lf 14295801989) (lf 14295801989)) (lf 17181573296) (lf 109960223064122)) (node (node (lf 11208532131) (lf 1053958868151468096) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 107764488405060) (lf 5436465227) (lf 5436465227)) (lf 3449251) (lf 774702703086764056))) (node (node (node (lf 1597587) (lf 123151745237032) (lf 1597587) (lf 1597587)) (node (lf 846773498580123788) (lf 1103490770289606676) (lf 846773498580123788) (lf 846773498580123788)) (lf 15101321375) (lf 3227975)) (node (node (lf 1187979) (lf 8486529189186280128556) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 666607518621007880) (lf 34638576050203) (lf 34638576050203)) (lf 1108016365720617126) (lf 83571943735320)) (node (node (lf 48929945346069) (lf 9150485880549023481910) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486430125394151096454) (lf 81370840498196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958565) (lf 116553870213131)) (node (node (lf 88255274378863047984037892) (lf 8634085142770878251080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 111057654448202) (lf 16040714443) (lf 16040714443)) (lf 3293455) (lf 7822239225953552613400))) (node (node (node (lf 11074117765) (lf 1008922871206674472) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 16443179168) (lf 12819243183) (lf 12819243183)) (lf 140752589553824) (lf 3162463)) (node (node (lf 3288473613) (lf 125351036928052) (lf 3288473613) (lf 3288473613)) (node (lf 105015575691422) (lf 828759097586614280) (lf 105015575691422) (lf 105015575691422)) (lf 13355938164705535475786) (lf 123154362794024)) (node (node (lf 1812111373) (lf 123151745286202) (lf 1812111373) (lf 1812111373)) (node (lf 48933166948361) (lf 108864000491590) (lf 48933166948361) (lf 48933166948361)) (lf 2023655) (lf 1008922873824018516)) (node (node (lf 127005875298467) (lf 8634103170363527299168) (lf 127005875298467) (lf 127005875298467)) (lf 1843409) (lf 3375389) (lf 1053925882802470936))) (node (node (node (lf 79790579942186610048679940) (lf 900814488306352172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 1103490771497566246) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 3391851)) (node (node (lf 1543675923) (lf 1026937269984591924) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 5682263784414951669772) (lf 55531042054213) (lf 55531042054213)) (lf 7449960527) (lf 128651921014836)) (node (node (lf 14966595743) (lf 1035951066443415610) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 891813892429758502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007229) (lf 1053968763756265483)) (node (node (lf 57727649128457) (lf 1103496267042521096) (lf 57727649128457) (lf 57727649128457)) (lf 16510599366) (lf 3522861) (lf 9150611964845915668504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059450884136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786243596) (lf 134699570495500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14899822746) (lf 3350935)) (node (node (lf 1155085) (lf 1053936877918748716) (lf 1155085) (lf 1155085)) (node (lf 855785096552530086) (lf 134704133767248) (lf 855785096552530086) (lf 855785096552530086)) (lf 65427854647335) (lf 3416479)) (node (node (lf 954846693886673028) (lf 900819985864589366) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630279) (lf 87970862514196) (lf 1630279) (lf 1630279)) (lf 974899) (lf 116557561364538)) (node (node (lf 11476983971) (lf 1035953265466703936) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 108864000032838) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 819738698689445912))) (node (node (node (lf 1409359877) (lf 136347495383080) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 134700107366420) (lf 3288719403) (lf 3288719403)) (lf 53332690018385) (lf 3162443)) (node (node (lf 1695889) (lf 100059853537332) (lf 1695889) (lf 1695889)) (node (lf 1414162721943142426) (lf 936823494652641288) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66527500755017) (lf 900803497418096664)) (node (node (lf 88520954912905) (lf 8634031089679745056822) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259987013) (lf 104465953177622) (lf 57729259987013) (lf 57729259987013)) (lf 2007269) (lf 125351036977163)) (node (node (lf 125355869642914) (lf 9150620998433449492552) (lf 125355869642914) (lf 125355869642914)) (lf 1712209) (lf 3211543) (lf 83567179153432))) (node (node (node (lf 13221798021) (lf 1117009263874179112) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 16442982504) (lf 16040452267) (lf 16040452267)) (lf 6778806339) (lf 3408225)) (node (node (lf 5436219409) (lf 123151745286196) (lf 5436219409) (lf 5436219409)) (node (lf 21475369008) (lf 936849886690279432) (lf 21475369008) (lf 21475369008)) (lf 131407411765419) (lf 94561892663303)) (node (node (lf 156136825372684) (lf 136347495432250) (lf 156136825372684) (lf 156136825372684)) (node (lf 57729796874249) (lf 891820489096872004) (lf 57729796874249) (lf 57729796874249)) (lf 13872496543863466164312) (lf 1117009263874179083)) (node (node (lf 1035927981061849222) (lf 9150639028225121796196) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14027399313) (lf 3522845) (lf 8412616101106624823320))) (node (node (node (lf 79791760605869320014209030) (lf 1116987273641361452) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3557187603) (lf 134701986283568) (lf 3557187603) (lf 3557187603)) (lf 107598678076773038304280644) (lf 3309935)) (node (node (lf 5570224147) (lf 1026943867054456884) (lf 5570224147) (lf 5570224147)) (node (lf 13490495683) (lf 6272559594774731063308) (lf 13490495683) (lf 13490495683)) (lf 16040943791) (lf 136348770959412)) (node (node (lf 123705863954585) (lf 1117018059967332410) (lf 123705863954585) (lf 123705863954585)) (node (lf 15772246211) (lf 999900283486847014) (lf 15772246211) (lf 15772246211)) (lf 210014640652350) (lf 774702701744554008)) (node (node (lf 90068884478223274941366282) (lf 1103512759717183496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16510599366) (lf 3309873) (lf 94561892663336)))) (node (node (node (node (lf 1335429) (lf 1008906378532012072) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 134700913033236) (lf 103915460059301) (lf 103915460059301)) (lf 761941) (lf 3506497)) (node (node (lf 774698310208405636) (lf 8633977040986658373676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220161190) (lf 7305541231908302716936) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 127008828350631) (lf 3539325)) (node (node (lf 30238650343447) (lf 1035927976698970166) (lf 30238650343447) (lf 30238650343447)) (node (lf 12027736546106405347334) (lf 828752501322055700) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2023669) (lf 126450682773515)) (node (node (lf 15235113123) (lf 1117021358502264896) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 114361558171728) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 954846689523826712))) (node (node (node (lf 2483134469) (lf 126450682822696) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 134703328296982) (lf 3154468903) (lf 3154468903)) (lf 1585320401457315920) (lf 3342673)) (node (node (lf 1302663) (lf 1026920777309929524) (lf 1302663) (lf 1302663)) (node (lf 4362592315) (lf 891800696276959240) (lf 4362592315) (lf 4362592315)) (lf 66527500738601) (lf 1116976279532273688)) (node (node (lf 87971199090824) (lf 8634085132875273601078) (lf 87971199090824) (lf 87971199090824)) (node (lf 44535120453641) (lf 891800697484918810) (lf 44535120453641) (lf 44535120453641)) (lf 8121147495) (lf 954873081494143048)) (node (node (lf 1368103) (lf 8634085149367948017748) (lf 1368103) (lf 1368103)) (lf 1513254010252492816) (lf 3326231) (lf 1026904284635545624))) (node (node (node (lf 319495) (lf 1117015860944044072) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 1103489671851704356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369789635) (lf 3391845)) (node (node (lf 10805715081) (lf 136347495432244) (lf 10805715081) (lf 10805715081)) (node (lf 13356277955) (lf 7453376393276635529224) (lf 13356277955) (lf 13356277955)) (lf 130857655943338) (lf 9060220980)) (node (node (lf 2080595991) (lf 1053952271081603130) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614601) (lf 10738270296) (lf 114912455614601) (lf 114912455614601)) (lf 140754200477940) (lf 1053965465221333003)) (node (node (lf 22542605918217) (lf 134700912934920) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400632900) (lf 3260711) (lf 8265096191712208519192))) (node (node (node (lf 900799099506311300) (lf 8412535047308448284716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387172460461703204) (lf 134703463465030) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 107598678076773038304034852) (lf 3252619)) (node (node (lf 97866870849683) (lf 1035953265466703924) (lf 97866870849683) (lf 97866870849683)) (node (lf 125908377182403) (lf 7231790286609372577804) (lf 125908377182403) (lf 125908377182403)) (lf 17248936145) (lf 900819990360948790)) (node (node (lf 123156108132504) (lf 1008916274136809536) (lf 123156108132504) (lf 123156108132504)) (node (lf 13624713357) (lf 855785096081817648) (lf 13624713357) (lf 13624713357)) (lf 17249018081) (lf 900803493189976088)) (node (node (lf 129204227498147) (lf 134700912967692) (lf 129204227498147) (lf 129204227498147)) (lf 66526426865737) (lf 3473717) (lf 1026915279751708712))))) (node (node (node (node (node (lf 548869) (lf 4295393320) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1103486371706159116) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769369) (lf 3522871)) (node (node (lf 221195) (lf 954857684640153644) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 1103496271069052996) (lf 34638307581975) (lf 34638307581975)) (lf 134155788124324) (lf 3473785)) (node (node (lf 46732801155093) (lf 900819985864540214) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111478853765) (lf 8191020978444014092300) (lf 117111478853765) (lf 117111478853765)) (lf 17181819056) (lf 1116992772475125814)) (node (node (lf 2617548835) (lf 1008922871206674496) (lf 2617548835) (lf 2617548835)) (node (lf 13557596300) (lf 104465953390654) (lf 13557596300) (lf 13557596300)) (lf 3252619) (lf 1053925882802274328))) (node (node (node (lf 1335435) (lf 4295442472) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 134702523645972) (lf 103915460010125) (lf 103915460010125)) (lf 1843423) (lf 3260741)) (node (node (lf 647199) (lf 9150539918246993887276) (lf 647199) (lf 647199)) (node (lf 136351858475160) (lf 7674512142180183867400) (lf 136351858475160) (lf 136351858475160)) (lf 1108016365720846502) (lf 3506559)) (node (node (lf 10256632915856606773254) (lf 8412616117599299239990) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15503794375) (lf 101165002719252) (lf 15503794375) (lf 15503794375)) (lf 1859763) (lf 109960223064128)) (node (node (lf 55528894308389) (lf 9150539933640156676168) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040730831) (lf 936857580050448454) (lf 16040730831) (lf 16040730831)) (lf 3211535) (lf 819738698957897752))) (node (node (node (lf 11074084997) (lf 1035937872303685672) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1103496268250480666) (lf 7449600047) (lf 7449600047)) (lf 140752589668560) (lf 3178841)) (node (node (lf 7600842271574581133446) (lf 109955995090996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819284142) (lf 7305658325498614562824) (lf 12819284142) (lf 12819284142)) (lf 1925227) (lf 109960223064104)) (node (node (lf 10404224882845061103626) (lf 9150639002936354357302) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 57729796874309) (lf 101166211137574) (lf 57729796874309) (lf 57729796874309)) (lf 16712130791) (lf 1053952273028038728)) (node (node (lf 88859811120682653817520134) (lf 9150621005030519259220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15101206735) (lf 3244315) (lf 954846689523925016))) (node (node (node (lf 1122313) (lf 819749693805723692) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 134701181108260) (lf 11879702701) (lf 11879702701)) (lf 15772442819) (lf 3457383)) (node (node (lf 14027202705) (lf 1053952271081603124) (lf 14027202705) (lf 14027202705)) (node (lf 1017924579749298371) (lf 936823496263729160) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 7315693613) (lf 123154362794036)) (node (node (lf 6375858207) (lf 1053958868151468090) (lf 6375858207) (lf 6375858207)) (node (lf 114362699776136) (lf 828759099599880230) (lf 114362699776136) (lf 114362699776136)) (lf 208914994790492) (lf 1053967664244621323)) (node (node (lf 26940786647049) (lf 1103489669972656136) (lf 26940786647049) (lf 26940786647049)) (lf 16376307860) (lf 3244331) (lf 8486511163792654336024)))) (node (node (node (node (lf 286739) (lf 125351036878888) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 1103496267310956556) (lf 59926672416805) (lf 59926672416805)) (lf 14966939803) (lf 3522875)) (node (node (lf 1269899) (lf 954857684640202796) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 134703462678598) (lf 105015777091751) (lf 105015777091751)) (lf 57731273252903) (lf 3219847)) (node (node (lf 117108257235077) (lf 1035927976698921014) (lf 117108257235077) (lf 117108257235077)) (node (lf 15369543813) (lf 828753600296828940) (lf 15369543813) (lf 15369543813)) (lf 974965) (lf 109960491499578)) (node (node (lf 11476967587) (lf 1117009263874179136) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 936857586492899398) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 7822194189957278826520))) (node (node (node (lf 1597603) (lf 125351036928040) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 1103496267847827476) (lf 846771849111306380) (lf 846771849111306380)) (lf 1827023) (lf 3260743)) (node (node (lf 1187975) (lf 9150611975841031946284) (lf 1187975) (lf 1187975)) (node (lf 1414164371814629418) (lf 87970057207816) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66527500755045) (lf 83571943833624)) (node (node (lf 48929945346057) (lf 8265096208204882935862) (lf 48929945346057) (lf 48929945346057)) (node (lf 1646665) (lf 12349341718) (lf 1646665) (lf 1646665)) (lf 958549) (lf 116557561364544)) (node (node (lf 125905692565667) (lf 9150593976835685220424) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 114356189331536) (lf 14966972615) (lf 14966972615)) (lf 3326223) (lf 8264961083723387158552))) (node (node (node (lf 13221601413) (lf 1026937269984591912) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 134703329050692) (lf 16040468655) (lf 16040468655)) (lf 1859683) (lf 3244383)) (node (node (lf 5435957261) (lf 136347495383092) (lf 5435957261) (lf 5435957261)) (node (lf 105015575691422) (lf 7305703361494888349704) (lf 105015575691422) (lf 105015575691422)) (lf 13355929156955920744490) (lf 126452897726504)) (node (node (lf 6241345557) (lf 125351036977210) (lf 6241345557) (lf 6241345557)) (node (lf 57729259970569) (lf 12349341784) (lf 57729259970569) (lf 57729259970569)) (lf 16577781943) (lf 1008922874092453972)) (node (node (lf 127005875364007) (lf 9150621011627589025888) (lf 127005875364007) (lf 127005875364007)) (lf 1712273) (lf 3391773) (lf 1116976278525181976))) (node (node (node (lf 79791760533807327459983364) (lf 954857684640104492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 134701315194918) (lf 3691421747) (lf 3691421747)) (lf 59930430971941) (lf 3441003)) (node (node (lf 1812111379) (lf 1035944469373550644) (lf 1812111379) (lf 1812111379)) (node (lf 11953868501719538221060) (lf 720657313635139596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13503516619794991923246) (lf 128652189450292)) (node (node (lf 12819095707) (lf 1117015860944044090) (lf 12819095707) (lf 12819095707)) (node (lf 1486246156383641610) (lf 909828290939273254) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 17181868220) (lf 1117019159478976523)) (node (node (lf 1400875) (lf 134699301928968) (lf 1400875) (lf 1400875)) (lf 1818822) (lf 3178801) (lf 9150638986443679940632)))) (node (node (node (node (lf 1106053) (lf 100059853537320) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 1103512759985618956) (lf 97318390292645) (lf 97318390292645)) (lf 1654938) (lf 3375425)) (node (node (lf 9887652990688889487364) (lf 1116987273641459756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974287311026) (lf 134704133898320) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 116558232961156) (lf 954863182198341686) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027628456416746422278) (lf 101165002047508) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 811059) (lf 123154362794042)) (node (node (lf 12013854883) (lf 1053967664244621376) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1071965575314260038) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 83566776451096))) (node (node (node (lf 2483101701) (lf 109955995140136) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 1103512760522489876) (lf 3288719399) (lf 3288719399)) (lf 12986944728738600517712) (lf 3195211)) (node (node (lf 1302667) (lf 900819985864507444) (lf 1302667) (lf 1302667)) (node (lf 1548460) (lf 74772696449032) (lf 1548460) (lf 1548460)) (lf 66527500754985) (lf 954846692946640920)) (node (node (lf 101715631349909) (lf 9150539923744552026166) (lf 101715631349909) (lf 101715631349909)) (node (lf 40136939708425) (lf 12348751894) (lf 40136939708425) (lf 40136939708425)) (lf 2007253) (lf 125353654517824)) (node (node (lf 125355399856260) (lf 9150639012831959007304) (lf 125355399856260) (lf 125355399856260)) (lf 53331750412361) (lf 3227927) (lf 900803493190123544))) (node (node (node (lf 1105927) (lf 1026943867054456872) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 1103473179177041956) (lf 12819226791) (lf 12819226791)) (lf 7181492323) (lf 3440993)) (node (node (lf 9731940489) (lf 125351036977204) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 101164197281800) (lf 4765294659) (lf 4765294659)) (lf 129207851638955) (lf 94567328596012)) (node (node (lf 1279072873453092876) (lf 954873077803057210) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 57730333745161) (lf 936857584882286662) (lf 57730333745161) (lf 57730333745161)) (lf 1693419988264583272) (lf 1026943869403299936)) (node (node (lf 1035927981531652230) (lf 1103458883646619656) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1744981) (lf 3178789) (lf 8486403077401597247512))) (node (node (node (lf 110511187435657) (lf 819749694074175532) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959873587) (lf 134701986414640) (lf 3959873587) (lf 3959873587)) (lf 107598678076773038304280612) (lf 3342703)) (node (node (lf 10403094675) (lf 1035951066443415604) (lf 10403094675) (lf 10403094675)) (node (lf 125907571876035) (lf 6493920523659648335884) (lf 125907571876035) (lf 125907571876035)) (lf 16040911055) (lf 100059450884107)) (node (node (lf 123705863905425) (lf 1117019159478976570) (lf 123705863905425) (lf 123705863905425)) (node (lf 1925323) (lf 101166210678822) (lf 1925323) (lf 1925323)) (lf 210014640521278) (lf 83566373699608)) (node (node (lf 90068884532267570048622602) (lf 666609718516678668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 53332287332425) (lf 3375413) (lf 94562295316520)))) (node (node (node (node (lf 1597573) (lf 1026920777309929512) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 1103472078591655956) (lf 103915460059277) (lf 103915460059277)) (lf 1826911) (lf 3522881)) (node (node (lf 253969) (lf 9150485875051465343020) (lf 253969) (lf 253969)) (node (lf 136901614297241) (lf 720657313366704136) (lf 136901614297241) (lf 136901614297241)) (lf 135805726941383) (lf 3359103)) (node (node (lf 84022336846697872777953286) (lf 1053942375476887606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736546106338197510) (lf 828753600833699860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007267) (lf 128649974464523)) (node (node (lf 1351717) (lf 8265096218100487585864) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 122058139484248) (lf 7449862223) (lf 7449862223)) (lf 3326217) (lf 1008889885857579032))) (node (node (node (lf 4630683653) (lf 136347495432232) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 16442392598) (lf 4228243499) (lf 4228243499)) (lf 1585320401323098192) (lf 3391829)) (node (node (lf 1433735) (lf 1035927976698888244) (lf 1433735) (lf 1433735)) (node (lf 4362592311) (lf 87970057748488) (lf 4362592311) (lf 4362592311)) (lf 57731139051561) (lf 9060122664)) (node (node (lf 101165808427156) (lf 9150593966940080570422) (lf 101165808427156) (lf 101165808427156)) (node (lf 57730333745223) (lf 828753601236353050) (lf 57730333745223) (lf 57730333745223)) (lf 8121147447) (lf 1008916277022687304)) (node (node (lf 56628540153895) (lf 9150593983432754987092) (lf 56628540153895) (lf 56628540153895)) (lf 1513262256791076880) (lf 3408153) (lf 1035911484024504344))) (node (node (node (lf 581639) (lf 1035953265466703912) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1103490771363348516) (lf 1450033) (lf 1450033)) (lf 15369789603) (lf 3424613)) (node (node (lf 11879456905) (lf 954873077803057204) (lf 11879456905) (lf 11879456905)) (node (lf 13624713411) (lf 7674737322161552801800) (lf 13624713411) (lf 13624713411)) (lf 129207784521898) (lf 4295393291)) (node (node (lf 4228112411) (lf 1117002666804314170) (lf 4228112411) (lf 4228112411)) (node (lf 114912455598217) (lf 828753601907441700) (lf 114912455598217) (lf 114912455598217)) (lf 1153058410315284664) (lf 1117015861950873696)) (node (node (lf 57727112241189) (lf 1103472077786349576) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400632852) (lf 3309863) (lf 8412670144302153367576))) (node (node (node (lf 900803497552822404) (lf 8633895976193365557292) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1387172460461703188) (lf 134704134553680) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 125909316706469) (lf 3375481)) (node (node (lf 1220629) (lf 1117018059967332404) (lf 1220629) (lf 1220629)) (node (lf 14295834821) (lf 7305577262904345001996) (lf 14295834821) (lf 14295834821)) (lf 17248936113) (lf 1008906381149601846)) (node (node (lf 123156108132496) (lf 1026930672914726976) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027366541) (lf 101166881767472) (lf 14027366541) (lf 14027366541)) (lf 2105569) (lf 954846689523728408)) (node (node (lf 783720904639398026) (lf 1103472078054785036) (lf 783720904639398026) (lf 783720904639398026)) (lf 48933972287513) (lf 3522869) (lf 1053936877918584872))))))
set_option maxRecDepth 524288 in
private def p23642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2641c063190531ce2988c728ac714cc2b14bdd8a662f7210ec0910439120e29a8482978b018c5e241d180c607420ecc06303b1075603181d483a7018c0e941d780c6075a101c091040507fe04881fe8403024410043e78a6e0f9a196c065065901ee030807a81030184040409d811a0272243c535090d121629a848487cb14dc1f243e98a6e0fa203ec06100f9158629985608abf14cc2af414b811e052a2a3c5470ab92f560238bd4976b018c5da4ce388ce00c2616c205185932560af805d050e3252309c6510c252b960238ae499c30f2c1c04cdf811e05c46664cdd86ba0fca66dc24b04d533660c681b699af0c9c1f94cd587460fd2669c061008e01f22d5c16d07e102ae2d580aa99a3011c5ed4ca19942205a667c0e70746031a666c0e719970e940634cc981123162663c6290b2933160468093070930c611e8c30998718ac31bc68f0c6d33060488249018d32fe07181788b4b016405585a50d1a16540388005037532f613480c68c7318e41e04cbb80c6092c0634cb9879a1432659c15f010e32ca65bc0b5018a09aa65ac2870bbd32ce078828718b132c614282ce995f00cc04b458781a20e542c34cab871a016416d8caa995b0164655c33d063132a60558ca90b4916a62d480aa99531a3431c83bc994f016419e831c8b5316a42cc80708b5f16bc05540b1816203041354ca58b3218ea2c3c1ed068601642c34ca38b4a02aa0ddc1bb0389328615e881498bf01640ee803700d930e602c8039069e01ba2efc05918be19442ef81c3001e001461c4c5f80b216742dd8c5e988f00540558c470b0517a632885e8993f093c27d4c9d831e08b2319c6150c65169e2d380aa9937093c2824c99990e0b52629c18d18a5325e09b82aa8b4716642d14c9581e2047a0f9c2ad03e530a60318c28992705bc6214c91811207ca63ec52b18f9323e13082d4991b0af41684c8b8d46182e34a860a9913036c111826a9877023406d82231875321e341861a990b0af46334c8384960742640c55718ff159c34086950d2530a61258c2898fb14ec2ab4c7b8b6e179a63cc25f182b13a42834609982a1822341c6850d0516b62d680aa98ef0f44226463f8d2a18fa63ac53104e209fa639c27104f931c60b782ce98df12bc5e44c6d84ee0b0c1584c2d81b230b234fc6a10d3e3082635c3a7018d31a60c681b298cf14c41388c668bc71a342f145db8cfa176a2ccc67d0b31048602d812098b3016c62c4c6784fa302c1584c638d4218222f8c53104fa307c2ab45e58bca17c41314bf3808a2fca2d0c68f0b41315e2f782628b27164c2bb45d98d1e17922c5c05d18c516062ec85df0b02162c2ca863118ad18b62d480aa8b0f02ac2d285a90b02161c2ca862d18af315c0384c658cfa18b2631c18b0389318616d831e98bf01b4001811e8be31a3c2f84c5d81260e840634c5b98b602aa2dbc67d0b6d316e2d58bef023d316605585a90b0e16dc09345f58b1617d262bc0070631315602681b2985b023461645b38d1a16ca61fc05b187d30be03680ab185e1652629c25700c60a3c0e845c98ce61722628c253059530d661a85d8989f057408f4c4d84ae0a62625c68d0bb101e603080788b8b1a3c2e246298d1a18a2624c0ab0b52161c3168316988f1a3c2d34c4582d6310e12682ca988305ac1654c3f81e230f605585a90b0e16dc0904c3b809a02722dcc5b90ce6177261cc11f00da30de2d98c358d1a16522d8c68f0b6130ce2c585de8cdb1a5433641bb8bbe02ac2c585ac836b06d400e81ba9863062c0e145ef815617bc617c68d0b4930b6025809c9857018c12b8c29831a074203fc06100fd309e0318257031a074a612c0b101660b2a5e7c049179d164e34f85930d231a442b34bc38a762f0a164c3c90a090b1e16480c1058d181e29b82ff07c916462c886069817302c3044197832e06642944c23883610e2610c53b0aed30266048608983f1a042fcc6950bf11636341858d0c360b4260ec3b50a15303e2b3843b181e1a4a60dc5510abb14cc2bd855c9833064c0184c178a8615da60ac5930c2e0b4a609c2d30516304630b86018d421802607c6950ca917ee2fd82d30b1a186a606c69f18171a842fb4be984fe19062b38be90bf5156629585588b871a14320458f8b1e170a604c6a10cfd301e071826a980b1744601c6850bf53006015802d08d52ffe1bb838097fb10dc34186850cad120629a848097f7150c15f8288843b063c10e81fe95cb018406f807895c72b8c572833b15c1158e2be856295c72b8c573833f15bd2fe613185d90d1a17ba5fbc5490ac12b8e1a8833915c52fd6032854d06592fce03080dd026a01ea5f8c62f17df19cc2dc4bed8a5a11f45f5c5670cbe2fa63428696832706440c9852897cf15341f7806507520cb25f2c5490ab92f8e282850d049e2f861d980c697bf148c1f84bdd8a8e15825edc0dd00c204ec03c464d8d1a19325ecc0af030702f40bf417d830602c40be4bd7818205fa5eac06101be01f25e9c3f107de15345e8c3a300ca0d6416e832c979f0184070835f00f92f3603083a306ba0cb25e5c56705a21a4c34a8618979314ac2ab8477178f1a0432ec6950cb92f162508bb49787155c5e0c575177f19fc5dec6a10d3d2eee29584c10806156a5dcc52b0a7e15625dbc27705760aba5dac19504a207622aac52b0aa9) (q (ReplayFast.packedGroup 6 0xaba0cdc19b033a14a26cec089046a16b26cdc18d03a536661cc82db09260c7a6cbc493063936560f68b769b27090c0b3862c9b2304bc0924d8f82de052a6c6c5410ae9362e071816b018d36260718d8782da031a6c2c249042e063c0ff4cf781ba33da6c1c69f0cfd2ece25a8bb316f6124c5d54d81978e155a23dc45308f5157e154854902d6157a6bfcb05025e2baa2afc1810afa0a842af4d7d80ca0fba6bdc0e501b22c0a663ccc7063935e626585e49aef014408a4d7589420762652cca5077935ce32c86969ae3034c1c68c3c9adf024412980c681e303b40788aec9acb18641694c3d80b630f26b1c05500613586231854f0a5135061ce848b06311d8e1d487628edf300c30d46a78cb21a9a08cc0f70295044e08c801b02251bae1808480843b095410e415582aa1dbc2bd86ea8ec70b8c196475b8af615ba375c1550ce61dba368c26f0bfe09f2321c6430d2d0556375868118fa055436887628e8b138c6a046eb8c161baa0abc52b0cb505560ab87450d021d6c2e781548eb710746b042b3857a0aca3a8c53b08b60ddc2088d6509b11d163a887450a76358c3ad84030ab135b612c84fa9ad715441fa47519ac61d6c0ab853b0ab20fe43a8830507d135a6071844702da2f8a6b3c57f18ed3596274841f0ae5358e0ab8d471aba1d141fe8d618ea2357e18583e89abb0c04240842717bd055e0ab8d5d083a1d42368c4bd0da1357629d8d5d0aae0f94303830b0e8a12ec3b14d5d81fe021c04286810b9e05426adc30b090935661bb8d269aaf18346018c748edb154414b41578eda03fc29586970ba6055a6a4c41f08251db66a4875b084e104c208876d0ec614d42bf856f1a4a355a3b6c4e30ed9355e2b5844b879a112a6aac45b09b11db61bb876c9aa70ddc2084d4f8aa20fc26a4cd490ea2353c20186070e89354622f80309a9f14ec2ac86810b9e03fc0abc087010a055a6a6c6430d1215626a5c5c307bd352607f8087010a352434085cf02ad35261fc8d478a7615626a2c45f08ba00c2375c08701121baa65ec2671979350e64382d28e3b04240ab46eb8e3a1bac15ac271056908060c782009a83022c04484ce9a7f31fc2ac4d3d88360556043808502a9133e22984ce98e3094c6384d3b80ba18c46328c330c5a002c0e24d3981160e6431a4d37811a03640634d1181ca344269ac319198f331c0384ccb82da0394665468580b61a145f881269a6714d40db4d31807203440f6834f00e134be23084d89a5b00e419b8319198e01ba695c42f0821158e2b1817e9a53058c143811e9a4f109c2084d2581ee05a40a545e5840e1792671c46919c5127e24c849f0a510b961728528992b0a1c64a85b90385348e1d1832c98bf15741554c35830e317c61a81c29a4309341354d1f8882060268ec35300de167c31e83c09a3730441684d1981be33fa68bc45b090133fe0228cfe99f708f40c5808900ba33ea68ac24f04d5344e281856e9a2311040bf4d0f849a05cc6664be182e62f82279c4f3018d343611b848d09dd2f8612d8be09a17116c26f4d0984e20aba683c5950b6633c2682c27d0bf21864168401582422fbc00a4227844e15ba681c56b0a192fe611b848d17f20712680c1c50bc218cc18d4cfb8b5a30cc67d4cff827201e267ec5e702ba03c414d4cfb9962070a0dcc193037133e61d882dd06592fde068835317ed33de023807899eb04a40bc4cf385ae0c62678c15d01e20482677c3d10a1933b612d8ceb8762031a674c3cb0a19339e1ae8cd2999f0b7418945e5846a06242f281f49967159c657c61f05a532b61708528994701b4630cc37189d2fde1c983bc97cf096c1664be58b2a16cc09046a181ba1a7609a869b808a01e234cc5dd17de049a34ac55105390a6e2db8126852b0a54292829a8d2703c409341bb80ba06ea2c3c08b0b0d160602f85808d1f2f9c1f841f3811207ca346c24319651a161cb8c608cfb14cc5fb467980ca333a33bc38f195919d60428cae80e30164038406d80b201b2039c05900e501be02c806e80eb016403a44798a5a11e223dc52d08f5070e02e81c2812f021404b41f5811207d20a3c087028d0c6e02f831a8633017c18c436d81160db218bc05f062d0c7e02f831e863b017c18e41c780ba071a0e5c05d0395071602e81c4839301740e4412780b6049a091c05b0245049602d8124823f016c08f436b81160daa1b7c08b06dd0a06298828084ff14c413f42838a620a0a1f1c52f07c50f8629783e087bf14bc1ef427d8a6209f20fcc08903f1155e29585568ab714ac2ad43dd8a5e0f720fbc08903ed11f6296847c88eb14b423a44778a5a11da339c53317c9181634286048b831a142e0465f8d0a197a32dc6950d25173e34a85ce8b0b19f42c246358d1a328a310c68d0c69187e310861e8c1f188430745ff8c4217fa2f6c6210bd9175631085d48cb3196c32c46438cb6190a2e9c65b0ba5199e33c86668cc319e4330451b8d42146a332c6a10cc9185630a86768cd7185433546538c2a194a325c6150c9518f630a863c8ca3194433a46698ca219a2324c6730c91160e34785828c4b1a3c31245678d3a159a34bc69b0acd1a4e34985668cf71a642b345898d2e159a28dc67b0a3500562c480148b0b161400a45838b0600520afc2ad02be08fc1624c3180ba30c2627c0f100b6313a672c0d70086) (ReplayFast.packedGroup 6 0xb6c5958759176614f4280855517021a2c02b861f0e62058c16946b9895a060c1a08343067a156c3448659083610fa24ac4950959060e2568495087a060c07f86b915521d361f38e150e9a0fdc1fe875e8d7304b407f806500c204f41f784270d72385420186bc8307018455f84ad092a02bc5548182953b03b409045af82ca0482256ca9d095a16ba554c4411af912b603280bd015e12b41e6817e953b16bc21e8aa900ca2a745ad4aa980ca02f4010814b16192a761aa834f16ae0dfc5aa46ad80ca005c0118d3314bd16be21e806500c22b840308065156604b455583db15b62ab4030806513d216bc2b78bd9088635f22d7c06100ca02f40108aa90d5a01840328ab3002e018c56380af010e053454e837d06fe027456e8adf043e08941c68acf0b5e035461f4aab81fe2aaa556c06100ca2af2555c06507ce0fbc2138e150e9b1d342018752955301840328ab3017a00840ae86ad82962ae2329c06500c6153425545af846e08f456541c18a9a0fd204bc20d012d03ce343855a80d3109432985bc80af08dc0f080d10686015c356862d025201a463280f3063e003c0e08c58877f16bc31e83be954f17fc141443d887a1c5e20f8d7c8dcf155c371cc1f04fd1ab606881e1046e18d461e8595000601b224ac06500c2125457186ad06722b9a24ac34109291ab6032806115c62ba224ac33d06862eba21ec6ad0dc60d0419e8495087a15fc373871717352a960c581ba8dcf125421e86ad0dc60d04373834316b91b9e22086e7173d11f62fe847c8dc71ab403284ad092a10f4371806508822a945ac458b847a162a552c6ad06ae10f424a86e3088201945ad4aa183ba30d2371c57f00ca2e4c37384488d5b10f424a86ad0dc615fc38b47579b0631f238bc44d0dcf04dc71046e380ca01845698ad706722b52356c43d1afa110403280610d5a1b8c19f8abc8dc711040308ac08d5b11040308abe8a37373c63a443d887a38543af8b910eb212d428d465786860cdc5d245c1857a1c5a2d6c51504fd146e21e8e150ebe384c373855118fa1bfc34085f91b9112b6256835306aa2eaa256cba706ae2ea224ac49500c201942568aa4892b2cb470a806100c62a84555843d0a3612543af8aad091e12ec3ac85839c5e1d5a24ac061092a04f228dc51b0b061ae4204875e8b07018424a8a9e8a370184554449588822aa419c8aa6887b01842198b29092a2aa4219843c892b10cc70a840307ee1d4c21e83e68923114c2718476887b2ca459e8e15087a100c70986f10aa2106c382843b0dc6372221ec061087a195c34185c10266124456b8137157d12463568bbb0d79046e22c848281eb148c1f940f3846e015c2d385ad1c0a160c6198495092203cc07a81c30a36046c33f85550d7938461218cb4972315347094b2b866e0d045d28baf06f22cac5d64b2996522e440328e251c4e0d5c7088b589c4f38540328e290806101435e813716b538961a0834316522e445ae8e11826e3842594cb29165b0d0c1a08b2c998717e41414b2b85b60e542448cc3063d2ca603284ad96560d5c59444a9895a148c2544b9180ca2e441ab834117292e465c8834317412cf603280611c4a389c569835517292c3659e814d161938c629a856e9c5f15347054e2d8a7615ca715c37709b1389e713835506a63894714c0651755389e7128e1500ca0184713840307ee10143a986bd157a04dc1f34e279c4a01840328ae09c4b0cf419d833900c22ba2661ccc306d5388e15e8c209c43008400b81109c3f057461f4e1d8d02386e2fc827c9a6b17ec63a4c478026001469a411b823a046c6234e198b2a18a418b4d0584de3412696c2d71a59385e2fe827c9c2b15242ae4e1380ca0fca34cc6990395384605e80af0301383e1688e0d8c3e1aa2371cc030cad1abe37186ae96c307840ee8b609c17019403184590955382603c8e07803a0742003c59b0c5e0cf418b800700dd381611b81ba8b0316040e24e0385ae0ccc18b4e01830e09140e24dff8086035c03d4dfd87620cb26fdc19703a11a4e0ae86929bf3036404e4df7847a072a6fac163024d0dc61b88d2a9be7035c03e45eb83ea17ac30a84ee9be3350c2ad48ed91da040c08487de91db1e8408288ec8d5f1adc08486ae8dc7041408186e29bdf018c0e98027018d37b6340865d08e937ae2a885289bd3011403f4de785da379622984749b77144c28a8dba9bc710443b183f49bc305ac6b7421d88b6342c10e84d89bbf11642404ddd85ee0c24018421589ce069413082149bb70afc1694dc38a62370a6eccb6516de132c5bc4dd788b2375619384aa9ba714ac201841b1a7d067620c852f04ee0b0c0ce4d739ae610e26e8c27f1b9f17fc34585589b9b023400c8091004e06dc11745fd8cc217f26e5c26f020609fa6e4c26f04fd371e2a68cd69b8b14ac1618bc28ecb12dc25e87649b8719046394dc18d0217e46394dbf812602341e683849b7b114c23b4dbb87be36e613f8db78bfe19126dac03300d936ce33d866108e936c622c85289b5f08bc6d6c019004e06da145c591051536962ff8da48b2316443454dab84e22fa26d4c093011e105a6d3c03300de168c33a4c138a7e09dc15d8c129a97352c2c44da58d16155a6d1c251032a074a6d0c34f03d611c44224d9f8496366a109c5310bf2196c1098282833b13940f8869118c6))) (q (ReplayFast.packedGroup 6 0x3bb606a83bc81e719840794eeb897a206a6dec0d50476315a42cc4af097a216223dc47b07b60a0a452c4e709c622925e3c555178e36f2774cb2b181b30347334ee78a82164a772c1a50eed385e70b8dbc9dc71dbc13f45bf850617e42df4ceb80ca33aa770c2e907c939362968e4c97832f042ac4321880a269a173c32105cd2ea62958ba89dbf37742404561853e158276ec65b0d4615e276dc4591da53b6612c81d09daf09bc5f44585831216142f38c909dab11642424ed3864e1aaa6d8c5351b6126be4d784b5096e21021fdc3fb1d893b461fc83fd08021f4a4d7c9a3098221421ffc53f0a7a24ca1fdc3fb07fe26ba767c93f07ee24b2766c26f0a7e0a22764cec9130d3b2e13082d097372e6c47488fb07ee23ca5cdcecb1736100c46f4ecb91c20ff44754ec9880625ea763c92f07fa2492762c7e90fb60fdc3f146b580ae1ad25d3c52b174d35c60458d7097d314c45f44ec3981a09fa760c53b1ba1383e70785749d7f068c13e4ebd832606ca0a9c10902a53aee0d18e669d73186416a4eb7841a0a0a5e4cc7d17921a0428b8e1a9d6b145470b4eb39b9e156a758c2b90b19054e20d81528da3139c36847fb8352069c3fd4eaf820637b2368c1a90da13ab62a784650a513a262988e889d5706a40d3880080d701ac0994ea984de374269fc52b1a7d3a9e25d88369d4b067c24141af88be06bc2414ea38346215a748c4e31d213a8620d88fa9d3f015402883e88da314c43684e8d83523a322c6c58d0aad3a76274825f0a152ff65fe855a9d370afc6824d8189c636046f24e9989ce196a3fbc1a9034e1fda5f5cbeb1bc93a5e02a83129d2b13ac2a085729d270fe449c4e9189ca224a728cc9b1ca13a3e292852709493a360d1884e9d171a040818cc296bb037c5ae4db99b720f8a334c6690c613a2634b85d302b11996332867e9763067c1748bb098df114429e8c6e9d0f138c27288729d0b0fe447b4e83933e13044264d51890e120c1878d509d03106c4dd4e7f89ca14ec6e94e7d834e1fe273dc41b130d326e64d850c993f327c2864e798a8e23da6b5c7631ad536c62a88db09c3b38745dc4e7782120a0c20e86418a5e190273ac54d064e0fb25adc4bb16b539ce1e585049ce30f342824bab8a7a2eaa737c4e91cd539b61378bfa9cd7097c2844e698496037c1354e6784de09f2553caa70acd399622b84eb0999398e073826a983b097c60e46d18da2159a72bc3f91cad396e1378e5a9cc30afc6594e5f84be08a272ec3a1088d37b615f8dec9cb7067c13e4e59812a08c25d5c4af0aad0f865d583e09caf04246f94e558a6234fa6f9cdbb1be5352e0848d4a9ca714741f64e51875a13ea657cc21195e1aa2727c4e30cb5393622984e31c972fac23b4e1d84de3872724c4590a9a14a2723c37907c9391663a827f04de2432721c4c1096a217a488c26f12213906295852d11fd112669284489c7f0c2c1f24e3d80ae1d22393c0570e4d38ee15f8cee8e8f015c3a3416f82de0b2a71cc0e100f938de07f8c749c6b097c16a44cf89c6133a719c2ab14b138be2a182bf0ae938a665e850a9817302c6844dab8a6236aa713c57f079a111a604c2bd18fa30246844c1f98ea307c63e4c95992a1a92712c3f907fa26b2710cdc91c1330342ba4df78602377a6f9c55907bf1a042fc863f07bd37b62fd8dc89bcf1a042ab45ad8cb616243408c030b5a155a321c64307c1373e66186809b6f37243b782d49b2f12ec3ab4ca981aa32a26c9c2d5190e155a3adc5330eb5007e00f81b6856b0ad46058c729b1732f41184d839b061562268c45709d613426bac0bf006134462ff827e8dc709bc08486e3177133be6a18bb8992b1a0c63e4c7f946628a42b88a36988f14ac29788f2987f05a40634c358cb61a0463e4c05821209fa370c0570dc12fe61fb83f913652f9e29d8bc8978704241414bbb980a0a0a5d9c10917630f8c6db8282975f06541288202975b03dc08b43df87be2eae28c827e975314ec69f4ba798fe156a5d2c16902fd2e7e1518a8097370fdc1fc88e897270fe41fd87a4959f00fc567443d895e10f2003c0d3000d2e4606a826480bb01746c9468582ca1a125c0c24319292dee0f18bf8812f038c0bf403d807a025a5aec24b1c112d6e2718de696b314dc6f54b57873a365a5aac24d1b152cf62bf8cee83e708fc0f94b3b8a562f0a365c38d0d9511ee271847a965b09646ba4b2b857e305a594c17317cd2c360b68d108ceb032c33a4ae9808637ca573c4930b012b8e043808905692b861d98255018d2b7e07f828295bb06340e84adb8496075a567c3db02152b2e015801b036d2b1e0c681d4838f311c0e34ac18a4e12aa55ec45b09052ae6068858086370b5c18d4581988e160255bc18b1bed2ad602881169567153c22c84a4955b238c08489a09557154414c4aa98b72049208cc17102311d3623280308d970b641b546bf88ce0dd426c46b9803e0442355c54d094912b6027809c887b14f42288ded0aad015e21e84ad00ae1aac1a0834316751aae03080ff156e0ce455a874d1afa01842208aae8caf15cc5df8558892b03fc1f341838d96042435f405780ae060c38b8427095a0d0c1a08bb080af015c0c1843d025603fc0308e150d7a2f6409e4057895a1ae40c184950682195c1bc86ab0aa614ac1a1833d00ca018c5bd8bad072a) (q (ReplayFast.packedGroup 6 0xfca7e2c51d0a6614dc25984bd097e271c66b89a69f8714d428e85330a6e213c42a84bb095e210466b88509f8314d429b89a1064e27021e9c56907a605dc22645ef81aa17ba72fc1a71b812ede15d8bb705a207bc72f4fbf883a2fa27dec417023210427bfc1a717913b8e1d98ee28b230b0c29f84b71efe164463e4f7f837e3dfa564c1e903b62b22780c53b09ce3c027ddc55107e53ee629d8d809f6f0f9c7dac05307c93ece1618277055d3d662308f589f6303dc2094faf879a0e027d6c4f11a5d2e0e04882551ee925465c1848f16d1072612181c8923b2544161891c95cf0e745734fab819601c22e0c255040515162a281bf0b8138367068dda9f5314bc20e865a9f4f218c40981a910013e960d181a511fd219e43388bd034621f2433c1a7034a219a75ec0471d793e8e0f6807483ff00dc03741d783ae074c14881968337066c0ff4fa1806601ba7cfc27705612e460b8814a8bdf08ec2f78b909f3b08d41324f9b808e12040db4f99832a09440e84f97808a04527cac9cb13820fe44e94e01891a38042f0866b098506ee0068013037539761bb8416885310a472e84109d6b03fc60f4bc99792144475a4f93821210746f94c69871a0ef2255c3270a9a11646ef811b061231a4255457d8afa19ca7c8c41b1ae53e3e231832909553e3602a8f2e957308dc55c4cd5999633522d4c0590b513e1e0b28a9c9f0b0e6c701410b8b6a16c40854ec1872a0b6c18b4d5782ca049a5eccf850c311d6606880708ea7166c03747399aae0ac238bcf8705391c161388ec08de315245ec85830e2e1bc420383f90042005c2a8870502220f9c35b470580c20a8c0a146f18de21ce42a887051bda1d6408487529f172cac7068f368e2f1c5c39c8e15017e02f42a88705059a0afc1518b868e73152439c47178e2e160c29c85591f131a2432c8c229f0f0ae46c14f858c163e027c1c1091b913e0613882b09ee7101c7b94f7f84ee0a223afc14518d91d662a486071c791cc608b813c8dff10741f146cd8a4e148c14c45838d9a160c70a875e8b8309dc15d82888b07160c3ac8d7d083e1d5c2e087308b071bfc25e85828dff019403184a909d22cec15c8f7d0dfe0afc3984f7d80ca018c2a78ec70a4e0a727bdc3051bbd3ae60cd82029bcb12847624007871e001a5c8c23b1721133627184cc819b138c6f2403d819a00f2720c5311c81316e02d8c5a9d6f0d2401c806e9c3f021c70f42139d6e084610882131d713ade32d85890c32300c75b82d49d3314b474c4f79808a01ea7bbc10918e93dd60728c6a9a87350c2ab4f7382063742771c24f1b1138967718f36993f327c2824b37884e2c9671289a5080626f256bcb2515ae04ac59b4f71809201fa1c3c08d01260e1a7b7c7631a460e022fdc271057a17ea355c4f70d553db627c85089ed7149407e4f69861612027b3c45d05fa12026bac0b91ae93d962938523052d1e9e15e87a69ec705cc1654ec78a9e12aa49bcec7126d3d865d784a709e213e41014f5f845e08c413382029c130af47048c729e9713d47a5850a9ebb109c2094f5b84e23d427acc4f109b53d5e28a85769a1307bc6844f35857a3cd27aac2bd1d953c7e78f85089e5f024c7974f538ad6141a43bc2bf057a21da7a8c2bd05613d3e09c82aa84d702b405c826a993332646a34f4d9e4a37aa7a5c249049e136a7a4c45b023613c46c284da9e8f0aa45c34f3388b63ccc2414f4580aa12027a1c9af07f20ff44d58f41896e210a68acf1f1a293cbe16f803096632cc44ac83fd12c12cc61fc8f2e96372c6c5988abf82562afa798c25304053b1e76384031e6117ee2fd827c928b15dc60b8944988f14c46234f3f84ae074a79ec25b09f53cee1d7832c9e730a741514f37857a0b4a79acecb0ede31ca799cd5509be063c7944f31924624941fc892c851714ec1458d469e4707c46054f138a9e3c9429443fb9e260fea650c2bd120d2d867918ca0959b2b345618b6116bd3cbe20189569e5b068c6394f2b931e0af44b44ad386760d545694f2989be13d40ff4f2791360fe444c4f2584f23c92455c89f11560fdc4534f1f816602d427d4acd9e3e2b32792c27b00613c8e15f82c3104d3c8602b86c69d8b09640e947d38fa61f44203899e8fa710041fc87d2978314ec5e045738ae615e42a08977057a266a32bc53b0cad0fee4aa82c312410c861fd8ec5064226fa78fc1e703b62b1278ecccb07dd2dfe56c8b7f03c22dda78dc55104f614a278cc4b510113b3e20f8c94926f3b3c49b4f1787f22422764cec9130a263c1fb89929d933b241fe83f912f925162a08944959b2d9c5b08acc9e2b252c16189169e270afc15e89128c0b18143524f1181f214a2787cf0716ce07945664c0b98e60af46054f0d84e209bc4854f0b8862104a3acc6cd096e1d626e0cdc118f930366068e2e9e1306fc5fd4d0585763412783c1e303da2b1264acc951c590f6629d852d1b020f6461a4f058f3a102446f4f038a9a129a23ec47d04f93c060d48bc8899b114c2664eff87a20d9277ec24d05993bee2a784a69df30afc1684e7d835239f277bce0d0ae91f7e20387de9deb09bc779c3e701fe2fa275aceb508ed33862a685290e9b118c3a6465f85fe338223dc4e30a5a06a42c48c030cbe11ea778c2f907d13bbe30388d09b0714ec6c140f381e611da5e3c4e3178d) (ReplayFast.packedGroup 6 0xd1c4f6801913ba14044fa89f3151a14d456589df00362a1c0168021004a14cc29b8ccb13e20ee418989e708e226cc4228571096e279470d89b087730084012851d0a420f145aa8297026e19d21a3c01b068e27741da8269150e2a344ed8285025203ac01080250ad2141477189f10722059408f85bd0c7a0ee421a89ee952304dc4f7817913b12a3629982a313c52a1e03c89d493c314cc0378071025207ac71947e180420094290856917c605c407e46758042009429083d302d203f21e9c7eb02fd02de7ba884080333f1405b832f0a3e14742998267003214041e982a314f61f845e8801d1fc500664f08019016e0d1c197856d0ad214144f68a87151a29dc1178f6107090f4e1338da90cf2006405b832f07a6279c4ea87e100a63f021e9c2671b5219e44f0835702b60a1405b8675147e0f4c09249eb85561db24f0c0b7068e0cbc28f856d04ce2a2c54b87e114ee14041bc801d00aa1364101822e816f02dc1a68861869e2a6205bc0b713e600645488333153102de2998335016e0a8c53e801913c502de1a58335151e0a146d4834704ce00644f685010cf2218405b89d58a660aac4f1486193ea14d428f85330436088c4f084db13be11c41bd89eb0996218426089d493af14cc7ea46758a6604a41558a8087a70cbc102835707a6284453b8a8887a716d42d08674816f04a40ad801907a6049405b8a15069e275a1e9c9db069e290205bc2e9003216d42d080b700ca099c10283890cea2774665816908250066197826900fa011402489e9003228ac1e98a888033099c197834704d201f402289e906962a5403e80190cf216ac52949e9946a05e454c434793d20d1c1a28a9893d30cbc7878ae913d229dc545835513cd29de02787e093d30ed453b833b06aa27a2787c569076a141419785350ada14dc1338ff91e1e0e1411784d505be0c4c00e82029ec3135428f851d05ba1f846fe801d1ec13fe6545835115113c3e29a853700aa0e1416f831296ff0aac526431780220c5a561cac316c62ddc0ee8ad895872dfc0f281df15852dfe5af81eb15891ea67878b7e8f4f1e9c3d44ff7857a0afc4854ff58a8209d27f9cda9018d3fc607d814a9ef303847bc4ca1857e32827f7c8070fee20ea7f6c04900f91c3e15e870e9fd702dc056817e9f7f04247df4fe787963f9a3a7c41d083636fc3a74bb19bbe2ec408d438786160e1a706ce0d16553fa618283e49fcf024c046830107053f9611f8c5a9fc707442534fe1883632ca590c12b164138961388e249fbf15ac3394c8598e617e430c8c0b190a0ab41684fdd98ca3b02560c52515813f6e578847115f93f4e049809109bd373e1e5856b06020e242438c3b19d1344625e81a71b9e31f2331c0cd1b02198c28a8d109f97106c20e89609f9300b45c8c417172210427bfc5651def12f47bf4d0b8122024c6854275857a3bdc79b410184ea040413f4f398836196a5ecc2bd17b23cda746c569089929de4f98a77152d168e2d18674951b0d3c1aa8343150e3f2c5464e5387e20ebc1f94e1b82d6147c28e86531d1a031c1958e1b1ca53a3628f851d04ae096c2534e1b97c2129253bc33d152105e61e98a831fa63f240bc85ab012d0fb632e8e1b0a2e11e20bccfc902f204ec1f6812907a614cc4f98a4114ee00d407680d100de16542d98e8d024510b628e85210a662d5465d8f3887db3f4c7e4817907a6147c28e85690a6614dc1978057173616ac1f983f1075e0fb409d89f306a60d3454b8a8b01ca36a45e8842d0a0e32ec2534d8b81da048a1f6c0ff0ada050406e8ae917aa01f452c8019009229ec1ed8d8b07d93f6615e882a9faf14fc6d28e669fab0a8c5414fd38a3a3a8e21383f090e3203447a81a510e11fee3fd8ea311513f4628b827c9d1b0a1415143ed9d1a14d429b83ed0ff13a3629a85371d193f3e78088a09f9b0d6c1f94fc987a629525eac535008e06dc0c781b50ada2ba45ea822c87db069c451417987a629541f680dd0b5605e21f6c3d307da04c44f943ed87da14cc29b8b938fc604243d243ed87a614cc29b8fc90f3a2e4c3cf83db07fa1e6c21383ec9f930f4c7e481090a6e1dfc72f87b89f9314d429b88ec87db14742b483ed1f92111a7e5c0550fc13f261ac8a8a9f8f058c54e4fc381a63ada6a1c2bf19a91d9629985370eca269a5f5c4e317d5335629f8d4297f304244df49a98b5635a428e8cd5018d26864d48bf913411f9e64d844d0a1a10ac6c447e58092333a3f0c5350a6e333a2d5c51d0b551f7e29a87df0fd610041fc87e7095e1f923efc5350a6e1fac3f084af0fbe26e23f0c9bb080e1f823f3c3f908021f9a7e0c51d07e205b409e4d698a3a384a3f5c5690fd5335e77185048fd70f4459e8d691acd0f4e7e083d30fd60ff47e085351eea04244078cd7095e20427bac10910111fae1e98fc10a66042440943d387a63f0425984bd097e1fac2998cd70212240266bc51d19ad1fae2998765821223a2216c4f91ee90f4e7e085350a660f4c1fe842c87a73f0429a853307a610b608488fe87a714d429b84b71f8a3f1c55680651f82100425b85350ad214cc29b83271f2a1fac3b28fc307a610b45f14fc78a6a15a429985371f8e0c9c7ca8fc3088d3f1e29a853715593f1628e83f29f8714d4299853707a23e527e0c5350a3a14cc29b8fc31f8a271425b84c11f82)))) (q (q (ReplayFast.packedGroup 6 0x237209bc88f11220fe444b40b79e4a1db200cc019016e27544ee8a910032278c05bc0b70a6604dc155813b143a060e0bc8a52826f2a041dc80b7868e14dc1348cff1f2e04d45264097864a1aaa011c53519b100660118533016e0aac00c8067068e14dc4f4813c804714cc05b82ab00320234134802302ea025a052c0891fc9025e2b484291ad210b2011c0b70a660aac09b82a3050a006410d802304d208140528a31144628640c48097174a056c0b58a1b1b2228a42da85d903e5029605b853305560a8c14281290032086c0118269040a05e45398a3f031203b4052811f0b6a176404b8ba502d629240f98a84816f00640468023068e14dc1338a4d13d202dc3f58a3b02fa060c1e68433025600dc2b48a7f1502111c2d58d89071e019453e4183886604ac01b838b078e29fc2d58a80816f14dc1a3801913d2019c0a040198032281405b89f902f2284205bc533192e27f200cc0b701a600643b5853302520aac29b8182816f14cc29b80b702520aac0c1c11313c102de00c856d0046067c11780910a6614dc1348183055602dc08987ea8307006401183470a6e08140c1811700a627d429a85330a6e283c5048a1503d611c46d0884f10c6203c1e8841d1cae215a0c1c01900b20d1c1338183145e27e4280808501963e8451b8595143a2c34519839f06c6286c0b08635048e31045144363961a363c63f41838ada008c0cf822f00ce0d1c1348363027a02441348267135102de29b8a05150607ac0a68183016e2934521816907a50d8e0488a0f029a29445238d8f02d22e9453f851d0a4215a429982a3053a10a465d4023803219d406983630eca14d46d689e504ce27c44ef81290046282475b859f0c7a0ef41c58391071e284c3568d88804719d44f883b50ad214141b187650a6a01540db818d140219d41da83850046277c09480d31b5a27941d68a1510be2d540f289fb02b638445034675803219d23b5c2051b4d19d61b187650a6a36b44f2826904ce27c45078501142a1dac50683a1079619d40b4816d082519d628f851d0cf232ec25286748ed7140450b82170a3e136c50a8a030a6a36b428e8267099627fc33c8a0b094a122c6cf876b0cea0f1442f49ff942e05ac0b68a070ae2284a4f8c3470eca27c410289f58196369a4f8c5330a6e04a41558d7713c31fac0988a8093bf14cc1558a048ecb0d8c10289ff019600643b281291b4d1d962998e3286c7088c4ef83630eca0cbc1a48a7714b91d9604d822314ce0d8c03289df076a27d4111808d13ca0d1c2b489e10a0a0e447718a6486c7277c1da89f50446019c1a3853714be0cf45338a2706c627c405bc5350a6e1d9455684bd016d289e19e838f0446013c4f0c537077a045c31d8a1f0b3200d44f049df844602344f2826713bd27d6111808d13ca099c06989df94c200644ef806506f6332c20849df8a0229a428f851d094a277c0318ccb14ca15c46208a5a93cb099c4f280cb149632244fe49e5803227d4299820513fa27946d34a2180a6045a4fac223149527c650f89e98096045a4f2c12916fd19d629a85330cea26d442384bd1361277e5338a6914ae12340f283cb108d217e29a856d04d232f4660808d1b5d0d1e29a85331596217c4ef82ab026e292c42f853313be0aac09b8347005a006c29a853713ca0c4c1e589e901a629424f4c5370a6a279400d802d0626217c29989df055604dc19782a3050a04a41a380eb03fe16542d98123147127961a380370a66277c151828510be0aac094813701ee14d456589e513e227a40f58a8a93cb034c52883cb13c927c629989df05460a14155812910be04dc1a380eb0a6a14dc4f8834d03fe16542d989f51ace048c52081eb08e2213c43183f910ad27d629a8da114a927c629989df05460a14155812910be03dc1a38a49003228fc63081fe93db21041fc884293d329146518a3c93cb14d45258a551b42293a4efc85f068e09a429a8acb14b200dc4ef8021004a32f4526838b13ca04a40bf8a8108660f1c2d58a7e93cb14dc08949df90be14dc4ef81290225277e061834700420094133802b10be14d45658a5901ee290c4ef8b551499277e51d851d0a420a5c53c81d114d607740c38b8090bf14cc4ef82ab10be2a024efc12910be0d1c0338535159603ac531803713b60a140a08a3f014a047c5f7859b003201cc0f58a98814b0a14052809f02c62a84542828f14dd276e2998b9e90bf0d1c0338021004a14740bc87eb1f82394c65e47eb8a660aac51347e18eee04243bf45ab81a634721dcc179144d0d1e134801b068e01f428f851d10be0ee46ea85690a0a147425083f28773099c1a3802b0a3a14840e983b913ae0a6468c89e88773099c01581d30ad209a41a3885f0a0a14d45658021004a0ee43f08a57091e297c1d880c70b56292a3f0c2670056074c1dc826900362a1c1a3885f0fc21fac28e8521053234644ed848f14de05e451049db951e05e451647eb8a660a8c53e848f14d51f8601581d30ad214140948021004a14741d880c707e205cc3f0817119fe28ec5358a791486061c0ef8b808773099c01581d304d2006c1a3885f00fa14d45658021004a14747e2835b0fd60fc43f08cff14b229ec23883b890bf006c03e851d19b919d633a848d091e2a4a33aca71091629b21dcc5350a6614dc42f8f9503be29ba1a3c26904ce) (q (ReplayFast.packedGroup 6 0x794584450181a60ab2078c2ad161203c457981e515de05a40b58aeb15da2bec1438d7f0a022e042dd8bef000a30cc2cd85c5091207222f1c0d10559099611d82648b8b01b403980d3069e0d0c5818afd17a22bfa280c16915d6313c57642ad866a2a6a105c501160503c619a80f082b7279457d40f1953635fc577816b15f605b458380f10bc615c2078caef02d62bec0b48aed01e227dc0c6819515e22bd4156877902ea20b4413841b02b217542e985670c3a082c3fa8e35045503c619a8a9b1afe2c2454d815b018207ac0f68af115f22bdc56e828f050a2bac57d8aef02d2301c57680f1042e313c57a85b5055a17140a345e3960a178c583816d15dd178e6f28aff0736178c575461595e207ac58445e382b603040e981d11bca12241428aff1612049419f85bd0c660c722d2c00d15ea0c7c2448da2898b3e640448af488470a140e8434780ca36a40638d6f0466095c1268af515e62bdc044818b142a07140688e050bc2131430a83551a1a2c0c265887916010cee12281e507160ebc1d183a9160e2c0c580835501a6108c2d240a5941a2bda008c28500ce017c1c780d3002216542cc86291896029457581c715e60a3c6d18afb068e2bd20e3c34303ca123c0e34011867a034c0948fa300ea07fc57b81e515e22bcc0c68c2900222baa052c38f15361224653401181a6092c19d8da900c604a41c78285051e0a4414681d315f612240b18d2d15fa029457881ff0b2a18a42d986770022047a052c16313f2066402a81b301d6085c0528af4868f058c0d64335804e2bba0efc38d05b20db2013c347004e2bfc0ef8b091b5201844fd8b03179e2bf416b8af919a22f6c00e85e313fa3b1419a8b0a93fb073c78e45e395f22f6c00e8b09004e2bfc4fd8b03179e33447ed813b03be3e645ae81d51daa280a1a3caf9004e2bfc0ef8b091b5201846688af103d2280457b8b0304963c72013c1df1612009c57c813b19a22bc40f48af716ba0a4462f402795f2077c03080dd004e2c1c0b68da9075e031c12c8cbb027602041ae8508804f009c1a345718ae22c2a013c1df0762009c6f243479616077c50b857115f5077e5798b0901ba0d1c5858a1915ee27f4572808100f22bc4197804903be178a50cc9fd14322bfc58481e301ba020467b832f06b62bc42f1cfdb1c010d1e5798b0901ba0d1c57b8a1915fe178c4fe808119ee0d6c7ed8487140528664fe8b0903c62c144fd8b03179e2bf416b833f091e08dc67b8af1030e34021a3caf300c236a41278aeb180e14041028b0313f62bfc1d885e316aa175c57a8afb02d2062c143834715d9285e57c8257051e381c5ed49df865e0d3c19682dd15f9178e1d880dd00c202446f0825515f6031c121816915d62bb414386930b7630cc4ef81870bc6070a50acda9091e123457f8ced1615277e4ef8af0877f2c2c1c980d5091208cc575805b02c6284c579825115ea367432884ef099615c458083bf160d284e0b1805b050e1a643168c590bb6003c0e546998012002c34c43bf83de283c5758489081e2bb45098af7160a022411983bf16062c345774a138466092c1268af315f6062c1438a12877f057402d80d519520efc2028e1e9427072c2dc8692941f2c2c1ce839f15fe2c1c5828f59064e0f9c213854709da2cdc4db89d107ee2722487ca0f121e2a6a507c4a115fe2c240648037068607ac038859d141a17d457b8207846a081c1314a0d81c62bba505c62913ca2f145da8aff09121dae3b5831c94132be46298af0940f123458440138022004c09085b903892816317863117de30cc090800f0389178e0ef8b088baf018406f80c6835b022411f862c833332b46b14185891e2c22020c0dd1af62a6c26181e7006e27fa013c027031a2bc44878195003a01f4584819906b612147ed8a0319762bf40208af5030a281410281ad0bae178c577816b02d22bec0f98aec940b06340ca801d121e01f4584819906b612147ed8cdb14072bd45788af70456081c0f487fc940307ac4fd8a9a93ff034c03849fb81ba0c541da89fb06c202044fec13b15f127ee0248bdb15f119a606a83c089870ce4582433589162bf47ed83351a8219a426149f180e607940f58af315ba2bc22f5c2410bd527961478af893c70d6c7f649e181122a924efccd115f127560f18b0893531dbc584491d81aa09140f0833d15cd21de6d48be0898b027c24681e30b16178430a84c5099621dc580490f81ba2bba262c2b91b5234341ce8393073e2bfc5818b0700ca13140c58af504a619ae6658aee898b12340f18237038a178433584c518421aa430f85db0be60b4c13248919af62bba43cc3a900ca12340f18d6f15ea062c2c58b7b1896081c2ca8af106f22bf46988ce7153521de43b8aed02ba2baa43bc40f10bf2c1c407c16515d5108e21183c08b4b022c1c685a48fd72bac6bf8cb48fa7079c578476f89160cec1c7831d18ca18ec776476b86822c123b2c571160d1ab624982d7073a0c7a355cecb0ede3afa190c3210fa63b4420484030fb919d64c883f9131116ae2d5891b0586253a2d5c2bf057a2432216c91d057e0af4487442990ee21e4161888287a70fac0cb43c7969e2aec0978b2e87730fec1dc82bd1fee0afc78b43b99e2a0fe448c82c312990d8e097813116290d1e67e81f284cf0e442d540b1803202c210dc98f0212) (ReplayFast.packedGroup 6 0x2bdc0028aff038a2c2c249855f03ef2bac0758249049a2bd457d828703ee355a0e2c29b15ee093c0e282ac894704a4162ccbf15dd0716015808901162bd40e28b00855b0a6c57b824f09462bac0b2823f01d63164142828713f62bea14dc29b055906ee24989d503750a6e2f18aeb02ca001457f823f03c206140dd41c589aa080a0ddcd3b03760c7a0a3c1451ed600141f9411d800a2bfc57580eb0042009407880c90a02031c58183a507422c1c3428b0081570e8c5814005866a2a6c0a38489000a0a14575823f004200940558af3050e2bec14d809f02ca057408e8b0715de2bb41d78c7116aa2bd457b818b03c20714625859509d90a6e0558af315d600141438afb047e051c244829b066a2a6c162855f850a27da162c24d04a62bdc57a85e303c22782055c33515360a6c002828515d6016c0158c831f3207445848af715ea095c2f181ed15f6058c0558d9d057617d47ce429b855a0a6c6bf82c485370e2c0028285004a00ac078829b01662c240f681e515ee32ec579429b83a20a6a162c2c5014613b650e8074858b029c57580eb17c9072e5758021004a03c42af414795d603ac0168147065a0b14581835d153635fc0e580a70146048461b85ca839700b40a3832d058a2c0c1ae8a9b06b22bf401c8d7f16120cbc57580eb0042009407884ed160e059409081cb17de0324068859b018e2bdc039824b03ca2bca276c2c51606051c0028aeb0042009407884ed15ee157e68780e715f632ec1438af289db00b40a3832d058a2c0c1ae8a9b16122bac010802501e2178c0f681cb02c62bbc57d8d7b17c20d1c58542c5805a051c1968aeb0042009419a8a9b1afe0b14053816315de2bec5aa84ed15ed0ef628083bc89db2a6c280832f161232947d142c5805a051c19a8a9b1afe1404196832f15d608fc0758121039635c45f78b010b36172403a829b8b8a2bca0e5c02d028e0cb41978aeb047e03ac6bf8121187a2fbc0008752828f00141428aeb047e03ac01580c5016a0e2c1d783a9074607645838b0116062bcc0b2808b0a020a1c57d8af9187a04a42af8aee800b2bac11f80eb000a0e2c1d783a907462c1c5808b0302ca022c2808c58800b006c27680051606051c71c8a9a828f051c57b85e3160a35fc14d8bef0b362c241ab8fa2828f0014581802d09da0cb4010802501e2051c07388791982283a002c02d09da0cb4244823f0a022c1419a8a9b0ae20a6c6bf835315ee16ec5f782c51866166c579806f000a072a2b8cb0505362fbc6bf83530b361762276c32f09da2fbc2cd8335153615c457982c515ee35fc2ec45e78d262bf22ecc5e31f462c222e5c3591afe2c2461c8afc8b9300ac1c9839116162c1c596827b081e03f2162c02b01e2051c12582c48ae30cd454d84ed17de166c2dd8c33065e08fc2e4857115ee028c0a34571865e08fc2e2857100e117260f087590ae300140e144ed95de009c54d829b95d603ac6bf8122828f2bac02d823f01d600b40a3824f049609341248b0b15e62bec57a816301120a6c3168501160613b4584848d156e30cc1ae85bb153635fc69444ed865a12246fa81f78b722ada0a3c021004a03c40a340ab804a03c40558af703ee2bcc0f98399941a32ea162c9fd161612840e941f783e62bac143818b01562bdc0b1808900b608fc0758021004a03c414d85e70c5a07e42768b0b049e051e50680c681572bac0b1808900b608fc0758147160202ac5798287053618b41c6839715de2c0c5868b06815702ac0f9c3af076215c458340ab93f202ac57680fb059e051c5808089005a00ac19685c9065e0e640fb8b0b050a2cb20a3c0ab15da03ec044802d005627e41d4814715e60b3c19685c9065e07cc0fbcaeb02c608fc0758df50b6a16ec5f785d90c26166c1628aef004e2a6c2e581f903ee001413080708b97131c2768d6d1615051e5758163047e03ac0c582870536179c3088c91058a098461885dd17de37d2055caeb02c603ac05581468b932bac0b185c7847e03ac0158c5903e70a140ea415f84f603f2055caeb02c607bc044805b047e00b42e385c90b3216dc055815f15e607cc12c8b0b07262c0c2e58bd1179a2bf4513ca9b0d2734c458445cb84b2283a0f9c38b15d60084012802b01e2031c0f984a116160e4c44841f383b20a14349415f8b96184c2f485c70bb6062c14381f3038609840af4a2383da2c2250ecb0914370d5c5824a1989862b9c54d4a179612280e07881e303ca2bdc2eb8a9a89a70e3c44844a38042009407880c90a02031c1d38b02859f12742518528848f00ac0e9423f9406285c0ad827b059e27e4123823f16162bd42698dea942f280c119802b03a10b3e50182330056074450182cf1616091c0ad490f942e049a167ca03046603ac015890f074e0ec41d983ad16062bfc5838b01059e076414284c315d6355c50bcbf11d810b3e4878489075a2c041d98b0707622bfc11980eb005603c41018af5047e2bec1678a15850a1a14575490f940608cc0108025005603c4063820315ea08fc57d81d3121e2822501caf304862bec11980f10595099e21a82668677123412281e5038a178431e833a9403132c57a49fd87260e741cc8b0315fe2c0404986788eb307843ac4181825206024fdc25b13ef03c41664879849e31aa413c287155207223facc33156d19de1aa8b088b8b))) (q (ReplayFast.packedGroup 6 0x3c46d480c7074e2c2c245823b101e161a009c0630022097c19a8a9b01e22c246d481ed06aa031c01381c115fe1dbc58581c507660eb40ec8b0716020a144078aeb121e3b0400186330b3e004a013cb0900220ed412f802715fe1284284402789120e2c19a8a9b06aa00442f180f10ede2c2c1d68b0119563194319863b0b3e19a47d1843303022bba008caf700222c22009c33d13fd004619a8a9b1b520044244805d00262bcc0a38d9f03ba2bc401b802715fe122c1a18b0b00e20eb42ca80fb1601009e19a8a9b02b602aa009c0111b5203c4246848f16162bfc1278cea80230cd454d802700c62bcc0f286cf004e004c00880f1058900462a7806500c62b0414c84a915fe0cd454d80110415004e0138013017e27da009c3351536018c57981e500262bec121809e804f36a419a8a9b000a03c44fc802701d607940f58af315e22be465d8c29031a0a44629838b051a004c0cc8afd024e2bfc2518d2c824f2bec58583af0ec903ae0138b0b1b520cd454d80f101d62bcc0c38cc1018e2bd4093858b18961654050833514362a6a075c23f004e2c2c6d480f119760cac57f8e8f03962c0c1d083a516022c1c19a8a9b05b603ac319859f068603c40e384a300e5072e19a8a9b068636a400289f90a0209145788c29031a153c0cc8afd039600e4319859f13fd08fe6d48335153603c411f8af3028e092c6cf8af103ba091457f867902b62c0a123c19703a5091619a8a9b068600dc1c58cc6847f009c5858da9066a2a6c0788245030e33040638af5024e162c6258595047e2bfc1ce81f6847f0cd454d89df066a028454d4187848a0cd454d838b03ba07dc57f833b03162bd46c2818715e107de1a1858083bb0cd40098a9a804f36a4078824f004e031a02ec335153607940f58af31b3e2bc2013c0f11b52009c581833515360eb458083b115fe32ac319859f0c6230cc632808b07662c1c1c583550a02093c02e8af3038e128c03741c7866a2a6c001803715e22854614405d866a2a6c078805d038e32c457d41cb871e0cc467941c596160eb458083b3160e130c16d808b00be14041c5819515ea08d44078c4883832bdc2f183b107522c2c58081d3031a06545788af503d235e20adc125160e0e442808d9f15e200dc584835503d601c42cf863d078210d4582412581e20ebc092824b141a37ba092cb0506a627e457b83d315d635fc2ec85950b6607540e9828504ae04940b18afa828f03c41cc411d83c2178c2cc80a19afe01d204fcaeb02c61faa033c45b0909004e6bf8aeb1b52178c57b8501160603c403381270cf22bfc1a180a3013e028408e8b07199a0e940318af31406123c0098a05063104766bf8aeb1b52178c57b8501160603c403381270cf22bfc1a180a3013e051c08e831d00c6123c5794147868618bc3198bef0b3e04942d78285000627c2093ca9b15d635fc2f18af704962bcc1268afb03ca093c585848d013e209a08ec0f1019214045818da90bc62bdc43c8b0b0cf2031c57f83a101d60b6c58040fb8c523b02075c3431a81016e07880630b3a17d42ca80591b52031c65d825904ae2bdc5858afb0bc607b469c82c104c9009e0738878801b2ca457d4005800a2bfc0a38aed001a0e6c1ca8b07081e2c02006c021004a03c40068b0701d603ec58583b3018e2244577800515fe016c57984c3004a008407d8b0b001a2c1c7718af7023a009c54d81851571047607d8b0b00b62bcc0068b070042009457780271dc62a6c0f08af681f72bbc07d80eb001a2c1c010814715da047457b8cdf1606016c579823f000a2bfc2498025004e36242618a9b075632dc5ab81dd160218c45788651042e280427740fb81d600345838021028e2bb408e8af719be2c0c0028aff00b62bcc07d823f15de009c50c411d800a2bfc02d8af3001a2c1c0758021004a2bbc0138ccb1536247458140eb80b62bcc0028aff15d608fc075811d1616124c5098afb049a094c57b8af513aa26a42c58b030bc218cc6cc86ad16020de457e40eb818a016c579800d160e001457f8aeb01d6027c28085e316062bdc0e5824f0492049c5858af50b76124c3fa411d80b62bcc575823f01d6096c12a8afb15ea058c1438cc880b72bbc0138a9b02b61224575805b023a092c57b85e3047e094457a808904ae2bec0b1862d18ca00143b58afe82b704741258af70bc62bac12b8afb02c6094457a80890b8d047608e800515fe2bac075802b066a2a6c19e824709120c743178bef03a20a146fa815a823b00345838021004a19ac58140fb8042009407880c90a02031c1d28b02801b00ac0e28af30382095c21181c515e6070412b8aeb02ca001457f814715da03ec11f80eb005627e46ab85bd0c66047462c80890116003457a8b01063e12245d781d909ae0a4c294411d805604720e0c1c515e600ac0e081f70bc62bdc125811d823a12240e941f795f607dc0028aff01d62bac0e08d570b7a18cc2db81c515e605940a38aed01f6016c11f802b18b206b40068af5063e0944244876d03b107de0028aff01d62bac0e08d570b7a18cc2db81c515e6059402d823f03ee31640d685a483ef27e42f18af70496075c244811c838307145798285000a107c01581c103a9071657581c5050e0ab457d41c585362bdc0028aff038a2c2c24981f715d6059411f80eb023a1a6462c42ad8536) (q (ReplayFast.packedGroup 6 0x2c2c579809f0019000e0138af7066a2a6c0f08af3004e2bdc00083351536000c3e9400980222834000828500122bcc0538aeb0022032419a8a9b15ee07846bf85de801300444488005800a2bfc19a8a9b07220e4c5838b0b09420492002c4d30021000e0c6801101660cd454d81d30006288c57b4003802202cc07880e713fa2c0c585838f09422bfa000c00100122bcc00189e5066a2a6c6158614800700245798001000604a457c828f0541000e0018aeb02ba2bb400080051b1d000e000800915e6002c575801101920cd454d8059185e000c01b8c5b15e20a14036400b800a021c0054009866a2a6c6bf80088017363c57640098012002c2cf863d00222bbc6bd83bd00222bbc6bd83350cee2a6a005c01115de35ec0648335153619dc03a4009802202d405980ad142d000600880a500020cd454d800903ce078402d8af1031a2bca004c01101920cd454d805915d62bec0b180090c5a176c2db800b15e60a1c02e800f1be9002e00083351536002c01b8af100db0634008801381660742005c00115d62bec0b183351536016400880c9001218d42ca80b315de35ec56e806d15e100260008afb15d6004405980af000a0224045800b15ea2c040048af1031e3e3457e805b00261654625805d15ba2bca02ec2870385016e00880b3066a2a6c0f081d115e5004e0088335153602ac448400980022bac57d83351536079c0048af3050e1b02004c4c500032bec008801315e6016c02e8afd112200140448af5032a022c5808011015e3e34578800900020a14575802715ee01b42ca85b31be901b619a8a9b03ce0044064867700e1017600880a500b6002457581630022224412f828515d6004419a8a9b076a0d24074805d0b66047c094806d0b3e18f4334843302f901b619a8a2680bb0cd454d85950d25016e57581630022032419a8a9b00b218d42ca805d004e016c2f38af680bb2244008405b95d6058c19a8a9b0022032405780ad000a27e40138af715f20a34148805b15e200dc0f386770b51016e0c68198804f2834008401380222bac57d80c9000a03c4346814b15d900460138aff00da00441d7885e8023028457d806d00b6009c57f8065066a2a6c008801315e607840788aeb02ba05945768b07011e2f8402e8b0a81430284036c06d1606016c0138aff00ca00440098af3046e0cd454d81e10bc603c40758af5017e2bf401c8349015616a42ca808b0016312c58081c3075235bc57d828715d502fe0758af5012201b4581805b004e2bfc032801100262bcc11b83351536178c02c80f105ba02fc316808b16020ea46b780c715f6095458583bf00262bcc5038154817f03ac57a809100da2c0c0138aff00ca004407880bf01f60cb46b780c715f609541df40fb81d62bd407880fb18a22bea07dc02703e62bfa075c06d1606016c0138aff0022004c5798237066a2a6c0f085e300b203c4044818b13c2367431684890bd216640558afd05ba02fc3b18dfd065a2c0458580c5099617bc0fc82bd19f62bea05fc335153600440098af3065e0472055c039069227fa036c05b004e2bfc032801100262bcc11b8335153607842f1805901e20e8c0368b091b52031c12a8af5011202ac31689e10b3212246988bd115f902ae036802715fe01941d180f11b52031c12d8afb0143058c575406d961600440098af3046e0cd454d81e10bc601b404f8afa80db009c57f83a300b60cd454d801100262bcc0f080f100bb0d1c584405b804e2bfc032801100262bcc11b8335153607842f180f10716027c6bf8afb1ade2bd402d8b0300ba02845858bd115fa00e403685951612312c246858a80b7016c583801100262bcc11b85e3066a2a6c0f0809f15f6009c57f806507260e345858b0101262f82050c0f1004e2bfc032805d071600440098af3046e178c19a8a9b03c2027c57d8d6f141d017602d8b070022004c57982370bc60cd454d81e1013e2bec0138aff00ca21da02dc01100262bcc11b85e3066a2a6c0f0809f15f6009c57f806501e20e441cf839716062c2c580825b18b9009e02d80a7004d016e19a8a9b0022178c0098af3046e07840c281f71611009e18a801100262bcc11b8335153607842f18aeb004e122402d8b0b161236a41a181f707362c1c02e8afb17c203d4329405d83c20a1c0e485dd18962fbc2ca8df500061d6202dc01100262bcc11b85e300b5009e008801315e608dc2f180271616016e1ce81ba804f009c581801100262bcc19a8a9b03c2178c12f80f11612123c1a18aef00b62bd42c58c4b0b2a028202dcb830e8613f467440278022004c5798237066a2a6c0f085e3067a0e3c0c285808027004c12c80111cd60f2c009825115ea096458580110bc60cd454d8b0903da009c57885e5040e132c2f98b010b320de46988afc804f0044009825916162c2419a8a9b03da094457a823300c6178c002818d004e3e3457e834f1a6201742ce805b0bea098c0f8882880bb3d643b1884709162bfa02dc335153607b41bc8afd069e2122013c18d00220cd454d81ed0026094457a8259161608cc06280b900c6001458084cb00b634c457e805500620b741708aff09c20d0c424401380c603c40098b0318ba2c0402e802715fd01760098b0300c603c41d18ff2804f004c581806301e2009c58383a51fe5009e0098b0300c62c2400883351536) (ReplayFast.packedGroup 6 0x15ac7f882e51e76111c24f8c930a0d134e70a82aa898b32f428344c3931613ac4c644639a9e000a223c56d059e0a72211c293109d0ef641784e310650abe5d28f0b02fd093e11d8d468303150c1618d830ab2107c34084130c161d7a006c10902061ee2001c00303020abc00683bd0ad60b1470a8dcf084609bc223824f1809111e4b48b311c75108e5cd8e3b119d0f262628234877b15942b5894b118a0b140848e151b9e25547648df2801b0abc0c082c7000615ac00682c3058a38546e782a31d922e1a006c2af03020aec00683bd083e3e2a1dec413028a319c5ef8ea4801b0abc15d83bd0302385415780030ad60b146e7847d11f62e6c00643bd855e06042198e150006373c23e8b9b0826107c12c8b2a855f060400183bd08660abc45a88b31e6e186c3418e151b9e230c49b8d46855f000c0c083bd055e24241498e1512250abe0018181077a10cc2b282af122e042470a8dcf124224dc6f942af80060af41388e2502122f6416981450c32185c2098e5d0c162ef420f8935055e13242bc43bd8ad60b1445d8e15125e04242b2893f1be6373c49b42c586e6349c213844707921a3a0c0c003077a130c26584d309c6060449e88bb1fee242c1bb8d531cba3c347d6841f028a0b147a8418180060ef426184d309c60dc46d48181046a1b6423142c59fbe183c35482c48303108c49a890903023972211c56b0526108c339891289a724c445e84231219132e2138e2689870ef426184cb09c60b4400184131c4e11f470a83a48997000c11a826f049e09fc262847d05a2104a262c10912cd130e1de82d11aa50ef61de88d7116a2314271847d1cba08d21dec0030986104c72e841f098a09bc1de84e3131a254c08482c309950ef613785ab077a132e7618c16898b246c271891e89870dc46d484c312361be42718463123d130e1b88da908fa1c244a784e312a6118e6a98431197a118a23ec543028a0dcc2b582c318da183c3548c170aea107c27484111ce61a3a211c1091c490b4620f8e0c849f0afc2a1856b0bee17e45de86190aea31e416840038c0e000c1f384231f7a151c3b1400387ce130c23e856b0ada181c1b9800308ee1544262824f01f20b3c14c44c59f76000a261c0030947181c1b9844986e2112223ec56b0ada181c1b98003055611de1f383d91f763ef414b876288c715ac2868507079e0292001c2a3058e38fc303844b06ee000c09484630b56138c11a847d07f6102429d81030985000e71f856b08960ddc1638607040a000c1f383e50756391c07f837d08ee16ac271823508fa128c1fd853b0806130e6e8851b1221128e42d8d1113a111f6650898288ef2e1c5c28b11169204d4568835313e9000e163800308c70f9c5a4817d1a4a3d72225cfbd07cd11261968fba884715241f943d99b520f9c1d5800507390f4e0028ff2877f0af46c143bd821226221dbc56b08263ec4692824f1a9e0fbc1ad814702850eae7ae842708910e9e15e8cae874b23344b1896b052625d21d0cf9f055e33c42dc858a873f0b0c710439d821a043c01841f38a8207ca1b9c3731f910e6625e8e5e8693079c56440d181a23e8a1a3c16d1a3d0cee20e871c866b07846ca40718a9a01c2198c0cb1f4100ce0198faa863f15347c7431d825a3e1a18cc4e307b10b867168572858b30844a242ad89c6385a150c3931b790a6e0968abe852f09e47564293883a395a148c4bb1c850a3e0348a9c851b0f9417c82878d1e1042140c41f07de0fc42a686070ec61042132c0c302fd09560288c18849f04447da8112848f095426a8200846b236c70a8903048e08d471d8d4f1181061e79b8c87030d08d611a88f91c2a093c48142598d4e308a12bc1d31b3e117c241425188361622123c41f046a23e470a8903048e093e20183f911ce181c478424989d23252123c23511f23e246a3424588b2356a121c52b186907960f283e4846b08d4713423f8a6e02fa11dcc871e6d08de2bf844a846b0f342bf86ed0dde1f9a115c30b1bbd082e08486fe840f0c4c027838483f315341f941f789c6139c44a41f388ae13ac24b41f18b8208aa0f5ccd70a1907965e9844683bb09c414041d98a9615820e5c2970532095c12341c998220a220e3c53f038b14ac64041c38586222a0ddc1a70a6219ec2b386610bfe06ea0e0c4e7035219742fc81bb9fa211da0cac3e701fe38920c3c4071a8d061630f8f36830305145ec415d8806351a0adcce309bd051e33982a2826313fc2b741278a4e09ec13c8ede824b09c423e411f86ee3ef41f4411d88060edc2108bfc81f70c0424340f1895e14f42f840eb883a2eca074c4df06fa08ba04fc1a7013e0a0a03fc04700fd02fe2bf856e815714c45e540a589ea13ca050c30d07d1027e2fe847880e3118c19484a480db0a346f5405d82062fa202dc02d0d71010604983ab1b0d00de56b8037162e04c45584037825e04b455140279d8a136a008c2ff07d1003e07f851a801b35246c1400b9cb6046a004c41d083626fa002c6f11c25000e3d382bf05861ed2000caef000200440718af704722bec11a8af504762c2c11b8af301520cd454d800314161652001c01101c62bdc0018aff000208e457d823715e601045044003800208e457d823515ea08ec585823715e627945e240018022032419a8a9b000200240018aef1af60e441c98005160e))))) (q (q (q (ReplayFast.packedGroup 6 0x16062b0818d06c2379428485731b3d15e61ce83e885e30f6c01f82f08ae7011c0db84591f3515c60c68ab3036d1586023818d060206da2afc04d036d11a623481fd09b5152e5908ad08a932f7c781454581222b8229cc46708d20e72292c5370add146e5dc8bbf1c5d0b461688bde8a2b0ff41fc889a8027004c03e4381903a20941fc881a81b715fc1e6850d070a036c1c042c5858a06bc6ee44ad8a4a149c2534381870a12b41c045138ad6046c110850c83930724169450f8576346c2a245018a5a2faa202ce3f17350f6615d83d880d7101403544ff8a7e1b9a26ec3e51f7613746a744f38a5616b2276c3011a2d137616e8f3a89af0f9c7dd839d05ba0f92262cd4f083e308a23ec0dd19a50ee61dc88e50982204223bc3991071111e29e84b70aad10ee15e83b687c70a8c09f43d98c123e7a1dcc4b71e3107c61bf81f0839f073c27c8f02876f0b4c6438c7c858b0b1424043ab86c62a7a193c1fb09b9060600b802100c2060216fc2df097a13044bf42df9d4e20ea168cf3b01e90b166a281b1090d0a860d78ede8503241412ccf83118907762a982a2832b01941b2872682a702e479281528303045c0a041538aa2313405b414f819636d2006c00d0f2d01765c98105020623ca001c56b058a000a007c3ab07cd000e70a8003001e14e42a6855102a6065402e814f0a56106c6e98fe1048610b465084af1fd216aa0a7c05d00063854007855102a606542958539029e231445a841b1ba60b0c2c988d107ce0f9420f83b6829f0f8c482841b1de901760018e15001e15440a981950a9a15b42b5814f00ba253448c818108fa14020a7c0031c2a003c2a88153032a153447b88cb11761644406405d80ba25b41f28e3f05d210f44b5405d80ba38940a78bd8832b0fec0ca88fb12de264c49f8f0d1f16107c20983e7028a03fc39c419587f606540ee8fe107c625520eecfe111b9065629888dd11860a047064153801e154429c8e150006054c62381950836196c348861918c6077412c8593083e104c0a284ed1f022ea41fc894a84b30fec1dc8ba8832b311c0ca81dd9fc20fec1dc84d6832b237426b83f911a5054e0018e15001e1544623815311aa23ac7fb841d1965054e007855100063c340a98fbf12c1054e00785511e1a000c7df800f0aa238542a689bf137624bc2c8884c80bb09c4779400f82a6104c20f84171c2a000c102800f03ba10ec02e82df0542096416888c3032a244a150c3e701fe0fcc20d83d9119e1c8439187c30a62101432d8589181e257c65986190d46300c7f4832705820b54170828312ea069c15043d988360af40ca87a5080a23a47f483271c823b9c48042df87ce03fc47d8e2512dd09661f282df0ada15ac303847680bb0774209841f082e3854001856d0ad6111c15e825907ca0b7c262805d0cb6164c1ec86550a861504611893f052e273a262c1dd00063854209841f088e0f9c07f841b1c4a23ea12cc50f0a6215dc12c88fa80bb164c28a8d7311f601743f4443b9326255446e83e38a62106c2c48c031c6e0f9a0eec4131c2a000c62380090b12300c0ee84f312a907760018e15083e311c004856b07c6077479584c483bb36a40018e15083e077400283e3188e002432d86a30caa10c4217856b07ee13fc21d895f076a371c17084e91c5113fe6238009057a131676e84e90012311c6078c1d17950f8e62380090b12300c4df88fb1eee25ba0eecc470012111c0ee82bd0b26144c6b989bf1a9623ea0eecc470012162460184f2801f054c209841f000614ac27f800f05ca196c3518e2d09d210c42178da9000a1312007c00f09fe054c2098431085e107c0018da903ba14ac20d865b0d4638b427487090989077624a800f09fe07742018eef04e2106c0018be883bb003c27f852b02a6104c218842f083e000c6d487050dba106c28d400f89fe14ec001894d11aa15240ee800f07cd077629582e5130e16245d381091806170c1f181dd05d211c40cf84871321152627f88d5129a09c40a980030ada15ac2808fbf130d14064a68413083e105c1f383e501fe0b7c280860712fa11dc20487c88a032354138891904fe0b0c34f85f689ff13fc20d81530826107c1d384ff02a6104c20f8fcb0c0e25642808ff71b2e38fc4b5450182a6104c20f84ff1f96181c4ac83730b0610c42178da90ada15ac23b87bb0812140432b44ff8a56054c2098431085e107c0018da90cb61a8c71680050a01054e0018da9028a0fc420f842f086204640a5802102a614ac27f851b8cb61a8c716850189d2131227fc41b083a140427f83e7130d14061f388ea89ff13fc1f38fca89ff388c6458f5a82a70fc408c841f028a385400183e702a5111e4b78447119d054e62380090cb6162434886970d46300c63185d309fe25bc467815312d113fe27982bd1eae3d42279c21b18ea237221dc43b12dd13be20d896e89db13b448983fb1f0113b66368ddb12a9138615d8f9e89af106c5d444c58ad6131224fc839034e2622231c2e5057a3f2a223c5311f210ab613881a705590b9620e8e7a83eb13240fa400385ca118c218842f000636a42b583cb088e0b941e58463085e15ac2868c9f044a0ddc1c24447993614341658f7d19790b960018463084e10c42a883f305ca105c3b1856b000a10bc6d48cbd0a1a141c1e784f91fe50b9621885510ada) (q (ReplayFast.packedGroup 6 0xd9c1b08013053a3af41c482230a120ec479e45e59356268c72b88e48bc7161c5ac45e185f612022efc14108fa04fa2e3c0210b8e0f3c24082fb08910f3e22e82d087870f3c1e180c684cb02d413245c7804236a42afcddf0236015417d85871b61036e2bf8499079a394406d43a798023c6a127c25f167902de6d480b7073e029400c8d148043093c27480210a760e9c2af84b7132a09d44b8455f874e14ec12784e9105e09d441d43a78a76093c2748021095e12f441882751079093e24c802101ce093c2a885490abe12dc4ca83a712e1157e41783a71075093e25784bd106220f412786070a51152620f83f0895b0fe42568f948a5312bc25e885907f2214227cc995096e20ea256c4b7109d0a461488856893b21cc451829311510a4625b89ca81cf0a4407382910b8e21121dfc4e30ffd0e967db803087070c0c04d838287433d4c0fc40219b8e00821cfc5690a190cae40384bd11ad0c7e1f383e505f20e720fcc2290abe08b2010c02109d20c7c32b8071883e353a010c0210aa601c2010cd4f083e0c7c01084e90cad00866a7841f09960c7c16f85530a76351c6c183bf0d0217e4010826d073e118c1d284ad1ca900862a783a103f20cac24e80210a510e866a7831f0a9e0e82256c46f04f9008605b8da90ad2141c058802089433a1c11a43f5893a0fd224cc57f1ce10e8625683a0863f154c6d484cb09ee152403884f909420c7c2ef8fbb093214dc1f3810f0b15177e25082ab0bbd128625081f88bbf3d8c14a40719b5201c42ef81cd09ad177e6d48f0308ca135a038c0711b520aac2ef81f9093a14dc7db85b68bbf12b455545498a9e0fc227bc55309ee268425e89ec89ef130425d83fd109d12a620083fd0f350e8620f8716873f231c25d88cc864b13dc19284a8851b270414988fc8517106c470423d833e30320e4c1870bc2257a0c5c41d0836267a0c3c5cb0316061c29f800f039208f413b85df0e5625fc4be841b080e0a2c3e284e309ce260c44683e707ca0be407f839d11a211a4274839e847b2524706841f051907266a385e50bba19fa007c57f001d061e2e5852b124e1bf448389150a7607244928fe1030e138c27382750f5624ac43d84e907ce1afc234839c83933cdc30b8bbd03ea388a0c5c5cb031608f42658b3106423b244d0812903910a2e2958243095e15244c042878afe17a20e4c2770a7e0b4c1db8c130392186425784bd0c160e8211ec287031507d620f8e268317172c2f1853f0bce1564340867f0c1618042f881291782179413b8c6d1f660a2c144818b047a17bc127853f0ab21a041728d3f1d3207d463d8cf08be3172c1638f468bcf179c2f145ef9c7625fa2f4c3cd0899179e6a386810c16179463681451eb9179671d89488bc7241c12789148bc324b42ef89848bbb0b0c5de8c63182e107c2ee8f9e8bbf38341ec841f0bbb051420945db9f323c0a2ecc1090dcd0a1e49b84271a4e0a1c17183ee8b27248c20087aa8a93150c32d85930c061a8c20f82890aea06f427485488b97328448a8ca1058625222e4c41b0389171e25b89b08b8b106c49245c381662f5a2b9cc6f11c9001600285728a8b00142a2406d800a01b22bcc0050af114e6002853889af001426b4255800a09521cec00507390b1600282c482a700140a942a1800a0a820f5c00503d5056e002815a824f00140934041800a01022ddc0050e9916e60028ce0814b00140524199800a06622dbc0051e2516b60028d448b5300143ef45a5800a3b8a2c8c0051e5d162e0028f4c8b0f0014792455d800a354227fc0051bb9124e0028cc0878f00146c44349800a2d52164c00519790a7e0028d36840f00145f041dd800a343a063c005018d00c60028030820b0424082879a832b040c69a418189ce138c44e40e7897a12bc42340bd840e2ffa032c52900c70014671406185f20f9202bc57f059100de0e68efa8043039c65d401782061b9a002c01709a6008403280611dfe0012010c01700420a7c02b8e3d0d8e1b8401b8057034e1d040cf819500c601841a484830236149c2918743053a12dc29e8eb0806f005c01086e1053e38f402b86c7006e1d0c22386810bf231cc386403780ae0194031854f1d8e382c23087410e8e12f47bf8e4c8043015c01b80211c2a1d22057c26f09fd00de00b806500c20a8c2ae836507a21bc2010c1dd002f00dc05780170042181c35b402180c200dc0a1806500c20fbc5868364802f018400b80ff02820f5c35740178cfa02bc1eb801703021af200bcd7d083e019407a83d7030201940318021002e04545918b1f0ca61aec249848f192902be03083c7017a02bc67a4037806e01947dd403780ae1bec0ca80610b0e1ad401b80ff1bda1b822c3c0570df601840a080ff0cfa38f429f819500c60184370826f0dce36dc7838f20832b0014393806107a20652259c5870966274c25f89b4896712e425989b28b0f212c43184b110c91606320827f0a32190a2b9c5371e2209522b8c45f031a120a2b0c04500f9126e3fd8870816f15a4282406d811e30fa011c11b0625004e0308047031a008c2b0807d002602b40598d9b093612742b982dd00da309405b449b80c2011c0c680230ac2004c03e80ad0166366c2b8849b036e15cc17d8f4c8ae3011c2b0807d0166366c0c68571002515862b0818d0b020d742c1c0f51f35) (ReplayFast.packedGroup 6 0xf9c17480ff019a372446b42a58a7e001400b82a50b52177c2ab86810bc2157427185130f41178629f85570d16187c340860b0bf23f5c0cf8f8300062edc3dc45df8a7e1e643e3826f0bb116a629f80050aae1a0432e85df07ca38fc2d445df8a7e00142eec26f092a1b9a152c553054a05f40028b50802f148c00285b91a86005a2e5c5570d16187c6ed4017880214fc00b88d28b73148c2048e3f0a7e00142ab86810bf219741f283e705d203fc0668dc90c0e238a00bc26f002d16ae3ce83f90f3d16a617484f9819a1e82256c6810bf212b2128c9c310a6069c733413382060a0c0f3813281e7156c341852b04a22e9c0ce80f309f22072079c45309c6069c079455d9f521e72294c6810cba3b8406645238aa60aa428dc005174114560f08b7c89f3106c5d344b38fee3fbc0d2886a84a3094445d44ad9b9608d21e7c459079d0fd629183f481cf039c259446588aa157201bc465006d11ee1e68388868f03941a3445588ba1782109c531042510b6296858884af092c12b43d59b5216a21e2c3c511550bae175845508e90f167938515080622821d6c5ab09ce10a2192cda90b710c1620d89bc859b24c420c8938852308fc76c8eda851b20341fc880a826f04dc1fc84070f5909a645d83f91171074620e8e80833b106c49c40db927224c472b88bc816f270c14989cc800b13e40024097860a121a002c0db000a025c1ea82691a06142404c8231045a063c2e0409780420a34062809701b6030c16680b70a26099421640b7851a030c06d8005078a025c05b853b0522067402b83ad0bcd025e010828d018a001419281d108ca025a216c55300420a8c2164291878a14241d68d2a851b00141488df7051a008400282911bee154c15182c708f605fc216cb49004210b425b8b6088f700141488df7018213ec1e580fb060214246448388852300146e3853b033a0a361e8857f193d067625680210656156433f8bbd0c02067425b84af08f6207a0cec29106560a3425e88111f26214209bc7af080224ba06dc13701b6067427cc607000912b627c84ab895e12f441e447b857e38bc275848d1d9a08d21b0ce8511dd07de49d83f91265067609b8005033a07dc195419d826e00140ce81f788f617c41b080fa833b008429d847b033a07da23dc3cb00090d860268360865714a42a984ad0523216414841f79a7e0cac0fb43bf883a106c497419d85ca0ee420e819c86570ee41958ba887732ee4345861f0a3639bc77c432b865621f4271887e86571394273894283ef07dc748899685bf229445184e5138504de00284ab026d08fe2a68dd6826f04dc002823f097a181c265827f883610744dc423f800a132c303818b883a106c4264137826e12840c5823f097a001426586071152395c451423f877e1ff20c5c00509ca139c2658607139a395c4e14137831608fc29f80050aa614ac69f84cb0c0e398409b423f804221f425e87f283170014295865b0b1218646018ba90c0e062c11f84bd1d76323c46b423f847e1b441378be90212213a11fc52b1cc20caa0c5c18b033a008411f84bd10ce39dc45e423f900611ec40f419d80423bac498418b8042250c25e8822800b062c0028e3f01cd062e265819d000a062a0cec005077200144d780050042130425a83fd0dc620820c5c3b9135e062c72b8f410bc900160ce822b004200140c3c553030d00160ce827f000a000c11f400585be154c01082a3033a13041638f67023611646d4854d000a177c0be8b61169113de5698ad506862e3a1b3c39d07cd0b7e25d84c10c260b7c1b3885684ff09fc115819c84ff132c13f4367857e100c677427f833a008425d836709ee100c47a83e704de03fc13f85f70bba25aa27bc02109760d9c0ce84f71c76235a27bc53f092a3aa21b3c87d128639fc49c419d89ee008408d819f033a0d9c2e5862d12f6248c46f88410c2e09bc30a8e9a8c5b130420185131099172e01085cb1a8e130434085f90c2d0d9e27b819d0236067c1b383fd07f2144c0108553126e3b245cd884304de3a6c733861583c615262fb860117f50d9e27b819d0236067c6ef82e90a2600842a484c1031614ec6a383670d0214642fc827d11a238ec45b45498042107429d8d4706ce1a0428c85f904fa201c71d8802833b067427b811b033e00842a6861512f6248c46f85491dd1185630a819d0982100c265884c8c2b13dc08d819d1bbe015422c819f004206cc0c68f0309d2172c260897b0a36248a2e5c80b1c3a206a0cec62d0afe008427b82c70236067c2a982a3033a172c30a8b86833b008426083fd033a208c40b87f3102a3c8c401462d89ee0adc71846179246399c46f46158aa62e6c28a8b2503162cc42728dc2833b387411a87f1100a067440646118afe32e227bc4f70c220b7c71d86138042207c26089268c23008425d84bd10122064420884904de138c7df44f7899613da304c5bb094d17a66d185e88c0702641c245fd883a106c47545f38b5a37aa2f8c301071117be23f8dea8bd3074c125822883e306bc2438abd03e1144e2bf8535093232e41e685130bce0eb464f8abd044202fa2f3c3cd070a089405f4513879a14d428980be8b8f14d422d8f1a804f368c013422389fe16b424040218042088c2e343679a9a0f721b0c09d18763c7a111c6eb0a460c0468b83cb01f637dc6d481270a6a))) (q (ReplayFast.packedGroup 6 0x16c7784099800602641ff42d188ce0b421bac1a91dc9050e23684b2827f050c2b0813e81c303841c443618aba0502061c0c1018613ea193c2fd01cd02f61bb80bc85eb0dd401842e786ea0bd423382e6803f007c12a402f8b56100420388ea803f00bc00f41879e02221a08fc3770895029605284bb08da061c00584ad014a12ec23681870016047c19384ab095e14b41bb865f1ab207441b0848f0c1a183c601856708de31ca1b0c965052625b2193c327014907d624781f51c550c9e0058377097a12bc0058fad1041047e05284bb095e113c00584bb08da061c257811e83eb183c2748584823f0ddc1e58fad0cbe23641dc84cb06c102960fa800b023e0eb404cc3771b520dc420b8d5302e20f0c1c2809907a6029419343c389fa0c9c1e143ad8016047c6d4800307fd087e001852484330f342bf84f11eb2142c00c8219017d056e00180bf003218420a4cdbf079a15fc1bb83ff17fe0e140278099044a087c2858e5d02b60524052411f875a14ec2ab86810016047c0058d53083e10a43ab411f8cba139c08f43ad83ea11d4121846d00160eb43ab851f883e354a23ac5650b4507d624c84e903ea32521ffc3770ade147c20884171c5605c427a80a50786180a08fc377023e2e44174802b07fe11d22d1cc7d0d0214b47d4865b08363f3c2fe45939c56354c2748ece8b0b1aa47174575804210ea288c003056d09061b4824088e7125460f43e182120a0c23983e089e711842db44a98042090a227c00b116e12b445f42498a5609242888db284a70304129844e889312a47824427821213ca188c02d089108462b28210860b069c7eb41c5884e071217ec461060907de18882fd03ed15c66a78fbb1e760f3c17e84848aab0f9c02d844887bf2104149884282ef04246dd83df0aa9053e2d1814e82eb05d40bb80a48abb3fb406e813e8a973f6441c4523957a0012147c165051d0d96350836489f33394572822c89ef15c40ea44e1961a07aa26ccd170009133e20d89d0899b097c72c444f814a136a0b7c16f1ec6104a213c511084d0ffe22783fe891f123c27044c985d2047a256c4f108c23b4a247c1451cb9122e3b18cf909b110b6017842c80f7012403d433795760cdc5a5442d88ce0ffa215cf15057a0afc4844337866e2d32213c52d1c950ffe79484d8867b152c59a43198ec637f46aa410b81da042c54e4313805a0c4a182c4f10bb63d62097cb73025e2cca166c2cd091a123c5cb42cd96da122c5bc42bb80a60c4a152c4f715b22e7419e8b9485033cfc14c42698aa23a8a0fbc5ad0bc5071e332855682cf0dcc2c340db9ac216ec2db400b8016036c0b3891f000a31f4345861f0afe0f34713841f05aa3a7464a41678016036c49e891f046a0a4c49a81670806181c4954167852624d420d87010e0600142ad8df10d121a2c32c861f087e308c16a839101aa059c11c85a70b42125415241bb8836090a079c3fd1f25036e26580f301b6002c71f83be833b0e1c6af8d5b021a043c2d640f381b6159400580050aa603cc0ce82cd04d23bdc1c0419d883606740e388ba81e7159407940db81b60aec00581bb117624bc2a98f93126e37dc0fb8381088e1a042fc80fb033e2f0a0ddc2bb01b6002c0028553095a24dc13483f91bee0ffc2ab86810bf203ec0cf8c731211036e15d800b000a154c06d828104d2138c0dd838081b70aec00580050a56156c340865b09c6036a15dce3f0016001415d830512723b8428043058806090c2718607124d0aee00580050ab61a042fc8ba709c622f41f380ff1c890a962ad86810b9e3acc01e815885033a4c4984259800a090a128c41d060909262ab86830859002e29f800b000a09242ab868b0c3e08d413786e704a238fc08482d30576259a124c00b046a094471f826f0a7e00141244251801608d4137853f000a155c37386810bf20964084825084b314fc00285dd046909262ec898c845f2ba4118401781220234117400b854a001400580171c7e117c26585531d920b9429f85550d0217e421384e5174d005e00284cb0aba0c62005c4cb002e001429f8e3f05ca155c0e286810cfe17e43058bbd001615d46e282811e29002e264800b1f660962005c8d30016130a00bc003002e00146e684cd050e15fc1e68e2702ea107c21582c90492142a266c5a9000a0c66172853f0aae071434084e30bf20c62256c5530546146a120c745099a133c120858488bf1bac1e580fb08be31542f8442790d63e0c447431991ae3e0c4c441378a56393a00bc523002e04dc3d98409080224ac3038934826f005c09b87cd054b14fc00285ca826f005c29f8005095a155a00bc523002e0a9421383190f621eb41fe87ab1aba04da18cc2a5002e148c21387ad000a0c62213ce3f002e0a9400287b10a763b846c042a5802e148c0028409080213e409b8593054a138c6ae8930854b109c73a82a5126513e671f85230812005c00283e505d2181c7dc8926854b31f4340866d1cca0da469341c787ce0f9407f82e90cc5005e002852b0a7e0a9427c8017038e155c340867f177a16e427281c5083a139479c87dd03ea2caa2dcc53f000a155c34085f90f1e3e0c3c541c7802e13e43e3841d054a1e342728005038d13e671f85b90a7e00142ab86810cba17e41f383e501fe0ba46e484f88b5300142aec53f0aae1a042fc865d07ca) (q (ReplayFast.packedGroup 6 0x39403a8ac48147082434d407581a60eea034cb7306723f7201ec03d01462b1201ec007007a0f345b8403d80d22c3c0648b7306a60cc42cf863d0b2e1684065800708660eec1c9838d16f22dbc049803d16ce02d45a3406996e603241bf8b7101462b14069835300d218ec2cc81ff00ea2d7c61d87a88147014c019835b00f901a61bf8b7116e6001c21980d306a60df412883ba800f01a41e5800680e72b1406480730662038a034cda9166601a40038365168d01a60038b7100d22dac5a380ad065e032405480a307260e3c1c680b516f22db45b78b6706b62ddc3d48ac501a2165c2ce85a10bea00f41318c2d161d02b60568b7502da01a45b58b71000e0324019835b075e2b146d480d3018e08cc09740ad96e20e445b98435083e01a45b58007166604d4056855d158902b619780ac826b05943268424815b034c1c884350c7101a65a38b71015a2dd41c88b73086a03240198b3300d2059459f816902f6109409a864f158a16647e14069815a2dd45b98b7116660e4421a80c902c201a467840ad968e1a845998b7101922b147e185950b661884056812c81c72c3c3d48c3b1585001e0718b730cfa001c5b58247158a0d3409f873d0e960fe439f413f96e6038c33e80ff1d9204fc49b8b9b04de15246e4413f81c619f45b98ec9048e06e419080ff006629ac09f83c30aa20a540b586cd188a2e6c1658e25003e05445668253077906e6071867d16e62e6c0038b7301c619f476481b9079e12120dccb7301c619f407f819f050617dc3008ab5078639b449b415180122fa476b826d155624da08cc5611589001e00380e31441031619889e9161d001e0628b6d019203dc5998b3f19e22fbc5b9827f0b3603241a0800706622dc41bf8b0e818b014c0718a6b199e046459f8a21005603e45998e4905ba03243b1832d19f20c645b780c5071633c42da863706de080c6ec411981c6014c5d640e381fe03241eb80e316e22dcc3038b3305ca0bfc56280d30232238420586470c9216cc2cd8cf1066207fc5dd8150823306e45b683e505ba038c5b882ff158a034c5b9860716660b94064803314d610d45a38b7502da046459f8cf117de166c19881ff161e2d7c046836306ce05ea17fc607048d0b96019834506a62dac562805300f909fe562824797e62d1a0dcc0e316e20e3c18a8607019200cc6d48b3307de10c421780c704662d1c5f98ac501a604be70f810f974a2cfa072c6a1168d038e0198a6b01c62dcc030810f16da0e8c1f282ff00a60de41858bd117ea14947d68547000606e403e8ac516ee2b0c072410f821e2d1a096ccf1167d043e5b980c907ca0dfc17f8379161e2dbc5f9812f1589038e1f2806116e6038c086810f06fe0bfc1bc8b6f025a082609a8b4684030cfc5bb412d961e0324562812d16da04be1a082db072a3864198412d87462f445fa84fd1b521822071c0e3168d03961ab80051095038e30380e306f20d1c20840e39ef22b142b580c914d62dac6898b770f520d3c3be40c981922d1c07186a1163d038e5b9812d1665007e6d6801e816b0e4c1c88b790b4a2dd2059c14d167d02b620786cb16dd00ce17280ad016a038c0598b47078e2d9c19a8ac516e6091c0728b71025e0cc44fa859f040a0834104863d16be2d945fb820116f213540198251871a2dba097c335019304bc5624033848e03945b880c9194a00ca071c0e301ca2dc45ba843516e5038e5ba80e516e20e44128863b0b3209fc5b380e3168d09fe123827f161e00cc562833581ba2d1a019c33500650b96587827f81b22d1a128c24701ca2dc406483c0848f03945b88b7306a22dda11ec34f16ed00f64fa803d040a08245af824716c903960728b4683eb28d42b741f183463cd20c5c5bb0d15053e0108756801309440c5827f014a00240a7875a83a3067c291418b84a20efc172818b0012002c22d81f51f95062e12883bf05ca0afc2fe826f0eb6062c35583ff1f96074412f8d031ea613a411e81f083a309441df8d050a1e067c08d81d084a3094413f814f0eb600242e585fc84a3053c3ad800900421d3c29a8c7d0cfe2ef43a8825108c607446ef845908aa0c3c2db4463829e1d6c00484eb08c60c222e5cf7f031516ee30f8c8e829f053c00183fe829f081415b4105820a1f4408188de825704ac0a744cd8c3e175416a84cd02b1113e2278976884310842f5444f9336240471280ff07ce113a2c0c019073d14be29785808b7300840524417882e21d22d5cfa70b563e9475588748b57218c7d288ae8a8714d42f942898a860a243028c168b5318fc2fc8fa907c310741f045a7895e10ea2d1c0211e0116160028be68387070c440455d86b60fba285c83f057a20d2259c9b509d626da0a1c1431fde235c0d18892809f01540278f5e87d714c455343ab8006344c118439b8736101c200884c87371dfc1fc878086c70fac0c943178b6618a41cd83170b5d0a6e58d836307560a6c557431380360c4a255c41d0efd123e6d282828613008459d422d98a2310c116415386120bdc0a984fe88eb0a7c1184465835e00c40d88464839715442c381ca82a70f0c0a981d2878715441e1446f86ee3cca233c37717210bee17d830f0b0d113e08489c68897106c42e44298212215220bc109114d0ffe20d841d11410a5e14b84d686eb0dd43ba81a70f150f0e13d8298875b) (ReplayFast.packedGroup 6 0x37e0c2856681a71f440bb879a81a33d1424140cf89d608d205cc287017214d42bf8e27088207ac28685050262088413540bb896626147fa895e8173389c1e6811b019e15fc24c81eb017202ec27d40cf8c22144c143845b0afe0f347a58c068197145456840c98a6a3922063c86710061fcc0d4881e80b30dd402c406180c20e92062c41d02ed02d60bc8a62815b10c416440a98a6e0f947db860705f213cc26e40a79c2a1e92047c1bf000d00f615e8796806f01e400580050aa61e64155803d02362d8c3d0837518fa1a2c30f805509d200dc3cb82bd191a2e2412f8f31074100f603c8235033e00f43d084e308a6161201ec55300f200141558a8300161e64358803d09d201560368796807b377c02a8459039e153c25284a705ba00f203cc4f11f5a3d6403c818f011e377c02a81b30147085c04ec3790a11023e3bb87990f4212f421d879680f31ddc29d879902361e8425e85570d16187c03bcf370f2d01d641f8275106901ce29e81c7092d01be037857b0ce601be039806f137101ce4df8069125e14fc03985570cfe2ef43a889bf00d2002a039c0051a2e0c04741406f937e01a4052406d857a0c22034c9bf130e008421d896080b31e443d081a30f05010e7f0885c808301046d48551024e0a62020cda90a6a010422c80fb031a0a4478d84ff1bbd010607d8ac71b3602e40c68153090203ec5638c271ec900fe084852e807b16dc6fd403b81f6004c11f803b007a02e405d8d0b09f500f600a80470b5a1baa01dc015002608fc0238e151fce16b41508223090206440c7835f06b6136c28480df1a421a5400582a3006b113c1fd8032802b0c0400a403392a22e2200ac013047e385468b8015078600cc03b800b089e120429380f517be00d400983c300762d442468b53165200e61fd8b48806b0d7401286a103d603f42218ba48067011c67280e100f1005668b802d004a004c11f80471c2a0054191835d006615442c38d4f053a05cc02682ab00ee031c12685088067334470a82a91e9e0f8a00ac02b0b0500360068282800f032401d8ac500660cbc0038b1f006a010c01c8b6b06b22dc4069806f0b3e18f400a8c6916dd00e6019832f000e2c7c01d8ac5006a00e42cb80728073001c58f8b7307b600ec562801516de0b640198035065e0312019c03b158a00cc5b5823d0192001c01983e9163e2dac5b983db0fa200ec0a0403380762b140218b7700722dc45e88b3306fe2c3c01e8007163e03b46d4803b158a00540648033066216542d98121024633c47e38165050a2cfc5b48b75040e077402087a91a5e212201ccb33019200ec5628b7706aa001c58f803501a601bc2ca85b30b320ed46d4804305ba2d1c0198a9d19e2059459f8b75075e3cec01c806c8077010c01d8b7300b22dc400a8b6f000e2c7c0648b6b007e0b641a283db05de188c31386210c92077c2638b77000a103202ccbcf1666001c58f8b7316d60f6c00a8b6f05b200fc5a38b7706960bbc31185b3063a2c345ba4043966600545b78b6d00863b041008b72809b0ecc79e40418066023c10380150081010e0038b1f01da00545b782db072a0324019862b0c5e18dc5f7836d1b1616bc6788fc7050a2dd459f8b69011e081c020cc711bb100f61ab8b72807303045b88ac501a60164019803916d2058c7b680b5092606b45b2403984b60d242844015802a2c3c01c8b7516e6001c58f80c906f60df45b88b6b068a10d41ed840b000e2c7c32385b3007900e600a8b0f06fa0dec01c8b4702da001c58f8b4716be2dcc5b583db07d200cc5bb84870ac611c44e28bff000900e600a8b0f007200cc5358227168e010422185c28073001c58f8015161e0df45b5837b16e20fa401c8b3f01de00cc04e8007163e2dcc1ed803f068a0324021804d158a2d7c7e185970c4a16c41798e7d159d00e601c80ac807b0c745994039807a2dc45b98007163e10d41c880c9051e2cca00acb4706d20054034807516e9005600a803906ba028a01cc0150752001c58f8b71029a2cfc59980ad019e0e4401c405f85c60ea45fa840f07e100ee01989e2802b2dcc5b6801516d60de45b88339015100565b68b7316660ccc5bb8b6d05ae001c58f83db00be00ec04280c9006603b40598b7502da032c701831b014e0b3454e810b002a15142da85bd04e62d94312864b03120bc4078840c81970f6c01d862b018b189417740b3863a2fc47c240a996da2dcc0038b1f01922dc4067814d167e2ccc2078b75086a02a2056c40f16e902a61c783170c71028e17183a917ea0fc403ac007163e103c059406996e62dbc0038b1f158a00d4064803d04ce2dc201ec3cd000e2c7c019837b161e05340878b46807302140038b1f019200cc0768165187a08cc0368b46800f2ccc01e8b6b0192001c07b8b3f00d2039456280391a0e01ca034c03d16d62dcc1a58b76800f00f45b58b730066001c197834d0231001e5a38069167e2dcc0038433019200cc67885bd17de192c2cd840b07ae01d434e8ac480eb032406240699a4a2d1a01ec06916e200f45b68b73179e2b141a0806916e22f3c562837f161e014c06483310b2a166c2d9864900ea0f5c08b80f7025a2cca03acb73000e10cc064840a80d300f45b68b73019200cc19c80750c7616640348b6f06fa2c3c19880a3158901d601e8b6d16e60ce41c780070866)))) (q (q (ReplayFast.packedGroup 6 0x6c1838dcd00c9007e2a88b59005a116c0018537003e005c7da8064805b0f9401183e6803715447e683f10046057c00d83f31b8e0d640168533081e0e142c08df9027a00da016c0230aa20fcc1ac8fcd07e2057c012802d027a05c4270857f02fe103c06c8384805b009400d802d1b8e134c0e5403784f600ac2a8803713d5008e07b80228087010c41f4023804600b40a782bb0aa214dc1f9855502a6151c155415384f60b3c1e1414f80460c2c0894023805a0094015839d01ee0c4c0a8802281ef03dc0a781518a6a11fc78d414f8056006c0db80f78aa20fcc1ac83f10056371c07b814f01f609ec34a81731cba310c1cf83a6829f074c6f2824b0a11008e016801b00460c4209fc53505f617ba096c12d00ed04d60be805d163104ce7cc8adb045104c61f28008817702ec227412f98ea0042096cc730021049e11a8005092102a61858d170015003605487bd0f86049c3e0800d01720042093c0a90f7a1f0c22d81270dd6034c2608120824f02a43de845b0b261f0a054c7c3024e31f434086b3005e02942d487b9025a138c05487c0825b1f0c29d85c904d20042093c005095e12ec3df84ad01a501ce29f8c030d06399c0e88556801b04bc27184c7000a31f4345861f001a1ef479b87ca801b131c00281270bf200bc29d8121001a04b46af822b0f6a1efc07f8d9308ae13ac03981db050500362638005024e17e42a98433055600340cf80fb06422e82006c02f1b820032097c4c7000a06ea096c02f000a3ad46af41278a76131c0028de681a7049c3ec81310fb61f1409080d30f560afc66a84b705fa1f5a069c02f02621f6c01081270fb204b404f845b017204bc6ad80090642034a097c1310fb600840cf812e82631f1409387d9025a027c55e819f026504b63e2812d02621f6c099c57b0f6e00bc09387d9057a32146398c0b04be17dc0f78bbd1eb21f5c60a8d8c826304cc098812d825a00ba099c4bd024104c6017812f9b821eda055c5310156370c2b3825f033e183c6848228824f3854093412d834e0482093c7db0f8a131c0028c7d04761eda090ce150f12049c2b281210f0604b43c2843d05d20f942558126825b1e2409381210f0604b43c380050a76360417483e5095504b63c481210f0616e43c484610b25049e70a878902421e0c0528021005e049c2398778824f049c2b585691c2a1e240908783014a0084017877f018a02fc1cd41278ef238543c481210f060294010802f04e2049c1248be905d203fc1f487e0824f1dec0908783005e02940108f010eea049c3c08293043e1dfa093c1210f06138c3c3802f014a008478087750432169c3c241218172385471f8120824703fc6af41218f121dfc3c08293005d046623082d0822f1334322410f883608341078e8881fb385407ac0f51086212c07e8021014a042e05c809e81fb212c63e8837047620a2076c53f1d360afc0cf80ec81eb10cc404884b01fa38fc42186c9013e029407a84070efa15446a784a309ae107c13c81cd053a0ae40a740f581ea31f43448659013e0294262884281fb0f7c42540f58042001440c80a505fa027c26c85230616067c7a18e1c81e3067c26640ef847625ea076c5230b190396149895681c3027c70a8915103224b4151853b00162af417e8929158e12dc0038d9316a2078423e8ad8813f256c47180e112fe0af40ca87d503b2249c4bf809f1bd903864d981c90042307c04fc0ff07ce2ab2040c4eb1c1101de03b88f70102151c47d8021013d020603b88f705fa038447d800501022352070ce7900ef027c03b84b71019027e46a8e1511f6020663e868b0c3e3cdc00840779c2a23ea02ac45508c900f66ff80811ee20382008c03d105a38544b78011013e25aa008c0111216232c25e8304807b20b400888cb12da385403b401180aa004403788cb007a25ac068c0a70b521a0201ec03d013f37dc03c403d92da14f44658079013e067c07d803d12d5027e01085570d0217e4008806f1786232a008c8cb183625bc008809f12d60344053c02118f9027e03c8c1b12de00844658f7b012e25b40cf853d091d004607f801100f338544b7809f1662256403c896d096a0024053806e80f3027c70a896f1662039403780791bbe0ba407588ca81cb067c02a809f001201bc03c8b310a46029e0bb88ca813f38fc03cc71912d601e44b780a5013e1eec0538b3101c70c7c29b801d005609e419284dc814f25ac03c896f12b212ec2ad868101c625ac05388ca81c7232c07f810907ce01ba068c681014f00f4661409f92b225ac465807912de102425d894d0ab61a04345861f0d12163c2fc82d5026620b203cc54712b225ac465882d12da01e477084b108a2125404f40798962114403782ed0212027a03bc96f096e242c0df848905463f5c00381a709ee25aa02ace1512dd00f60d3882c806f0aac140402f9c2a00bc3d2853b00ee1562017c02f0f36029c01b84030f4202e43cf402f9c2a1e9401b87a1017200f471f802e807b00f4303879c807b38543d280370f4202e43cf84190a6a1ac46a386810cfe18fc3008799007a01e422d8d170f46034417482f707ba162c28c87951e121dda01ec7a5006e1e8400582ab008100de2a980370f3200f407183b6806f1e9402a80370f45015611a87a5014a1e64275805481c712bc03c87a280ef1a2c30f80770f31) (q (ReplayFast.packedGroup 6 0x984642895e80eb02040e488e900ea26dc04f84e30046269c4af82711f7d02063a5807500aa02ec064827b000d01d63a5806f9ab20262026c0b7046901060378f77002100ee0cf812c80730ff4049403787fa031201ac49b025900a62fc8f76804b0af400180aa800f06bc01482c705460754003800b089e00dc00183fb006a2e24012848d171617041d882c904522df40cf81e3019d00a600a854d07e100562188014804b030c227848d1715005601c80c91c2a0054241845d000606bc012800b058e03ec2f482a31e7600d2012c003035e00542438f5f007217a434a837f188601342844015800600e40d7819f0362385400a8025005202340408087045a1a5400540159c2a06c401c81af002a00ec12b8ec50a12150c1e583108077005401c86951886013428484550796348c7dd4015835e002c16381d505460fec2278007006a115402a8b890a820ebc1968015091a01d416480ca807336a429384811c2a00e417d82a2807300e429384810076015407c836080770b1401d80f9028100e670a82ab00720b14020803b01f2002c16383fb067a00ba01cc2ab017205f4041800b0071020e155802301060c8428d40cf904a204c606883e8103113c39287730dea020439d409d8a82237446780cf04e902062a0808080cf38544c78067111e02744c5894b1072111c34085f91e5a234a033ce15131e02744c58067033e234c41c84b71b82252a033c0d900ce107c70a898f013a1cbc04c80db001626242a880fb1bc5036e04e898d1c2a263c29580d90012262c5d58e4f0d01019e70a898f013a262c41c84b7088e32543ab868109d2130c2fc8469129610ac06e819f00ce036c4c4406780ce35542e3830f0b21037663988d281b3036441c40db834e234a06cc57d131e02e44c480d911a502762a388d3131e027405c8989107203661cc894a813b151c4a580d9131a3eb427888d3131e11dc4c48ddf1e92027206cc8d30012131c4a580db131e001412c8dc109c6067c06c40db91a600245ee857b0e5e252c06d888f01ba370c271898900aa377c08d8151028d0376469819f0236127a06dc4e51b86067c0d480d982362622050c52b0b11024e201806e811f023c4424091830e2322047c95f013e168c463406580ca315a045c08b014e1a2c30f861104be0b54468408b8116069c07e408b8042024c0508021014e1a040458091011e02f61bb8fac814304a423680210142112429d8bc7046a02ce1e6814906ee10b405e40a18252029c34081051985024e7458c7c8123008c436408f9e02139c2b9408b8cba17e4093849118e62572044c88d1e6e2212043cd7503a501f65638132808b011402fc0dd16a1011603e8fed008a2e3459380871746017c5ca8ba101662ce202fc087174601f40228fed15d22e345938ba116262ce418e85b50c6e05345a0805f17320b641cb836a810f01f40228ae9164e2c4c5a8814d1682103c69382ae810b10a4409402f805e1f3a041c2ab010900be0068789005e0af413886ab0f260aac041802f0fc602147df814901721fbc27187ec810b044c09a40838046003c16382a902fa2d22032c06501061a0405380850d82023c15f80831aca023a042c0830d02036a041c087010a182c041808b033e0224050830b00cd0226042808b0c162b8c044408b8c162b8c03283d70bf21974041828304fa399c07f85170dee024c01080a1099211e2044c1a70d850216305808501b21c4a043c60b011e021c044808a810b021c305808f01120acc04286da81170acc36d408381060194005809101161d12048c065001604643058090810701940058083014e1a042e78767017234f43ae408380ca002c041808b8cde1a0c053408380ca002c04581550106044408cc681014d044604780870112182c159871a8107019400580830abd022e045808909a1036e032853b014e036a07bc19f0339036e0328557088e001417e815481b32b8c37240858b9e021c04240a18dd22b8c38d4097833e2af2049cd5f0e25024611a8ae30e3d023e04380890dbe023c15a870a811f1b7c047873301720242047c19f0dbe023c048c735034e1b12047c6df00ca0a4c39684330aa6067412280970616357c0be83ad0e523dbc6f482ab066d0196032857b0ce6019603287611a7a1734631808e80cb02e43b480650ee21d14338860f011d019603287550a6e02fc0a482b680cb01943794085810a0cea047c72315c61bca032c087010a0cec2e68c6315c61c8a030c0a50042139c7808065034a018412482e9004201841f2828d174d019605280211e02139c0e28061883601da02dc12f00ed0146154817d16a1012e64e823080730b1c01c40378da6023c38340238a6e15440118193006e3a7c0db401f804600dc00f860709ba3eec19485510a6e064c6d68acb033215e2011c60707ca0f9c1868003002e007c2a883f31a9e0b7479d85370046036a01bc01f16b23fa41e7402d87ce3edc1f280230221007e1f2802d04f209ec00f808d05f200c200fc01f04f209ec0018061070e36b47af402d84f2007c001804e803f007c293803704f209ec016804b09be0244018831f00b5012e04982f4806f00b429b805300a2012c1d58388805b028400f827904f6000c01680171de200c2016c01f0a4e3f4c00f827904f60fa40fb81b6803f007c1f48b5908b6154400185370232) (ReplayFast.packedGroup 6 0x154c24e80970122213c6478066812f01dc034809389362f0a048c3f9087100060478da90002128a047c0a5003a246c0058053103e023c2568940811f111c11d890c80db019c010886f00da024201cc0391b8e01d2046c08d133100c61c180308117022c1098e88811b25d447f8e25021212544e2408b8aca08440ac85d10ba6300c30e8283021e0b52044c19f022d00060008296810f000412a408380023ae2040c001017d01fe00081d680f300040cd406b80023c6a02ec0011bd50166000819680af00042b7404b8d0217e401a404980ce3cdc4644045801601d402980b900ae00e42a982fd0546012c022804880af02a4029c0a500a6007448d405380a601d400e890d04760574007893880a701d400e88bd01e624c2025cabd033e01d402584b50972204c41f85fb1069012e55e819f00ea113c01084c110423874408404988b61bac03a8d17157a122c15283791aaa087427e8e30808f0bb403a403d8206069c2df806a8057067c07d401d8002006414280a511ae09bc005853f0a2202fc4c8801d0056119a00ec73705263dcc033831f0f950066142800b003a350c14280a50aa600f400c80e6807b0a1417e401d857e0074023825f0afe00f460a8b3a808f007415f853f0b1a00f6244855301ce015c27484b500ea0afc29f824f1c1d00762448d43096a01d400e83cb07710076303832a80330afc2a984cb19de181c7ca401381aa10fa000c0530a3a0fc400e80590ada000429a81b5008e34cc0c784f90272006402580d71b5a3344009851d0a42081c14e8082800300040bc8a99000200f402c801d003214cc29b804914ea298c0f488551026041c017813b14a501260bc80018a6e000408980190ada0124118803d0a6a14cc03c40498002339400e4001800200f402c801d003214d428e856d0ad214cc09c8a1f144a07d40f4886308e23f345154001803a00642b68049045e0002024cbd50039000600e8ae9003a016402e8139007a012400080b5007a14d429985aa8003006450f8a25041a0002024c075003a14d428e85330a6e22bc453841705da28ac0248ccf07e5017601e8059003a006429a856d0a6614dc03f8dff046201740408078807b016400e803d027614cc155403d830600f2041c53307c500f602c801d0ada15a40418075007a04e451883fd03ea14d429b8005097612d427889c0807b00f400e4083810e01640408a310106371c1ea408780b20204299808300420f8a041c059010215b42b481f48103007429b8139022501660438a8300ea016453e833f1501016603a805914f60d2c5404059803a14d429b87e4803b02041e5801c80a700642b48506803b00641cf851d010601d402983f306ae0072029c07500b2279c02989f280b3020c29a851d0a6e05e41f9805913b1020e4f780190a6a14dc045808d14ea2a2453b82dd14220aec74b8a3f146202240418a62811b218403a408b951e01d41a18a98811307b40f38a66810f0f2c0404083841a04aa040c019073d014e1a5834f13dd00762b6856900ea0074040805302f207d2040c5350a6e0d64667401d86ae0d345454019803a00640588533054614d40da8a590286031c77e82bf14f100760588521003a09341258694803b006465b8c0704d6175c4ee80191cc6301c00e8dc700ea14d40da825f0a66292c52885ab02860d4c64c40798b56287a00ec0790796007429a853301ce275a03cc01d003215a464d85350a6614dc0da89d70546301c52c8e8d0b560cac4ed405980a6333a00ec521003a1a54126816e803b00647348d9f0496006429a853703a600740158c0700f2045414d8059149501e629b824b180e1cc203ace1500ea020c03c8081021614ac05280a70d021a2c32d84e3130606144ae408180ea020c00285650102027c05280a70d02021c11a80891f52237a044c529014d021e03a80810156027a040c0b900f301e4145807501060014043809f00f20024045808100461712040c087013e01e400480750112029c34085f9011a02646af80ff01020a0a046c28b00f1022e09180ae80f301d40418079010e027c2958089014e1a042fc865b0116139444d886d052638fc44c408b813e26b411a889d052603f44d281a315be357a044c0750106002a03cc087013e020c0038e3f00ea029c345861f011a01d405386810bf201e47bb80ee810f020c03a852b014a029c3408683010e16240c084e3046a16a401189a4810f02dc03a40838106027c03a80a5010601d404380a701121a2c1e6808b111a0614047408b80ea027c04580d3012608642bf850500ea029c33f8bbd004213a41708b3b083e1c3c0ba8236812715fc39580970931022604f8075014e1a2c30f808900ea029c345861f01263cdc463802300f1024e03a88d101262522036c0a70cfe2ef434085f9004231cc7118c0900da169c0d08420816f0a2c055cf7f01e9026620d889a812f05d42264093873203d2043c0a70d02008404f84e703823ea408f88de80f3039403c408380ea020c053868b0c3e021c046c8d11e6e231a043c0750106029c34085f908b614d4241819f04fa09b46f5408388b63da423680e10106025c05c807511a23b2470e408388da038403a80b908b6020c03986a501da38bc12f84e90a1235541bc8480810701d45cd8e3a8103068c07a403f883a00fa03ac8e9130a01d444f80fd0346))) (q (q (ReplayFast.packedGroup 6 0x232000c00117f10236000808c8127000404e408580020212017c001005d010e00080428123000420b408f8002070a041c001089d01fe00085aa80f3000428540738002112a038c0011d4101be00084ce80db0004277406980020fea032c001043501860008f2a80bb000437a405b8002255202cc00111b9015e00088ce80a70004479404f80022672026c0011391012e0008946809300044e840458002229a020c001112d00e600088b0806f00044bc40358002222a015c00112d100860008880803f000443a401d8002200200cc0011025004e000883e801b0004412400590aa0006002800109da00140008d17157a342c09f80448003001400080031b9a01ba000c00d0002007c009801d1179004e00f8001001a21cc00c80a70d021a2c2fc861f119a3d54015400180260064006801f036a00d401b81a30072000401084b7003a250201cc00d0aa6044c4768283163a17fc153868b014d000600c80370346007c0da8001168900de01a801f0026006400688ad1146127425b80c5006e10042bf80750f22000463b4035803e004c30384a300a5007e2378004802702f4002400b9bbe3eb408d8f5909e2028a002c01f001600e4053868b0c3e001400980151a9d004e11a84e500d221a2002c01f1c7e012401a8011003e00e4020800b014e1a2c30f86870cce001414980670e2a0b4c02a82b904f61a546d880128093002c02580a68083002c053845f00ea0104024804b8d0217e47bb80648093001401b888709ca259a020c00b014e1a042fc8d5f045603fc141819f0ae100e600584a9003e00d400580a70d0217e40048d5f01fe106c02d40358172007e01c8005006a090c02084a1001a11cc00f40358836001463e86810bf2010401c800f006901060028049003200e4020841d04850106002804118f9012601c84cb001a1274272804c80830034451818b00cd00ee7bb82348073000c040800d0072001463e868b0c3e004479b89908073002c0028c7d0cfe2ef401c82b900e2308201cc0050836008c63e803b06e20dcc01c805d000637342a88695175e016423581f9015a0fd201cc00300ae37342a8827904f600e40b3814b009e026c06083890106140c0fc403b801a0fe433a823b12c500e6002800318fa1a2432c841302ce107c027809b086e0ed41c4402b801a224c79688d6803f25cc27288888033006400680390056108c00c802b001a106c01c882f0a5620ec00e881f014e1a0434585f90cb6187c6398c7505aa040c1078783003e1ff2015ce3f005600e401d80191a8e1a2c1498048807700e400c8293105500ae00c840300ea181c00c83f9007210cc2a9882b005600841c080730586186c16980668057006420180750056370201cc03b0c0e0114053868b0c3e00e4402403b900a006440583f91a8e1a2c30f80399e6e201a00cc0390032029c34085f90076010403b805b0022040c63980f70241010605c8038807700e400c80a70d0217e405c804100ed00e60068019014e1a2c41d8185105d0066005801908b61bac0224019801a20ec00c881e802706f44b381f312c90036052800d004601b400980a5014e1a0433680610aca003401d80211792197406682e9007201d45ad81ab05d617e410280090e220404025406d8026029405386810076008432e80cd05d200e403a8b5b0bf231d407f83e900cb08ec033406180ca004e009803b014a029c340868b001a008c2d4806080cb029405381370d0101864b38049830a019a01cc03900760294053868100420f2c02483ed05d22ffa024c6070076069c05280a70d16187c02480670a960b4a01cc0390c0e00ec05280a70d0217e432e8021092231cc1e48cc28073181c01d80a5014e1a0432e86830042003429581a700c2138c066858905d200e400440618b52214a024c0a5014e1a042d4803a807300e4040403d9b5201ba01dc03b00270034009806e807700ec05280a70d02197411a84e300420334174813102ad00ee0408003001900e623d82250c21004e006846d012d003605280a70d16187c024843300c2003403480a5014e1a042fc800d18e61fdc2ba80a4801b0294053868b0c3e0124219806110d2220c16982d50472106c36a86d700721a2432c80210aa60b04303807501c6100c08e800d002600f40324039814a029c340863f0bf201242198061004214ac004865b09c601b401d803910d100ee05280490866018405386810a56002432d84e300da1a2c30f803b00d33cdc435404b84823eba024c049056e0202024c46d014a012c053403b81a2029201cc3e1083a109a000c00104d2023a000c0490002023c05386810bf21a0c2a885c3007200ec03c8f588077002403480a08073154413285c30a223fac00480a70d12196434085f907e2107c0b683c7053e00e41188439007501a625082df0526024a024c07f0b86074c2e18c41011e099404c80690006000400480a70d16187c34486590d0217e434a826d1a9e107c0b683c7053e08c40cf812d04fa0244024407f8b86023c13c807f031a310434a407f811e09e42e18265013201a4001809f0eda01fc34a409f82d60d2423a409980d2025e0018dcc80d3023c03880010012023c05386890cb21a0431f85f90042154c04b809900ee01a41f0824281330184004809110de1fe41cc8886812f0024053868b0c3e1a2432c86810bf2) (ReplayFast.packedGroup 5 0x5e0058007011a138c0598022802b00540408003000e02342738034802b001c04684e7006a002c003808d0aca016c0158011008e012401c805701d6082c00180888017001c04684e300460054001808100160b1c25683cb00fa354c2188cc5002e10bc16484f503f6097200bc3771aa6180c02a40158016001c04684e3004612b404184e7006a023c010801d04ee06fc28f82888017001c04684e70016003c01c400b800e000c6e683cb011a138c01182e7001601ac00a84df03fa00c200ac007011a138c1bb802280170f2c005830317fd002e0018dcd0796018c00d8bfe800f005c00584ed000d002e00b81af08aa00540118d0b08b6002c68b8abd004e020c18c813f00d20b1c1518032802b005c2638007802a353c0034017807202e42b2845f08de008c2728045006a02441e280290d46005c5d88082802f13ac2448e951b1a107c0478d6b0821004e02b81f10109003e01a804101223892006ce151c7e0234303800d009a00b419384cb0085003670a800d001e00b4028400d9c2a004c0048003001a067c71f808d0c0e00b41f383e505f2043472680231b9a0c7c04382a3031a11a42a68cf900d20b1c0198082802738fc0da800d9dc200341f380ff1c2a38fc046802d00ba139c0098020801b38540068e3f011a0024001801707ce0f9418f82e9006d004e27380391bda0102006ce15005a0aa4009817d1686385471f802d001a00ba009ce15005a0aa4303804b07c90036029803b001a3abc0094037806e005c0fe853901d1017670a80091c7e023403f8bec805b181c0168da901c5015e084802a80ab10c421783d280a702340d3803a8087023401184e30a5a01e4021404b80962d44220844503c9012e5ce805315b2012c5d0405380be01ea027c377082900f679c86190079013625f807480970d4c03a404987ee01d2003ce15000d00ee02b800900b200e401d8e4101bd00ee00480391c7e016462380df00ad00e601c80590076007c273808d017213b403b851f080a308c32c861d007b323c00c403b807a00e602e802309ca138c00f808d000e0154049827b1b62020a004c039001e002201cc0390012025c01d81a500921074022404982b6002201dc41d0056019c2fd8052807310740024009807200241858d170046357c07f8565045601b47de808306d239943378c0318ea01c201cc08d00121594036807300e2181c03a84bf034e0ab409284c9004500de2808023806e00ec04c8023009500de01c803b009e08d401b804900de12540454037846a013c05c808d035217ec01b403b806e01340278f370c3217e401d4099809e383420f8413006e05141ec40978172)) (q (ReplayFast.packedGroup 3 0x4005800f0026022a005c03d003d0016002800300120ba462380070172023402383d10016007c00c83890ace02542f68214801702e403f80090212001c1f5400180ee002400380011b560042002c0030012311c02280070cb6186464780048007311c01d8009000e16242b38c030016015c141800301e1002e01d8009004a001e003808d09c6008c005801b017a020a005c015001600e41388017000e02342b28061057a011c76480651b71006e2a08039002a001c04684e30046006c00e85770d461aa42fc861f18ea3cdc032401d828a107c027401b8a82005401c8271000e023427180230562183c354851f0aed) (ReplayFast.packedGroup 1 0x38540068003188e001c000802b0012037a000c03b0002001c01f40018002000e02c8067188e001c00485670bfe3ddc02d4001988e001c0048003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23642 : (runProg 6 (evenMask 217) (s23642,get4 s23642 0) p23642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h107 h108 h109 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5071 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,Z6050,Z1072,Z1072⟩,Z2258,Z3572⟩,⟨⟨(R Z192 u84 84),Z5220,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1312 u28 28),(R (R Z6554 u28 28) u108 108),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2607 u116 116) u118 118),Z3859⟩,⟨⟨(R u14 Z446 14),(R Z5410 u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u102 Z1750 102),Z6895,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u120 Z2914 120),Z4353⟩,⟨⟨(R Z809 u96 96),(R Z5593 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z7728 u108 108) u116 116),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3318,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5097 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,Z6118,Z1113,Z1113⟩,(R u63 Z2409 63),Z3620⟩,⟨⟨(R u7 Z305 7),Z5270,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6735,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2658,Z3881⟩,⟨⟨(R Z515 u43 43),(R Z5441 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u107 Z1793 107),(R Z7128 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u121 Z2953 121),(R Z4413 u93 93)⟩,⟨⟨Z873,Z5666,Z873,Z873⟩,⟨(R u71 Z2007 71),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5128 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z6226 u75 75) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2489,Z3710⟩,⟨⟨(R u71 Z330 71),(R Z5323 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 Z1563 63),(R (R Z6791 u16 16) u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2686,(R Z4131 u84 84)⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5494,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1827,(R (R Z7360 u28 28) u116 116),Z1827,Z1827⟩,(R u63 (R u57 Z3029 57) 63),Z4490⟩,⟨⟨Z932,Z5774,Z932,Z932⟩,(R Z2055 u56 56),Z3434,(R Z4822 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5179 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1193,Z6382,Z1193,Z1193⟩,(R u121 Z2544 121),Z3780⟩,⟨⟨(R u71 Z367 71),(R Z5356 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),(R Z6865 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2771 u125 125),(R Z4266 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5544 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7512 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R (R Z3121 u108 108) u116 116),Z4667⟩,⟨⟨Z976,Z5982,Z976,Z976⟩,Z2161,Z3506,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5076 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,Z6070,Z1079,Z1079⟩,Z2262,Z3589⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5229 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R Z6614 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2613,Z3863⟩,⟨⟨(R u14 Z459 14),(R Z5421 u93 93),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1754,(R Z6899 u116 116),Z1754,Z1754⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z4370 u93 93) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5611 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z7739 u28 28) u116 116),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3323,(R Z4766 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5103 u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u118 118),Z6134,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u109 Z2429 109),Z3642⟩,⟨⟨(R u7 Z316 7),Z5292,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6744 u108 108),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R Z2662 u116 116),Z3886⟩,⟨⟨Z546,Z5449,Z546,Z546⟩,⟨(R u107 Z1805 107),(R Z7154 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z4423 u96 96)⟩,⟨⟨Z882,Z5687,Z882,Z882⟩,⟨(R u71 Z2016 71),(R Z7825 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385,(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5134 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z6278 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2503 u108 108) u110 110),Z3729⟩,⟨⟨Z334,(R (R Z5330 u90 90) u93 93),Z334,Z334⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z6816 u116 116),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,Z2723,(R Z4144 u84 84)⟩,⟨⟨(R u109 Z638 109),(R (R Z5509 u93 93) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1831,(R (R Z7444 u16 16) u28 28),Z1831,Z1831⟩,(R u121 (R u107 Z3047 107) 121),Z4506⟩,⟨⟨Z942,Z5784,Z942,Z942⟩,(R u102 Z2067 102),Z3446,(R Z4831 u96 96)⟩⟩,⟨⟨⟨Z156,(R (R Z5194 u90 90) u93 93),Z156,Z156⟩,⟨(R u120 Z1224 120),Z6398,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u121 Z2551 121),Z3799⟩,⟨⟨Z386,(R Z5361 u90 90),Z386,Z386⟩,⟨Z1712,(R (R Z6879 u108 108) u116 116),Z1712,Z1712⟩,Z2825,(R Z4291 u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5549 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R u126 Z3200 126),Z4687⟩,⟨⟨Z983,Z6002,Z983,Z983⟩,(R (R Z2187 u105 105) u110 110),Z3524,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5083 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1092,(R Z6086 u108 108),Z1092,Z1092⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3609⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5240 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1376,(R Z6646 u116 116),Z1376,Z1376⟩,Z2629,Z3873⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5427 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1758,(R Z6992 u28 28),Z1758,Z1758⟩,(R u57 Z2939 57),(R Z4381 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5632 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),(R (R Z7750 u28 28) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,Z4778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5110 u84 84) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u118 118),(R Z6154 u108 108),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u109 (R u107 Z2440 107) 109),Z3649⟩,⟨⟨(R u71 Z320 71),Z5308,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6754 u28 28) u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2669,(R Z3988 u90 90)⟩,⟨⟨Z561,Z5467,Z561,Z561⟩,⟨Z1819,(R (R (R Z7198 u16 16) u75 75) u108 108),Z1819,Z1819⟩,(R u62 (R u57 Z2972 57) 62),(R Z4442 u96 96)⟩,⟨⟨Z909,Z5693,Z909,Z909⟩,⟨(R u71 Z2022 71),(R (R Z7849 u108 108) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3413,Z4807⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5152 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R Z6330 u16 16),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨(R u7 Z340 7),(R (R Z5340 u90 90) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2745 u61 61),(R Z4171 u84 84)⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5516 u93 93) u96 96),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1835,(R (R (R Z7451 u16 16) u28 28) u116 116),Z1835,Z1835⟩,(R u121 (R u107 Z3060 107) 121),Z4571⟩,⟨⟨(R Z964 u84 84),Z5848,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u120 Z2073 120),Z3454,Z4839⟩⟩,⟨⟨⟨Z164,(R Z5201 u90 90),Z164,Z164⟩,⟨(R u57 Z1242 57),Z6446,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2576,Z3809⟩,⟨⟨(R u1 Z398 1),(R Z5378 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1736,Z6887,Z1736,Z1736⟩,(R u120 Z2852 120),(R Z4306 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5572 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u109 (R u102 Z1899 102) 109),(R Z7592 u28 28),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,(R u63 Z3231 63),Z4715⟩,⟨⟨Z1032,Z6018,Z1032,Z1032⟩,(R (R u107 (R (R Z2238 u75 75) u105 105) 107) u108 108),Z3546,(R (R Z5057 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5090 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R Z6102 u75 75),Z1104,Z1104⟩,(R u62 Z2360 62),Z3615⟩,⟨⟨(R u102 Z289 102),Z5248,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1391 u75 75),(R (R Z6694 u108 108) u116 116),(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2651,Z3877⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5436 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1788,(R (R Z7072 u16 16) u28 28),Z1788,Z1788⟩,(R u57 Z2947 57),(R Z4396 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5641 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R (R Z4786 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5117 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R Z6174 u16 16) u75 75),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2477 u16 16) u64 64),Z3689⟩,⟨⟨(R u71 Z325 71),(R Z5317 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,Z6772,Z1553,Z1553⟩,Z2676,Z4022⟩,⟨⟨Z586,Z5488,Z586,Z586⟩,⟨Z1823,(R (R (R Z7255 u28 28) u75 75) u116 116),Z1823,Z1823⟩,Z3018,(R Z4462 u96 96)⟩,⟨⟨(R Z915 u90 90),Z5768,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R Z2051 u38 38) u56 56),Z3427,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6362 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2535 121),Z3762⟩,⟨⟨(R u71 Z362 71),(R (R Z5347 u90 90) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1666 1),(R (R Z6846 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2766 u118 118) u125 125),(R Z4254 u90 90)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5525 u93 93),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1845,(R (R Z7470 u16 16) u108 108),Z1845,Z1845⟩,(R (R Z3094 u28 28) u64 64),Z4654⟩,⟨⟨Z969,Z5958,Z969,Z969⟩,Z2147,Z3498,Z4845⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5209 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u121 Z1276 121),(R Z6534 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2584,Z3830⟩,⟨⟨(R u65 Z421 65),(R Z5399 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u102 Z1743 102),(R Z6891 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u120 Z2858 120),(R Z4318 u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5582 u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u102 Z1951 102),(R Z7596 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4754 u84 84) u93 93)⟩,⟨⟨Z1049,Z6030,Z1049,Z1049⟩,Z2254,Z3564,(R Z5063 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5073 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u93 93),Z6054,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2259,Z3574⟩,⟨⟨Z194,(R (R Z5222 u93 93) u96 96),Z194,Z194⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z6562 u28 28) u116 116),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2608 u116 116) u118 118),Z3860⟩,⟨⟨(R u14 Z452 14),(R Z5413 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u102 Z1751 102),Z6896,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u120 Z2924 120),Z4355⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5594 u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z7734 u28 28),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3319,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5098 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z6122,Z1114,Z1114⟩,(R u63 Z2411 63),Z3632⟩,⟨⟨(R u7 Z306 7),Z5271,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6738 u28 28),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2659,Z3882⟩,⟨⟨(R Z517 u43 43),Z5444,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u107 Z1796 107),(R Z7130 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u121 Z2955 121),(R Z4415 u93 93)⟩,⟨⟨Z875,Z5667,Z875,Z875⟩,⟨(R u71 Z2010 71),(R (R Z7766 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3375,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5131 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z6254 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2490,Z3713⟩,⟨⟨(R u71 Z331 71),(R Z5325 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 Z1566 63),(R Z6796 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2689 u56 56),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z5495,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1828,(R (R Z7401 u16 16) u28 28),Z1828,Z1828⟩,(R u63 (R u57 Z3031 57) 63),Z4494⟩,⟨⟨Z938,Z5775,Z938,Z938⟩,(R u120 (R u102 Z2059 102) 120),Z3437,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5181 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u56 56),(R Z6386 u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u121 Z2547 121),Z3783⟩,⟨⟨(R u71 Z368 71),(R Z5357 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1698 65),(R Z6867 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2777 62),(R Z4274 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5545 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1867 u116 116),(R (R Z7529 u28 28) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3123 u108 108) u116 116),Z4675⟩,⟨⟨Z977,(R Z5990 u28 28),Z977,Z977⟩,Z2162,Z3517,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5078 u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1083,Z6074,Z1083,Z1083⟩,(R Z2264 u43 43),Z3591⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6622 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2619,Z3864⟩,⟨⟨Z464,(R Z5424 u93 93),Z464,Z464⟩,⟨(R u102 Z1755 102),Z6900,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u120 (R Z2928 u118 118) 120),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5612 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,(R Z7740 u28 28),Z1977,Z1977⟩,Z3326,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5105 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u118 118),Z6138,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u107 Z2432 107),Z3644⟩,⟨⟨(R u7 Z317 7),Z5296,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6745,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R Z2663 u116 116),Z3947⟩,⟨⟨Z548,Z5450,Z548,Z548⟩,⟨(R u107 Z1808 107),(R Z7156 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4424 u96 96)⟩,⟨⟨Z884,Z5688,Z884,Z884⟩,⟨(R u71 Z2018 71),(R (R Z7828 u108 108) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386,Z4801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5136 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z6294 u16 16),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2504 u110 110),Z3732⟩,⟨⟨(R u7 Z335 7),(R (R Z5333 u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6818,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2735,(R Z4150 u84 84)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5511 u93 93) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1832,(R (R Z7445 u16 16) u28 28),Z1832,Z1832⟩,(R u121 Z3048 121),Z4508⟩,⟨⟨Z943,Z5838,Z943,Z943⟩,(R u120 (R u102 Z2068 102) 120),Z3447,(R Z4832 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z5195 u90 90) u96 96),Z161,Z161⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6410 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2556,Z3800⟩,⟨⟨Z387,(R Z5375 u90 90),Z387,Z387⟩,⟨Z1715,(R Z6884 u75 75),Z1715,Z1715⟩,(R u63 Z2836 63),(R Z4295 u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z5566 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z7589 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u126 Z3203 126),Z4694⟩,⟨⟨Z986,Z6006,Z986,Z986⟩,(R u107 Z2232 107),Z3525,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5086 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z6090,Z1095,Z1095⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3611⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5241 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1385,Z6650,Z1385,Z1385⟩,Z2632,Z3874⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5429 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1762,(R (R Z6999 u28 28) u116 116),Z1762,Z1762⟩,(R u57 Z2940 57),(R Z4383 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5636 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R Z7751 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,Z4782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5111 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z6158,Z1129,Z1129⟩,Z2454,Z3651⟩,⟨⟨(R u71 Z321 71),(R (R Z5313 u90 90) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6757 u75 75),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2670,(R Z3996 u93 93)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5468,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1820,(R (R Z7217 u28 28) u75 75),Z1820,Z1820⟩,(R u126 (R u121 Z2992 121) 126),(R Z4443 u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5696,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R (R Z7851 u108 108) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422,Z4809⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5153 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R (R Z6334 u16 16) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2512 57),Z3757⟩,⟨⟨(R u7 Z341 7),(R (R Z5342 u90 90) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6841 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2758,(R Z4184 u84 84)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5517 u93 93) u96 96),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1836,(R (R Z7452 u16 16) u28 28),Z1836,Z1836⟩,Z3071,Z4582⟩,⟨⟨(R Z966 u84 84),Z5855,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2074,Z3456,Z4842⟩⟩,⟨⟨⟨Z165,(R Z5202 u90 90),Z165,Z165⟩,⟨(R u57 Z1244 57),(R Z6478 u108 108),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2579,Z3823⟩,⟨⟨(R u1 Z401 1),(R Z5380 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1738 u38 38),Z6888,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u120 Z2854 120),(R Z4307 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5573 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u109 (R u102 Z1902 102) 109),(R (R Z7593 u28 28) u108 108),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4716⟩,⟨⟨Z1044,(R Z6022 u116 116),Z1044,Z1044⟩,(R (R u107 (R (R Z2239 u75 75) u105 105) 107) u108 108),Z3547,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5092 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z6106,Z1105,Z1105⟩,(R u62 (R u14 Z2364 14) 62),Z3616⟩,⟨⟨(R u102 Z292 102),Z5251,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1392 u75 75),Z6713,(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2652,Z3878⟩,⟨⟨Z496,(R Z5437 u96 96),Z496,Z496⟩,⟨(R Z1789 u43 43),(R (R Z7078 u16 16) u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R u57 Z2948 57) u61 61),(R Z4399 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5645 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R (R Z7759 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5121 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R (R Z6194 u28 28) u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2478 u16 16) u64 64),Z3691⟩,⟨⟨(R u71 Z326 71),(R Z5320 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1554,(R (R Z6783 u16 16) u28 28),Z1554,Z1554⟩,Z2680,Z4030⟩,⟨⟨Z589,Z5489,Z589,Z589⟩,⟨Z1824,(R (R (R Z7288 u75 75) u108 108) u116 116),Z1824,Z1824⟩,(R u63 (R u57 Z3019 57) 63),(R Z4464 u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5769,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2052 u38 38),Z3428,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5174 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z6366,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2538 121),Z3763⟩,⟨⟨(R u71 Z363 71),(R (R Z5348 u90 90) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1672 1),Z6856,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z705,(R Z5526 u93 93),Z705,Z705⟩,⟨Z1848,(R (R Z7472 u16 16) u116 116),Z1848,Z1848⟩,(R (R Z3097 u28 28) u64 64),Z4655⟩,⟨⟨Z971,(R Z5962 u75 75),Z971,Z971⟩,Z2151,Z3501,Z4847⟩⟩,⟨⟨⟨Z189,Z5210,Z189,Z189⟩,⟨(R u121 Z1277 121),(R Z6538 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2585,Z3833⟩,⟨⟨(R u65 Z430 65),(R Z5401 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u102 Z1744 102),Z6892,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2877 u127 127),Z4322⟩,⟨⟨(R Z806 u78 78),(R Z5588 u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u102 Z1954 102),(R (R Z7628 u108 108) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R u120 Z3301 120) 126),(R (R Z4755 u84 84) u96 96)⟩,⟨⟨Z1053,(R Z6034 u75 75),Z1053,Z1053⟩,Z2255,Z3566,(R Z5066 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z6062 u28 28),Z1076,Z1076⟩,Z2260,Z3575⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5223 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R Z6586 u108 108),Z1341,Z1341⟩,(R Z2611 u118 118),Z3861⟩,⟨⟨(R u14 Z453 14),(R (R Z5418 u93 93) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1752,(R Z6897 u108 108),Z1752,Z1752⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4362⟩,⟨⟨Z811,(R Z5596 u96 96),Z811,Z811⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z7736 u28 28),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3321,(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5100 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z6126,Z1116,Z1116⟩,(R (R Z2423 u43 43) u45 45),Z3633⟩,⟨⟨(R u7 Z314 7),Z5273,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6741,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R Z2660 u116 116),Z3883⟩,⟨⟨(R Z518 u43 43),Z5447,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1797,(R (R Z7133 u28 28) u108 108),Z1797,Z1797⟩,(R u121 Z2957 121),(R Z4416 u93 93)⟩,⟨⟨Z877,Z5668,Z877,Z877⟩,⟨(R u71 Z2012 71),(R (R Z7813 u108 108) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5132 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z6262,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2500,Z3715⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5327 u90 90) u93 93) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1574,(R Z6808 u28 28),Z1574,Z1574⟩,(R Z2691 u56 56),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z599,Z5501,Z599,Z599⟩,⟨Z1829,(R (R Z7409 u16 16) u116 116),Z1829,Z1829⟩,(R u57 Z3033 57),Z4495⟩,⟨⟨Z940,Z5777,Z940,Z940⟩,(R u120 Z2062 120),Z3443,(R Z4826 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1207 u56 56),Z6390,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u121 Z2548 121),Z3784⟩,⟨⟨(R u71 Z369 71),(R Z5358 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1701 65),(R Z6874 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2781 62),(R Z4275 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5546 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7568 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u62 Z3191 62),Z4676⟩,⟨⟨Z980,Z5994,Z980,Z980⟩,(R (R (R Z2183 u105 105) u108 108) u110 110),Z3519,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5081 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z6078,Z1088,Z1088⟩,(R Z2266 u43 43),Z3593⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5235 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z6634,Z1369,Z1369⟩,Z2620,Z3866⟩,⟨⟨Z470,(R Z5425 u93 93),Z470,Z470⟩,⟨(R u102 Z1756 102),(R Z6939 u16 16),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z4374 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5613 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333,(R Z4771 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5108 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u118 118),Z6142,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u107 Z2434 107),Z3645⟩,⟨⟨(R u71 Z318 71),Z5298,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z6746 u116 116),Z1461,Z1461⟩,(R Z2664 u116 116),(R Z3978 u84 84)⟩,⟨⟨Z550,Z5452,Z550,Z550⟩,⟨Z1814,(R (R Z7168 u108 108) u116 116),Z1814,Z1814⟩,(R u62 (R u57 Z2970 57) 62),(R Z4431 u96 96)⟩,⟨⟨Z887,Z5689,Z887,Z887⟩,⟨(R u71 Z2019 71),(R (R Z7838 u108 108) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388,Z4803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R (R Z6310 u16 16) u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2506 u108 108) u110 110),Z3750⟩,⟨⟨(R u7 Z337 7),(R (R Z5334 u90 90) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6829 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2740 u61 61),(R Z4162 u84 84)⟩,⟨⟨(R u14 Z657 14),(R (R Z5514 u93 93) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1833,(R (R Z7446 u16 16) u28 28),Z1833,Z1833⟩,(R u121 (R u107 Z3058 107) 121),Z4562⟩,⟨⟨Z958,Z5839,Z958,Z958⟩,(R u120 (R u102 Z2070 102) 120),Z3451,(R Z4834 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5196 u90 90),Z162,Z162⟩,⟨Z1235,Z6422,Z1235,Z1235⟩,Z2560,Z3803⟩,⟨⟨(R u1 Z389 1),(R Z5376 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,Z6885,Z1726,Z1726⟩,(R u63 Z2839 63),(R Z4298 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5567 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),(R Z7590 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z3206 126),Z4695⟩,⟨⟨Z989,Z6010,Z989,Z989⟩,(R (R u107 (R Z2236 u105 105) 107) u108 108),Z3534,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5088 u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u30 30),(R Z6094 u116 116),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3613⟩,⟨⟨Z247,(R Z5243 u96 96),Z247,Z247⟩,⟨(R Z1388 u75 75),(R Z6674 u108 108),(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2633,Z3875⟩,⟨⟨(R Z490 u90 90),(R Z5431 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1765,(R (R Z7038 u16 16) u75 75),Z1765,Z1765⟩,(R u57 Z2941 57),(R Z4384 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5638 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,(R Z4784 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5113 u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z6162 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2459,Z3661⟩,⟨⟨(R u71 Z322 71),(R (R Z5314 u90 90) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6759 u75 75),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2674,Z4002⟩,⟨⟨Z583,Z5469,Z583,Z583⟩,⟨Z1821,(R (R Z7248 u28 28) u75 75),Z1821,Z1821⟩,(R u126 (R u121 Z2996 121) 126),(R Z4447 u96 96)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5700,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2030,Z3424,(R (R Z4813 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5155 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R (R Z6342 u16 16) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2515 57),Z3759⟩,⟨⟨(R u7 Z344 7),(R (R Z5345 u90 90) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6843 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2761,(R Z4197 u93 93)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5519 u93 93) u96 96),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1837,(R Z7461 u16 16),Z1837,Z1837⟩,(R Z3092 u64 64),Z4583⟩,⟨⟨(R Z967 u84 84),Z5858,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u120 Z2075 120),Z3458,Z4843⟩⟩,⟨⟨⟨Z166,(R Z5206 u90 90),Z166,Z166⟩,⟨(R u57 Z1245 57),(R Z6518 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2581,Z3824⟩,⟨⟨(R u1 Z402 1),(R Z5397 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u102 Z1739 102),Z6889,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u120 Z2855 120),(R Z4308 u90 90)⟩,⟨⟨Z791,(R Z5575 u93 93),Z791,Z791⟩,⟨(R u102 Z1903 102),(R Z7594 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4751 u84 84)⟩,⟨⟨Z1046,Z6026,Z1046,Z1046⟩,(R u107 (R (R Z2241 u75 75) u105 105) 107),Z3550,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5095 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,(R Z6110 u16 16),Z1107,Z1107⟩,(R u62 (R u14 Z2367 14) 62),Z3618⟩,⟨⟨(R Z294 u78 78),Z5254,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1393 u75 75),Z6724,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2655,Z3879⟩,⟨⟨Z499,(R Z5438 u96 96),Z499,Z499⟩,⟨(R Z1790 u43 43),(R Z7085 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2949 121),(R Z4403 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5648 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R (R Z7761 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5122 u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z6202 u75 75),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2479 u16 16) u64 64),Z3696⟩,⟨⟨(R u71 Z327 71),(R Z5321 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 Z1557 63),(R Z6786 u16 16),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2681,Z4042⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z5490,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1825,(R Z7300 u16 16),Z1825,Z1825⟩,(R u57 Z3020 57),Z4476⟩,⟨⟨Z917,Z5770,Z917,Z917⟩,(R (R Z2053 u38 38) u56 56),Z3430,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1177,Z6370,Z1177,Z1177⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨(R u71 Z365 71),(R (R Z5350 u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1689 65),Z6863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z5528 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1851,(R (R (R Z7484 u16 16) u108 108) u116 116),Z1851,Z1851⟩,(R (R Z3118 u108 108) u116 116),Z4659⟩,⟨⟨Z973,(R Z5970 u16 16),Z973,Z973⟩,Z2157,Z3503,Z4861⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5216,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6542 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2586,Z3854⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5403 u90 90),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨Z1746,Z6893,Z1746,Z1746⟩,(R u120 Z2912 120),Z4324⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5591 u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u102 Z1957 102),(R Z7688 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3302 126),(R Z4756 u84 84)⟩,⟨⟨Z1056,(R Z6042 u16 16),Z1056,Z1056⟩,Z2256,Z3568,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6066,Z1077,Z1077⟩,Z2261,Z3579⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5225 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z6610,Z1358,Z1358⟩,(R (R Z2612 u116 116) u118 118),Z3862⟩,⟨⟨Z456,(R Z5419 u93 93),Z456,Z456⟩,⟨Z1753,Z6898,Z1753,Z1753⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4364⟩,⟨⟨(R u1 Z814 1),(R Z5610 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z7737 u28 28) u108 108),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3322,(R Z4764 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z6130 u28 28),Z1119,Z1119⟩,(R u109 (R u107 Z2428 107) 109),Z3637⟩,⟨⟨(R u7 Z315 7),Z5275,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6743,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R Z2661 u116 116),Z3885⟩,⟨⟨(R Z519 u43 43),Z5448,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 Z1799 107),(R (R Z7135 u28 28) u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2962 121),(R Z4422 u96 96)⟩,⟨⟨Z879,Z5670,Z879,Z879⟩,⟨(R u71 Z2013 71),(R Z7823 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5133 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6274,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2501 u108 108) u110 110),Z3725⟩,⟨⟨(R u71 Z333 71),(R (R Z5328 u90 90) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z6811,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,Z2719,(R Z4142 u84 84)⟩,⟨⟨(R Z625 u45 45),Z5504,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1830,(R (R Z7413 u16 16) u28 28),Z1830,Z1830⟩,(R u121 Z3046 121),Z4498⟩,⟨⟨Z941,Z5781,Z941,Z941⟩,(R u120 Z2064 120),Z3445,(R Z4828 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5193 u90 90),Z141,Z141⟩,⟨(R u120 Z1212 120),(R Z6394 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 Z2550 121),Z3789⟩,⟨⟨(R u71 Z370 71),(R Z5359 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1706 u105 105),(R Z6876 u116 116),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u62 Z2790 62),(R Z4286 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5547 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7578 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4679⟩,⟨⟨Z982,Z5998,Z982,Z982⟩,(R (R (R Z2185 u105 105) u108 108) u110 110),Z3521,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5082 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1089,Z6082,Z1089,Z1089⟩,(R u109 Z2336 109),Z3596⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R Z6638 u108 108),Z1372,Z1372⟩,Z2623,Z3868⟩,⟨⟨Z481,(R Z5426 u93 93),Z481,Z481⟩,⟨(R u102 Z1757 102),(R Z6961 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z2933 57),(R Z4376 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5615 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z7749 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,Z4774⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5109 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u118 118),Z6150,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u109 (R u107 Z2438 107) 109),Z3647⟩,⟨⟨(R u71 Z319 71),Z5301,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6749 u16 16) u75 75),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2668,(R Z3986 u90 90)⟩,⟨⟨Z555,Z5466,Z555,Z555⟩,⟨Z1818,(R (R (R Z7192 u16 16) u28 28) u75 75),Z1818,Z1818⟩,(R u62 (R u57 Z2971 57) 62),(R Z4432 u96 96)⟩,⟨⟨Z897,Z5691,Z897,Z897⟩,⟨(R u71 Z2021 71),(R (R Z7844 u108 108) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390,Z4806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5151 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z6318 u16 16),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2507,Z3753⟩,⟨⟨(R u7 Z338 7),(R (R Z5338 u90 90) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6832,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2744 u61 61),(R Z4170 u84 84)⟩,⟨⟨(R u14 Z659 14),(R (R Z5515 u93 93) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1834,(R (R (R Z7449 u16 16) u28 28) u108 108),Z1834,Z1834⟩,(R u121 Z3059 121),Z4564⟩,⟨⟨Z961,Z5845,Z961,Z961⟩,(R u120 (R u102 Z2072 102) 120),Z3452,(R Z4836 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5198 u90 90),Z163,Z163⟩,⟨(R u57 Z1239 57),(R Z6434 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2573,Z3805⟩,⟨⟨(R u1 Z392 1),(R Z5377 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1734 u38 38),(R Z6886 u16 16),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2848 u56 56),(R Z4300 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5570 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z7591 u28 28),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z4703⟩,⟨⟨Z1023,(R Z6014 u108 108),Z1023,Z1023⟩,(R (R u107 (R (R Z2237 u75 75) u105 105) 107) u108 108),Z3545,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5089 u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z6098,Z1103,Z1103⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3614⟩,⟨⟨(R Z270 u38 38),(R Z5245 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1390 u75 75),(R Z6682 u116 116),(R Z1390 u75 75),(R Z1390 u75 75)⟩,Z2635,Z3876⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5433 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1787 u43 43),(R (R Z7043 u28 28) u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2946 57),(R Z4394 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5639 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z7753 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,(R (R Z4785 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5115 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z6166,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2475 u64 64),Z3663⟩,⟨⟨(R u71 Z324 71),(R Z5315 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R Z6760 u75 75) u108 108),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,Z2675,Z4010⟩,⟨⟨Z584,Z5471,Z584,Z584⟩,⟨Z1822,(R (R (R Z7253 u28 28) u75 75) u108 108),Z1822,Z1822⟩,(R u126 (R u121 Z2997 121) 126),(R Z4448 u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5703,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2035,Z3425,(R Z4814 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5172 u84 84),Z88,Z88⟩,⟨(R u71 Z1172 71),Z6350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2518 57),Z3760⟩,⟨⟨(R u71 Z361 71),(R (R Z5346 u90 90) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),(R (R Z6844 u28 28) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2764,(R Z4200 u93 93)⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5522 u93 93),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1838,(R Z7469 u16 16),Z1838,Z1838⟩,(R (R Z3093 u28 28) u64 64),Z4650⟩,⟨⟨(R Z968 u84 84),Z5954,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2136,Z3488,Z4844⟩⟩,⟨⟨⟨Z185,(R Z5208 u93 93),Z185,Z185⟩,⟨(R u57 Z1248 57),(R Z6526 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2582,Z3825⟩,⟨⟨(R u65 Z418 65),(R Z5398 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1741,Z6890,Z1741,Z1741⟩,(R u120 Z2857 120),(R Z4315 u93 93)⟩,⟨⟨Z802,(R Z5579 u93 93),Z802,Z802⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7595 u28 28) u116 116),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z1047,Z6029,Z1047,Z1047⟩,Z2253,Z3563,(R (R Z5060 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5096 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z6114,Z1110,Z1110⟩,Z2401,Z3619⟩,⟨⟨(R u7 Z304 7),Z5256,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1430,(R Z6733 u16 16),Z1430,Z1430⟩,Z2656,Z3880⟩,⟨⟨Z514,(R Z5439 u96 96),Z514,Z514⟩,⟨(R Z1791 u43 43),(R Z7097 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2951 121),(R Z4407 u93 93)⟩,⟨⟨Z864,Z5665,Z864,Z864⟩,⟨(R u7 Z1997 7),(R (R Z7763 u28 28) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5125 u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R Z6218 u75 75) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2480 u16 16) u64 64),Z3708⟩,⟨⟨(R u71 Z328 71),(R Z5322 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1560 63),(R (R Z6789 u16 16) u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2682,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5492,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1826,(R Z7322 u28 28),Z1826,Z1826⟩,(R u57 Z3022 57),Z4488⟩,⟨⟨Z926,Z5772,Z926,Z926⟩,(R (R Z2054 u38 38) u56 56),Z3433,(R Z4821 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5178 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z6374,Z1182,Z1182⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R u71 Z366 71),(R Z5353 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1692 65),Z6864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z5530 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1857,(R Z7491 u28 28),Z1857,Z1857⟩,(R Z3120 u108 108),Z4666⟩,⟨⟨Z974,Z5974,Z974,Z974⟩,Z2159,Z3505,Z4862⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5218,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6550 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2596,Z3858⟩,⟨⟨Z440,(R Z5406 u90 90),Z440,Z440⟩,⟨(R u102 Z1749 102),Z6894,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u120 Z2913 120),Z4342⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5592 u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u102 Z1963 102),(R (R Z7695 u28 28) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4758 u84 84)⟩,⟨⟨(R Z1070 u93 93),Z6046,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2257,Z3570,(R Z5069 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23642 ok23642)
