import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704900767711256) (lf 57349) (lf 57349)) (node (lf 1333122667527847972) (lf 868442) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14430134419) (lf 1130525561656688652) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 972852293282758664) (lf 3285391) (lf 3285391))) (node (node (lf 1138699) (lf 1035951066443415576) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 1080963974583681078) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 138000118136864) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 792714905257377812) (lf 3309887) (lf 3309887))) (node (node (lf 117108525670547) (lf 8486511165991677591580) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 963882478899740748) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1130514568553513002) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408241) (lf 118754235842592) (lf 3408241) (lf 3408241))) (node (node (lf 6375596055) (lf 105565330604086) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 1026943868799320160) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 6051162634893771505672) (lf 811059) (lf 811059)) (node (lf 1106010) (lf 108864000032838) (lf 1106010) (lf 1106010)))) (node (node (node (lf 1204357) (lf 12214255640) (lf 1204357) (lf 1204357)) (node (lf 3288703019) (lf 131956831289446) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834291348) (lf 1130507970007253012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 8191020978444014092300) (lf 3260685) (lf 3260685))) (node (node (lf 112711552835717) (lf 6715389547731715719196) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 1008922871206674490) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162959) (lf 134706147213344) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293515) (lf 6979584022) (lf 3293515) (lf 3293515))) (node (node (lf 18143619768341) (lf 11543593004) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295802051) (lf 8855446078252865290324) (lf 14295802051) (lf 14295802051)) (node (lf 8121032805) (lf 134701986414640) (lf 8121032805) (lf 8121032805)) (node (lf 3219847) (lf 8191327236412815376420) (lf 3219847) (lf 3219847))) (node (node (lf 87046200935750735069642768) (lf 15033172026) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713566560397) (lf 1117019159881777254) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 74768938352648) (lf 1859763) (lf 1859763)) (node (lf 954863185621057590) (lf 1071967769371410506) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 1409359877) (lf 1008906378532012056) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 100064014319670) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108007568553951430) (lf 138000118136854) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463))) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (node (lf 483357) (lf 131949851967546) (lf 483357) (lf 483357)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (node (lf 3342681) (lf 122058139484182) (lf 3342681) (lf 3342681))) (node (node (lf 85231410240267290920763402) (lf 1080958476085575724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504384708614) (lf 1035945568885227606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856929895) (lf 1130514569895690302) (lf 62129856929895) (lf 62129856929895)) (node (lf 105562176487448) (lf 972878685722574886) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 15235113123) (lf 136352327729216) (lf 15235113123) (lf 15235113123)) (node (lf 1695943) (lf 1103478674856214536) (lf 1695943) (lf 1695943)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575)) (lf 1026926277217255488))) (node (node (node (lf 11074183301) (lf 1008922871206674456) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 8855401025763917086774) (lf 7583703085) (lf 7583703085)) (node (lf 123709622509781) (lf 1130496975293464602) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309863) (lf 747678904554356756) (lf 3309863) (lf 3309863))) (node (node (lf 1450129) (lf 85769020981276) (lf 1450129) (lf 1450129)) (node (lf 12886466718) (lf 8486529200181396406336) (lf 12886466718) (lf 12886466718)) (node (lf 130307497435301) (lf 1103490771497566246) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506533) (lf 972867685371379744) (lf 3506533) (lf 3506533))) (node (node (lf 86322065875085) (lf 9150548925446248644652) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613961) (lf 1117010363788755030) (lf 1613961) (lf 1613961)) (node (lf 16108085454) (lf 1130534361642156102) (lf 16108085454) (lf 16108085454)) (node (lf 94565113888779) (lf 855785095679164458) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079629) (lf 137998104707084) (lf 16175079629) (lf 16175079629)) (node (lf 2056429) (lf 828759097586614280) (lf 2056429) (lf 2056429)) (lf 117656804900950)))) (node (node (node (node (lf 548869) (lf 1035913683047514136) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522516036) (lf 134700106694676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023))) (node (node (lf 614411) (lf 123153758814232) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 105559156588602) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 138001460477984) (lf 14832803997) (lf 14832803997)) (node (lf 3178821) (lf 7969885233938512265236) (lf 3178821) (lf 3178821))) (node (node (lf 116558702747794) (lf 1080949679992946716) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235326147) (lf 1117004866230616140) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 1130534359763107882) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359091) (lf 828753601907441700) (lf 3359091) (lf 3359091))) (node (node (lf 14966841503) (lf 12214550582) (lf 14966841503) (lf 14966841503)) (node (lf 113263322349706) (lf 1080987064327864416) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056437) (lf 630578721601978376) (lf 2056437) (lf 2056437)) (node (lf 15301640203) (lf 999917876880851032) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1204359) (lf 14227767320) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 16643981418) (lf 3288703013) (lf 3288703013)) (node (lf 48934106488855) (lf 1103500665894404116) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 76972793446412) (lf 3244303) (lf 3244303))) (node (node (lf 7527046280383705464964) (lf 774704903854850076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16644513974) (lf 126450683035706) (lf 16644513974) (lf 16644513974)) (node (lf 123160269340830) (lf 1103475378200330276) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375445) (lf 999889283538255894) (lf 3375445) (lf 3375445))) (node (node (lf 48930482233367) (lf 819749694074175532) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295867589) (lf 9150611997831264501844) (lf 14295867589) (lf 14295867589)) (node (lf 1630363545429098538) (lf 138001461477438) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 828755801064947750) (lf 3408255) (lf 3408255))) (node (node (lf 1335331) (lf 16107044922) (lf 1335331) (lf 1335331)) (node (lf 13758931085) (lf 1130480481410842632) (lf 13758931085) (lf 13758931085)) (node (lf 2007269) (lf 101164196741128) (lf 2007269) (lf 2007269)) (lf 125351036928011))) (node (node (node (lf 2483134469) (lf 123151745237016) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 864791190053584950) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 138001460477974) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 693635708220522516) (lf 3195163) (lf 3195163))) (node (node (lf 1187857) (lf 10470015004) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 918839884214009920) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 137999715991588) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 118754235842582) (lf 3473755) (lf 3473755))) (node (node (lf 711654513434574986) (lf 864785693569187884) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14430101703) (lf 117656200626262) (lf 14430101703) (lf 14430101703)) (node (lf 69826572574799) (lf 138001460822078) (lf 69826572574799) (lf 69826572574799)) (node (lf 131950455947288) (lf 7969849215037097885734) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 6778363941) (lf 13690945612) (lf 6778363941) (lf 6778363941)) (node (lf 14966972619) (lf 1130507969201946632) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975)) (lf 1116998269764829248))) (node (node (node (lf 73735) (lf 1117009263874179096) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 1080963973643976758) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930391) (lf 1130507970409906202) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 999880487445200916) (lf 3195179) (lf 3195179))) (node (node (lf 1812127763) (lf 864776897476165660) (lf 1812127763) (lf 1812127763)) (node (lf 4362592305) (lf 1035933475868033088) (lf 4362592305) (lf 4362592305)) (node (lf 9003074083391570215076) (lf 1103500667102363686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 972868784883023904) (lf 3457383) (lf 3457383))) (node (node (lf 120956816408716) (lf 1116987273641672748) (lf 120956816408716) (lf 120956816408716)) (node (lf 1663051) (lf 1117015860944044122) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 138002266128458) (lf 62129856913457) (lf 62129856913457)) (node (lf 1105978) (lf 855785096081817648) (lf 1105978) (lf 1105978))) (node (node (lf 126456052375686) (lf 14228111444) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843345) (lf 1103472078054785036) (lf 1843345) (lf 1843345)) (node (lf 1941725) (lf 792708308187611144) (lf 1941725) (lf 1941725)) (lf 7114276875)))) (node (node (node (node (lf 286731) (lf 94561892663320) (lf 286731) (lf 286731)) (node (lf 90068884532267570048622602) (lf 136354475212896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530389) (lf 1103472078591655956) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 1663115) (lf 125352782102552) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 105560230330426) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 138001997414432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 972858890352525332) (lf 3162439) (lf 3162439))) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235375299) (lf 8486466160781729382484) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 1103489672657010736) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375481) (lf 8781397866791225835556) (lf 3375481) (lf 3375481))) (node (node (lf 35736342732825) (lf 12214681654) (lf 35736342732825) (lf 35736342732825)) (node (lf 182524098199564) (lf 9150621013826612281444) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439)) (node (lf 868363) (lf 1071964470836527172) (lf 868363) (lf 868363)))) (node (node (node (lf 1335435) (lf 15301640216) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 16644030584) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311441748167) (lf 137998642249748) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178773) (lf 7969687071156861091852) (lf 3178773) (lf 3178773))) (node (node (lf 647215) (lf 10469457948) (lf 647215) (lf 647215)) (node (lf 4228341803) (lf 125351439925306) (lf 4228341803) (lf 4228341803)) (node (lf 1843297) (lf 134702523777060) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 891803990382395414) (lf 3490133) (lf 3490133))) (node (node (lf 48929945329673) (lf 8486322023603420708908) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369543813) (lf 9150621005030519259220) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 134704671424600) (lf 16175177957) (lf 16175177957)) (node (lf 85771235328007) (lf 7969786164642314584102) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 137997836271624) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 74773770190856) (lf 8121147495) (lf 8121147495)) (lf 131948912001035))) (node (node (node (lf 4630814725) (lf 105559156588568) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 864791191127326774) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 138003608223766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 101165002047508) (lf 3178785) (lf 3178785))) (node (node (lf 2214731785) (lf 819740900128636956) (lf 2214731785) (lf 2214731785)) (node (lf 35738356211759) (lf 8265105220901695832128) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 101165404782618) (lf 3375457) (lf 3375457))) (node (node (lf 86871821664394) (lf 918828890439909420) (lf 86871821664394) (lf 86871821664394)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324271) (lf 1130525565414785092) (lf 69826438324271) (lf 69826438324271)) (node (lf 8455913483) (lf 8191246172719034187814) (lf 8455913483) (lf 8455913483))) (node (node (lf 94569074278532) (lf 13691076684) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264484952) (lf 6272640657369000624136) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 963886877550231636))) (node (node (node (lf 1122439) (lf 117654858416152) (lf 1122439) (lf 1122439)) (node (lf 131954281685164) (lf 8855446061760190873654) (lf 131954281685164) (lf 131954281685164)) (node (lf 16711885013) (lf 1130525562596212762) (lf 16711885013) (lf 16711885013)) (node (lf 3326251) (lf 7969732111551181389844) (lf 3326251) (lf 3326251))) (node (node (lf 12013756563) (lf 7896161312436369653788) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1116998269160849472) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 137999850209318) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457387) (lf 96764002959392) (lf 3457387) (lf 3457387))) (node (node (lf 2214846491) (lf 1035922479409578028) (lf 2214846491) (lf 2214846491)) (node (lf 58829040083011) (lf 1080990361923141722) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175194349) (lf 1130534362850115672) (lf 16175194349) (lf 16175194349)) (node (lf 12885426187) (lf 891817192172601406) (lf 12885426187) (lf 12885426187))) (node (node (lf 7046750245) (lf 126458199326806) (lf 7046750245) (lf 7046750245)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 101164197412872) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 9329164378)))) (node (node (node (node (lf 548899) (lf 1008900880973791256) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 131956697071716) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406084) (lf 1130500273425743892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 81000833945388945089052676) (lf 8456585240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974287311026) (lf 112156226453562) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 69825498701855) (lf 138003205521440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293511) (lf 91262015504406) (lf 3293511) (lf 3293511))) (node (node (lf 84023517438318590189256710) (lf 11543461932) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11953940565911115702338) (lf 1008922871206723668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7584161895) (lf 1103500667773452336) (lf 7584161895) (lf 7584161895)) (node (lf 3473785) (lf 792723701350400036) (lf 3473785) (lf 3473785))) (node (node (lf 35736342700049) (lf 13690830906) (lf 35736342700049) (lf 35736342700049)) (node (lf 14832738507) (lf 1080990361923174502) (lf 14832738507) (lf 14832738507)) (node (lf 2056419) (lf 7305577260705321746440) (lf 2056419) (lf 2056419)) (node (lf 1106046) (lf 999907975907491910) (lf 1106046) (lf 1106046)))) (node (node (node (lf 1597603) (lf 16643981336) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1035927976698921014) (lf 130304007577765) (lf 130304007577765)) (node (lf 999917878962176198) (lf 16844587030) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162391) (lf 972854491231813644) (lf 3162391) (lf 3162391))) (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 126452293746746) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556769312) (lf 1103489671851704356) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490135) (lf 972874282441244694) (lf 3490135) (lf 3490135))) (node (node (lf 32437539397651) (lf 864785690750566444) (lf 32437539397651) (lf 32437539397651)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 16845832296) (lf 15906676909) (lf 15906676909)) (node (lf 1105944) (lf 855785095410728998) (lf 1105944) (lf 1105944))) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 1130493675550572552) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 101164196823048) (lf 8523800663) (lf 8523800663)) (lf 918839886160166976))) (node (node (node (lf 13221568645) (lf 1116998268757737496) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 8486457137089800208438) (lf 7449600047) (lf 7449600047)) (node (lf 12691792317210438565912) (lf 137999044313114) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293473) (lf 6125012668180596998164) (lf 3293473) (lf 3293473))) (node (node (lf 11879456909) (lf 819740901202378780) (lf 11879456909) (lf 11879456909)) (node (lf 96114251527134608588390430) (lf 105560230543424) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603338648727339076) (lf 138001058676774) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3514795) (lf 972878684917268506) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 9150539918246993887276) (lf 2214830107) (lf 2214830107)) (node (lf 1777863) (lf 1026938371241181270) (lf 1777863) (lf 1777863)) (node (lf 132507192058063) (lf 1130525565549002822) (lf 132507192058063) (lf 132507192058063)) (node (lf 85771235835932) (lf 8781623047872106397734) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 1974479) (lf 137997836943368) (lf 1974479) (lf 1974479)) (node (lf 136905708437720) (lf 7969741112153366380552) (lf 136905708437720) (lf 136905708437720)) (lf 117656804606038))) (node (node (node (lf 1677795333) (lf 7114276888) (lf 1677795333) (lf 1677795333)) (node (lf 3959873587) (lf 8855473083357955145782) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 137999715434528) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522871) (lf 7010510426915794632724) (lf 3522871) (lf 3522871))) (node (node (lf 46731190542357) (lf 963856090620674076) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953518256) (lf 9150539935839179931724) (lf 12953518256) (lf 12953518256)) (node (lf 108203214782563847118798886) (lf 138001058709546) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 122058139484192) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 1116987273641803820) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 131949851967578) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 134706147213416) (lf 132507124990128) (lf 132507124990128)) (node (lf 14362001415) (lf 104465953521726) (lf 14362001415) (lf 14362001415))) (node (node (lf 3288637449) (lf 14362329174) (lf 3288637449) (lf 3288637449)) (node (lf 14430150867) (lf 1130507969470382092) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139)) (lf 126452897923174))))) (node (node (node (node (node (lf 90117) (lf 10469212184) (lf 90117) (lf 90117)) (node (lf 1333122666856742920) (lf 16107044954) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1744981) (lf 134699570495500) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 999873891047030792) (lf 3293443) (lf 3293443))) (node (node (lf 106507) (lf 123152416636952) (lf 106507) (lf 106507)) (node (lf 100067571941522) (lf 1116992771602710582) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305037) (lf 134701985955872) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 855785094202769428) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 9150593952646429409308) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 9150593979034708475980) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1130522265135022122) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441009) (lf 122052770775072) (lf 3441009) (lf 3441009))) (node (node (lf 6375858207) (lf 112162400469046) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 1035951068054077536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 6124949611188743929864) (lf 679987) (lf 679987)) (node (lf 737291) (lf 1071965575314260038) (lf 737291) (lf 737291)))) (node (node (node (lf 1335429) (lf 475160) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 666609717644263436) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 774704901707366428) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886417590) (lf 1035944469373550650) (lf 12886417590) (lf 12886417590)) (node (lf 123710025162911) (lf 138004682096672) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375437) (lf 747687700647411734) (lf 3375437) (lf 3375437))) (node (node (lf 13745439023113) (lf 131952938975276) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543875) (lf 9150593983432754987092) (lf 15369543875) (lf 15369543875)) (node (lf 8121098345) (lf 138000521297968) (lf 8121098345) (lf 8121098345)) (node (lf 3416479) (lf 972867686445547556) (lf 3416479) (lf 3416479))) (node (node (lf 87046201075363972919820304) (lf 15301640250) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 121509793849485) (lf 1117024657037197418) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 738665108095549448) (lf 1728691) (lf 1728691)) (node (lf 963870384875814966) (lf 999917871512141912) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 2483101701) (lf 100064014286872) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 7527136373262611120182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 134701985955862) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 747674510937079820) (lf 3326231) (lf 3326231))) (node (node (lf 1695879) (lf 10469851164) (lf 1695879) (lf 1695879)) (node (lf 532525) (lf 136347898544186) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 1103500666968145956) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 12348882966) (lf 3359067) (lf 3359067))) (node (node (lf 85232590831888008332066826) (lf 94566456180780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504854511622) (lf 117654858448982) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826572574827) (lf 1130522266477199422) (lf 69826572574827) (lf 69826572574827)) (node (lf 117656804573208) (lf 999900283486847014) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 8338730055520019054755) (lf 12885934144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827023) (lf 1130500272620437512) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 6493992579054663139336) (lf 16712130791) (lf 16712130791)) (lf 1035933476472012864))) (node (node (node (lf 13221666949) (lf 1026937269984591896) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 9150548930943806783542) (lf 4362477585) (lf 4362477585)) (node (lf 14564384981) (lf 1103478676064174106) (lf 14564384981) (lf 14564384981)) (node (lf 3408169) (lf 101165002129428) (lf 3408169) (lf 3408169))) (node (node (lf 1204243) (lf 864776896402423836) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 1026926275271098432) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820260036) (lf 1130512369261789222) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359079) (lf 90166933094432) (lf 3359079) (lf 3359079))) (node (node (lf 121506572181645) (lf 963864886713696300) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564237449) (lf 1026943867054456922) (lf 14564237449) (lf 14564237449)) (node (lf 131957436235982) (lf 1130522267282505802) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116987274916986924) (lf 101166479114282) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 100066766635142) (lf 14227947604) (lf 100066766635142) (lf 100066766635142)) (node (lf 15101173905) (lf 1130488178260787212) (lf 15101173905) (lf 15101173905)) (node (lf 2056413) (lf 7305703361494888349704) (lf 2056413) (lf 2056413)) (lf 126452897726554)))) (node (node (node (node (lf 286727) (lf 1080949679992307736) (lf 286727) (lf 286727)) (node (lf 58827831894059) (lf 126458870415456) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531272257522515988) (lf 137998641578004) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 666609712812425228) (lf 3514795) (lf 3514795))) (node (node (lf 1155211) (lf 1035953265466703896) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 1008911876090232890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832738461) (lf 134703328296992) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 8191246162823429537812) (lf 3195205) (lf 3195205))) (node (node (lf 116558232961156) (lf 85770363551772) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 963886874530332756) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 138001058758704) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391859) (lf 7305658340891777351716) (lf 3391859) (lf 3391859))) (node (node (lf 122058542669978) (lf 123157516910646) (lf 122058542669978) (lf 122058542669978)) (node (lf 1679437) (lf 1117015861346893920) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 666607513118081032) (lf 2007267) (lf 2007267)) (node (lf 15436144742) (lf 118759604682840) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1335431) (lf 14362001432) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1032298) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 1103503964429336596) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 6125012663782550487052) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980976582794) (lf 8855211860285916020764) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 7114276922) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 1130496975964553252) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391829) (lf 90166933094422) (lf 3391829) (lf 3391829))) (node (node (lf 48929945346057) (lf 7527091331768779194412) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369609413) (lf 1026937271729553492) (lf 15369609413) (lf 15369609413)) (node (lf 1630363545428901930) (lf 138001998348358) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441023) (lf 765703203097755686) (lf 3441023) (lf 3441023))) (node (node (lf 2885984291) (lf 16643981370) (lf 2885984291) (lf 2885984291)) (node (lf 14832738445) (lf 1103463281693196296) (lf 14832738445) (lf 14832738445)) (node (lf 2007253) (lf 855758700152012808) (lf 2007253) (lf 2007253)) (lf 7114014727))) (node (node (node (lf 4630618117) (lf 125351036928024) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 8265006136212335362102) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 138001997414422) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 81366008119316) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 819740897981153308) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 8855355995265201438784) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 1103512761596231716) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 122052770775062) (lf 3490139) (lf 3490139))) (node (node (lf 711654513434574986) (lf 864785694911365164) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 69826438324327) (lf 1130534361105285182) (lf 69826438324327) (lf 69826438324327)) (node (lf 136348502523928) (lf 855775195645329446) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 10773348923200854310916) (lf 123158993305676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 1130511267736879112) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 8191093033839028895752) (lf 16577781943) (lf 16577781943)) (lf 105562176995392))) (node (node (node (lf 188423) (lf 116556688949272) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 100064014581814) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885015) (lf 1130511268944838682) (lf 16711885015) (lf 16711885015)) (node (lf 3244331) (lf 81370840039444) (lf 3244331) (lf 3244331))) (node (node (lf 10403094675) (lf 9150449837458353291292) (lf 10403094675) (lf 10403094675)) (node (lf 4362592289) (lf 1080969471202246720) (lf 4362592289) (lf 4362592289)) (node (lf 1099008066820014244) (lf 1130522264866586662) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359083) (lf 999890383049900064) (lf 3359083) (lf 3359083))) (node (node (lf 990878240020267148) (lf 8486511174787770613804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081294923) (lf 1035953265466703962) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723713640) (lf 1130534361910591562) (lf 202317723713640) (lf 202317723713640)) (node (lf 475147) (lf 972878686393663536) (lf 475147) (lf 475147))) (node (node (lf 1035927981061849222) (lf 14362034262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1974417) (lf 1130493675819008012) (lf 1974417) (lf 1974417)) (node (lf 137455329968348) (lf 855785093397463048) (lf 137455329968348) (lf 137455329968348)) (lf 9329000538)))) (node (node (node (node (lf 548875) (lf 954857684640038936) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 15033417824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 1130493676355878932) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529))) (node (node (lf 1155085) (lf 1080990361923141656) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 1080969471201902650) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 134703730999328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 999880488116797460) (lf 3211591) (lf 3211591))) (node (node (lf 47830836387863) (lf 112161729380396) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 8855401042256591503444) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1130512369932877872) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408249) (lf 828759099465662500) (lf 3408249) (lf 3408249))) (node (node (lf 53328528777241) (lf 131953610063926) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495237412451287052) (lf 1035953267077333092) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651)) (node (lf 1138794) (lf 8191327255104513048646) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1597579) (lf 15435874328) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 864791188308705334) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 1103512760522489876) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195157) (lf 747674506507845644) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723245044590002182) (lf 105563585773596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228341787) (lf 125352782102586) (lf 4228341787) (lf 4228341787)) (node (lf 53332690018337) (lf 138001058660388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 972868784883023894) (lf 3539285) (lf 3539285))) (node (node (lf 48930482233353) (lf 819749697295401004) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377247941) (lf 1035944470984310868) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 138003206307928) (lf 16175177933) (lf 16175177933)) (node (lf 85770966892568) (lf 8191147093527231856678) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 738665108095631368) (lf 8121147479) (lf 8121147479)) (lf 9060728890))) (node (node (node (lf 9463472261) (lf 1035933474257109016) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 16442523670) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211553) (lf 972858889278242836) (lf 3211553) (lf 3211553))) (node (node (lf 3288473609) (lf 8264961085922410414108) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 8412679173491640680512) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 1103478676869480486) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408225) (lf 891797393312579610) (lf 3408225) (lf 3408225))) (node (node (lf 1286173) (lf 7896161321232462676012) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 9150593984532266614870) (lf 1630405) (lf 1630405)) (node (lf 110620845065368920025317422) (lf 134703328591940) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9329164312) (lf 891803992664358950) (lf 9329164312) (lf 9329164312))) (node (node (lf 125355869642914) (lf 131955086458956) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695949) (lf 1130522262853320712) (lf 1695949) (lf 1695949)) (node (lf 206716307161192) (lf 6494001586253917896712) (lf 206716307161192) (lf 206716307161192)) (lf 1035944471588290644))) (node (node (node (lf 1368199) (lf 1117010363385823256) (lf 1368199) (lf 1368199)) (node (lf 131953275011216) (lf 1008906380545622070) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711950553) (lf 137999044902938) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 738671709728833556) (lf 3309873) (lf 3309873))) (node (node (lf 14161240211) (lf 954848888949997596) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272048) (lf 7896161338824648720460) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273252903) (lf 1103512761730449446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506539) (lf 104465953177632) (lf 3506539) (lf 3506539))) (node (node (lf 2214846487) (lf 8855473077860397006892) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 126452293746778) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192107185) (lf 134705073422430) (lf 132507192107185) (lf 132507192107185)) (node (lf 13690830859) (lf 909831590682116158) (lf 13690830859) (lf 13690830859))) (node (node (lf 3288653833) (lf 14362165334) (lf 3288653833) (lf 3288653833)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 1071957875511640072) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 123152416636939)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476942986) (lf 136354743648356) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834406036) (lf 134702523645972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765))) (node (node (lf 81000834017446539126980612) (lf 1117024657037197336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107986675685277862) (lf 1035940071326974010) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825364451415) (lf 138003608223776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 12348293142) (lf 3342663) (lf 3342663))) (node (node (lf 84023517546404981246148614) (lf 123156845821996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11953868503918561476612) (lf 1117009263874228308) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8121032807) (lf 1130522265537675312) (lf 8121032807) (lf 8121032807)) (node (lf 3506553) (lf 855785095276511268) (lf 3506553) (lf 3506553))) (node (node (lf 53328528744465) (lf 14227767354) (lf 53328528744465) (lf 53328528744465)) (node (lf 15906480331) (lf 1117019159479009382) (lf 15906480331) (lf 15906480331)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403)) (node (lf 1032203) (lf 8781650087062056714310) (lf 1032203) (lf 1032203)))) (node (node (node (lf 7158066364012550996100) (lf 1032216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 100062672142390) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568621101266) (lf 134701180551190) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211543) (lf 6125057699778824273932) (lf 3211543) (lf 3211543))) (node (node (lf 1695889) (lf 10469720092) (lf 1695889) (lf 1695889)) (node (lf 11584834533905444192282) (lf 131948912394298) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321437) (lf 1130511269615927332) (lf 15101321437) (lf 15101321437)) (node (lf 3178841) (lf 104465953177622) (lf 3178841) (lf 3178841))) (node (node (lf 50029725442067) (lf 94564040261676) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 1080980467258097748) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 138004682702958) (lf 15906480301) (lf 15906480301)) (node (lf 1138712) (lf 882806693175001126) (lf 1138712) (lf 1138712))) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1103473177297993736) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 972852292208558088) (lf 8523800631) (lf 8523800631)) (lf 954868683179196480))) (node (node (node (lf 10000375941) (lf 105561572507672) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495457816) (lf 1103472078994309146) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227941) (lf 828747003763834900) (lf 3227941) (lf 3227941))) (node (node (lf 1187981) (lf 864776894657544220) (lf 1187981) (lf 1187981)) (node (lf 96114251522628260181950494) (lf 1080969471202115648) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727339044) (lf 1130507971215212582) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391845) (lf 999900282681540634) (lf 3391845) (lf 3391845))) (node (node (lf 15944730714125) (lf 963864884297777196) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630345) (lf 1035945570495938646) (lf 1630345) (lf 1630345)) (node (lf 131957436235982) (lf 134703462809670) (lf 131957436235982) (lf 131957436235982)) (node (lf 11543085067) (lf 999890383721447462) (lf 11543085067) (lf 11543085067))) (node (node (lf 3691307043) (lf 14227816532) (lf 3691307043) (lf 3691307043)) (node (lf 1843405) (lf 1130534357481406472) (lf 1843405) (lf 1843405)) (node (lf 136905708437688) (lf 8191102041038283653128) (lf 136905708437688) (lf 136905708437688)) (lf 1035945571099918422))) (node (node (node (lf 1677860873) (lf 136347495645208) (lf 1677860873) (lf 1677860873)) (node (lf 3691405347) (lf 1035927978309894198) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 134701314785312) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 7969741118750436147220) (lf 3391803) (lf 3391803))) (node (node (lf 10182728842672787832836) (lf 1008892084881145884) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 954875279644983372) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118569510) (lf 1130507971483648042) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3309935) (lf 12348882976) (lf 3309935) (lf 3309935))) (node (node (lf 4228112411) (lf 94566456573996) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 136347898544218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 138004682096744) (lf 974947) (lf 974947)) (node (lf 14362402902) (lf 1071961177267748926) (lf 14362402902) (lf 14362402902))) (node (node (lf 7046832165) (lf 15033172058) (lf 7046832165) (lf 7046832165)) (node (lf 14295916739) (lf 1103489670241091596) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 891787499989942280) (lf 3219847) (lf 3219847)) (lf 126452293746699))))) (node (node (node (node (node (lf 155653) (lf 963856087935844376) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 16643981402) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 137998105378828) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 1071931485487693832) (lf 3318163) (lf 3318163))) (node (node (lf 221195) (lf 1080987063388209176) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 918839882200645690) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 138000520839200) (lf 15101304989) (lf 15101304989)) (node (lf 3506497) (lf 972878684514615316) (lf 3506497) (lf 3506497))) (node (node (lf 85771907383428) (lf 1008892086894460956) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 1026932873683042380) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 1130525563669954602) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457393) (lf 130849266532384) (lf 3457393) (lf 3457393))) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (node (lf 113263389532298) (lf 1080987063388291168) (lf 113263389532298) (lf 113263389532298)) (node (lf 1666396739890462770) (lf 6493884492663606050824) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 15033491552) (lf 972888582535184458) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1597573) (lf 12885426200) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 15436071014) (lf 3020251173) (lf 3020251173)) (node (lf 52232775721031) (lf 1130512368053829652) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383))) (node (node (lf 6346382602072256233604) (lf 7084324429206577840156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136352328261814) (lf 117654858416186) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269340878) (lf 1103473179177041956) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391821) (lf 792723697592205334) (lf 3391821) (lf 3391821))) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289283) (lf 1008922873220038740) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 8781623046772594769956) (lf 3359103) (lf 3359103))) (node (node (lf 87046201075363972919787536) (lf 15435874362) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 130305886871693) (lf 136347898544234) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 747672307484508168) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 6040272907) (lf 1071975465952804952) (lf 6040272907) (lf 6040272907)))) (node (node (node (lf 4630585349) (lf 105557411708952) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 7822284278442500816950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 138000520839190) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522841) (lf 792710507210866700) (lf 3522841) (lf 3522841))) (node (node (lf 1695903) (lf 131951865233436) (lf 1695903) (lf 1695903)) (node (lf 532509) (lf 7896125303430559924288) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 107759119400982) (lf 3391835) (lf 3391835))) (node (node (lf 85232590957989897477251082) (lf 7896071249239915102252) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217821735768159698950) (lf 1080981565830021206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929871) (lf 1130525565012131902) (lf 62129856929871) (lf 62129856929871)) (node (lf 125353386082328) (lf 101166210678822) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 1958095) (lf 134702523547656) (lf 1958095) (lf 1958095)) (node (lf 16712130775) (lf 828752500516749320) (lf 16712130775) (lf 16712130775)) (lf 1080969472745799744))) (node (node (node (lf 13221798021) (lf 1035944469373550616) (lf 13221798021) (lf 13221798021)) (node (lf 7583834161) (lf 1035927976699183158) (lf 7583834161) (lf 7583834161)) (node (lf 136903762043093) (lf 1130500273828397082) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457321) (lf 891794094777696276) (lf 3457321) (lf 3457321))) (node (node (lf 1543675923) (lf 8412580074508629049372) (lf 1543675923) (lf 1543675923)) (node (lf 12819284126) (lf 8855464081656258527296) (lf 12819284126) (lf 12819284126)) (node (lf 1099008066820260004) (lf 1103492970520854566) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408231) (lf 792724797103849504) (lf 3408231) (lf 3408231))) (node (node (lf 86321998758028) (lf 1035922479141044268) (lf 86321998758028) (lf 86321998758028)) (node (lf 1777801) (lf 1035951066443415642) (lf 1777801) (lf 1777801)) (node (lf 16040902862) (lf 1130525565817438282) (lf 16040902862) (lf 16040902862)) (node (lf 12214919222) (lf 972870984980430890) (lf 12214919222) (lf 12214919222))) (node (node (lf 126455045701766) (lf 131955623329876) (lf 126455045701766) (lf 126455045701766)) (node (lf 16174915729) (lf 134699569905676) (lf 16174915729) (lf 16174915729)) (node (lf 2007277) (lf 7969786148149640167432) (lf 2007277) (lf 2007277)) (lf 126453166162010)))) (node (node (node (node (lf 548871) (lf 1116978477548142616) (lf 548871) (lf 548871)) (node (lf 90067113590792198824411146) (lf 15033253984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237843) (lf 1130488178797658132) (lf 121510599237843) (lf 121510599237843)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 1080989262411497496) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 1026926274868150330) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 138001863180320) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 891794097059708948) (lf 3227973) (lf 3227973))) (node (node (lf 954848892909928580) (lf 100067101294636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 8265105231896812109908) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 1103486374122078256) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424627) (lf 7969741127546529169444) (lf 3424627) (lf 3424627))) (node (node (lf 53328528793629) (lf 125356540198966) (lf 53328528793629) (lf 53328528793629)) (node (lf 42336231399437) (lf 1035953265735155812) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 666607513789169672) (lf 2007251) (lf 2007251)) (node (lf 15435874315) (lf 1071975470918910040) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1597575) (lf 737304) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 1130525562193559572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455))) (node (node (lf 385041) (lf 774704906270769180) (lf 385041) (lf 385041)) (node (lf 16644571321) (lf 8456454202) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926440472734) (lf 1103478676735262756) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424597) (lf 792724797103849494) (lf 3424597) (lf 3424597))) (node (node (lf 18143619751945) (lf 7822239236948668891180) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369674949) (lf 1035944469642133588) (lf 15369674949) (lf 15369674949)) (node (lf 1630361895557480490) (lf 134703731900490) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506559) (lf 828759099599880230) (lf 3506559) (lf 3506559))) (node (node (lf 2886000675) (lf 1032250) (lf 2886000675) (lf 2886000675)) (node (lf 15906480269) (lf 1130484879457419272) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 972852292208476168) (lf 2023543) (lf 2023543)) (lf 9060565050))) (node (node (node (lf 2483200005) (lf 7114014744) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 8412580088802280210486) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 138002265882646) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 738671705165316116) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 7822239228152575868956) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244527) (lf 918839885556187200) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 130849266532374) (lf 3277151) (lf 3277151))) (node (node (lf 86871888846986) (lf 8486421102795223040044) (lf 86871888846986) (lf 86871888846986)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 61030076833871) (lf 1130514570298343492) (lf 61030076833871) (lf 61030076833871)) (node (lf 136348770959384) (lf 882796793409601574) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 125905692565667) (lf 125358016593996) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 1130512367248523272) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 738665112659066888) (lf 16577650871) (lf 16577650871)) (lf 112157300195339))) (node (node (node (lf 319495) (lf 1008923970718318616) (lf 319495) (lf 319495)) (node (lf 132503030833297) (lf 8412724203990356328502) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272277) (lf 1130512368456482842) (lf 15101272277) (lf 15101272277)) (node (lf 3260715) (lf 7010501419716539875348) (lf 3260715) (lf 3260715))) (node (node (lf 12013707411) (lf 864776898818342940) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 105561572851776) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 91266444738592) (lf 3391851) (lf 3391851))) (node (node (lf 120956816359564) (lf 9150593961442522431532) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829174317131) (lf 125352782102618) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657386792662138928) (lf 1130525566756962392) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 1138746) (lf 101166881767472) (lf 1138746) (lf 1138746))) (node (node (lf 3288653861) (lf 123159664394326) (lf 3288653861) (lf 3288653861)) (node (lf 16175079569) (lf 1103473177566429196) (lf 16175079569) (lf 16175079569)) (node (lf 69826438225983) (lf 972878683709308936) (lf 69826438225983) (lf 69826438225983)) (lf 9060728922)))) (node (node (node (node (lf 286739) (lf 963864884028997656) (lf 286739) (lf 286739)) (node (lf 94569476931722) (lf 126459138850916) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307415701) (lf 1130494775867523092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 828743704692031500) (lf 3227913) (lf 3227913))) (node (node (lf 42334217805837) (lf 126452293746712) (lf 42334217805837) (lf 42334217805837)) (node (lf 855785096552530086) (lf 1116998268757737530) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 69825498701911) (lf 138002265882656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 1071938082557460500) (lf 3227975) (lf 3227975))) (node (node (lf 47832447000599) (lf 116559775957036) (lf 47832447000599) (lf 47832447000599)) (node (lf 55530505150531) (lf 9150548947436481200212) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047274597) (lf 1103492971191943216) (lf 7047274597) (lf 7047274597)) (node (lf 3424633) (lf 7305703376888051138596) (lf 3424633) (lf 3424633))) (node (node (lf 53328528777233) (lf 12214845494) (lf 53328528777233) (lf 53328528777233)) (node (lf 182524098150412) (lf 125352782151780) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635)) (node (lf 16644104312) (lf 972886378143219782) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1335443) (lf 868376) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 100061598400566) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804250415303) (lf 1130534358286712852) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 101164465258508) (lf 3227925) (lf 3227925))) (node (node (lf 1187979) (lf 112160655638556) (lf 1187979) (lf 1187979)) (node (lf 3959775259) (lf 126450951569466) (lf 3959775259) (lf 3959775259)) (node (lf 193520556818520) (lf 1103486373316771876) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359063) (lf 999890383049900054) (lf 3359063) (lf 3359063))) (node (node (lf 10330573015638421454868) (lf 8855256905078282829868) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 117111747289221) (lf 1080980466318524500) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 138003608961118) (lf 16175177901) (lf 16175177901)) (node (lf 85771235328024) (lf 792724800862027814) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 12013838499) (lf 12885639232) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 137997836353544) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 747672307484590088) (lf 8121147447) (lf 8121147447)) (lf 8456192011))) (node (node (node (lf 10000343173) (lf 105560230330392) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 864791192469504054) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 16845176854) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 999880487445118996) (lf 3244321) (lf 3244321))) (node (node (lf 3288604689) (lf 8412535038512355262492) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 8486466149786613104704) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 972862187813208090) (lf 3440993) (lf 3440993))) (node (node (lf 18143888236565) (lf 8265096202707324796972) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564253893) (lf 1008923972731666518) (lf 14564253893) (lf 14564253893)) (node (lf 110621361578709332567638062) (lf 1130534361507938372) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 10470088732) (lf 8191327237512327004198) (lf 10470088732) (lf 10470088732))) (node (node (lf 125355399856260) (lf 136353133035596) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101190349) (lf 1130525561388253192) (lf 15101190349) (lf 15101190349)) (node (lf 206716307161176) (lf 828753600028393480) (lf 206716307161176) (lf 206716307161176)) (lf 116555346771979))) (node (node (node (lf 1630343) (lf 117656200593432) (lf 1630343) (lf 1630343)) (node (lf 1080969475564863632) (lf 1026920779055136822) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1117015867454570708) (lf 1130534358689366042) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3359031) (lf 6494001592850987663380) (lf 3359031) (lf 3359031))) (node (node (lf 945853788618653843) (lf 963856088204754972) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12953567416) (lf 8265096220299510841420) (lf 12953567416) (lf 12953567416)) (node (lf 61029808136231) (lf 1130534359494672422) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211631) (lf 111063023042592) (lf 3211631) (lf 3211631))) (node (node (lf 4228128799) (lf 1035922480751755308) (lf 4228128799) (lf 4228128799)) (node (lf 58829979639883) (lf 131948912394330) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194289) (lf 138003608305758) (lf 16175194289) (lf 16175194289)) (node (lf 14228185172) (lf 972881985465417790) (lf 14228185172) (lf 14228185172))) (node (node (lf 7046832167) (lf 131955757547606) (lf 7046832167) (lf 7046832167)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 882780300735184904) (lf 3162371) (lf 3162371)) (lf 123154363039840)))) (node (node (node (node (lf 1106053) (lf 1116987273641295896) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 15301853284) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 138001058529300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 95118293082253) (lf 136347898544152) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287311014) (lf 112157300195386) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 105785658228184424664121374) (lf 16442523680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 118753161642006) (lf 3195211) (lf 3195211))) (node (node (lf 84023517546408279848181766) (lf 125355869110316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953940561512599404548) (lf 8412724220483030745172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 1103503966308384816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539321) (lf 101166076461092) (lf 3539321) (lf 3539321))) (node (node (lf 53330676293657) (lf 14362001466) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980237) (lf 9150666050922397696102) (lf 13758980237) (lf 13758980237)) (node (lf 2056371) (lf 8191020976244990836744) (lf 2056371) (lf 2056371)) (node (lf 100064886734902) (lf 972888577166475338) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 1089541) (lf 100059450884120) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1080963973643714614) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108004270019068102) (lf 137999715434518) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227927) (lf 738667311682322444) (lf 3227927) (lf 3227927))) (node (node (lf 1302667) (lf 123155772080156) (lf 1302667) (lf 1302667)) (node (lf 532539) (lf 8456585274) (lf 532539) (lf 532539)) (node (lf 15101321433) (lf 1130512369127571492) (lf 15101321433) (lf 15101321433)) (node (lf 3227993) (lf 111063023042582) (lf 3227993) (lf 3227993))) (node (node (lf 50031738724379) (lf 1035922479140782124) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512300269574) (lf 1008923970718351446) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080994217999302828) (lf 1130511271360757822) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 100064618266648) (lf 891813892429758502) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 15235080355) (lf 12885770304) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 1130494775062216712) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 999873890375434248) (lf 7986798679) (lf 7986798679)) (lf 963875882433953856))) (node (node (node (lf 11074117765) (lf 1117004865827602456) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 954863185017077814) (lf 4362477615) (lf 4362477615)) (node (lf 12691900407449987498008) (lf 1130493676758532122) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3227943) (lf 7305604288900155785236) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 918820090991296540) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 105561572720704) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603336999258325028) (lf 1103489671985922086) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 747687700647411744) (lf 3424613) (lf 3424613))) (node (node (lf 18143888187405) (lf 8265105209906579554348) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564253833) (lf 117656200757334) (lf 14564253833) (lf 14564253833)) (node (lf 16108085478) (lf 138001997692998) (lf 16108085478) (lf 16108085478)) (node (lf 11543863340) (lf 8781650069469870669862) (lf 11543863340) (lf 11543863340))) (node (node (lf 6912663591) (lf 123159530176596) (lf 6912663591) (lf 6912663591)) (node (lf 1974477) (lf 1103463281961631756) (lf 1974477) (lf 1974477)) (node (lf 1121531563521802424) (lf 747672311913824264) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035945568885194763))) (node (node (node (lf 9739988966106397196292) (lf 8456454168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691405331) (lf 1080963973644107830) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224209946) (lf 137999849668640) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244351) (lf 8191102047635353419796) (lf 3244351) (lf 3244351))) (node (node (lf 83418980732527781374738436) (lf 85769021243420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4765294659) (lf 8265105227498765598796) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1130511270018580522) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 107759119400992) (lf 3342703) (lf 3342703))) (node (node (lf 6375596059) (lf 1080958477025542188) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918090) (lf 8486529217773582450784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 5460866824533992112136) (lf 974931) (lf 974931)) (node (lf 14362001419) (lf 972885284000301124) (lf 14362001419) (lf 14362001419))) (node (node (lf 7046733833) (lf 15301640282) (lf 7046733833) (lf 7046733833)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7969903241739952013320) (lf 3227907) (lf 3227907)) (lf 8456585227))))) (node (node (node (node (node (lf 286725) (lf 1026906483658555416) (lf 286725) (lf 286725)) (node (lf 58827026571307) (lf 1032282) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 666609712141336588) (lf 3449251) (lf 3449251))) (node (node (lf 352267) (lf 1117015860944044056) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 963875879145439290) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 16845832224) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 101165002719252) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 1035913683316555804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161584323) (lf 9150666036628746534988) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 138000118644778) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3482023) (lf 6494001601647080685604) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (node (lf 112163810721930) (lf 123153758896224) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 7969624018563054534664) (lf 2023669) (lf 2023669)) (node (lf 15033171979) (lf 111063023288394) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1138823) (lf 13690830872) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 16107044970) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 1130514567077117972) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 747674506507763724) (lf 3211535) (lf 3211535))) (node (node (lf 7526974222789667537028) (lf 7895981168451274506268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328261814) (lf 117656200593466) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926440472734) (lf 1130494776941264932) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457357) (lf 972867685371379734) (lf 3457357) (lf 3457357))) (node (node (lf 18143619768329) (lf 11543756844) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 134702926594110) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 1071946878650482724) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972785569808) (lf 868410) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15906480325) (lf 1117024657439916144) (lf 15906480325) (lf 15906480325)) (node (lf 2040053) (lf 792708304429301768) (lf 2040053) (lf 2040053)) (node (lf 9328869434) (lf 1071978764487688286) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 1409392645) (lf 6040272920) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 7896071254737473241142) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 16845832214) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 1071933684510949388) (lf 3162395) (lf 3162395))) (node (node (lf 927828394321723526) (lf 136349911810076) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 368669) (lf 8486421113790339317824) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 134701181108260) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 999917870841004054) (lf 3440987) (lf 3440987))) (node (node (lf 85232590957989897410068490) (lf 864785692495446060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503777987) (lf 1117010363385856086) (lf 15503777987) (lf 15503777987)) (node (lf 69826572574823) (lf 134702925938750) (lf 69826572574823) (lf 69826572574823)) (node (lf 126452897726488) (lf 1071957877524906022) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 6778298403) (lf 117661435084876) (lf 6778298403) (lf 6778298403)) (node (lf 13893198023) (lf 138001058430984) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7305649318299359805448) (lf 16712130743) (lf 16712130743)) (lf 1080969471201902603))) (node (node (node (lf 7231862348606289805445) (lf 1080980466318344216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91882494649641645491191824) (lf 100062672404534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272279) (lf 138001058578458) (lf 15101272279) (lf 15101272279)) (node (lf 3162411) (lf 972858889278324756) (lf 3162411) (lf 3162411))) (node (node (lf 1812111379) (lf 8486367050803601473564) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1026926276613275712) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 1130514568285077542) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424615) (lf 101166210138144) (lf 3424615) (lf 3424615))) (node (node (lf 120956816408724) (lf 94565114265644) (lf 120956816408724) (lf 120956816408724)) (node (lf 118760544960648) (lf 1080987063388209242) (lf 118760544960648) (lf 118760544960648)) (node (lf 1974385) (lf 134703731245130) (lf 1974385) (lf 1974385)) (node (lf 12214255627) (lf 999892582744703018) (lf 12214255627) (lf 12214255627))) (node (node (lf 1035927981061849222) (lf 136353669906516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1974497) (lf 137998104789004) (lf 1974497) (lf 1974497)) (node (lf 2007261) (lf 8191147077034557440008) (lf 2007261) (lf 2007261)) (lf 7114276871)))) (node (node (node (node (lf 155659) (lf 11543085080) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 131956428636256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 137998641659924) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 1400971) (lf 1117018059967332376) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 1035933474257109050) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 134703462531104) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 8191327227616722354196) (lf 3342661) (lf 3342661))) (node (node (lf 116558702747780) (lf 11543199788) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161633475) (lf 8412679184486756958292) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 747687705076613156) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793625) (lf 126456051843126) (lf 53328528793625) (lf 53328528793625)) (node (lf 182524098199620) (lf 8855473108646722584676) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007219) (lf 6051198663690790535176) (lf 2007219) (lf 2007219)) (node (lf 1106026) (lf 130854232637544) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1204363) (lf 15033171992) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 16107159664) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215052822) (lf 134700107366420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223))) (node (node (lf 647179) (lf 100066027552796) (lf 647179) (lf 647179)) (node (lf 4228341811) (lf 1035953265466703930) (lf 4228341811) (lf 4228341811)) (node (lf 122609909481630) (lf 1130500274499485732) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473749) (lf 101166210138134) (lf 3473749) (lf 3473749))) (node (node (lf 48930482233365) (lf 8264961094718503436332) (lf 48930482233365) (lf 48930482233365)) (node (lf 14295801989) (lf 8855473099850629562452) (lf 14295801989) (lf 14295801989)) (node (lf 13355938164155175485482) (lf 138002266783818) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539327) (lf 7305703377987562766374) (lf 3539327) (lf 3539327))) (node (node (lf 3422904355) (lf 112163071557696) (lf 3422904355) (lf 3422904355)) (node (lf 8707854107422429315212) (lf 134699301388296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 999873890375352328) (lf 8523817079) (lf 8523817079)) (lf 9329000506))) (node (node (node (lf 4630683653) (lf 8456192024) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 8486367065097252634678) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882073) (lf 138003205521430) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293467) (lf 747678904554274836) (lf 3293467) (lf 3293467))) (node (node (lf 3288473613) (lf 7896026204447548293148) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 954868682575216704) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 1103475378334548006) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 747682203089240090) (lf 3318163) (lf 3318163))) (node (node (lf 85772310036618) (lf 9150503889449974857772) (lf 85772310036618) (lf 85772310036618)) (node (lf 127008023109831) (lf 1008923971389489238) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438324303) (lf 1103500669115629636) (lf 69826438324303) (lf 69826438324303)) (node (lf 9060728856) (lf 7969885243834116915238) (lf 9060728856) (lf 9060728856))) (node (node (lf 125905692565637) (lf 126457528238156) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 8781388844198808289288) (lf 2039929) (lf 2039929)) (lf 112158642372619))) (node (node (node (lf 581639) (lf 1026938369496236056) (lf 581639) (lf 581639)) (node (lf 105564995944592) (lf 8486511180285328752694) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930389) (lf 1130514567479771162) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 7305649324896429572116) (lf 3309867) (lf 3309867))) (node (node (lf 14161191059) (lf 918820094346887196) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047604256) (lf 1080969472141819968) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 134701315325990) (lf 61029942616135) (lf 61029942616135)) (node (lf 3441003) (lf 972874282441244704) (lf 3441003) (lf 3441003))) (node (node (lf 1302559) (lf 1008900882987483180) (lf 1302559) (lf 1302559)) (node (lf 50032947060803) (lf 126450951569498) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723664432) (lf 134704670769240) (lf 202317723664432) (lf 202317723664432)) (node (lf 12886007872) (lf 8191327243009885143088) (lf 12886007872) (lf 12886007872))) (node (node (lf 2617548809) (lf 125358687682646) (lf 2617548809) (lf 2617548809)) (node (lf 1080987069697327248) (lf 1130494775330652172) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1720444884563640414) (lf 999900281473581064) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8456454155)))) (node (node (node (node (lf 548883) (lf 94564040146968) (lf 548883) (lf 548883)) (node (lf 11544125578) (lf 15301689444) (lf 11544125578) (lf 11544125578)) (node (lf 121510330671253) (lf 1130496974890811412) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 7010429357724455305228) (lf 3260681) (lf 3260681))) (node (node (lf 80999653353768227677749252) (lf 136347495776280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 105561572507706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 134704670638112) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260743) (lf 90162369658902) (lf 3260743) (lf 3260743))) (node (node (lf 84022336846697872777953286) (lf 117659287601196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042086981) (lf 963886876946251860) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1130514568956166192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3449251) (lf 7969786163542802956324) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 12885426234) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758980293) (lf 9150666049822886068324) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 7010429355525432049672) (lf 2023603) (lf 2023603)) (node (lf 16643981323) (lf 8781623065464292442182) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1597587) (lf 16107044888) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1026920777309962294) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571270) (lf 137999044263958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326229) (lf 891789696731185164) (lf 3326229) (lf 3326229))) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (node (lf 34638576115755) (lf 1080990361923141690) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315872) (lf 1130507971080994852) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 91266444738582) (lf 3424599) (lf 3424599))) (node (node (lf 1269787) (lf 819749698637578284) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 116556689129556) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 16443179112) (lf 15906676941) (lf 15906676941)) (node (lf 196615) (lf 8781442903887011250214) (lf 196615) (lf 196615))) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 1103472077786349576) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 792708304429383688) (lf 8523800679) (lf 8523800679)) (lf 9329164346))) (node (node (node (lf 11074084997) (lf 1080969471201902616) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 8855355989767643299894) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 138004682096662) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277089) (lf 81370839957524) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 8486322014807327686684) (lf 9731940489) (lf 9731940489)) (node (lf 96111964126363120197550110) (lf 8855401031261475225664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 134702523793446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 828753601236353050) (lf 3490145) (lf 3490145))) (node (node (lf 18143888236557) (lf 8486457131592242069548) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277897) (lf 9150611998930776129622) (lf 13356277897) (lf 13356277897)) (node (lf 110621361578709332299202606) (lf 1130514570432561222) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 10470121500) (lf 972868785957175334) (lf 10470121500) (lf 10470121500))) (node (node (lf 125355869642884) (lf 13691240524) (lf 125355869642884) (lf 125355869642884)) (node (lf 1843407) (lf 134699302060040) (lf 1843407) (lf 1843407)) (node (lf 206716307046488) (lf 7305658325498614562824) (lf 206716307046488) (lf 206716307046488)) (lf 116556688949259))) (node (node (node (lf 1122313) (lf 125351037190168) (lf 1122313) (lf 1122313)) (node (lf 131954281685136) (lf 1035927976967716918) (lf 131954281685136) (lf 131954281685136)) (node (lf 52232909840411) (lf 134701180551200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567))) (node (node (lf 1220629) (lf 8265105201110486532124) (lf 1220629) (lf 1220629)) (node (lf 12953567408) (lf 8855392030659290234956) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798918) (lf 1130500274902138922) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244399) (lf 118759604551712) (lf 3244399) (lf 3244399))) (node (node (lf 6375612447) (lf 1080958476085968940) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 8456585306) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177905) (lf 1130534363252768862) (lf 16175177905) (lf 16175177905)) (node (lf 14227767307) (lf 999903583229689918) (lf 14227767307) (lf 14227767307))) (node (node (lf 7046750217) (lf 136353804124246) (lf 7046750217) (lf 7046750217)) (node (lf 6107619411) (lf 138001058463756) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075)) (lf 125352782102539)))) (node (node (node (node (lf 1138821) (lf 94566456066072) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 15435907174) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1103486372243030036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7969660049559096819724) (lf 3244301) (lf 3244301))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974220161190) (lf 963886874261880890) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105785658223678075989245982) (lf 16845176864) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260747) (lf 122052099178518) (lf 3260747) (lf 3260747))) (node (node (lf 84023517546408279781031942) (lf 126455380754476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953940565910645915652) (lf 8486511196778003169364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161893) (lf 1130525564072607792) (lf 7584161893) (lf 7584161893)) (node (lf 3187075) (lf 7969849213937586257956) (lf 3187075) (lf 3187075))) (node (node (lf 87045020344130017658339344) (lf 737338) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130305886871749) (lf 1080990362862747750) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 666607518621007880) (lf 1859795) (lf 1859795)) (node (lf 864791193073483830) (lf 999910174930747466) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 872488965) (lf 864791188308672536) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 1116992771199549494) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568621101254) (lf 137999849668630) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3277079) (lf 6494001588452941152268) (lf 3277079) (lf 3277079))) (node (node (lf 1695883) (lf 125354795368476) (lf 1695883) (lf 1695883)) (node (lf 483373) (lf 1117024657037197370) (lf 483373) (lf 483373)) (node (lf 123709958095064) (lf 1103492970386636836) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277145) (lf 118759604551702) (lf 3277145) (lf 3277145))) (node (node (lf 50031738707987) (lf 94565114003500) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736546106338197510) (lf 1026938369496268886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1130512370872401982) (lf 1957999) (lf 1957999)) (node (lf 9328607256) (lf 909828290939273254) (lf 9328607256) (lf 9328607256))) (node (node (lf 12013887651) (lf 131954281152576) (lf 12013887651) (lf 12013887651)) (node (lf 1695947) (lf 1130496974085505032) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 74773770272776) (lf 7986798647) (lf 7986798647)) (lf 105562176700480))) (node (node (node (lf 13221601413) (lf 963886874261880856) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 8265105215404137693238) (lf 4362477613) (lf 4362477613)) (node (lf 12691900407449987481624) (lf 1130494776270176282) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260711) (lf 7969687075554907602964) (lf 3260711) (lf 3260711))) (node (node (lf 1187977) (lf 85767947239452) (lf 1187977) (lf 1187977)) (node (lf 12886466742) (lf 9150593972437638709312) (lf 12886466742) (lf 12886466742)) (node (lf 1603338648727093284) (lf 1130511269750145062) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457381) (lf 101166075904032) (lf 3457381) (lf 3457381))) (node (node (lf 2214830093) (lf 8486466138791496826924) (lf 2214830093) (lf 2214830093)) (node (lf 1777861) (lf 1080981566769725526) (lf 1777861) (lf 1777861)) (node (lf 131957436235982) (lf 1103512763877933126) (lf 131957436235982) (lf 131957436235982)) (node (lf 94567328858156) (lf 1071947978162110502) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679505) (lf 1130484879725854732) (lf 1679505) (lf 1679505)) (node (lf 136905573990584) (lf 8781397851398063046664) (lf 136905573990584) (lf 136905573990584)) (lf 117654858416139))) (node (node (node (lf 79174032212100) (lf 1026943867054456856) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388643) (lf 100064014712886) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 134701583253536) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 747678908983590932) (lf 3277119) (lf 3277119))) (node (node (lf 10182981046451145187332) (lf 85770363420700) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 5033730115) (lf 9150548943038434689100) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1130512369530224682) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375473) (lf 999917870841004064) (lf 3375473) (lf 3375473))) (node (node (lf 4228112407) (lf 12214288438) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 9150612004428334268512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 630578716099051528) (lf 811091) (lf 811091)) (node (lf 14362435670) (lf 999906881764573252) (lf 14362435670) (lf 14362435670))) (node (node (lf 7046832137) (lf 15435874394) (lf 7046832137) (lf 7046832137)) (node (lf 14430134467) (lf 1130514566540247052) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 8191327221019652587528) (lf 3252619) (lf 3252619)) (lf 136348502573176))))))
set_option maxRecDepth 524288 in
private def p33600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32832c07305ca0a3c326807f1966415668581f9178d34ee2f09063047e25e4172828f188d25e601a9037007203140c48389188a30f461b8c4d18a2087c292847712cd17662ec8c408c9b02e44bc45d9990233dc6308d051a020354126808501d200361de84770019082e2f085d90416022c32690551a7608fc831c1b9043534ee82a905f1a7535560d5808707520e746aa8d6b00a20bfc00d506185ce067a82fc2f1051e0b7a82ac64d199a082c82a8cf503de2f6c0298fd0a0bb0b9c14282dea0b30b941709019851e0be2326c20b0bb208dc692805d20aa406467a81f30c99406603981b12032078a820c179022d25a61a585048c9b3f445ed420b841602f4820420b980e176482b8ca3019a020c2f185e120b23424121864d208203040c481851aee315c63a816902ae082c093812120b9082e074806b205a25a482580b3049e33d40f18285022e18e431d85f70bf6194432481a102860504249820b121541062ec904120ad417661a8bdb00c23f7a326c5d920ae1934820d04105c1193660385d9194600d481b8c7502ae416468485e1048606c467a824f00da00e40668969010603140c483891aee315c6b5902d01d211dc326505b8e42192282ccc070bb2415c65180cd12d2020c10e822d0436333401a8039009240dc63a8157012e186c2fb864720b20b840628189071235dc62b8d6b01d211dc0a150598bb2410482bc5e10482091434fc08f0d3d41562ec85e1016a02e4170826901b60904829c2450d3f06cc10d46918e3e1a42326c14301661924300c7210c4d00360a186490c9a17ec30086270d3e02cc00683788bb3176469d50518c9a1be434f504b81d201ac825504981aa4122827c2e1018e0b9c1d89049833e02cc81a8650a08f02340a65031a062055c0458c06a08716742c88073053640a22ecd03f1a121764013802900e202dc060901d17b60b8463a82f1194640c48248d248bb3176469282f105c202e413745d9a07e34242ec821f199a088c603805d0116328c8218bdb2092054c05290472049412603480d512d2091c0439049031206146bb8c5718ea40b4093904d81d202cc825c6250c4e18a42fb85fb0bfe1944324863d0342050c2478118a0930b94823c28f208b07cc67a504380ba40ee06b807ea06f061480e50338c7e1be432f49638c721c7c308495b8ca61d7e39086328bb3256c69d82f11a4a1d7c2ec81d3199a07b467a828f05c9256e170875f8ebe40ec4b1475f8ebe40dc2cd8591017206240c28d7718ae31d407490331ad60f1c6b084410856256a4b1c59b0b2206240c28d7718ae31d423b8d6b078e258c6b0504185e234ea4b1c4410856258a81fc08f042d40f61ce8384a077178c2cd8591017202f40628189030a35dc63a8ca3093611dc8188d6b078e0e1422088a7073a05a281cc05300fd1bb639481d78e461bb20e9c1d30046075a81bcca312d305cc62b45d98bb240a44b450358e3e1892819cc75194640c481680850bc611dc454814302d2059c326805b015218041c5869f06f20bfc1d48d54a063054c0aa8157186a301c817c05b014940b61dc83b5205735841e38d6aa053030417249698bb2409416f896917b634ec1788d2503e607e467a9027a04233324b4c96900fd409605c82e4a04701cc810c1b103c51c1603981b103c91826304870492f30be417049698bc216642c4805700b213a24afc5af0be2253e7dc85d08bb317642f085990b120d7c27145d992be17623b1c025007207422ecc5e10b3216442c484e30bb20cac191897912d21d8c4a7838706e635aa80fc5e30b3616241968418a03b02340a8495fa03235c42f0859b0b3216442c48c5709c635ec283895f20370d4c21e495f92be109c2148d771ac206241e684ae92bf146c4af4fbd8b5e3ef280cc28f1a75405e2cc85910a0d405606282e08c1b16ac1948487083106f63068678837706ec0de85a4a027169c23885d8a023102c807c6b10baa182e305871a8c1f183c392500d832612da805c5af0be5183e30787110ba940262e385a705421772803c5af0ba906d60da803aa00b12dc1f986d50d5a102a801c5bb0be5400639386749fff12d47fec6ab0e461b4a7fdc3f708f53fe61fa840a851704541454ff78b8a169c23585d88e1b1c342c246ad8e2e1ab2361c6a90e4e1b0a7fac5a70bb1181e303867705151ad639386b49fe700d401b84d29fe317042268fef822a10b27f6c5990b163f227f5c5ef0ad61c9439386fe9fd317447f3c4b51fcb1c5438b86d49fc716a427185e908313f861f98408842b023c0d982149fbf01c47eec0dd00fd3f6e076810487030c2c1c043c781220f1c1858388957f2afc28d8ab69fb3041401a81d49faf1a5c0dbc6f90c7d06d60da81b70b493f562e284a49fa70f440634e8b9d1e39542148e8a9fa301c403f45df88e6177a21fc5a70bbd0e0604883c7070110e621f859508713f3e25d85ea9f9b2f3c23b8bd49f970d4c21c44a981220c147e544a5895203142524fcb872e0efc1c04fc9891617aa7e3c3730a553f162e984db1f871c4c36dc7230db53f061b9847e9f7f0f5c1f480c69f7b174c7ddc5f11f731c447dbc7270e493ed62d9844f0ba9052e079814a9f67167c2ca81e30a153ec67d88b21088e2d427d8c44b08a22c4a7d7c5b50ba93eb61fd83fd007507ae0dc81ea9f57123c7d4c3f708f1) (ReplayFast.packedGroup 6 0x96c2c8859b018a05bc0c281890aca41d417c90850a060b7c2208285128a34ac69a83b904ba098c6238c67085603a485f49459296251c4a2849b1a69419e1e280c6a0cb091c1248cd090230f44255480180d6341467f90650302419a2ffc25b10220d7487988010bfe0a3c4508bbd115307fc67848a180aa43aa2ffc81104b60d7487990ad207e41d481482df05ca0b9c06281890ac2159c4508c3f19a217fc676806b048e099c453c3b9076a4302450c1e3004606c487590ed17b207e466448018bc616442cd816721ea01cc147902505ca07a40f180bd0312140c0118441014a437440088ad1152228445381150936314287ac5e302ce30fc63e8c5f182a04840aa8800a1e7061481b82e5006a008414790eb177a0744878c1f9194d43be0759036a1db07ec0ff8bbd1772439e0d881d0a05f02e405e902ea1bb43748738bdf02aa2f8a873c15d02ae303286ecc0f18b2056c5f350cb81aa2f9a408d0dd21d6008402a8057219640dc40881ed1826048461e481183da204440b8057212e317409e8800a1a332540b98c4ca15b42b461b81711871433e6408173188117de12d85f6a157045c07480e5181942561078cbb8166180433446678e3e199a2fbc20b06ba01b412690cf01aa437c8739095011202cc31285f70c3643b401e805300ae016482b903f215607b45f58cbb071a026a855d0d121562fc2876d0df21d701c48665095a1be0d6c84a835ca16f07d46b45095801a16442cc850f00e2082c2f080df00fe007c012805300ae415c2bc90b9212a42dc874c3bf0711439e2cd859107620ef41dd835b1ab20624872c4af0956438e25e843ca1c30eec1d890b106b6424a86fc35d21bb07cc0fa8bd8a1b734041e38cfea19f0d7486781f3176943661c290b1071600fc04c50d79882305c5df90d58246045a85bd0b71981434e0f681f31771434611582231955433e03890cb219b037c03f50cb80ae43260f68c78a18f1954862c70f0c2942f65e783c717990d7600680810bfe30fc1ae817318f902060408085010e317c6688185210117fe06480d3177a01c485e435d801a30fc035820b2186093405986250c5217dc2ff86510c7a1a548628cd118fa01ac86190c7024e04840948bbd182a33ac02a835d06c63f446718cdf017202ec67882fd217613bc1a250c7a16a01ac08b8119050a108c16f82e7034a12c42528ced0856123c24a8ce316ee0f1c2928ce6a18b023c10b821b20ae008c01581b3194e07e481d8bbca1870edc1dd90c199ce0f1c67150bf80d602cc83e811ea17b034c0678bbd20722fba85ac0e301d242d285dc423085612bc67650b989e213d46ae50b7843a087c81f8d00a16b40dc62f50b3818a0b92858c091078e0e141ce8bfc973313bc5cc50af81aa034c5da50ad82e605e462c50ab843e2faa854cce709ea355a853c7210c39429662f8c6f09ea0f1c63650a381b6428602e80a4a13f1c843345095a12a25c284ec17102ae02cc04c909b8c4a1c7c30d50999572150c55a50978bc6014c02a816aa12b25d42a18972a07b0efc81e5093876e0eec6ab50918bfe423e31480b2a11b02cc19f862921171c3c34a508980da01bc67150878352086a81ec08b207942162ce859105360be416f5083860210ac1a25081a03a00d410d5079876e0eec4bccd17078e344a2fdc3c71ab100360069057207e082c2fd897919f141ae31e8116a0cb038c074903718c125e6105800d0bf601cc043897905f20b7c1708285017205bc0c48185188e321c8329079024201fc02a8c1c84cf099c0594d3b80fe015402b8c1292f3082c00685fb1a15259e02a807e8ce70244326c3bf018d17ee82b903f00e6178c147902505ca078c05e80c502de06240c28023007206a40d88169071219342fd8c8518ca2fcc6578cf71a3e345c0ab8477044e22a22fdc06b0ce6259c2fd821f04462faa4b3c06b12ce3302339c5e302d22fc46558c6119023404682822b02ae11dc454464d817a40fc4bc8c40801b01cc00681b11a760034105864d0ce605bc0c4818505f20b7c142906aa0ff41f4059496992d202ca83dc70f0c7941ae04590631a1641ec02e906aa0cb09346238c8718ce01ac07480d5022e419483ec63d0e1e18a283dd075188e41e65e3806b049a034c6438c6720ca049c07489698c5606dc08b46058c0a2f1a339c64d001a06c40458073018e07942cc859112d118160ff8d3884cf18b413386050ce541de2928c4ca0eb02140438c60a0e706c4838c05d03a100360069058a0df152c48f505598ca05e462245d98e3e18e2006c00d0bc2022c831823f00e6082c05c816f031206142ec808704a641bc0f1828f20724152837c073195e30f462e8c79198a03541de906f209a04840938c131772016c03f506f8116054c0aa80a500b6304a836c05320d54136035904ca0d701cc03f5069816640d681a8610a0cf10ac08f5065988e34d403583bd016541460398d3b851e078a2ecc07303c60a3c67c400d8bc2022c831823f0416008c01a8039206e419405c80c502de062405480a507120e2c0a985d9006a40dc0d480230bc2418c11f8073010e094c69d806b001a259c6328d1f1a2e03a41de84770a4a0df4828814292cf07e410f85fb00fe2f3a2fdc253010e0edc2928967041e19a42fd86270166035462c8477193500366578c5d18f2331466080e901aa)) (q (ReplayFast.packedGroup 6 0xa7c83190f9109a4494085803b03aa0c9c27150f98b1216642f08c3d09ca31e4655824321f2049c40dc209103545360348c7d17de03440cf803f22ae195a43bc877229a32bc6858cd520a306c4828514d85ce0bc46338cd91966321c62390432042439c11b80e9024e0a145fb8157220521de2ce859110ee33646598299204521de2ce8591173e0a1414f887705ed451e8318cf690ef0b9c2f185890b32178443b826b1432139427181cf046e05a4196810e989f326462748778b1216642f090e718ba30f42728c7901d243e40939103027a21da873c06121cd43e60e9884b187a049c63c4b9f8b9e0aa255fd0f9157e29e416a8b9ea1f316642c890f8a15707dc0fe81ff229a42aa8a1c2b9028144b603480cb22a542ae2e7912d228e42b48aa8007055a311c0918c1c800f178c0b3915b22b242b41428069228601f40038617036e42aa8adc0d10196321463c90a117cd001e2c485990bc230fc61e8c450362001c0e881d300ca138a8acc03f0082304c5ef90a11831450e8568069188e321c60e91432155455e03e86f90c2d45560429147050a01a42ce8591055a0a6c6598d0b188e321c0d8806101d2034409381d1022e087411b863917ee1c7c0ab803f0c36025a003c085050a01a410e822d046e001c1478c3f18fa2fbc8a780d102ae00fc31f80970df21882003c06922aa30e45f3914f0196001a8aac08500d20344003914f17c2055c01f9153812e01f48a8d0c50c3d453e0748116800f021403486390c7e1c7c37c86110cda01f4003803f17e22fe412882b9041945362e781fd03ee451c2e7859d0b2245148a5c2ad053145262478b80a28f0a9466c9023196545160c282e0a287034431c80410e3e184403e514187ea102289fc087041944f669482018402199438c511da23a02ca89dc08d0bc609bc05c80d9029a44ce80e80eb02d944962ce8591006a06c481b829e909b02342f1802100c2017488f4659857e269a311c2bd15d91246034910b011a19d4142859d0b2221341739133018a05bc0c28187053e418c41a807b224a2ddc3fe8623025a049c6058c4918a231040758251029e0b640a986810d9e18b432c80b30922068a311c069011a30e46448c9b1902048c1288c0f05b203ac340814f0d9e054c316862301660ed41dc90d9192944960c282f7030e03148928c89193617b489cd113194544960c282f7030e049c6248c51224a17b42ba8c56a267442c7e688348cf71c8c33d510380d203440b9819f022e41ec32a4fcda03a03ac7e68c0b10ab04b461c484da21619d4881884d057a2152881c077011a16242ce85990b22178464c8c4f225244e409681271816440c8998c44a27301dc64c8c4f011a16242ce85990b2217846428c390246303c8779133a01603ac14f81510172418c1378243036201840ea810b082a138a894c1ff193e049c62a510b8cea44cc6328c5922162ecc0f98c6718be0a3c63482f7186e049c894510ba21622846065133a2163034899913780e201547ee510d8bc616442cd910ca26744cc5d951358d2a0cfa899cc3718b2049c41a466f8cde1b3c311513198ba44be06c823704dd44b61568c66a143022c06c8237214144ae0fb8c72a253226442682cf10a9442e8858834a24f07ec63946038cde006c3678602a24b03140c3856118a217b462b46658e0e1992891c0b3206b40d403e51218042014c88fc16d029d447637c862a9933326461c81331761326609581291769313e6278c99024e2f4a88dc5e3097e16442cd843b187e31f46768ceb084e12cc5a746759322269c33a82d51455259e05c80c112cd4466180833ca22f0f14889511598ae444e2ba8560a2130d34220501187ea1154808460b8c161ac2883cfe5096d19d633a89a68e5f178c05c872f04dd40a617882de8ceb19d44c84d298b5e174a33ac2bd137a19d469482e5030a319a33ad10905ca442481490250cea07140c2818918b230dc63882a9220e04840938d3b1765442633a8c4918d2443c6878c89222244241545111811a0544888814ca213071406080b9030e35148839109024e34ec5e451118bc600d401080eb0e5e0742887c25b05ed44362598427091a10ec25f8b4e8e5f08dc0b6435d86ba335233ac2bd0cea26f2362c7290cf31c8c3624675945619d451485bb04f219e4144872f03ea07c46598cb705e232ba397cc732182352233cca010b76178c33c86870e5e17cc246849b092627cc5068469097d19d62dd82790b3216448868fbd0ba614fc38887270cea0a240ec81dd0a0e287a886c5890b32178429084e5142d442e62c8121186d441e24685910b36226443c84930936220c8838870a2130484644510788d210ea882cfe50ba91c5638b8714a20730dc8778c0a8d731ae436c872c8d571c8c35551018712350287dc21b19f543de17390fb21ee2af287fd0fb152143f61788c66a1f743ec16582d515d943ee53f82cf14a143e6283850b079e158287bc2d3147543d62dc84950be543ce8588d40a1db35041db8d4aa1d7023410b50c1830a0b92805c08d20154216046803f00822fe4610900b81d605840a74fcd824e048c60747258e4e1c9480546338c661c8430945ff98c21494637426384b6098c00685ff19b207b40f98cb3178e252e02b90ea928b3f345d9426384c60b842ff8944928f0f142b2494584b60be2131c5ff207e) (ReplayFast.packedGroup 6 0xb9c17680e3000a039468f814f185a09bc0a9900b043a025c6004d519036061c682808706e2326c09380c5017a45cc6b283c70712356401b83050776053c6a88d7702a6011481e8561180215d489682231a3d45ce06283b3076e35646bb861d8a061592057c0af030e0a140ed8ced22b233140fe8d7485a314946b240af86e2076c0c2816f018a02f403480af157e336c63e8127114e456c8b68cd121d6086c10e8035007206cc0a78389194e054c673808905a21c8430e809717de1a040fc8cd485a3189c32980b305a2067a8b6c1db22b6229c1b88c7d024e061466d8abf02de01a404382512245456e01f804117de402c60a515780d24086022807c815f0dc406280bd1036408405783b5077a0ee481690db0aca15842818d5719220e2485881270aea00dc01f8d13029e088c0a9912ca04306148ab902103fa3522810d157103640848ad516b84b23422810d15720421a543878629026e12440b780c500d201dc0438251016603448578c8522d644e62929138a2af408434a870f0c520a140c2816f00d245648b78cb718f2021c12880d10165408614283710182455c8b6902122e3031405e806919820f1c1c48cbd05f610ac19e516f90364564655516da2ae45ae14280c5018202f40f18039071207f46b4515790360a1409b849122ae14948ac91679956456e0fe8d06a2b303048105157850a455c1b85027850a03048135157818201a40f181e9036213b48418cc9199a07f46bd4cc98a0632f40fe8d5c8e5f07e40ff8cc886e30dc4142872ea22b13b419f455789da07921b8c371188a07fc62a4371830e31448ac81851892076c61f881b1882094461c80d102de01a404380b30c5a1b3c37d862b0df219fc06280c106e230f40d881e509da44540b780b90bda155c16c856705ce09da397c1db187e03048108c3d06e307f462a41db826e12440c3818502de031405e80690b3a16440ec829f03b6455c61c8c4918a2034412a915922ce456c39780b317c218943138629007e1c7c390870f0c3617e432e81ef187a053462081ad06e2077c0a784ed02a6159404b8c57041217b45205167a2ae07cc622515780ee455c8b3916981a242bc6425167a2ae076c0c2859d0b22076414f81370922061c0b780c500d207cc0f78d0f1a3e321434f91530df218fc32b9163146a302a8aec3bd2059455e0c281f71a92455c0f781f722ba076c0c2859d0b22076414f81370922061c0b780c500d245848a986f9146a061c64f91631ae928d653582cf1469459664a83c71921458e32b863f02de02f40348127022e0474071848f029e054c0d0515783de07dc8ae915722c333240a68d06a2bf1be433f515d81a2327a8abc1db026e12440c3816f018a01a48a986f90c7e195c64f8c0b82de02f40348127022e067c071915683b706140ed828703ee35220edc18503b607cc83041db830e31448ac81851892095461c80d1026e12440b780c5017a01a48ad80b30c4a1c7c30d872f17c200fc0ed8855181603ac0a781530132025c1c5821d070a43ac6268c410a4a44520edc72f17c200fc0c38c5122b206146248255187203440b7806922b602cc31387210bf2189438f86510c3604dc24880b9017a076c1b8814f02a6067c04b82e7043a09ba1b8cc39018a02f401b80e301d60e2400d8c0b189a0dc40ae80988e5f061c6289159030a312412a8c3901a205bc034915b0166189438f86512016302c09681ef187a1cbc850515b810e020c620868117c145661da83b9189a0f1c625515782a6053a830cd0f050e3112397c15302de30f461c90610e5d45560b780b90bc2090c63c906104dd454e12781ad010e18ac32f80b303be13b42a68565205a35da8a6c0e902f2021c15c82870282453c83d864a995f43dc5484601803602cc30085f88d3f32bc34f8cf6a24b449463a414d836605328a3c3891981449615c8d08a1570e2468b464f82f60214327468d8e1e1a3284dc1d520ab06cc120469b8d061a6a340c08b045e085a327c2d702821a04367864e983b426c0594c1383660742606c62701652afe0688c7c90ef039461f484b99ee0ae4687481b811e418a10cc15302ae42845fb414d811e08b410c40078a36148c29081f703fa07fc2f190ab05ce21dc0a6881b000e317c66c8ca719aa30541788cdb02ce31f40bd90a1025a212a003c28505ce01a455f828f000e319460c9055188a343c07380410246045c31c863d0e3e1c3c308867d00fa02b406582d717e60ae40459146800f0b9c2f18167181a2154609800721ba428462e4c0d981a303c6058127000d304e1428855000e30dc62c80e5220521560918854957f319c60e8c87025a001a40dc5cf157e01cc5cf881a957f0aa466c484b82aa45320a6c87705ce173c034808d029a212c66c8ca719aa30fc60a884d205201040918cdb18fa05fc0688abf00fa09ac30a81d10e1e00d432a814f02a6067a425c0730552206e8108cb2829b04dc248808d0b1216642f0912520c6053461e8caf09ca304c65581231432212c135881aa24b16742c88cd919aa0bc414f414d909a44940e8814d046e342c87cc28f05ed0536046906300e616242f08599109a44940ea84e303a2178c2c8816d0482053413580c503ca1584282883700ee0d5462748778b9e16242ce85990b22178443b808d026e43bc80580eb0922054406082f50552))) (q (q (ReplayFast.packedGroup 6 0x1be42a6862b0cbe07bc1b882f117ee4284659425d815e049c068800502de01a412e85f503e6337c6348d0f01d2453c881863902a6055c38f8bf90c2201f48508043196d337e0b7825d0bea02bc09380bd00d209540f781f719be085c81680e9229e440c31e815302ae1c3c2a6867d05ee0b5c15c8bf1214232aa816c00518e5337e2fa825d03de07cc2ce8591053e02bc00280c50b32337c2488c6518ba0534630854d04d6158463a85ff0a4a0f1c852850f14f6150c53c4cdf82de049c068825503de0314034808501d2453c881863f0c7a1be4387854d0c5619f417b826b01660b5c2b082b9027a21dc533854514d117d612e8005031602bc093816f00d2317c66d80e9229e17d4881863d17de054c0aa870f182a19f48178cdf19a20944810c2b905ad0976002818b015e097462f8cdb02b2408266fc6810466337a810c5f517de001462f812701a205bc05e806907420ae4668821b0d0206cc66fd0f119a917d60028c5f010a02bc09380d102de02f40348157033e0e8432b82b90df233443108217043a00fc04b43a181d20214605814084bb001409380d102de01a42f1828704ba054c0b381690742067c02d82f70caa1c3c30a807d017202f40218045196e34f411b83a90151097614385f4815f0b9c057828505be097414383a10beb35440028c6901d202140c5812701a205bc06280bd00d2408403e86110e3e17d431c801b02320bec2118389094a35042588cdea04302e405e803d007e01145fc8c0f1a79337e0028c69010a03440b7806900fa184430a871f0e1e17d432a801b03420bfc66f8d3c9aa302f40d481ad21f5337e05c80bd02aa055c6108bf900b6303e1d480a68743049c068816f02a6303c0d086550e1e18541d04c0f800a0a1416f828718d203a40c5812702de01a425884a50846046431c871f0c220e862f1800502d2054c14282df050e31a40c5848d024e0344034807d008607cc1d090609817192c324870f0e4218f43298119157f068421184b10949097617380af050a0b7c0938cdb05960b4c42740af85ce049c068800502de01a4057854d18be02148a786390c7e1c7c37c861b0c56302c059825d194e07f4678425d800a317c04282e701a202e412e8cd5214209bc5f7821d007e2afa605c0c50b3a16642c890c3114e33d4676856503120a7c66d8a3521ee0dd467383c70a151536002912b02de07cc09380d100d202148a7863f0df218ac32f854d03de0dc22a6c54d03de07dc8b04abf82ae025a43bcd09029a33322a6c069024e05bc8a7863f0df219b432f862b010a034406280b9035a093c05981df09da09bc2b2821d041e08348a9854d057206246a5437182de031434f81ad049e02cc0ef907909da076e2b28d24815f0b9c00285e302d202bc1b880850bc600140b48069024e05bc1b8914f03de07cc31e870f0c9603a40a981db0286050423b83a10d3e347c102818910950e86340912f198a32ac0c4914d196d0dc600281f303de0dc20edc153024e0344002816f00d2076c37c863f0cae453c08e81a118de108c25883c7094a31b42158c7083b7049c068861703b60b6a1b8d13118c9076e2f1800502d240f40218cc103e6076a16dc06900f9076e8978d16815f178c002816902a6049c068816f018a02f40348c5f010a03a48a786390c7e18f438f86f90e1e1844315864b0282050c0578ce7070a0e848108cde815f02140b7859d0b2211dc6768189053e336c87b82cd06ea02ca002c16f018a02f42ce8591030a061c0ed8371015e001414f8abf19b633b463e915b22da3344875821b043a00d401c814f0712054c673808905b60bb451a8cd522c61a0437c8bef0c42025a16dc12722b62afc0cf91030cae21dc37c8c150c42402c04b8bee800b031405e881b1aa20b6c00283b5077a0ee481685650ac2140c6ab885587ba0e1216dc087010602245f88207a07a3402002c81b015e0dc40c2816f00d2081c67d8c8101a2049c42a80b30c520b6c387800520d5215640d80c504b2092c684911319ed0b6e1b8881b1902049c068818519f63544057816f017202f403486250c521c7c387861b0ca218f408b8c0b01c60b9c176814f19ee054c1379177043a025a103c371030a05bc05e806905b6081c42a8127191245546078251007e03ac059814f0c4a054c38f861b012e0874113917518f1081e16d80af06e206140b78069040e0014842811704a241fa103c2db1aa202bc1b8818502de031406080bd00d2081c0a78035006e038c1c481170c7e1be431586970166094412981e51a82352c2768503210634fa16dc07701a242bc06591391909081e03b820722d20614103917902a635440578371026e12440b7806901661894314862b22ee1c7c38786f9225a194431e867f0446082408e8c851a1e068424a82daa2f309441238d0e840f054c6a8818502de03140348207227245dc059825104a6444c6a55177815e0dc40b780690c4a18a4315871f0e1e1be4328863d022e0474072915522c6302c0d08495057a2ab28aacbe72016303a89cc137092203140688be7207a44e464a420782a6206c09b849102de01a404980cb225a087410382270166189438f865122aa45d60d8884d03a1354640d80af06e2061c0c2816f017202f40348d45193634140688127010e09446a880b30c4a18a438f870f0c36194431e8c0b022e) (ReplayFast.packedGroup 6 0x11dc2ab8c4ca2cb0014040881b20ea2b6c0b78069063a28d46a58cfb04a602cc06280c1017a155a09cc13d0272098c0c48a3504c6082c19d8081103616442cd844122c2458e1298c411a0a10ac5a185511691458613181db0102417c56d8005103641d40b78069016618a4387863d190e311c577842b1a69098e0a9831d15b628d40ed80050102206c83a816f00d233ec6a58c8904a605540ab80b318422fe431390a1205e1c8465b821d0bf219a41315159800a020440d9075041a08440d58ccd198a14948b8507f95b628d404080c5018202f48a985578aae0e2267ec38b070932ae091807c981f048c08c465f8356197a577c069024e046218ec0050102206c83a8adb02de01a451a8c9f016618a4387863d0c4a1c7c3288aef22a645646848d01190242ac18e83a120fe341218ec3010c4e1c8434e85f90c4a1c7c3448adb03b60014040881b20ea02e405e806902a605548508c171956016c0218c0f014e33f41c58379063a04ec0e3801aa2b328d45779153000a020440d907515b605bc0348c9f0166189c390866905724584106821d22b1458651a8081067603040d485990b2214140f25159946a2bbc8a982b9000a020440d907515b605bc0348c9f016618ac37c867f0676076c05c80c10b32164428281e904de0a1417382d6a2ab166c2468591067611045568aa708ee10ac62651538102206c0029147892244a62ff8c74a2032ffc603847706ff14941bf4c0f817202f460743a1800a020440d8c6102de01a41d050ab8102206c640800518c205bc03485e317e205a40ab906b1a0a0e866208127229e0e84165819ea0d717b423b88fe993f09448b54aef95b628d40028081103641d40b780c5018202f40348389193e342412c8aee993f2b6c0028081103641d40b780c100d20944577c0b30aaf18a4387869505f600e40348557067d2bae14281e295b728d419d8081103600140b7806907760ee48398c751a12082c6bb903d1a96301c15c8ca318ae055c549c127074128d651a81da915717d464d4855a0be34d212fd05f188d076e040800502de0314034825f18ca076c6878189001a32146228d1f0aca187409380e909da344c1dc842b02323f5c1a141db8102097c06280bd03b641e469285610c3a344c1d988551a2d076e040881b04be33dc128800518ca0ae483a816f018a01a405986270e42192433481db1a260f1c68b861d1a4a1526292821304220054163814086ef094415c80170032051c1bb821283b70014040881b20ea097c67b825102de01a405986290e1e1a5406280bd1a46076c19f82fb060242aa0edc0c509da13bc0ed425f84be07fc64f4545878e3592131c081103633ec0029075018a02f403480430356006c10782fb0a4a440212fc081018a098c2b0800d04be15141768d4b0ad235222a2c263010203142b0800d05ee097c130881b225600142f085490a8a31d46849131047e06c4040881b000a449463a816f018201a40f1828505ae315c33e812701d21c3c83545458102031406080bd03f215140f1916f21fe00e40d88525228d15160028081103641d40b780690a8a02cc31586f90cfe189438f8651050a0b6416b854322162b6409e9129033d15260028081103641d40b7806918d2352c8a985458a8a1524576425f810203141318561001a0bdc40d80051156097c5778adb15262bac1048c6119f604fc09e82d5188243ce09391029157020440d80c504c61584006912b05ee00140b780690bc617848aa82ed21e631a4049815702d209044555155a0ea099c5778a9315d6153c8928d4aa1e703141768d4b22aa0edc1dd90f2a2ab0bb40028c690102206c83a816f00d2454e05981f90c5232dc3879159189218f4142909284c717841318578a127049c8a75073a12635841d98d6a8e5f1894059426384c6454c111821d010207fc39790731809454e040860590361812131c0811036098c302c1ff1a0d098e2f080811036098c120903d018a15942818567000a41d40b78069048e18140c4913922a60bb46368c6f0766099a8a9c2470bc2020440d8263048240f42b3800520ea05bc03482f722720bb415c826715122a441ba914d83fe35a2131c0811036001413182f7227207fc63991311a0d44e60ff8d48a2630bb415c8938a25745e41258cfa8c0b020400280770e5e18148ac828f031543ee0698575190943661e38d3ea16b42d412b825919b542d667a82551a9517ee2fd8d64a10b0d64681507f8bda11dc825c2b3155940b62928aaa99bf149415a8aaa8103020461f81f718a932ce1db83bb22c92fde10e8216946b0314889470b8a4a33ea2fac18919110976391870b0b09020612e80810be9197e10e820c8beb07dc64f425d810231f210cca3505960b4c55640af94922b7416a8a88810302bc12e82190bea0204142902919b102062fa80af04ba08640c48ced114e42d4040800518be049c068816f018a01a48a791030c7e055c37c8bef0c561a040598cd104a6444c67a45f584ba02bc10c88a919a9086610c854d83e607dc6914371891e125443e421986e20a140c490291a6a08640f78cb2843300146338085024e03440b780c5017a01a40a6821919f2067c825824f0cae02cc37c83b50772188486c8d2e86e300140f9837118ca319c178854c86e305bc0f9812701a201a404280e9229e440c31f815302ae)) (q (ReplayFast.packedGroup 6 0x3254040881b190204e4651852501a63214056800520ea322415c8c3901d2076c63c81b1046e41c20edc069008606ac3018212827302c406880c521f61582058c081000a031409c80b118da0f1c30e915282b30ae40a340b1816204e40028081103641d40b780c500d20c740c48abf093a076c0ac83c7074218bc32487210c4e02cc60590ed05722ab45558a930a9e328a317c143028a03a415c8c4887430314040813903122afc002881b20ea05bc0348c25074202ca0edc49d063a06240588139000a020440d907502de031403481530c5e076c32f83c7181643b407482b9155a2aac0a3854f0c96328c815870f02ae049c1b685fd0c7a301c8a78a991aaa409a32fcc91185a41ca0edc1530c5e1274062808102720c740c48abf0162076c002881b20ea05bc05c806901661894313871f0e42184432486690d3a40c432f83c715b603a40a382b919123504093907706fd2b6e6248c4d146b0ddc1bf465f9a7e0ae432f462f893a03140408139063a062455f881b184a332224ec0c501020c7430e8adb02b10c76040881b063a28d40628139157e082c12981db20be33e218eca350102076c09c831d0162001440d907502de01a4059849d20be082c82e862f190e0f1c0028081103641d40b780690166189c390869d0c4a1c7c30880b1188e049c83f837f1a5d41fe0349077801201f282ec1391a5518be040881b19f1127631586f90d9a189c390869d0cd2192483a816f0c5e05140a18017093a0ae469f8d4b078e0dfc6a0449d8c561be43668cfb19fe32046828d090bda127425990848c5f05bc05c80bd02a618bc818905d1a7e32241e3815502ae35046108bf90a4a016c1be838b014d417615c865f155a2aac1e382d18bda0b42818cca31a9640c415c821d028e0054106462f99f632046828d090bda12740c9887c8c2b18bc059421185721494163821084c7314423b8c4c827f35dc23b902a816304e4040816f018a098c0c480b1157e04fc8178159078e187487682b918162a4c30a4c0b98ae0edc6264a9380d22a4a0acc18902720014040881b20ea05bc0348c91189605640748127181540be40d8cff0c3a309255fcabf04a2094c69f861d1a952afe40d8cfb19fe187464f413f8162098c0c48139000a020440d907502de031403480b30c4e1c84324866902b20f1c30e83a1027e050400a80e9042641dc62b413f84c602c41d086290e1e18f4312871f0ca206240b7813f05722afc64443a18c521c3c31e86250e3e19440c48081103633ec1d08c8082b3312c67f8d3f01d2450a058c15915b602c430accb3194502c6040881b02723094058813d02a6076c0029075018a02e4034815502ae41741db90b1189a309c5ff8127214240bc660821d008606ac106866b0e1e185403e505d82ae02c409d813d205640c4603837506d6087411b8a9d042233346aa866b209b1c3c2fe4c25a1b60edc684415984c60624040881b15b605642facc9f22dd0566131818915b604f40a9813903b60014040881b20ea05bc05c80bd00d202cc31387210c9219a434e8cc90cbe0f1c0ac8ca30bea32541bb852506f608441c58095043a02ac5f3465f82a632440aa8157184a2ff4850902f0cbe32f2664c0050102206c83a816f00d202cc314870f0c7a189438f86510272076c67d90db1a1242ac850916695b7054c09c81db010203142b2861d1922055c5fe90a11991098e09c81db000a020440d907502de01a412f831d03162b6c105825301661894314871f0e1e194431e8263209a314482e8c9aa09b098c040881b0272097c002818b15b6082c12981db063a41d40b7847720fe0f1c64a904d189941fe09c80050102206c83a816f1922312c826c1272099098e0028081103641d40ed8139063a05bc034825f03162b6c10582530166189c390866902a604f483f82631ab141fe09e8153000a020440d907503b604e418e816f00d2097c0c58adb0416094c05986290e1e1a5431387210cd211dc83f83c7192a31340aa8157184e2ffc850902f043a456283fc477018a32446ab8c2d82ae42c256dc1db010200140c5905f0272031430e8d2a863b0314889915d1ab245cc2a2426399360f1c0aa81571aca30b46008525205e0874108425fa1b611dc6824139800a020440d907502de01a451a8adb027231d4630907f04a602ca09cc31d146a020440d813904be2aac131818919f6352c8b285251a81098e09c825f15562ab451a833b000a16642c8818b0416152c2828aa884bf04e418e816f00d2097c13181890bea2a4c624426395b628d40028081103641d40b780690316082c13180b304a645b40748c4084c745a412fcadb146a04ec131818922da458209cc139063a2b6c51a80050102206c83a816f00d245ac12f80b322e20cec2c8859b0882062c8b1820a84bf0c740ed80050102206c83a816f0c4e1c84324814301d2097c624516b82720c7456d8a35000a020440d907502de01a409f916b016645b48b8c18922df33ec1298d4aa2db020440d800502de031405e80690316082c1298c8118823414215847715de340431f83890df20bec34b833ca2d70c740b786250c521c7c38786510c7a45a40c485f5157f31240938abf15dd45a6314870f0c7a189438f865103b60204002816f00d2062c82f8c8722d24176093819f20ba453a8b4cadb0102031406080bd18a2) (q (ReplayFast.packedGroup 6 0xb1c1065071878602022a4c2b904a205ec04285488277020409d905f812235561e480050956155e1ed83848277020400281390aae04ec1dd9073076e309403a808f20c6430c0f98bfd1a2d04ee2ab825902f60204042800500d202cc314870f0d2a18f409d881b1a0230b467f83cd188212bc0748423086604640958d02985b0c041e181db800a01a482f413b8aae09640bd80811aaa04ec0ed808102f609640428069016618a4387863d185a33ae002806919c60f3461f84af01d2108c2198119025633aa68dc06920c2346c622812b023930b60028c2d079a197a0edc25902f6076c67381f31a2d076e04281db20ba335282fc4af08460cf282ec08f043606cc87841db860201a405986290e1e1a54002905c8277023c042806901660204002814d0d02085c10d821d005606a409d8bfd03b6355a5fec3cd17d7038406341db8c4e1c842fc86250e3e186c0428069197a2ff402181da8277021403480b30c4e1c842fc86250e3e186c5f5804303de339c5f7830102752fae31387210bf2189438f861b010a01a46608beb060200fc09dc13b012d355612c808502f601a405986290e1e1a540028d0119a2417c67f83cd1aaa310282fc00500d20c0482ec4f5068a108c6bac3c3095d155e04081391a12023c8318cf510ee155a6aac4af01d20a1c662c423217d21de684808f20c633d40f78876827305ec042806907a2355440d861d0ac233fc3178cc50d2a1c3c31480b3049604e26aac00507a20dbc32f8cd103e633da317c8550c5e33fa42ac33b0766215267ec24b04aa3352662c00507a212bc211806922320cec42ac62f1a010dbe1e89112842303a414390be810335d40408211198a097c6a2831d86de215212fc31d010a05ec12f431d81960c7212fcd7704a60f1c6ac83bb012201a405986250e3e186c12f8d1f207a0efc5538c00998b02041088d0501223312108c0810422034464d4c7989de2ad25c2cced1aee16642c88d590a1e1ede27a8ab4842335d40408d65042235143db885599da215400647b781020dbe3db800520e20b82108cd75010235dc1db808500d205ec12c80b30c4e1c84324866906de206c682852505720844109801502810dbe6ba80811aee0edc042817b00d2096405986270e4219a4676836f1a0a149415c81ad04250dbe0408ced1aea35dc1db808502f601a412c80b306de1ede0f98d1e86df023c31387210bf2189438f861b010202140348681042e086c600821d035200fc0edc7b7012e0dbc09dc13b003502060408b8503b52a9e1118aa6970b01cc0488005077e0e141ef80c6954f33f43db4aa599c620062778cf083b7020400281db0f67081c3d941db83b635d44008d4b04a6164404083c70b32143c8ae817d010a01a405986290e1e2a9c63c8aa51a962e1427a82b515712e161ae8cda954b02440028493077e2a941c28389005a0bec063905d07c6152c2a38b8498f3338c616c1f31a252a9e12f8080840f024410348019aea164404083c70b32143c0ed8005057220042f68ab9157a15045608aa5877e31e2400c64d04bf02440028207877e0384616838883b702041e38d7522ba05f404280050b22166c1038d4b1002206c12f8cfb05ca0b840ed828505ce31042208c8101d210ac87990bf027a2a942a88aa69003200404080911aa940c62a18547213204f44834d4b8416352a400c20701020f1c6ba915d02fa02140348d0919a233ec12b81db212218f400282e5050a200462047b3a07a417a326ccf50aaf07cc6924207810202446ba915d02fa021403481db040e01cc40d825f193e02cc1df855683b7024400280c90196076c10d802b0c99081e6ba82c9216a0204048915d02fa021403480b30c4a1c7c30d82070f66355610d803921d11ede01f809a8f6717b46ba859101020f1c2cc850f04be334427a82b31571081e04880851a12085c10d821d007206cc1c38ccd07160e74021809b180d02066ba84771ad645740be8085000a01a40408d0104a6081c3d98d4105ca0a1483b80b30c521c3c31e90308f67340415c85ed0f6e1ecc06380e11aa9081e6ba84771ad60204680825322ba05f40428069040e02cc83bc0d11929081e6ba8477010234040be800500d218a4387863d040e350417282852061081e1e08d570572081a040c477010140c613190931929020604790630436339c0d98080952702441e58389005a2a4a6bac3c5206215842ba8d1f03fe35d2838c2f11a693316831821b19da06cc0f78cc4a0bf034c0658bf2a0bb01a489a503188ee00141e2856118f2409e1e285610aea453468b465f811e086c015865e9aab345c68082c90bc2036c64a82f719932ffc1208c8d844644c232fc5e1011e085c10d80c70366197a013c02b004e086a63cc091070a0e241f28c2d805a031a549c091070a15841f280c68cbf036c122462f878a16642c8808f20c602c62858564810307bc6604005818a001405880d3019602046328be3207a444c8a946038ac218742ba8d12893b35dc2158c568743166c2c8833b088233ec6208d051a1210ac2f68b48863b40f460042079ad635942f6915483b734145f88477040d04e62ba8cf6810302c406980d10102321409c905f190d04e605880d101962f9c81e8c950102206c64081391946149464481db05720bfc5558c8d06de0ea454e41db816203440658be7207a) (ReplayFast.packedGroup 6 0x204042800500d2097c2578423040e0cf439a801702b1097e04080851aee341412f879d1ac91f8e625909319211e76180837e8e6b18a43878695103630b4680470b828a051c00a907e82fb05ec0be8d44812b00142ce8591223202521b7c52519f10d0e00282e105e2321a04ac081000a025407083430762444c876836f21b10d0e04a8085000a01a41a18d4519120f0c0b89113095e42d421180b30c521c3c624863d15dd0d0e04a80e1010200140be83432226352c1b78d3f00ea0f1c31ccd41018e155e047870b0fd50dbe6a58cdb0b32164419d84f50a1e1f8c3f280c68687025466d808500d20efc1e083c51a8234fc85a8d4b060213d48464095810200142ce859102f602541d88343095e12ac1b784b10aae15141e38433053e302c10c863921860a1c535854f14cd18e603b90ab1ae218e464c8ca30e3e45322a2c3b1000a1514255455787620014255833b0a8b41cc048855686870ec41a1915d1aee0eec1db854519790d0e1d89112812b05ec0428069012a0f0c1b790b5016618a438786950c7a0d0c0ed8ceb012a0f0c0bd808500d20014040836f216a02cc312871f0ca212ac25884af084601dc2ce8591042212f414f8c39189e08640d24343800a12bc2118069068642aa168c26b042d025604080050e6a444c04a8ced19ea17b407087ed0fe2031a04ac17b010a01a439a9113216a02cc040879d06760f1c04a880105722aac1688aac900301d400288011a0a03846a1480180ea020400283798bda1fc45f5437782ae41aa04ac17b010a01a405986270e421a743348649010221dc81580e1057206b41bb83790f4e0514106838b012a054c10e80ab180d1e7685a8081000a16642c8850f197a200427a87e316de2aa45b982b90bda150c682879d16e1200631387210cd219240bd8081010a416239ac3c5216a20041e08734900302042cc85910676143c8388ced19ea17b44008b72a0e305ec0428069016618a4387865d017e020483884f515522dcc15c82d50bda341484381dea0e305ec04280690166189c39086690c92020482cc8770572412e0d6907f0289410e390869c9a87023c063438581220e1265ec5990b2235646b0850f0bda2dcc5568b770fda150415c8b7919fe1e7604782170e9b09b4063473f8bda412a24fc5ed093d1cd60408d5919c635842f68aad057233fc0a681ef19790fb6668868117dd0d7667a84f31af50d0e19d833d06860bec1809091215235aa09dcbf90d0233ea040c005010204ec1ae80c901a2034c0658c89190a2f9c170808b05e20f0c821435d800a0d741f6905907da0d7440d90fb20e204ec69f8d0f078e187489590ed1a850fb61ae8081000a41c4255813700ee178c25e80e1189e1eb4045873f02d204f439a435d8102001483884ab096204dc03b83ed0a7e1d348a1879d097a42b4627835d21be07cc83c514d8ca2069286fc53f010a01a405986250e3e194486f4aef81d22bba86fc00500ee0b8417390df034a32128a1c74d226b00142ce859122330b84172875385e20a6a3a6c3ed0a7e43ec09d8d3f226a0f1c87643ed810241c409d8d4b2232001e6a585650ac2001417282e1095601dc2cc8591097a0fb4804850b00ea313c06387530e9a001c7de5119810204ec8388005095e12ac88990fb0962108c042807719b634fc687911919120f1c32f9065193205c46a08c4919f6350c1ba80e9035a2bbc31c863f0e3e1be4328866d034204f41095135a16a350e87d8081000a41c42578423027602140348d3f086631246a180e902f204ac898c0b320fa046203ec0b30c4a18a438f870f0c221a5403e80090679446625e8d42a1f70cec040800520e24262871c1372159426625584af0b22166c87141db87760cec00284af084601a40ed82fb060242448548342a12302441c45043a086031a0edc3bb03b535766ae8abd0a8e2aea6aed099156d1e76126825719a904ee04080050b3a1644164813b0192034406980cb190a153415c8be701161e741e187ad216232546488c7d00ea357414f8c391946355614387af8a4a28ea3cec13b01a2032c5f3808b01a632142a682b90192001483887ad207a1e723d6c073018d1e7619d85990b2202c42878c95194631f429287b68a9b32043408be6816316642c880b08a9319243348548827704ec0488d55010104ee09d82b902f60204042800500d215341d884af0956108c258879d0f5a355c03a8433189a358c074812b023218e431e871f0e1e19443258141192a06940ab82ed17fe345c0458bfc8f5b020409d854d000a0ec425582b906d60dd454e87ad0f5e0f8c063508585da2a426aec5990b2215945fe850a8f3b0cec1d9902720e5153609d825102f60204042800500d202cc31386290e421c3c32486690c7a42142a685491aae0f3462684af01d2108c21981190256358a2a6d08502760944042817b00d202cc314870f0c7a020484890ab0a9a18743ce8d1303fe3572855c005212212bc21180691ac2315c21980e9023204ac6b8479d84b6180a2a6c08102760944042817b00d202cc314870f0c7a0ae4675879d0a9908460bd808504211e7684882c9000a16742c891131ac201d45fe829f18ae0a1c3ce5091879a0f446b0508582760944042817b00d202cc314870f0d2a189c39082b90102001483884af08460cf43348649010a005c00c814120ff))))) (q (q (q (ReplayFast.packedGroup 6 0x45748768d45078e1512104c13900320ec4002820900e6187454982191a7e0ecc6a04219876215840028a9301020ae48138aab0f4e0db406383e51531082610c8759012a082210cc0190762025400282190c062a4c1d98d16843302546878209810216742c882f7053e02be10c80ae8273006404a80810b3a164409c915d028e076c1dd83b7184a023c83185fb0a8a0bdc65983c7053e350417680ae83b7342404790632089051e83c8d248273006404a8005028e33ec0ed90db06d20ed409c8d0483b70ee442a905f1a09051e1d8865e828b197c67b40198032025400282e105ca40640ed869f115102961e285608033076c04a8081010a01a42198209103644ac05986270e421924334869d0c0a0e8405281451a9634fc1e38d410aae14941bf837d002e00641c58143041e054c10e822317f2036c0554145968644ac219808505721e9c0a38145002a039c0748153041a0874111821f21622b6c24f40a587421814219808500d2076c04a8209103644ac05986270e421a74312871f0c3602040528d4b0f3a3504048903d077e2a9c5fc40a587421814219808500d2076c04a8209103644ac05986290e1e1a5431387210d3a19a43248081000a0ae45558aad0f4e051c0a28017002a039c0a9820d043a088c10f80a5093e21dc2a5825f068a108c257449f986a301c66680611001029604082b90f4e2ab404280bb07860efc12f91010bda029461a806119990e863028433010a01a40ed80950412206c89580b30c561be436686290e1e18f404080050bc2342467d83a11686127c25787350bda15e4683856916f1127e684808108461f9424f873487431934104881b19f6181421981db012a44ac04080050742086417b80ae8743206c04282850742310425780e919891936104881b19f618146848433010a01a40ed8095225602cc31387210d3a02041e1873f04bd1816219808500d2076c04a8209103644ac05986270e4219a43248605227201cc0408085000a0ae43d38147002a083411183c5018e036c0ff8c048413076c3ac864d086602140348209216a02cc314870f0c7a025404085e10d3e33d467587e319d9193610481db06761fc432682b90eb119362c885990a1e02540408aab155a2aa42a5864c9003036c05247f183b61a7c82e8cd08d3f07cc0ed42098866076c04a869f22f208243acc1f319b5082604280690166189c39086690c92076c04082b90f4e051c0a2801502a6083410e8223043e07cc104469f878a076c04a8758886705ec0b88c8884132fbc8518ca683b70254040800503b610cc69282091a2625e41e0865f19be33da104c00d19aa34942cc85910bc20cec27a850f16de2aa40f7869f040a14941048d1712ca40f4120443383b602541e28d230866180c0fb8cd4886700141e2856505ca16642c8833b0a160a3c68541db812a020404280691a1e05ec4008d2504b202cc31386290e421c3c32486690d3a18f40ed8d1312f210cc40d8a3519ed10ce1e08d0f1a4a05ec04085e119aa10cc68f87e38bda15e45bb85990b222de42a0850716e5076e04a8d0f02f6021403488011a4a096405986290e1e1a5404087e31a4a1fc41e181da90030254687817b10021f8e40d87e2900302541e28d0f02f60204042800500d233f466a80b30c4e1c8432486690cbe33dc425904a8fc71f8c67b4433800a12bc21184331a351d663ac80050cbd1fc619d85910b32143c6878cd51a4a347c3f5c5ed09ea2dca3f1c08500d202548bc80b30c4e1c8432482050102212c0a380e918891d660f98cd08c73347c2158c4486f32de45ba854b16e10566832824f19a90256040800504b60254039881b02b20ec41bc902f0c0618e46a580e1018e1fc42a787ea8c73457404080050e6a0ae42a287a717f90de61d8833b040e444c8394159a1c6025440d807304b6020409b80050bc605641bc82e105ca0b9c14286390c06082c3f180e1040e031c04587eb02d214943ac8c9502ae2ffa3f1c00519023104070812701d2031c881808b02ae2fc231cc08500d20c743858253016618a4387863d07821f8a1bcc159012a206c039825b0102021400280691686180c55f80b30c521c3c31e863910022fac1bc46399a960384103863886f334241bc8cfa96870f0c1e2831d0e162d0c43b873496870f0469f4877857217b4556470b878a0f046b0431d878233fa0acc081000a0cec0ac82e5050a2d0c889820b10ee1c2c84c831c9687056400282e5050a02041e2820b10ee1c2c1e1831c8e170cec2c8859b091a11043854877812a001440d8081010a01a4620820704a63134059879d2086189a385c08501d210ac5a18b490aa242fa0acc09510360204042800500d21c2c88985f50166189c390869d1816056404a870b222601cc040800510ee2fae15c87a717d51c2e04a881b010a01a438583c50bea02cc61683c31a8930b631387210d3a0f1404a881b0786097a385c09510360204042800500d20f142fa80b30c4e1c8434e870b181733ec6a582070f3a3502385c08500d202cc31387210cd21924040887705721c2a43bc0810e7e21da577c4670879200640d80730102001439a84af2156081c3f282b915561e9c2928bfd1aad1f96211806919fe10cc6208d0301d204ac08c47359ab234146bb83c7057240b46b241598c521c3c34a86270e421a7432480951036) (ReplayFast.packedGroup 6 0xb94147801918cd081e03d859d0b2202540a3860502b345143a990c0828f034400c8c58812b01ec002859d0b22025417082e505ce0a140a3808d208e054414d8153006a038c178821b02b215320a3c07b000a0b8400c8c5f049243f46324095812a0ec4040808d000a193204ac081011a00140a880e3006a411c0a9807b00d20b84172821b05ce0a147e6854d010e02cc31286290e3e1c3c328863d033e045c61c40818cbe44d403dc019000a0204634808d02a200dc103801901023124634808d000a05440758c210246038c014803500f618142488089012a336c40d8cfb063a14946a582fb028e0d0e03481db01650bee1d883b30c3a34fa0edc0690c521c3c31e8aeb022d051e0b98c88812b01ec04081f31a1d020603d80050102051c40d831d152618fc1e38091003200140ed809518d9076e0488005012a0064002806918ca30dc83a8c7501a60eec05986290e1e1a541df909105f60cf4211842b095e31c20a3c07b01020244002865f012b054401b90e88103006424885ff028e206c1f285ff028e206c1b6808d000a0544075807b0c0a00642488603193e02040348095205631346138d010082048c04381db0166153c17b8cb305da216a0edc069206902562ff814710360db4046800502a203ac03d8605003212443018c9f00d202241d0809501660edc1ba8c3502460bdc65182ed10a1025600c849110360e8403486250e3e18440ed8525012a305a0edc6250e3e184403480951869051e31f807b0102051c3248978828f17fc85a807b0cbe0d0c102837f028e0edc0ed437fa1d60874044808d000a054407580e3208e054c302806901661894314871f0e1e186c31e837f03e6456c04b8bef046643c21bfc069188a30641bf8cd48687155c2fd40818bfe01ec00c84910102206c30283e506da0234002815101d6327c19d907300d20d0c31c849f1a0118e6046800502a2038c64f8019092201a404483a1016618a4387863d078612bc2118fcd02311276176819e86870db4046800502a203ac071833b20e6006424880690c72022405986290e1e18f41d083430a4a12746078c34868701a460b83431a090e861d08c568c7301a46808c4d184e35940438123085644c2301cd1719ee149469240818c7e01ec2ff90b50cbe0234002815101d6038c01a85910c0a0cec2cd808121ca17fc85a807b0cbe0234302800502a200d407180eb01020cec83980690d3e02cc314870f0c7a180c2ff807b216a197c046800502a2038c302833b20e607cc31c469f8b36164419d84410b32143c0448d6b189a3594854842b0fb918e668b9061188a18e404490be8103086c040464da08e054401480eb0c9919a6143811e8c9b001406385e30c99197e00c8c6503e6317a2ffc3c5000a178c2ff808d208e054401480eb018e193606d816c8c9307cc673463f82fe05d461c460581a2034c6424603987e305485d8c0e8bff01ec00c8c6503fe31ca2a2c17518b10c768bc912b19ed02560208caa80f700642488005222e01ec6348d4b011a054401b80950a4a081e8748d40812b025403dd117000a0c7403d881b028a081a03dc31d0032001403d854501220f1c1c48c6d006e05422a2d117063a00140a285448bf733d40fb8d7a8aaf0234002815101d6038c00c849100d202241db852519a2305c6208123050e045c31f86f90c5602cc0688c8080f70c74002807b095e12ac19d85910b362bba03dc591222e166419d850f216a0c7400c800500d201ec2ab836901220e2401b82fb203a31d463890a5077617b419f87fb0d2a1c3c31480b3019640f45f14557a22e0c7400281450b22166419d850f0032001463a8c5f18e20db407085ed09ea023c3fc80c6828b178c0a2436d8032451a18ec019092200141b6881b0aae0c7438545578186445c40d8207017e00140a8803503ca16642c8833b0a09153662090f31901081e00c8491000a31d410385fe86db00641e180bf092200141b6870b0a9a054401a821b063b0c7429282070782355a2a6c3c118d90db60028207003201ec88b90b5017e1244002859d0b2215140a8829f006a038c075821b010203441b68ca30a4a32521b6c5910b320cec2878d0506fa0db22a2c019092231d462f85ff029a07bc62e40818762006424880690102021c05986290e1e18f42a2852519ce31341bf8c268a8b01a462b8c3506fe33d2040c3b1017e01a403b808119a231040448287016641f486b449f989a309c04380410246448a1f2c17f18ae31341d0c52518810dfe14390d486fb342427a8cd086db34246688c410bda0a1c53d43438856303a10cc25519a10516046904702a200a407580c701b205b209cc6910c21025600c800518d233ec0469080810300640028c6f2102340203dc17f0306314200cc01901a2034c642807b003203441a1407b8032034c0688c85010200640a28139012a352c00282071a82149403d88788413336c6a585990b22143c69f84f516dd025604a81458032034c0688c850032032c068854c82730f14889801901a600140a28d0f012b0ae400c808100f6211a00cc095003204e4104820b001a051c0f990c2841304e400c8095000a14fc17082e51526406416483b1000e08240f988a719d9082668b83b51a3d04e600c8095010204e4104814704320ae45558aad0a9e0bdc651825f85da2a2210cc0190412)) (q (ReplayFast.packedGroup 6 0x8341ba8223219602ca09fc59d0b220a7c66a8c8520c204fc5f943e599ee33440fa8d0683b700341f28d01057200145e78d1705ee3254176849107a212ac2cc859106b60f9c0ed449195122a5c2f18d650936124c5438a8b08ce12fa219cd011a2e178466443e5878a003417b83e519a2335463e82b905da2a44544837308ee2a1467683db09550f9600682f7078a33f412f84ab09620db41f282b9086602c40028bb505da2a44544837307b62a12219c00d04be33f417b83c5095612c41b683ed800a02c45e143e5800a02c45df436d80da05ec04285e30bc209040b48377057206b41f2836d07da2f9c11180cf127e08341ba8cba87db0fb415c836d0bc617841768a9106e62a141b083ae87db00145da8c8d17510f9615c806d010a00145e18c8517e601c406f80cd02ae228c47088df044e0dcc1ba909d008e34ea1bbc17b010a33dc5f88c8102ae033c17681a311d2238c32b837522390b4631580b284bf003417b82190162178c2f0824102d2097c15c82d106da11dc64d8c8d18010db6544893b05da088c5f342d1990a2fcc68f815708ee237a12fccf717e23204682815705da11dc4714219800a2efc5e18bb5128a0ae412f41db8a16156a058c05300e240ea006c00d017a05bc0588c6918de317c044806d04aa445c03d8c75029a1a0410b83b718ba2f8c10e804903b600640668c5883b700145d9838d06c231aa058c1db000a2f241ad80b08413015c7ef420780a63f7a0edc1db016200141ad8bce83b7445c85a80b10bc616742c8829f03b60534340816906b602140028bbd17622f6c5da8bb9175201b414383b70092055c06688d9213a0dcc46841db8b3a164414f911701620d6c0ed413f82ae232a04ac207057204fc39a887711be0254651413f88ee04fc64d8c010a4a055c47042079a122fc464083771a09051600285e317b625145ea8bb510ee2efc340816906ee2ea209dc0b90182001481c8bbe81630214006816f018a42240589073216a05146a08cdb1a9634fc6a8830109ea312407482070a4a33ec09d814d196e012400d85f90e42189c34980b32106033445542078b22336c06280b11a9634fc27a80051792166428785e304122ad409e890712ce059a0a2c591001a031405885990a1e02f42ce814519ce35ac85482d0828b003406280b10b2216642879089010a02f42f1859d053e0db40a28205029a1a0410b821b02d208740d4820707ca338c61f8c7d07da329c18080e902ae0124066801b0432025a1f2c287187a07c462a4207840e2a9485c82079472299409e88d6828b16442cc850f028a081c6718cd119e20ae42928c7886db16442cc850f0bc633d462b8d61050e35ec2798a3914ca449409e868102d2235a168c29f189a0a1c51c8a7714f60ae416785431a02293c1688a78840f0a1c10382b9188105160a2835d85721eba0edc005177e0ae40ed400d801a00141b68bc8801b0034047821b00560d741c4c0e10782031a1b6c00d011e0db410d435d801a023c10d802b06ba0dfe070837d8786031a1aed117001a023c10d835d06db03740a3435d8b2216642878005177a2f6c5e689450fd62f5210cd04d0c3d051e015809b804601fa00ccc1d0135003600684330a8a31a2006d11700f6051c00c800d010300141ad8bc8801b16742c8829f001a0ae40408ce7189a35ac03681ad01d20a1c5208a3b0bda152c6b281df079a12bc33084230d9e190408f40818b3a164414f82b906b6076a00cc147222e01ec2c880050b32143c00c8bc91a82336c69f8d4b00e2037427a85250102082200cc591222e1664287814700f6167414f82b90032339c6268d6b21520a1c51c4019828e445c03d801907864262103c2871896315c1d087b683b700145de8bb11aaa2f6a0a3d11700f616742c8829f000a2efc67d8cd118820a1c1ad81458b32164467f850f06fa0acc51c409582ae301a040cab5027a241c84b807e80330ae400c8525157a17b45c240198b2216642878d611aee11dc00c407ba252442a00cc2b910ee0d74554400d801a09441278cda801b086467d400788ee34d2002c00500f6025417082e505ce0a1400c8007215a051c1e48144800f0064003807b000a003200cc07b000e0014172828f05c20be4040807b000e0014172828505c20b9c40d81450032051c1e8820a810301ec1bf800780f6001400380910102054401b838907920b8417282e7050a051a003c005010202340a880350436020403d80070416006604a80190922433c29290d0800f01ec00282c90a7e0b8417282e7050a051c1e88006828f0234002815101c6411c0a98095028e43cc0c08c9a828f30e40bb8c50812b01ec0028147040e02540ed800d952600320edc07b028e081c04a800505ca0a1417082e7103602441f2904702a2076c0a2815301c60f2c2a682530415081e00287b2828f01ec00c8491000a081c40d82e105ca0b9c142836d20ee051c046904702a218140a980e3222e1534292820a86db01ec103800505ca0a3c170881b093e0be41b6808d000a0544071904702a601ec172828505c20b9c2a68253222e082a1b6c01906da3184123911718c9127e03d8207000a0b9414782e107ca0be40edc08d000a05440718035208e054c03d82e5050a0b84173881b00e601a40a28fcd0a9a02ec1d88087209e02cc0ed8c3887cb01ec103837f800a) (ReplayFast.packedGroup 6 0x2eb40d5804d003508460028bc683b700145e7813b977e149488b8bda80f7003403d800502762f220bec055011a178c890417b82da411a03dc00d0b3a164414f807b02770374038809b811a178c03f90390042015488f408180d601b461f407b826e19d40468005177a2f3c5da8bb100da09540448175050e445c5ed83b70a4a2efc875814d0d02086c10e8bb9175200d40668049003240741b9818714d617b45ea400d810200340028bb3129631948938c5c801b0204006881b222e01ea04ac03906710206006881b20ea020404a8d4119f6026c6a585251a96343c0028bc90b3216442f0835b0af235242828d3f0ad22e6204dcd0f191203540b8881b063a083417d8d3f00de0c0405986290e1e1a541e291150ac9025604082f7001a206c0028095179e3254219805302f90256006808105ee026c04a817b057204ec0bec073219905ee17b881b063a34241ad881b19ee3204176817d1a0a03541db817b20ea16442cd8cff00de02cc312871f0ca2076c04583e50425076e1db907502f633dc64080d500de02cc314870f0d2a0c04176817d1a0a178c0b48bf106ee055c25888e911da12942a58423068905f623b825e812b003404082f7013605ec40d831d20ea01cc10683c50aca13b404a82b9219a04ee2f185e100aa014c84b805921ba0ebc46f88e106e6237204accf7190218bc67f80d50129026e40d8005177e2f0c5da82190572076c17683d115222a242b0837307ba2a12040c00d103601cc00285890b3216442f0911701022f246a08cfb1a9614941ad8d3f0a0a35240f284ef03620d8465b84e51a7a135c5c64081a22e003440d8073000a16242cc85910bc202045e78d011ad60ae41ad8d570a0a35a40f284ef03620d8466084e51a9a135c5574081a22e0204006881b20ea16442cd809b06b604ec1b283e7042105161a6843c813705ec40d85f500e600142c485990bc22f6c5df8bb5076e149415c87ab0a921c8431386930dea02cc06480cd1752026c5e681450ace154c5ec84ed03ca0d4c0d88bcb09c62ee426b8ab0828b001440d8bbf057214945ec8abb0b1216642f082730a3e08dc2728ab081370edc00283010136159c2a984ef17b1026e3d58abd1576151c19f409580de0c048464081801a206c83a8073000a05f404a8bc91a8233ec6448d4501ba0ed423b91171a9617d429287e7010234fc3ce869d0e42189c05980cd20722fe204ac0951aca445c6b585ed001a206c6808c95000a2f3c2f185e1042e08245ff8169048633040ab8227115902560069117028a037440d80730bc616642c8821702d2025419d85050136079210bc0dd20d908361e7861c8277082406e881b00e6178413990390485003609d8c5f001a31940fa8c72827704ec006820d19b5084e1b28211887a1292106cd0f03ea352209fc54116e504ee09d800d19fa05ec042859d0b220bdc09f80bd041a339c68b8d6b192a01b417680d5053e313487f82871466295415c854f0a8634045fb8266841b04fc05e800d05ee04ec1088217041a08cc1098c7d21923212109c21d0b3a164414f80af19fa05ec042821305da035487f837505d60d7461f806b04ce150c1598a9686bb43fc03682670a8607b452a828718790bae67a81ed1999084e2ce8591053e335483082eb07d908462ce8591053e0bdc67e8211042631f46408ca318720a1c1ae4213815e05ec04282ed01aa43fc1ba83a100d602cc31586f90cfe084c2928cd1050e0fb2109c17b19ea342414390208423180c4258cae827f003417b813b19fa05ec0428005027e2f3c6738d171ad6325403682ed01aa084404782131aca083404983c309560f9432b86f90c5643840594213800a2f3c64a8d6b02f602148ae85ed01662b7454b8625027a1c7c32881a309660d946b142119a2e32541768005179e01c417b8d0108660ae404580d706fa124209fc00d027604fc109836d041a084400280b117690fb61598a328423023c67e817b010a001417680d5042233d45de90c3078612ac1f286570df218ac059806b187d084606a82ed011e05ec042806d07da0edc05986250e3e194410883c307ca12aa108c0d5076e00141e184af084608445d843ed80da0354176808f02f600145ed83c3095612bc21183e50caa1c3c31e8c5701d219a21f2c4b101ae014c0d1815307b6029a1b6c00d05ee04ec10680b1000a2f6c5da894517aa0bb412fc5ed15b9084e1f6820d811e17848298216827f003417b813b027e097c0ed8071041a022c06b837c841b003409d82f7027e178c2f0824102d2084c106825f001a0bdc67e83c3095612c41b642138bc209046408bf105da055c45282bf11b5076e0028bdb177e2ed429282b9210904fe2ce85910c06212c548829f21ed04ee006813b011e086c0d985990b2204fc062856503b6084c0d641db800a16642c88213178504fe2f0808f042e086c0d982450056008c09f903b035b00148698bbc827f00145e180d720cd04ee006813b19ce42dc68b413b83b603142b2800d0b3a16642c882f7053e04fc09d82b9035a084e1ad850a835b00145de8bc3176a2ec41768287146504fe00682f70b3a16440ed80c50aca0a7c05784ed19fa05ec04285e30bc209040b483e5057204fc0d6820d98fa32345f741ad80da06b410681df03ea0a1c62a420d835a01b4330865d0d9e1c3c316866b0426))) (q (q (ReplayFast.packedGroup 6 0x102c2be85d48de3067425c46eb82060bea374c4cd099600ea373c26b05ed1b8e04486df81060e4236cc089010e1b6236ec7150ddd1b66262852c857709e416a82ba8daf0fd423f46cf81120edc2ad46cd80420742365c05f014d1b0603081d48c3b01ac215861d1fae047a35fc15d012d1af62d481d48d6f12140b646b1808a0cfc353c13905b51a9602980a68d3f15d42afc3c50abd1a7629d83ae8d2b02ec2b0468f890e1a2e2d585ea8d0f12242f5468387f20c7231ec23b0c7918e602990a1046e18e2340c3f508f119fe16d8677a2a202622bbc5770bd519d611c85ea8cdf094c847466d8a6a090a1bfc18906fd19ae0c48fd28cd3118c1fc860c8cc30bf419e461f8342026485386528757161430f4309807e032c184416381b6058c1d580a68cbf13842f5465d8b4e17aa32dc42b023d195e20380fc8c9b0a1485f4649847a17aa323c5a7054d191602b8fd08c8313cc17e833e8c7f0f04026463d875a02a231cc0a90916059a31ac32b0a6e3fb41ba462f81b60ea40544309812e19bc107430786120c1c2d2462d80aa3f42315c55509690fb6085848902d10a7609383ec852b0a542cb829c8c5319b48af82d6868701cc1a1401981060062313c0cd21391896221910c8c3b0ed4841461b810644b2302c0611fb10e2603a8388800b00144a2460380c207422efc5a70bbd05060428140841f021c1074143810a050a1a0c06f06810cfe037833e812f020c04b437b81120dea19ec06f0679077e03681de823f01ac08f411980d6046208dc06b02350476035811c822f01ac08b4099810602622ffc7170e1917f638b86e68bf71c5c35b45f98e2e19da2fac7170db9177639186a480371c3c00d45db8e1e1af22c4c70f0cb5161638786348ab71c7c39745578d0e19122aac6d90dad153e36c86ca8a9b1b6435845498e0e1bc22a2c7070dd113ae38386a689d31c1c36f441b8e4e106a273c7270dd5139639386e289c71a0c37e449f8d061b02248c6830d1d10ce36786fa88431be435f441f8df2195a20cc72108311076390868a88371c242c2401b8bfa006a20cc5f900350fb6074806b20810f962e19012874301847ed40a9811602a21c3c5a909c9078e03981e2870702441c1437981220e1a0f3c07303cd079603981e483d301cc0f4421b811e086a1bbc5ab0835029e04580a68157022c05543758b52138a1b7c5a909d50db62d484e686bb16a427443518b5610821a2c5ab08390c762d5841885f716ac20f42eb8b4e176a16cc5a70bb9052e046814a829302340a4414f811a053a003c369000d098e00290bc84bf170c7fa41eb80e607aa10cc00517a9085e0028bd2842700145e741db800a2f320ccc005178505f60028bbe82f700145de4159800a2ed209fc005176104ee0028bac819f00145d940af800a2f6203fc133034101ee02d8104809b01d41a84007801a16742c88159001a178c02682e505be03140038681207e05a413585610416405c03d807f221501ee006804d05ca031416f8007207e09ac2b09017041601ec006804d05ca062481480ae800f01340678007001a40a41728a670422062488b901716de07741b2911a800f033c885800d009a001a067c00d009a40a488b836f0415001e17281892052001a057c00718cd01fe03f8d5d027a242c818890880ff2ddc1bc854716dd01362c8859d009a0a6a03dc3790a8604fa026c00d01120bc417090ad017a030405c8189009a01fc00682f105c202e4060807b2072003417882e1017202bc137407b80f6003417882e1031200145de8945019e00148978bb903e22f62067c005176a442c2f181691752055c47e407b809a003417882e1031202e406080bd215a022403d807f829a1a0481f821b043a008c03f800517662ed44a28bb9175203a40248157019a025c0a1861b01671c7c323407b801a0bc417080b900f609bc0609039015f1784104824280f7001409d404d801a0bc41708189186e098c03d804d15b20af4555407b801a0bc41708189186e098c61c85e30d0205a45f0815711c60af446f404da22e0e82006c00d009a01ec108409b8106033c1158049012d0136006800502fa0034002817b009a026c40d831d05ee003403d8089000a2f0c8578bb1176a01ac0bf82ed03322eb4072812103b6061c5ea83b501661894314871f0e1e194431e81a5022e0464142848f015d076e0028bb100d602248238153033e195432b870f0df218f431581190166108c1d883b5095e2f520ccc005177e2f0c2f0900b1752090411182b1127105f603d8bc882f701ec5e7409b8b3a164414f804d05ee0a8a03dc07b02fa01c42f1807f207602e40bd407b81d6259c80e404d80f600340268005179205f40398fdc809b01ec039800d026e013433a81e3004600d480e80b900fe01ec40d81da809b01ec039800d009a037404d4151806e0ce2026c28500f6206c039800d000a2f3c5da8bb1177e02240ba806b04a2445c5ed83b70a4a03840a88bd50bda013489d827715da08742b385550dee1bec37e870f0d9e1a0c31e862d0ce202cc1078199002a045a026c525076e09440028bb100d62ed40ba8089009a22640598121019a2eb48058ba882a302340c3837e809b18ac37c867f0c4e1c842fc8251000a2ec40358bb502ea0224142808d05ce0b642f68bd5030e2ff40a89111179a038c0758bb90602) (ReplayFast.packedGroup 6 0x12041bb4c878b7a16cc2dc8ba0990b172c2648504990301c406b8fd28d4b035c3524c6989a200ea4a7c5af129e17ba60bcc1703e631a263ec3c90955311644f81c9117d17e62428c448b03151c2f8872b0bf217f4144858109f12c8e224844d089e2c8a577c5b109862bbc2e94c79891605b263ac48705f531ce2c685870881183e30785ee8c3f011c30f4c71897a129a637c15d02aa38c2342c5550d0931b60c08c6b88560462634c1ef1e2931962e6829e8c3f057430f4c61871a02621d5c047019a0eaa62fc37518bb167c17d4c59890e0fe417d4c5780ea01cc2e4850a98ab123406180c100ea01c401680290b36164409f9091203a110421580050fb13146468856a84af095c00c4c4d80ea167c2c98440989716cc2ea4c498e4a34a2622c5350bd531060388199018601cc038802d2122001c1094c3f89920e1a61ec59f0b2610f25f0cbe11bb9189e04286268a1b1b3c30845098a1a164c28443ab82ba0eaa61ccc391da6056c71b4c3982ba05547174bc78b922f1a61bc5af0bdd30d62aa84b6875702641d580fc985b14c41ba4c2784d60be25fcc07117f130962e382a105d530860ea85390bd53076039812b02663a6260cc4291d451ac617e86b0982f3c2c0fc8f2e982b17145f94c0f83da07bc6f24c0b9d4e37240938ee0980f3acc0938ee8980b01cc0388c051b4a04c47274c0580e601c409581251b212fce03a8bef87f210f23e9c7d303ba1e823edc7db17b7030c06084aa8fb72fbc5ed87db180201cc7aa81f71f452f6e5f787db180a30040398bf31d691cf65ed873c980b1f6c2148bef180201cc03a8f5103ee3e62600c07500e237fc6d784291bf11f6e5f7807508721dea3d1c7db03ba1e8a5ffcded025236a25fcc1df17f236540388bfd824236a25fcc1df00e236e20efc1df024e04b472841df9cc6048c74d411f83be40cc08f4bf7805200740854bf180e236bc6de81211b392fbe06080c308d612b439c847117de01c45f88daf17e707dc7654bf18182030c23584ad0e7211c45f880c1018612b40388029003a36f4090810b1b392fc6014801d0246049c0858e6897df01cc0388029003a376c75a8123021639f25f5cbeb1eb63d442778f5c97d72fac7cc84f11f352fae27984f51f4d2f9e25a853f100320043684be38be618ae315872c97c307b46f44bbd977a3fc25edc1dd0e8d2f666da81f51b6d2f560fb81ff1dc92f4e7758dbd03ee3c0a5b7cb6f0e712f3e03980711cd639840fb8d8c979b3a046c981f71ce92f2e0f981ef1e252f2629c836e978f01d40398bc38992142a5dfc01d005607525dec6b50da12ee67e8802303c52ed608581051767122418e4bb1804a00b401980391f5a0d125d6cef103e63bb25d4c0bb0ac91a860dd81e286f70dec2a984330d412e6618885a4971b008c0824b8582d21adc075901c96eb15243644b71906222fc07c89de96df1d5407c8774968739bc73884291c992bbe38986db09b12bb61fc85cd0b4918fe31f836695bb11c430646ed898a13622bfc49315ba15fc2be85270dda17ba575c55d04152b762498879157d2b6e2d785d095b313241ba47af898a1ebc2934abf892611e2558c541098e149a556c53b01460902555c323066200ea0a8c02102a12aa62fa87028edb07747a2475d8eba1db2553c0f914650b6623582d8954b170c175475d857e1d7254ccfb70be12a5e2a684089527022c017801f011a042c0b54a919cc6396c0ab8e14951711b418e493b8116023c135893a951317a41204a41811602345204a878b920512542c48108c21c2a53cc2d51f7929de0e48a67898a136a532c5230ba5290624281688eaf0fb43ab4a3586e611e23abc75705821db2145c5c1051528ce1f98449081525e61b9852c87db022c017801f011a0fb40b249658bd205a24a2c6bd048524ee29a82408e3b090c018c01f00620752303c6070e5506f60de871c9273124c23d42d98b8a0b62484c15b1c71241e0dc81e491fb455c4b1811691db017c05441bf837e07042d248e99f56112c24788e38cf21b4c25b48e1895a02e41f748df81c20fba46ec0d9045e02a21cfc483073e17aa392c7250e21236e2628fc491b33f0c2e944dd898a137246bc56d11a3182438c46a78d4e0cf2362c6c508f519c603a843889c7138c33848cb80c2042a0a0c17901d2050232bc04f0cad22b62548e1c9157101c22c4633880e18cc16d48a981ca03a470446338c6603f21d6c3ad015214d41f748a780d644c2452c0650075228e1dd84ef067d21e62a7872d0d9215242a185270af617ba43bc23b10ab036405448518916028c0b6484b9096148c28f8a1a909728b42908a18908f0dfc17c46a98fd6125435488019f6e17ba3fdc1dd1e711fe622290048fe3130c26d47eb87e6111420547e7892a43d425b85550e591f96240831c821f171c1754109821e008408447e38a8617c21c9c31307251f762d38ff50f6f16442f547b38b3e0dd23d7c4d90f5717d437747a781b602a23cecff50b260e1a3acc493096d1cfe35586db09b215fc2044735862e0e4a397c3f30e4f1aac20447238b5217aa390c5cd08811c7e2e682988e2f0fe41a2470f892a112c25b470d865a0d42385c3f906ed1c26199835c8e0f075c37ec7010ad51a8e2a1852a89cf139c35146fb8da612d237cc32d1fc51bde249847c8deb1b4c36a86ab0e2a)) (q (ReplayFast.packedGroup 6 0x13142b682210452336c84c50a38b72150c400c801096d42762498495168942662628528a12f15045125093898e16fc2a084f983ba13e25bacb750a4d0e3e1b9838e85b30a8c16c5089887610f41e684aaa10f059c0b4805b02153eee7dd85d49a9716c46a58ab0a10b148c1328c9e977b2ef425a5083818a0fba840c3470a0941fe28b8547208541be369906ea0fb40bc3ed43c987920e1283cc2610add41de4688adaa0eb0ffc2d250738a46098464f50718a863f92356c6c70d5a4502837c495096941b624a8b34a0d70c4c8a050638a863502830c33106d9417e0d8850aa0bb0f241c1504f8992413a82cc5a308812076229881ca0a713241b6504f869a347a826c531187d412e298836e9fcf3f9c2ea504787ea3f0268bc3731a2d24e61fa8938a08b16ec2f8504384c23f922c0c5bb0b0141062d88a24a07716bc2da85b114f540e6515903589262802819c5b50b66261a818c917058626ca817d02d140e123c4fc502d892a124c4f5487986e621e2815d027105e113c4f6502992460b0c4df502788ae112c41550218a46146c5104961903a11344b040bb817609ca80cc3731a25256e6b183ae81fb03f44ad81a0a02f150c61b4caf87f21224657457f86e615fa3f8c4710fe1344e2478d131f5531466288adaa0231254225862b186d40161fc8cae881f16542078ff4a0070fc418e4fed893630da7f2c8d71a513f8e2a385170ad5346e29b8d1a90f30fdc24d887908f13f762a18c511a513f6e304856a9fb3126c2f74fcd826e11fa5bfc44516fd3e6e24a900c9f330c141bc4a7f8b5e16d453f45338a66197259fc493167d3d7616990f49eb7172c26885a49ea3126c2498b529e5f118c4fc4f0389362d2a637cc6f118d3bc67e185d09dd714c456c4ee58b921692717c6ef0bfa13e26a4cd49086d236646c86ec952f38bc49046e1952e1b826dec3f3168d364e6c98dbc8d330c5c361443388661a6276ac54b0b6e17ba769c3170e7d3b2e0e48fc49d6b0f744eb4e99936a0b0c48c4e8181f220ea73ec5870b161412738c3bf070939be48a82c7116d2ee606e8bb89cb70b1c4574e4f8a1213440f14e4d892a17ba272c4e50e2138e62288a0a9c6f172c14d4e318b8a3fd2717c2c3137937e6161891c9bd304543598557026935de6bb89c29bbb41bc4934dbd913e0b0c4594b9988e63fd2187c30f173136de2238451169536be263854b0a4d3676070826e9b270b1416389109af701740534d778a9626ea6b8c311070535ae55583749ad314fc2bc4b7f892a40125abcb7f088a2d5a6b2c3171fc10e5e2438397077e0c741fd90909ac70efc8484b3f892a2cfa6aec035043534960628d249ab30af44cf4d57857a26926aac9a1057a26da6a8c8cb203a05aa6a6c13702d1352e377871514c935262cf85049a8b150c2b54d418b760b4c2f84d3f806e00940854d3d858222ea2a6c54d0dc134ee848831186220c141ba41c1838206cc1c34d25843600e48484d238a2e2cd4615cc2b0e55347e2e485049a370cac56c4d1788a2124c55f8d138cf21bea687c31315b1342e38985d6966b16dc2a385ee965b2cd42a38b2c965f150c2a58b2e9617124c24a8b0a9a13150c2a58a20957f0fd455f4d0788021692361c3f50dae1b0c2044d0589362d32681c4010e41340639f871299ff124c6244cfd80ca075267dc0f9202133e601281d499ef266c15e89b099eb3f942eb4cf1857a26b2676c541166533ae39285d48a5f131c2a5852e92bf150c4af4ce7918a0b144df4ce391920b144e14c33839e0d72615c7151a51307e6158c1f0bda30ca66fc8bd058a26da66dc7ab09b533562d78fc499a31c4c2e846dd8dba1a8a666c9b9058a22fa664c8b7058a26c2662c19d100533061ac8508997b26a416088c4821b03ac086485f8896217a65dc9a1058222f265bca210a9628ba659c5af0b6a2652640c9a3058222fa60acc1518fb0b1415e88b098ab0a946984c41934e0b044614c1591660b044cb476f8eaa0b143b7437b876e0dea5c2c485170918e606c863897ab0f2c8484aef8a262bba30fc0cd0c3d25162f28944975b2f545d6476d8a361db203fc0d100fd1aa62dc86a891c30f0c470461d83021872576c08b190115fe2a1857e951716ac57643ad81b60eb235fc0470d7d186e01f861a8fbf12045454787830e31f23b9c1870291193616990028c7b036c31e41db829e00dc82380c521220614006417b8056086c01480c1203a41d4038813f019e03a403a81db005a030c848821307663104039817b0492315410c84af084605e400690af0c9a0b9236fc4651829052e0c3814a82c7016c0b144eb898e14b223ec0890fbe3eac3f443918112020c659877308fa1b24275839088fb1e0c65b87870dbe1ddc2368085011211fc23e83f107ee12343f28fcb0ef932ce65b83db0f0d1b7e04280890dae1b242a48cb3010a022436b86c909d61b7a65bc783010a022465b86c90dee1e6a65bc4eb0a921b8c659c7730a6e1e463c486d90f2132be231831c8fe30c74353c5951fe9198e10187f10db6198a03ec03500420752009c07d0006004c3534cab8362079a653c5cb0536328e2d0850a993f15bc46885d69937168c14d434185fa0d02055c0db015532661e88c95831212aa648c061021932367c38f8f0a4a3d8a26ec31709b931be1638924921331bc4848ed49913) (q (ReplayFast.packedGroup 6 0x3fd24acc1e103a117be2d8854b0bdd204e554881908a2204a40ec959103a25b2554c45708aa2552314c5470a2e29e2274c56b1552136215bcfad063906be15b81af0c5244fa26dc4c509d215248a884da8e0f150c89182f704b63f92293c7070a4d1cbe223872e9aff13d42788f8082870104073815501a2050c79282da9803060421391148fff0ee433047e187660c0419e467f871a19fa03fc4b302ee01fa3ecc0a7004a0e0a319c0410c65196e0c0865a8f2b0bf4203831a8f1738a46bf81f71c4d1d3e0938ea68a1f1fec3c2807500e61d3c22187950fb2312c3888fb70f32125487a860f059214fc3f08765053e1684287878b1daa1e3a3f0c78501860304256874f0f2a1f643cc844318961c447db87ff0fc12fc6196853915b12e7e30b82da8fff1e541428b9e8fc301cc24a916521e91f663ca874f08861f843c290070e3615543ec84b48fdb2fc43f68e69024e39523f6c123025a3a7a303c5b90c0e43d23a7d16d0fc245bc3a78c010fda1ffa600c7e101860304256878518961c6c2aa87d91802459c763516f8f0a11343a7516da2da1dea8b2d1651e8545b63ec916d018603042568c010fb61e143a5844d1d8e049c77f516d8f0a112c2dc8fe6a2d71e143e487db0b8a1f2c83ec4950f791fee3fd916b0f0a41f42d68fe68ff71fec83e87850896115c3a1516b8ff61f628b4c2790511459e09384b6a2cb0a1c760507d8ff61e563c2907d0f29458e068819f218f431c16d47ed8fb61f663c287ed092a124c3ec5161850a0aa28aec32d18591fee2e485cd0b8a030403987650f321e2c172876905aa0aa43fd4bf388c62fca8adc8d10ba5456609181211b7d45562d085930535454e0e28fc4a2a342640e28205047d453e29a826b0af11cbe803872f0e2545362e58f1f0b420a7a872c4c900ea01cc87251478b6229947f1c7190c123f8a62ec53918ba0d72821c523208545162989143865a2b62281c50303c9358609091428d3b028c34e47098a6e1c22576c18915d91afe06686be96d314e45b4420b9ac2082c1e3800c92d301ac4b4514382e6445289dc269018d44e623684bea26b0fdc09e847aa2673a146f681231d7d1c963928adaa263086c121512d818a1582799c08d011605a21d7c08b01220eba265cde71e650d3e1a785591a3d035e06b80a8864f132c1938374a0b716842c982989e4b416c30945018a02169241ec2cf10793c7e2e5850a8bdb3c7c2f68f249ea30ff480e4b69899a07341c341c18382086a58cc16d02d203ac4654af19ea22c645b44ac395862bc2895c0c5070a003286ec4cd224d41d62e69074990f321c86e51299e4638040f78f568d5b1ab455f4bfd857a243a4b0c96112d9077e0ef8db917fa3652683c5c91a0d449e2988386a23f024488f45ed8bda3c821bdc3010a4a13d41bd5125a26605a2891c2c91f79354603283749a4b34946ae8d508d9b00d4366512182f605a40b6808d206e03ac8778063001a447e182803aa20b16bc882511d857e246288dc37909960c141ae5119857e249a888d1111cce366c0938e52a22f003c2ad511581ca0462889c26b048944466dd8dad025a3a726ddc121024636ea886c525041d40de01c8035203a40dc0629103a12200326deccf113852f6e2cd85ea96372f6c3384ac395860b2c54143e387c636f458d4a538b96379c2d24a3f947e294a880c04105b53786292837a979737846e28bcb1e113eee05c82e09e6717346834de784fe379a317c05f0c5d37868808de09bcf0a0401d4ddb9bce3ccc0ff8dda9bcf07d40fb8de6968f16bc7dd460f8b5e183a529ca9505aa294a58cc495168d2c2e5858b1894a329442a58a4e9aef35dc4de510183f207b46ea50ff887e1fd62e382a28fdb1fd43f6848f0fc13e4e7c984f31ea943f66f88f6d03e63d1287dc5cd08020a042d250f789123eb401d810106ed319664c8c65094943ce416849b10553dae7ba8f6b05da3bda427c2cb109d2c66586849b163143c624788749bc33cb45e58de0802701bc00950ed80c6042a4e0c9c1057a26aa51fc2d3059e28fa875c4850cb943a607680ef0b4916ee2d785baa1cb170c28550dba1b63cb40fb8de08d3b122c34e4297855a0a5a871c7c921c3146c3e150df81d605a286ec5b116b541062e98d292081436e0fa81ff1ba930ae6158c36a1b312142f5402d803a00b4038807506720d9a86bc49b21610e6e1cd85ea8a5b08141b4852ca1ab0ab414a50d3855a0a6a7f7c49b1fdd2d161fa83f3168943461ed89d2a19f045475f50cd8b96141a7f7c3f71fdd432e1898aee8dfb1b6c37e44698b8a11a47fa50c987ce14f2861c5c71731298e2dc842d0bdd16ee2dc85bb14c543062e18b9887c70fd41fb8b1487ab0f8c1ea80c6a17b12241bb50bb88962c3a327c25901ce193a85cc5c90b4a31a62678c68a16f111c5aa50038626400a85ac44f11111ae619282fa885b1ae421650b18a3a30ac80b481588ae112c40a42258a860892855c1c9215542b624985af1fcd08a626282289d971aac8374ceb8b5e33aa4a9c44b08a2254a380c4630e1508a62908eca844b147411487010db6075c533822521313f0e7e185d6a1571484854c5d11f873f0c5334a9988aa111c43646ff95321bfa362c5b907ee126c36285f2a14b07244914fab8392249a66dc4451ac914ce245853291c711344718faa8453) (ReplayFast.packedGroup 6 0xab460d4cb19b0a16a403e85a704d60ab469b81fd1961357e6af81449b0b0084136826b1b89357e2d385ab1abe111422589e69abf169c6c28f1299c3338427884f31abd338667984ef19c137167e88bc49b0b111c5084bc58b4e0ab45e2439d873a0e024a2c039004a2512535c48f14d5005e00b833c97b32f6478e8f4503de37c25eccbd903ee07c46e24bd99e1207f46ea407980f22f646c281f51b052f660fb81ff1c7d01e672280791b1120fe86d90fc907b20f441f4bad975a2f646df4dc39d0223226e0c1f103ee373a61ccc391dba07dc6d94c3983fa07c46da4bcd979a30e46cf81f31cfd30e673a81f51b212f865f08dd3187237045f08dd31872370a6e9cbe103f607f40f88dd29b8307d46e0516986a60dd28b3c0b50116023c13b824088170fcc223840aa2cb14dc8b2490987ea03e4205453d921214f23d9c32d0f661f7a8b2c48706660eba7e4c32d20091c36240846d0e1919b6045808f0cd92dd62368c8888f30dcc5ba84789ceb07dc0ff8e749e0f14ec7e44e838b2e16842824e3382463a0a61cc1f703fe07f4783415b82b638ca182cc390609328e2cb8ca2a2b703a430e415782ae06828a8c3e70ac1410e2a19042a27f14dc1ba51238486009e0138d429de33bc437647238a721c8a619c539066e30ca864c24301b2029a7f4c3170dd9046e08d89e69ee306c4281411b862e2752072c0e502353cde16288b89e6b28240e4891a880b1a4435d4145828a10140978c9c9e33072448a4f138b562772202c4050b4e20e2202c145088616ac414882b080e101441d8f13105a12346948c490e2619e441182b308f53c4e2c3858d18f610da09cc1390fc1323e06d83a90d9531ee1a98d5286f7323c6508c7f18f60dec649488d8a2e2232598cb1f08ae2192593c45108aa22120a2c145164e169c2d58f1316292c9e2d485a713ee1484437c45510dd051622181450a2a14845938587069a163421e4b278b4e288a0a2c5a90b4e286c5938443028a115428d85a9069a222a593c58d0b0e110c21e41458b52161c2d385ab0b1a0514594851b164e10f20a2c5870b4e16ac2c685150a4205145984b278b5216ac1a68b269e2716a42d58521161d1e5602787949e1f172c14f44f98b7e13e2768c5410ad53ae607587729ccf02741224e6584b6136a730c5ab0d0d397e39f8cd09cbb14e41c34e59890e0ccc18e44cb899600ea0dec2d50b6a146c72981bd1a51394e0ee916897c3394c5f08dcc9ca7394c0f981ef1e31394e78781f91e69091e129824f048e3cda724c06901a6091c16846c183621b0271ac493186d38b62d9848f1fd110b61f985b921ea1254222842c81fb03940b980fc829312140a442b789120ada06bc05301ad1e9e02e87a69c5716bc46c4dfd80c60c7251ac3f7146936ae2a18528846b16d453240ff9b5603fc11a4dfb8a6e0dba6f2c48905f5374628885470b6e3faa6d5c15d04692ba60ae81551c552a3e7b884f31e71293e5748a8f05aa293a6ccc4291ac1313e5cb8f1d1eda07b47a24b97972e07ec0f88f2c972f3c4c0fa8f089723121c1a84b8f88de3fd2182c3051c35202e1248e0e8a7b387c72f81571ccd0c1673281571cb9092672c81571cc108d671a81551c5903fe0ad8ed0813703fc04d41a78392286a0d1d15b0add057e4c681c9121903fe28d85210a462e3a04dc09b172e14645c8409b8a2a147c5ce407983e6390a021c04305b501261738481096216ac066836102be03fc20a84bf034e313c5ff85eb060a01e43a7804905e2201c04d862103f207ec20f81a302e636c2024c0cd06c203fc20a81a70902057c62785ab0bd612fc18280790e9e01241d382e709620bdc2bb832d046a14f410e80970c42107c0d1817502e636aa11ac1271b3101e6270807905ee08e40e9407997fe033417384b105e24144403880b00f2068c0b98de5026607cc7594079846a087440380cd0ca6429c03c8097048e092401f8dd0901713841d390c880f3194c8538651100e0334041821d012e000403c8353101604a46f2cda503ea36c25ffcbff0266049c75f4d99826607f47644807900e04cc0938eb8900f36646d3474f900e04cc3a74d9982523792403cdc90252368a402c1e903ca0a440dd4745806a04122edc03f012d117e0748118834f12a417384b102be03340d38655218a03fc20a836101260cb41a98f81080612c417381a70caa176c402848107ce422c25f8807148205a40c3845f0e923efa22fca41080612c4402845f0e8a3efa405cdad1bee37f40b983b30ab5117e28e851108be37dc82e8dfc900f201c28f880a900b36c470091151bf50e7e240868a81ff0d8440280ff025e11b48884305873e0c1207fc0cd02be2014023840309620b9c0d386550b0a03fa402c36102be024c35b8805090200fc89c82e7150a12f48918e531c9204cc0b89162950b05cc0939162900b2a1474984bd100a0d4c6cc4e93890244e2402cd9b1b1604a421488049d1b3a4c2158e8ca247120425f814b06ed033e0ed80cea22b10a422c505d86020ecc19f4f81807e0b6a792c1211c29240602b81d503a2239e29c837490132404404819d11cd0dc6417837110553a9e0dc81e29d3f01540854e6996fa2c9c2288b90860b0c1482e44338866154a72ac3bd096938a629a823e9c4f096c2b74aa9891e12da305cfe10c16312a4b6c5c508ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24708855303561eb41df83d91c3a09cc10e814c801f03848334003806e000c70d800f07620f2a007c00f1c4203240018e1b1c0e00a401780090786382c063817301be35f40938011084610a417140118006386c0088012819300a4017800901920df2007c035001e383c0dc800f1c1e381c0c080031c3610ac00880e3022e42fc043881b1c21045e01a811709da0792007ce07001e0a1c08e8e16801f000c70d824f1c4a13d47038181085600440718117001e42fa08ec11d1c2600241428146849f0d041278e0a868300dc0448388849f0474709824f1c0e06040018e1b0856004407188a7217e3c9414282870682385a08ece070302000c70d842b00d600440718a7503e635f47058501114e1854094869b023a387a280c035010e28fa171cc711c3d051e1718e14822f000c70d8e0701c600a401780090192031c1e183bf1c42187470e400380060d6c6be400380060a1401a81e3028e383a001c3c106b635f408b8e0f000602462808e12800700d400480910005045e1ad81471af9000e703801101c600a40178009018e2b0c0648d7d1c16049c0b9811712d206dc0018b9e812302442818e248a0307fc71143cb8766424470e438997aa3872127c029005e002406490668023093c01a81e3049e0e24712825900210e2612780e3006a0e241e783d10796386c7108e1d0a02079c1428e070856196c7eb87e08a030e2427683cb1c3a0f4471083cf1c36038c01a8009043638441288e1705ca0a1430e8e068713093c014802f006a0024063821b1c22094470b8be917890d0e27e8500849f383c1278d5d1c2102461dd83b71c363874048838886830024171c2f105c504ce068813305b50536129910c828f07dc711411d86c6388c3208e1880130d0c6be8e0b114a387c1a086431c0e293c09480091c1e04740a3814c914b0d0c1b28d7c86831a6c71183431afa0024707836506b60d8470f8e1b1c3213cc1a084291c0d0d0e1a18e22877b0344705434380120a3e0fb8e0e829b0a1c70b414782de06140c48e07115231ac7104011951a385a004ce07028e00446be814d0011051e05c81e3004606c47e883431af900460a380b903c200420a3c0b9028e0792004ce231afa07f47068e1520460a3c70380091c150d0e5f28e0c853b381c0a6c1271c1500266be80d11c2e05bc0a68e2503fa383481187051ee20a142768e1b114a38840c38e0911520a7447e8643036e386434d861705b6002419f83b3115905366be80d1068638240c38e21077a053470b816f018202f40348bdf17ba07f47068e150362408c4528705050a0a441468e1b09fe169407983071c32455c47e91170c212296068816f017210ac1dc801304b2092c1288e251c2638442ba822d04e50d0e0a68d7d17da386c1dd8343036222925f6c0e91afa22940b78d7d20460a1447e83531c310d0e074808502de0d0a0a6cd7d04a609347088e13029a22960fe8e0c83730a140f1411f8312229206ec1b91d4e0374008c1e51fa2381c02c8e1909da382c14283651c3e04a41ad8e1b085204747eb8340801f003c008811e97d32f9406f8d7c97cb07f471141bf837e086a5e2ce1520a23832561c07101ba031a548c1750496156a452c3c518e10c1e18388a48aa73834271c1fb1c250e161e58384841f094c10784e30aa52a361478e1494f707d47114a7581aa382a527c35b1c3528fe10d8e109473388c0f882091c1928de11b862e928b115422b8b1c90b70afc161899681ff03fc548484f949e2ae41658a7a908729d457382cb156520f641e8a4d05aa2a3241ec2d3059e28da21aca4f05a60b3c51c4431886a10c42d2481d9026213c42d4813907a210a38ecef71b7204ac74d450d947e2b0a1cecfaf14e90e0e09581310266392a1bdc813103909b61fb847884af0bf4451401984ae006413583651789095e658826b04ae16ac74f85a7055a361469883e71abd04760b984290239095e00c826b178900666e28018812b10a40a2402d80ca0ce200cc26b003203440658c77225e2f9200cc0690b16161c13585670aea025412b8c7719163284897822d008a2f944a28c7f04a6006464b83dd06b20de42828c930e0a0e341bd40198aea32841298be51916110c2ba8ca10b5216ac10e83dd07b20de4016826d192605bc1db838d0031095e04a85751962162c2c3826b0a6a087412b85070a0a01cc1e0826d07ba0d1c1ac83831972353c89781b10d7a04cc5fd80610c360574611438382de01a40228383045e08dc6548ccb1986094c1ce8133197e143416d43838b4e0e0c0d886bd00c20de41568d851a5a2fd4096804502ba19fa1c1c0bd00e601dc2d5821d1986090c5f481330372186c01d81530212019a12bc06904ae01cc38281e5120e00e40d48ca90aea332c1298087043a0f741ec837904da32fc0b78525076e425212bc71d04ae00ac00e86bc84af15d404a871d045a09ac897894500d208742b383dd07b20e0c136816f17da354c6bc8c031ace33bc022838d076e095a5f6cbed03ee33ca5f6cca503ee33745f68ccf19ca094c17f838d1bc132960348ce109e20d646748bed199e33940998f8104a6143204ac5750b52162c2c383dd06a6141404a81e519fa1c7666381f7194902562d485ab00460252136c5a904da14d43a68d4301161c726e2c26b0b4e0ab40fe8d3698ab169c62a4d858b4e) (ReplayFast.packedGroup 6 0xfcc4f1c3e513c528061ea8a0d152e27cc22585ad14022aa47164a9787aa283454b8ac309f628a2561ca97088638c22dfc5bf1ca52a5e56183d5141a2a5c38d8555207212d254bc5ad1552175a546c1e50e0a13341c345fd822a17f232cd107189516b632c86e7140216b44f9872b07aa283424784b50b5a27cc1ea8a0d05921b447db90f51455285e2498be28b5b0f545068ff7145213ec2d649d18a6a09ac45391128b5b3fdc51483d50cb2283451585af206a16b2461c8c31069269e2e18bc3204630fa461cb0d07aa283446184951455230e1f983d5141a114c4618a17096a1b4c36a86ab0bf63f847f8831313222b646128539152d230e1ea8a0d08a6269c4de84a10da61aac5198d65058603dc07c89d11242214446149a787e60f545068453184a2ef44c8472b87aa2834303c44d106917f616a82790c0d16b65f3914e89f7115c41a44a1833a114c25b43d5894228a45cc83e7144e0f5424684a1145228ac2e18a1f166a1cac2fe85470aba17144f985c7132216b44d3847303ba13ec76684291f49269e2508a2907ce289c59184a1173228a2145c2790515235e16789a6908f211c17a44a1894228aa3c9c53b1cc11e3e46b85d289430f9c513852307aa12343c787931a52312438982c90cf2269c16789bd05ee0afc1598921094244ec2518a8c89430f5424684a1151b27cc7fd8a00949f17241a68d489213151c7de43d59212285c1f38a2714562cc45a9844316ba28a456d87190c1215bc12d871320e6248452789d1090614ec5bb85ab16be0f52527c4431da62a321eac8c316ba28a441a8909142e0f9c5138a2b16622d4c2218adb0e3218242b5853f0e262d944de878f0f2616ac4f181091da603e44e88c1b183e0f54154490994562d74514883516ce230c527890896cf28ac1f38a2716ba28a45a9844316ce14e45b289bd0b522cc456d87190c1215ac29f856f090a17ac1b2910f02b208640bb85f696ef096c24185eb149e028c82b4b6787ce289c5ae8a2916a6110c839892096630f9c5138b5d16612d961f38a2716ba28a45a9844321092d7e0518b1904892d762398b538c0231025a0c34d0b920fe421b49098b5e0f9c51385a9058e248429c85eb14ca120438989e314021aac22a89089663148c5144b238b86146450f47f5887e1fd47fa4601890a12fa1eac2dd07a9044e71382f88223044c0888600961b3fdc4f94ac39fee28a2554c523144d2a3623689e294f7113c8674a759f961f92531c3171aca153426c4a4f9186076c88589a7027a280232cc659124128fe51f8b9d0a962e8a51fc5430a8e2e6a51ccba1174e15045d249698b9210f2392c17702ea1c92485c3e708e9241e1958c2c8dfb150c37e86ec8dff1bfc2b543418a8e0d0247ec487063923be2648ee491d3146484940e381c60a6a471c2df1ee922ee75781271ba922b61328f6c8e071c0c2fe84f89153112c85448a783a6075429a9054914b0f442b2489d824e04a46c3487d82e60682439cc9907a245422b9c5730bd521a60978656828704b40a148618b420a0413f8aab1859134e30e84d31fe62e3242fc32b1bf5211646089e101f220ca116c5432131004e1168012903b0ee42598425067a101422c463381ce18ca409c05b014d20064098801103a118c5b0481d900211944fc4801890e275c240881d10262004422837308e22e2c44e848f0326238a422c47116f5207640984711749204e400848110262e1c5bb88990326211436a87151f6a2072422c443155220762318b5c902720744098373140d20762408a1310022074221846310fa344c43a481d9e5e064c4748a069027121c4eb48019216120424388ef11fe0dcc482844308c6344c47c47b789262002396caf117151aa62dc8e4d14c61aa4396812118691eb63d68f5f1e4e07bc70247ad9b82377c0fe8f108403148c532826504011c7618b84d8866b0cd463a469b8992418232dc34d1785190629d82448c3b00dc01281048c2b279407c88c48aa7276c07c88ba8a032c8c280845508ae2c32281ce39166114065918b531646114c58a44f5891e2d7a274cb41092a2d92271cb67213a2de21c4c389110e21a42228872899f034447e43cb830e40721ded133077a39440988da8877b04ac0928d9487130e2454c88608713114442f437d8b2a168c14c43639b5e131c71743418a22130c274411780e6045a19fcbff0e390c1e1948b9085c714e41ae429d8b26165437c429186260da434e428f888e3592143c5870f6d093e189872e841f12241bb835f1bc906ee15f89a0837314845c04147831212b208ec07106c643da048c813103a0b4c16a8844802315d413a4003802235f40018090822f06c418340dd88d60ab2001c0e10006388a004c525041d000e00184ed01b9000e0088d7d000601cc14740038eae00446be800300122f7c5ee81f703fa03747078e0d1c2a1eb481181b105220ec414683bd060e38641a58e1b053a1ac2071c1bb03c903760088d7d03ee07f470787051c19004606f80111c4a1d5c038800920cd032602c8fd08027015c60940119c4600442778a4e802300447078a7b1472384a008c013120e1c14008401386b614fc3ab8071000614240098057036200ec26785050b96408a009c53f06b614247118e0d0022037427140119c460d84706835b1c360eec70c82fd067e1a4c84f80df0eae)) (q (ReplayFast.packedGroup 6 0x42c3c08785018603043cc84ab09261fb23b4c44b1c591d967908dff03de3d522c0c1dd0a3216023aac01d00561da40e8411387ce044a127c0a713a1044e3b2824f022601cc038802b003a074405b827317c1093e24287548227044c06e824f02f601cc03887690f4217ac2c78587053e0bc45f047a18eca03043d0823b170a1d523d0c76900e601c45f0476982f6007401586bd1841093e089817b00e601c400e802b0f761f0c3d085eb0a721da412747a1890a1e823e1c0b700e601c400e802b04e607445e547bb80e6163c2c3829a8ed301cc038823917b11d9616087688227044c3b247a180e200a400e810503be1ce2089d161022611b439c8029003a042c5fc474b822a3b0a3a4c0f703bd044e3a587a10e9208d438c86090a46044c06e41a384b6068a3a5c74b0f4301c419f46df8fa61f443d08073022a3acc0398071022a30746d2446f83de3ab206ec02b003a03740398071016e09bc0e88be0820f2e3c23785951911037608380dd0f3e1b7c3e1873900e21eec2ef91108dbf1dbc01488cb0dbe0ab23cfc07300e209de61c8ee31b7e07bc776410784ee1e7c00c853502f6436413b817b0a6a0e7c06e8029003a041c5b78bce81bb037439c819d0f0a0f9c13b479f84ee0f9c3e44277816e01cc038827717c21e7c5df47c98e72037403980710f0a06745d6479f8ede01c405b80c300ea0ab415185df0b8e0d9c5cc879e8f8b10ac75947c3855a1dba3dec1151d391eee03883831b4204946c647b988961962320c0a30c811a1629c90ea85df1a14177479f86560fba3bac96302f1182e223860a8edf1ce40388029003a1dbc201810b03bd1dbe0388775067e118c236850e8e83105487646df8dbe143a2efc46b08e6143a127c1d51795037612780dd016e01cc0388277107d093e3a087c30ede1f2c2ef801d005607548a28bc71dd61eec12787bc8edf0374039807117b11d0627685df0b9e438c06e874100ea01cc5ae47418bbe0374039876f05920a543a0879e8edf14fc3b785df1f7a1f2a3b7c4ed21c2177a3a0c0dd00e61db22efc7c901ba177c8b582ea81bb1f2c3a0876f174203743de476f9636143a3a0c7410f721dbc15647c19d9210ac7ca47bf83f237623b7c567018601d403990c108e61f0c2b185471f2e3d642798fa48e831ee422187bf0f7a1d043b747bf80ea19c461e848d0f7e11a43e447bf98ae348c3e147418f721d045d287c88e83121486087410f8611243dd87f10f82374424d87be8f731f141f387b8974b113c3a047b98f8a2e943e487b90f092e963c28ff720fa1f6a3dcc3dd0f7216bc5d287bb08a217547f38713091a12543de8671189a0d7c62b8c2d0f861f042898ed2974b16bc5d28fe7091a12543de84630ce12e9622b87409743108c28748f7889e401a09ec49b092604f447b46a18b42165c2ce85a30d42142a5cfc5370666121c62f4b9d865644fa079c0f302cd2e6e7fa859306d925be24483508df3164c2ca84710df1102e07c840a92ab25bc0de892e92a713340d88386920b254c4ae844712a923ee47d88f7093624125b3d02f16ce27ea456c52311592e462e6843d187a166c2d184ca8d330dcc34c4b8d88da12041a845019f5a0bea265d07509950e262808388971701bc1dd908c952b101c40e42b985722a5218fc407009e0c7a454c5b311512406382836103622e2c27e890097172e34811805717161c125c6c70506c206c427f8900971706c464281d4970f131c2a084788a53174c38981d70f1e087c2944b8180ba07525bdc2c1118d2de67198dea96ef023c7e94b679426126c4f64b659e062e025afcfaf1f7235025aecf8f1afe3d1251fc9f9088e27a230ac615106d28e651f8a3895c314e45708b6915552d4e051853b12b50ff61fe8104966b39642cf8708966311447fc4b238252362a570cae106e92c366e189e895c31ba40e7836e95bb2da46b54adb8caa41ec0bc45538aa620b2561c82301f2266a557c3f90fc92aa641c88c701f2279a544ce6b22b23a82071c5a101c52a0e2d082811ad523960ce819311c928ae55782bd15c1095612a82511e51210e15680e2907b0d7c1a98c3c837f20f4421414f8b2e16742d181be81e303c40a74a29933a0b0445c4a278b7617045414a1f95e22dea0abc17102ad20062448800828705c40a14a0d8b723932500c0871c91004607080108d73121c35c48d781963e023ffc26b1c5118960928c0084c710943ff42178b9e235a105c535222505f62cc85910a0a0d6c28383e7069a129410c81590676098c105881b02fa14941ac82170c4a04fa4f9c2810535278e2dc8fee937b04946dd48d78b5e321a3f8c32d0fe1230e13f8f5a88bf074c0ea81b3151106d603081b482af03340ab417982f2117a2edc2230bb520d60c28d428dab165464d45fb8206040463445ad862e114472f44fb88ae33d480643d587aa283451590350bf628a41ea8a0d09f628ac2d683d5141a12dc2fd9105145116b62d689bd07aa1b54506472b9a02175a2fdcb0d14560f5450684950e56287c2db85ad137a17ec46b8be28e57230c4f146d5833a20d2368c49517c50b2e29a8e6085170b2c145460795ba165480945fb8e562c322d6c3d5141a2a5c4f986070b5a280451445ad8b5a30944c845ad94562a5c4f985ad144e0f545068495096a1b447db906d143e1b542fd88351fe2) (ReplayFast.packedGroup 6 0x74c2f683471e69083e3ab8aaa829f1d5c27e826b0a6a0a342c7827f029e227207ac06701e21ce42e78757088611d41ac84fd01ea12343738293031716bc8038fe70e263cd436d8a9713ba282426e89ca81eb45342e584ff05e502ae6f581fd1e35019e03380ab171a062c1fc84a48157019c39c83e706be0d4c25283f912d1019e07887390eae0f7427e820f1ce2003407a834506a225bc2d185e9051a02ac07881d3068a168c2cf8bb10e72172c3ab82af1636019c1ad82f38a0a15d417b42af83c240fc0e1428d855e078478740f58eae1ce407884fd07ba39c40068321065e0d4c07a8f1f03c22c6a07ac757065e083c39c8b4107ce1cf481580f4841f1d5c39c80f109fa0f742d585cb06b239c4006820f0a0a3c7c2b88575051a10342f5428d8b56169414682f2841f1ce41af846312c6110c3ab83e70b3e083c17d847b100113f616e8aaa88f732ec1a3d02d1fcd0abe13581478436227207ac5a10982167c07a8963028e0a4e2908a1c828f401c38d8555026e051c0efd02d0969062e5ba834508c612920a3c14703160fdc362849b08f61b1c38a85ff11ee0abc424418b8a422d2a0a3c52116c503c60a3873915c2294c07882c90b9e1ce40a38ae1068e258c29f82ad0b56172c27682850eae0f9c1ee8aab02de061473886eb194e078427e8293031616941fd85df065e1f4c221836508222d1c0ef81b906e23f9a0c5cd2f1a6a34ac633915b188d03c63ab8739068e2aac2b883dd0b96173c0a382ad1ce2003414c818b0b561a1c07847d38eae1f4a1a3c739028e2b841a38a5387ce12921a3c3470e72051c2e78ae1055a172c142875707ce2aac0b781850dd61414529820f8b3e17ec10746eb86b60d641a9833f06e23b046f78f7f1db62adc77c43478b9e0ab42e583471d060a621a3c1470eae0d1c2e585cf055a1bac5294b1b8b56177c39947d394a61f4c4b746eb8dd60a62570c3f908c62a1a555c3d91555294e63e8a5295071484595417f82fe1484423d0bb16391c7e15e899a899f2c2c61b417f8a4236da0a3c73907b21c7c2468a750b961ce42e78285028e2b841c48475108e168414682931d7e12b40c38ed901d23dd475f817f099e141429f85750c1e3dac54144cf9dee3afc1ad83531bda0cfc2678f7c95c31c7c246834d108e168c74189690a7e110c3078dbc908f1c7c2e587390b9e1d5c1f580c70312452a0a3c71f14ea173c423814721a9211e39c8757069a1424651884715552ade07484ce8e3f1c7c53a85cf07122abe23a82ad16ce3e2238fc34d0b9641645578ab7088614fc2e782ad0e3e0b2456ecb471b792ade1a68438955f0d3468f859f0e412aae1f580c692c716bc4b14a838a422b9a53ac3e70e71294e29089b892c716cc2908b58913b08fc5c0824089ff167c27f844090eb37f41bb4861836a0bea423c4a318c920d641a8829089e276241ac44708aa20aa403c80716aa115c43a4807889642d23fdc2bf156d1fc6190803a8dd712242d186df065e1baa3f6c10103691f6e227844710c51f4e08186e08fa3078478f401d820200723e5cae30fc62b9a3e4c5cb0a0e3c7c1a5c34b0ac11f0e16e80c68e73173c42543ff87fe1ce23ddc1e32251068e2d781130592068c17b468389121a0a07ec12101f91e861fc87a08f5f0c4c3d1c461155d1e862308a748e8f0aa43a3479f8146122c0b440b78a8602da3a3ca410e8e1802089c1131891030e24580c28f33112c192474f8e9e1e64770812b1d2d1e663a78db28a03201c777401d803a14023c5c01d16ed1e1600e8b908997007426541b5803a06d23bdc01d15c11dbe00e8adc8eab007454145fb803a17ea3a6c01d10691d1e00e88468e870074430473d803a31a239cc01d217119ce00e8672801f00740074733803a294a374c01d0dd10ade00e82b68dcb007488f46e1803a43da36fc01d1bcd1a1600e8aaa8ce300743a6466b803a19aa1bfc01d06fd031e00e80c68cb300747df403b803a00ea2efc01d1f59153600e8fb28a1f075c3724325891e1962124ce8d1cad05ee29d865c82d70c5c2d6857b0afa1b8426c40dd9da63342039c45500e5030e051869d02d60da47e640c18a76028c12140b78c1239942b6407586e61eba039ced31a1501c62a68d6480570c9447e402983c2433200ec0b7018611a405b802b0186037403980710ede0a8400e874321821cf4014807508523a8c6d281fd1d6d01d606e80c30ede0a8400e80b721821cf4060802b00e601c46ec8f0d03fa3d5a014c02b00ea01cc0388f0b1bae07f47a9401d81820374061876f05423fd42e1801d0dbe09243bd401d8186030406e8ff50b2a02dc015817b00e601c4014801d0fca322408290eb17c21e7c31e8049113a1e2a124c0c100e200a400e84030892042c88840c18bbe030a05bc0b7018500ae061802b016f3fdc287402b8056007406181d521ca1d5405b848117ee03043a385df0e7103060618755090205ec015801d03aa07443428b6f17ee02dc03a80730bbe3a2473d84f31d2102de0618443016e1f6c24686710a1d02de06e80c3088640240bd80c1016e01cc014801d005607440ea875521ca1a142408483029204145b780a700061e14399873d04911e1606190e501ba110c8048c050fa611247fb87a28f030bf418d473980e24442089c48d0c01030e39c81130ff600a400e850f17e6))) (q (q (ReplayFast.packedGroup 6 0x133c03385cf12b20f9c055814f00ce40ec0dc82f3092614841a340ab8b9e019c15283e70be615d4550817f0156408c660880a954317241a68aae8157173c03382a5153e0b7c4058365015517ce26785f30a7e0f9c29a8aa1156e05fc2e4834d028e134482f4ab7953e2b72550c5cf00ce0a942678535154117ce29a80670b9e0a9455b85f3153e0b7c7b481ff1bd52ade0338aa1847e3a9c5cb48539aae26ea424c84908a242da2f9c35b120214222eac0672066133c1f385d50e223edc2e782a505be1d5c3bd8037009a2da40f388090be62a3c274480980ce146c21a409180ce0b7c429809110123bca427c2df1e823dd47c684f1086b10d442748e396d2211e0f1865a9017019c54f88e282b7202c574815b1d9d1b166db8846866f14c43ab848922ba0cb419b859f0d8a1ba2274c4e909263412539c54b07a92966599845117052516537845114b111ee4a2847a94bb166410883611859133e267851b0f91053e290814e920b44644d648e592fe0afc48644cf899e451455044cf87ce133a393ca7308a22972267c3dd00ce2a842988eeb209a0c4c19881d112a6196c47b853f099e241415f899911ca26844cf83d51a2e26b2267d0330baa1c4c38886ab1f6e133c4f491411fc22d22267c7270c1e133c1fa83f3205a2cf2557c5751c9e1412550c521123b268c15f891c90b7216c5fe8910953f019c29081be952f0b1c160890e95070c5c566465b8b92196a363c3330d8d1f6e3ed823e94eb14ec34747a189461e8251ecb6d091e2d62515c935057e28f250ad12d05c90b4e16987e292cb248c16388c492c7408c47b49598552309a47bc3530a11219e075896481b30364409458f8b1e2f0a421c85b10862442430c05d00c205b2429c51b10a5210e16182bd0a462502404c51b10111b1e2448537173e37ec08086c68f93247c15f89a481eb2c9c590845710cd036e4e983d506e6280a033c06701b61f2442180f50e1a0cb423687df07f618fc1a5c3e90c5903d603380f50f92036c43085390e1a0cb482990e7069521868a18066908712047e480668f9303d4810852301ea019c3e485390fdb248c15f89a88f9303d403384c90a46036c1ba831313ca28bc3e4834d190a0f5c2b047c98e5e27d239ec73d03a10d2e26485cb17860d2c283473d89921cf23b7c0ef21d91cf60f087c88dd714e43b74273817209ca06dc0f501b6408234ac0e104e50db62918fb081b7019c26480f50fda036c29c8d1b22d20fbc34a8c8481b7019c3f684c901ea346c37585e907de1a5406d87c9190a0d4c1b6873d21ce05b46c9473d91be43e439e47ed87820f14642473d91be0be2375c4c90b9630fc1ba9169066225645e140f587ce03d219bc021066e1cf4363c3270b521d5c1ba859f0b32164c43046c582023792223c46311ee10ea10bc451088e2bf207ac0670a6216a43ab86c70dd603d4196915d064e167c2cc85930fda379207ac6c501ea20f428d8a0b042e175438d85551085045e6de8117042e17543888fb707aa2d9c3078ceb1daa35dc16789a490872d9c25a46f58a362e0a375c0f50b9e019c298836f065a0ef408b84a5155e14c41c384cd0b26258a363c0f500ce14c42e786c7065a4574193904b0b3e16642c987570e8616a437588428d8f03d42e786c508ea1b1c3ab86f509fb09ac27e82f68deb03d42e786c508ea1b1c50a8067107a1d8c3758593185a0d8437a81090a3621146cd81f71cf51b1e41e85cf0d8d28560338531070e164c86e80f512c71d5c3a184fd03ca0a7a362c0f50b9e019c3ab87430a6217344b182ad0d89258e2e680f500ce1d5c3a183bd0e0a13f414f483d8a36140a375c75709fa1baa1dec53106de20f41c3411792c6045c22583bc92c71144223851b169923de0c4908890df26cc343c2bd13390ef628d8b1e822f146c5884007800e34ba07ac0670a622b642e5904d10de13248a287570e8616a42e780f5055a0844343829b08ea0e2408b90e9094a0ef41b88f8881eb14c456c833107b241343ab874307d603d416e86e703a2254c78748e5953e112c550486f86ae24045e14849964a112c58b4727a00e183c3898727161520264048191032e22023edcd7b04811bae3ab86eb185a019436f86f5053d1bae2d086ea8fa70b241788d69168d1cf63ab836f070e0cdc37446f58a622a32375c705053d1b1e15681091d0a146c42246c5951a0a6a343c4c90b9616a43ab90fb022e434a2ffc7db10de2c3a2f6c2bd1345163e480836689ff118c77b447b90fe1144431440d8a42146c51543478a362daa149c3470a420a4c22b814e868f175438d85550a420a4c0a788e509710bce29085cf029e3f9c28d8e68837314840dc42af92ea0afc55c42938a36222a033c06703150a365b28b628373146c5c9418b8a42146c50a414f8a362df2033ca7500cd03c61c0800c80cf1ce41ee87390b9603c403380f7055e0b740a7829305ee15d4146834d0a0a142461e84ff088612340c58a8303721bd425a428d8b9e258c1c48475094a0a32149c2af01e20b7439c82f315c20a4a179c5ab09120bdc2ba817d0aed0a4e815896308f60a4a157c20f0e71019e39c83dd00cd03d63ab80c680cf1ce41f3806701ea1ce407885cb0eae0d3427e8c3d05e5019e25280670e7203c40a7875709fa173c1c4896301ea0bdc2ba828d851a06e48178fe6851b) (ReplayFast.packedGroup 6 0x37443b89d2864b229c8428324873f2094003839f000e16d42e887130db61d2c0eb8461137221dc46d446188c226e21cfc5cf05563e2c2318ec3022a26ca0c7c3e70eda001c0c78d930b9e0aac77d8f8b073e29544048a2694ab45144718474944f173c1558a268edb063c2e782ab000e1db442d85a91a7217e2374c10302021ba23b6c85b000e063c2e782ab07da007452a839f0b9e3e2c23a88e319561db46ab4a558b9e063c1f6801d000e0aac1cf8007031e173c1558f8b08ea238c513ccab0eda26ea00ec48903721dec1968b69039e00721cfcf8b06be412a0c7c39f199a0e7c0c78df91062001c2da85d10e221ad42e782ab14ba27bc52a8a271411297641889fd13c628721cfc18f073e31f2528c8091df50e7e42d818f14a20e7c2e782ab144e001c2da85d10e26075c43b8a6114aa2972530c82901ba209a52ec9dd01ba272a52ac0070b6a174438d85550de129461cf80070b6a174438986db0dda0c4c657439f831e0e7c63e486f8b9e0aac4378963858a200a437c8091e6e202e08a8e9a873f063c00385b50ba21c44800839f10de118440585cf0556242c4b144618b6a001c2e8871310de075c2e7847508c220a406e885b10ee209a230c5cf055629ea1cfc0070b6a174438986db0dda0c4c230839f10b5202e296828b2156243a1cfc535073d11860c780070b6a17443888fb70b9e0aac42d880b08c220bc7ae883a90171c447db89ed13f240b43264461822a311c165418f800e173c155818f1372202c2308109116620944d880f91d0d118600385b50ba21c4c36d874b0a6a11844598825136e064c27f480b800e16d42e88713031e26cc355880b081722cc412840b1361202e00385b50ba21c4c36d86ed06261d2c29a839f031e26cc40589b70f3226d20c7c0070b6a174438986db0e96173c155818f137216d42e887130db61d2c0eb84c514ce1bb40e283130182236c513c46712c7315469985f891b71bb418985b5195e26dc4d785ad13611d2e4dc8a67051f0724488418f8b6a063c4dc8535000e174438981d70d561b6c376887706260e7c4d989af051e26c21cfc39f0b361f7a0c7c8250b9e0aac00388db09da1d2c5698ad10b6a174438886b51f6e1c4c0eb86db0db21bb443b89b3138626bc08a8495141a43d418a842f04b21ee40cd818f1715236e4dd80070b6a174438c8545098e35dc27c48d594a22952230c39f08c234ca28dc51b1a8228ba45ec279132d229e2da85d10e261b6c244900506261bb44004877a15213147788857838a0c4c060485588da1f7c1fd83791f0a209c1b9882c909f11b43ef83fb06f23e144e3837313d519fe065867e82d711440b548438b66289a2edc0cb0bb51dbe209876e80531344014483d8bc6448235cc3fb0d710d8e2f1805300aa05b2088c06b022104762a5836280b3016408e467f809619fa319c1310c65094606a8a90835f09440d7452d857a208a060c0c10a5a1a72405c809116620940c989b690130b1466288bc900328744c68a190be626e23e5c8db07a90db64e989af130617cc4eb4293804a0284031895a828f018c19c410b9a5202dc38c4091838a42a2004c1bf0f95001e0039021000e019c404814711c62fc42e780090a720a4c085836d15b20c4c291809110022792404c0070a461fb2085c7470552042a004c00700124082400d00f022d00260a380671002001c05280089003001c42145a5890a437c35b40f38bd217842d290e901e51d1e23687468deb11b453d40c38626030a192ca0f106e27d40ce832514051a864df82bd13511a2e2f689b88be7150c5af45d587aa26ec8318a248a9b215c53d8ad68a3732dc1ea410b890a346c17c851b187e1a6c43b86b702d203ac085451b96322184267c23710a910d62318b40881b2a5c44f82bf1161100651a8a068527148c14943b7814a413a1a3c45115310a4e003829312c90c9e687872e85e727d422788368527001c0a38067014a00248104147800e1ce208bcb45081102ae16288d4812316cc2da8a6080132da4264853903c645a428440078012133c1ec80070aca453a003c0090156001c19b840c800f133c03385cf12b2173c03382a507b20f741f38009015616ac0a38cab022e39c40038577081a0824048829308c60cfa149c0ab065a133c29a8327001218fc22185d51001045e03385cf054a051c0048cab022d093e2318716828f02ac0a381b9865a412a0a3c067001240ec1f3829280130f7426780ab00ce173c0048489028e39c4154800d184e0b7a0a3c5350d1500261f583dd0156133c29a9143001209ac0a38023049d00261ee80ab099e14d48a184ed043a159c03385cf054a2a7c16f81b90aea3dec0048f390a120d6c0fb8dea80133a9c0f18f61007206a41bc8f73076e00220dcc067099e02ac29a91430b9e0a941ee83eb05e606e21a1c32f00c20d42179cd7b0a6a1f6c4538ea700ae20fa0dcc067099e0b7c055853522862a7c2e782a51ed207ec78d414f967e0a3208bc06705be146c21a8f3903ea3da2055c4cf00ce173c4ac84cf0156019c2e782a5029e045c0bfc3d90ac9045e3ab84cf01561dec03385cf054a0f9c0a78b6903ce20f481d884f022e0d641af8401185a164c220848d1fce1bd44048cea829f29745b485a90a6a019c2648eeb209a45a41b086a10a9a053c2ba8343107d053e03389628157)) (q (ReplayFast.packedGroup 6 0x147c58347bf8a3e2e8a15ac67903ae0ad482347b39652147c59c44cf8176237a02ec05d099d0a2e29a828a856b0ad47e3477f8efe23c41fb88f28a1f2ac428788e889cb08d427288e88edb1db458147af96ae2ca23bfc3f507e623d23bec8151032113c4ae47799dc63aac0938dcc8edb111457f474b84c21e3a396c37315ed1c0e5a7844f1105183e2458b5286930d241f7451b9caa125c30741918322146c0ce89028a3721640c888ea832f065c40644f98a3613e46cf46ff82da02a405c901c8c9b19345978b2c8c9b2cec6768b3689d313a432646f5a19208fa0c8c19303222b7a288c5111135065e443819710b119c68a48b6c851b0a341b6466d94722baa110c2211e550a3614684e90a222cfc51e44e989d22dcc2478b5a851b1934288828c8c9b13a45c1464b95e21cb450f848f16c117ce2cb85a3221117565bc8eba8b0705cc09f44619f3a11847b2454d981607bc603451b951204b40938e56886310c428543ff9a0e0ffc01d44ff9dfa37d40938ec489f345646d844f583ee078c7aa447788ee2cf2279c4f509e213cc7c144f59e7a13bc7a344e39e0238040938ec889b313646078dc903e63c5a26ccf310f7e3c32113cf091c82089c79444618a4a3e9201fc041007e000a20dc3c3097d102e7d38f670a4a3e7a1cfc5430dfd0db61b68b511712126c271436da13a13d4271427385f20bd413982e4868f1c0c2b543258b6216bc52c424d8ad612e425a856f1caa09340bb904881873fe48a080f70185023e047808b04850b4e1fc88fc858b131446c885714cd0ade263854b09f10a2e33686711cce031a13ecaf508962bca0c7c34713b2112c4ee4075898a1364801841a803b0b544af400987aa00740048820803b00240c78455003a01d452282c5119901d600e818f08ae113c0048075056e09f4055828a856f291c52580ab89023f2203ac01d031e115c2278009000e01d413e828b0f460c4c570903b11b202aa145c2c511a509f622782c5119d01d65238a4b149a1e8c3348ae10626290c46a8075149100760c78455003a00244c2401d831e00242278489003a3f244c3401d831e12240038009089e115c00e827d0f460c4c4c68e2b132909f62278986803b29b452f8ae1200a432c53740098012216a00dc31700e9002600d800909fd006e004818f08aa332400d818f089e002400e827d0a721eca13ec5b5000e174c38986db1e6e1e8c18986ed1999007600d818f089e00742408fc91365007600d818f089e001c2da828a8037063c22b8cdf001316d40c78443000e173c15380090ba61c447db801b003a20d441d864d1a82123429f854b149e20ca13dc82908a220ba00ec5b5000e174c3888fb7091209ec39d827d1062007441b82d3107509f600385d30e26075c33c8443098a23647e28313038a1e8c3f280c110560fec4168379104e28d41b984271d7909ee2da85d30e261b6c221902b07f20c7419683130dda20c200dc009031e115400d871e84e3115c22a89dc8037063c22784430912006c12e84891f921dfc196870d0fbe040c2cf82b7039a0b8a12ecfc92055006e244818f089e16d400385d30e261b6c2e782a702a609c41ed83e700361e8c57083130dda28746848a791345006e2da8007003627bc13c825c803716d400385d30e2619e44f789c70ef21df4262825d11b23f142c1827d04f60c4c02883150fbe006c1fd89eb0c960de41b98fc102823af2138c4570b6a174c38986db088640ac1fc831d06261bb45044009904a063c22a89b1031e115c22785cf054e16d4003848900120c941f385d30e3215141384009917a16d4003836d07ce174c12e87111f6e0024572436d831e115c4db42719f922fc413888e915a90c967e48ad0851726e44d987af11b109762e98713098a236412e8313073d063e1ea828b031e0af44bf428b831e2602138c48108da3f242a6418f831e0db420585f31075063e0c785cf0556102c230828b04e222b2145c40b08c217cc19280070b6a174438c854511d2001c2da85d10e2240047db85d511c627e414589ac88c3063c814840b064a063c00385b50ba21c4435a8fb70a3628bc23088e313e911864f18a028817001c20585b50ba21c643048d451385102e0c789be86db063c350432586da33341b684ff06da063c1928ce70be6338a192c461000e16d42e8871306da0c9435585cf055622cc2058109136226cc07c84671d0911861b684ff064a001c1b685b50ba21c4c36d86ed08c20c4c3d185cf05560b1437a88b888c316d42e887130db61bb418987a30b9e0aac3b6436d831e200400385b50ba21c4c36d8a670e96063c0eb81c9101211842f9885b10ee001c2da818f13d203741b644618ba21c4c0eb892308c22792404c0070b6a174438986db0dda0c4c19285cf0556202c40488549017001c2da85d10e26075c43b885a9013001c2da85d10b9e0aac19287130db61bb418987a30dea213a3a5c9b9104a001c19285b50ba21c4c36d86ed0626299c0e284c5090a075c2e782ab0e9603044d78ed3136240143b6c6f513650e7e1f887de864b0c941cf84ff92c620921cfc5cf000e0aac192839f14a204244db88b3032626c407c8e62873f0c941cf85cf0556202427f886e873f173c15588b3136e064c77b8463101626ca192c39f031e001c42d8325210a001c2da85d10e26075c4f28a1908c3) (q (ReplayFast.packedGroup 6 0x34a438c86091a8a2502294cd290e261b6c1ea84c514ce1fb42d785430a51182e4628a0313ca283c22885ad966224e40aa87588adf125447a456d800e136c2a9c1c519661f2a2a8cfc307a9146e0e287ca81eb03d489844db81ba3052136c49b04d912be29f914e8897108c421402b87f600aa223c6f9202510be25283db1ce200341eb84ae88030fe422343238b721b4218ac1530aa50b8e13f875480b30c8402c41c7900a0a7a0d1c16921de05b206ec0dd01c628744eb85210346071c509816b13d220ec22b85d70e261c6c36d8555096a0f543768313195e2d9a0e3c1a301ba038c50e852113ae12141ea883b07ce28bc03989e9038e16cc4fc87a10f1d071e29088d914ca0c4c38987a30cf227e489c848d0801068e06e819b91920b044d641118e06112c22b887081bb001c0d180dd1a521c6430482e309b615b41ea83230ade34a438986db0dda299c028831303ae1b6438d85550e221ad47db87190c1216bc6a28315141e32bc0e3902713ea20dc28d8a0d092a1ee42a585510e4a066c0888b8b085d0c8e69487190c120c8c2b7cd4513a515b626d80dd03460b8c69487130cf21b6c242856f0ada0f54376870706261e8c89c89f5091a28d4456456f89b609744e9456d9a521c4c36d83d51fd2182a26dc0dd034634a426d871886f70aa417c42e39a521c6430483d505c634a41bd871889bf269416088c089b70dec1ea43239a8a0c8a1bdc535064b09ac6b484da8647283c0b589e485c70f546a28cbc8347001c06e80e31a521c6430489cd05c6068c1ea8d451432082c16580b113fa39c41b9821285c7038c1718a0908f642b44fe42e381c60f9c16eca1904bb1c1c1ea41a381c632020c5cd4507a9037606e890481e7299c1ea40dd831603cc06e81df00ce068c48d825d0912203c22b83d51a521c4c36d85af0dda0c4c8028917092a3f9a12ec06705b9068e033840d08da0f9c0d1892281bb062c07980dd03bf019c69487130db629dc1ea40dd80ce16bc489891501ba1154407418b81c62472079c00701c62474079892719660472079c0e301e616bc08e891c81e703cc0c5825d1a52246c38d85550b9e2b843be81de85bb246c43d889f10ae246212ec18b01c6097450e89e913ae05ac509425d81c6062c2d7891d023a038c69487130db616bc48989150b5a0c5c79a84de84530d3423389688317173c15482f907ce1a5208ec22907a903ce071818b11322392071c0e30dea0972071c0f3023a173c071825d81e6216a071ce5d0b2616a407141b9857a26ba0b3cafb1fc22c0207ac05b10dd038e15680e281e704743a980f50992414c34d8c3f1cba17a42f08323065a172c26485a915261ccc36f876f01e61bfc0b340f58ea603d419681b90a72023c17141b981ea0cb43a98caf03720474003832505ba1e3c815837a841f167c3748de481eb1d4c003820f113615b412d88cd01ea1d4c107889b0ada233412d80070bae1c64304825c8adb1d1c107425d8ade175c38c86090e2619e42b688cf141d083e08e832505ba1d4c003820f04ba1e3e5208658864b047400383250a07220c3f64325a24e43740f285a10b260a7a07ac3250a0603d442c878e84bb09741bd456d8c9a15b44f240e38b3e166407148598c9a151c2a088588ea70474443840d0a7230fc72e85a10b2613340f28753053d221e20687478a72070411f47278912040c0b646cb801a0bc4108437b920a41dc1bd460b91660f522dad11b00190dee44387ec84bb140c2d880f50b9e0dec48285470e95047608e80070b9e16d4365800903721d1c4c8899304ba182a365c5b511a6234429c86cb000e235446d8727187e34a44a287190a8e3f6a46dc5b50d96234c46a80070bae1c6430483d51a8a265246aca5b14fa295c5388a811a2e29a2469c009113623462da88e48d971b2c00485b5000e264c1ea8707132922f6304856e91374134453488787aa3b443e4488387aa1c1c48242e389120b8c3748c5c8d971b2c08e425d891209722dac5b5113622f400385d30e321514304853907aa001c61f888709ca220a467c0db14062afc51748cd8a7216a486c85991cb922f644d85b5000e0f542e987190fda24143048d449167279438389e8915b280c3838a0691374134004889b114f251c8a7489ba09a001c44cc3d520821c6448287c90a8a0ada365c5310b5243642cc9126837706ec48d460b996626542e888d11a890476004811d07d6412c365820b0819047630589930c160f542da8007113214e461f80db1442077408e8a2e91332594305c60b115e260c1ea889913120dcc37a8d4b131d220e6a28a248c170f5430584e51106414c46048838582414c4d246f58a7230fa305c88307aa16d4272860b118230fc29c889f20862322305c31307aa001c2e9871303ae182c16383310dea30fc29c83b7122d1bd64e7891f0a721bd451282050a863f1c4ff488391060f5473784e50a7230fc4f04899858e2432401c8230582200a441c32d1792220a443ca21056e28ba441c32d0372221c8298882910f396c486488387aa259427287c8895f0624257487b901e0b1c4014877830e031a437c21b0de92176272893690b3115444c4857892613ea42ac44d1f35213e73c8d9703de39b240cc1bd1255205605c90828efb1df44b0480d81620824120480b90f60dcc42e4809982e375c0f68de29003) (ReplayFast.packedGroup 6 0xb340c381411dad09461ac8f3d07660d947a28089093e1844348905d09da13cc08f8f391dce094434f8f2c821b0434211844301d210fc1c4410d9d5e3cfc20a8f3b0f260e5c1ad8f3d0fc21a4c34b90a7036e05e476b810d02a605847738e4100960334630410d8f260d6c79e87e10d2e06dc0bc8ed701d204321cbceaf1e7e03a43c98dd508b6127c30885d902f20e5a24fcdd50f26235c41f8bd92142390222dc4151e7601143c981530cfe39040b08ee71dae1dd409944158f260d7c1b083531e82375479e8eaf085212a479f81390fc2390434b8c8f036e10160b0868e874f03a40844397821a3b5a18cc319111a223a18cc5130a210a5637e862c81d30a540748f3f06323cec17f84030f26108c80281631c82012c1c6831b0d12124434886190fc2235c79e835b1ba90c663c984a506e23d0a074c0e91ce10a5625480e90dfa0d4c79e8f3f06023d1420a8f41082e100c3c98007052a0fbc1e183c51e863d1c21288a3080a116a14accd719b20a542b885ea852b3d1421f850909e6001c51140e999b21c0c0748f3d074e3cec1ad8dd5072e3b9a08cc64b05ea053a074c7031e820e2c20187931dce0ca479d88fd05fa0fe440e8f4307a6129c0b78189030e0a5476b8eaf01d210a408c863b0c86107424f831905ea116a347c1791dad0e9e1d3868e827304e446b47038716100c20a8f3b06ca37543818ee6872f3d041c58403008a04cc309841d06360bfc1cb8f3e8e070344022879306b20b6c79e8613083a1e02115c22304561c0a3d3c109020a03bc18e47938f263b9a3d0c46d02111e4e37e87931baa3abc090862d1ced1e4e03b88ba8ee703a4757476d99ae33642f5474587023cfa385c7731dad1c0e78482151e511bf606f80e1107d1b9600b8eae8dbf05cc75746d5986230bc2f54291898a0a42354ce731b3e07bc73f46718b3214e419583748cdf160c0ac462b8a7216a40518f070b3220f41ba45fb83260e622d0c09b1f1d16762dc85431fb113665b882f5155106fe28682f5037d07b60f684d88ae712543158a0c8ab3014c31e8fce89cf1124222882e89bb008c3a242a78b9e019c00e82a688df021c33744138e662aa4586861500ce3f92208c86103a1069e0d3892487f7001c7de439988a61c0a1cacad906fb0d544d34311838a037217dc2d50b7d0a66291874a851f001c66a428b800e41c210fc42508563b2201fc03f05b5071e2c985a1038e416a0bec53102f907863b68af8836b3d3c2138eb082fb0c441bc411180de02241d9908e816b05b40b480eb1d3d0276003803185ea172c018405980ca017c898403180b214d401884890b5602742eb87130db609f41898bdb05f5027629a84890b56110c85e896f0e16166c18990d9100e38ac088405987ba13540e980dd10b500c6080810307ba0bd42d584d50b9e06d42098031055a01640be88c30dca086c64683d480b3173c26a82f507ba06d42098031055a16ac08184891a72230c2b981d50732040c7e880b500b100c608081030b5600c42ac809c836b0f7417a848909aa173c0da831d0b36078406e82cb03a50786244831d07f6040c15686d503c21b8405e837c836b040408183dd05ea16ac26a85cf0822087c01882ad02fa230c0da85fb210200ea0dac033072900c608085ab01ba00c40be81b4843f16ac17a8103020210441ee84d50b9e156404e82ad0ab212242d584d5072a00e434d821b08de02e47dd828b053216742b98f631e3a3db47bc828f1f56087c167890e88df040c24485ab1fa208442b983999be23c740fc8f6c872b1224799810102061b7c01d81e11c6d027606e803103a606d434d89d1220602743e1414f8732053c5ac4205862e13740e2914f0ffe082c29f820501264264273839487730c5c28f86fc8737111424a83f30d5108f63d3823d1f9d005e2ec869108560ee400b8c6c8733053c338438387320e6a0f6c46f07061e3c0f68809085236923c7cdc70852368a1c1cc1703f207cc60c412fa2220e0c3c789bd025e36823c7c383164636323b7cf211ede07b47aa446f8ede10a4752846f1b4d1df62158dfe868b1a9c1a2476f90123c523aac3331bf51d4e79e83b91e851d1e0338fbc8e6718545868547108902be04d80ae8adf07342ef87de841f0cb41078374899b11c4804435d892615ba0e6c539099a07341ae45df8b3e30cc2ef47278c3a2ec2381c7030eb11c962468fea8e073ff47fc46ff8b9a27ca37cc53f209d149e2e887190c123b42265c375070e019426542918dfa0a4429346f58fd63ff442a46e983922462371c1c9101d1ae630e86b8861f0c3c1bc46d196f626aa35ac925057e26aa13ec6ed07a9085e10b827c8d2b126c89a45539a120f52294c4a50815027e04f87268a0703142b2437d85c20df21fec60d07fa0c1a17ac01d00110b9655a82bf12e10076003801c84f70b9417a401d8aa602dc00e827b0146140c41e87928a0702dc00e855304f61a741cb8365015e1e4a13dc55307ba140a0dac69b0369007605b8553003a2144051848b02d203ac29d8d3f21da256a00ec6b507aa09c413d89050fda14a434a801d11c909ee1ee855284e309c413d46b587b6154e2a980dc8d3700e467c4551838a1542126c71b0aaa1c6430487130bba1b8c126456d8b9e135442540b7800e066c2068d290e3215b429d83d5016e32f41ee856c8d2b))))) (q (q (q (ReplayFast.packedGroup 6 0x22403d8dd5002a01be037805a802b014479f808900d63d040138f3902ea096403d8dd5002a033406a8e411e5a3d1402e86890d22095c02d405d80a23cfc17f80431cee101c027831f0636135c1c5805d1e1100560288f3f011205d412c807b1baa0bfc0218e77080e013c3c9908f181a1b3c2c2868d213e194418d838b071a390402986a501ae054c10e804b0cae3cb400a88dd029a3ca203dc06901a241a4049402780d63d047a180511e7e010c73b86fd03120f0c0138f2900f63cec027840705fe01fc6ea806901a2024c30990c5083a0c6c1c68e41011619ac7a386df08dd01fe0218e7700d63d0403d8f3b080e3d0c0288f3f0f261bf403f8f4715da19ac720808d071a0eac0738ed680ff010c73b807b1e76013c7a181890dfa0f0c0138f2900a23cfc129807f06fe02340458ed702ca03fc7208731071a189a03fcf2d1e52094c0288f3f0a4a3cec7a2856900b6095c277843280f701fc06880431cee01047a181890dfa0f0c013806b1e8204cc30990a7016639040ae8097044e01ec7a240b38c261d7c3088667008639dc02081890dfa0f0c0138f2900a23cfc3c9808b0c5e323c335821d02a63d1c0a6801501f501ae7a183591e7a014479f80431cee0d7c03584230fc203f4757406b80a23cfc1ac8f3d076602240218e770dfa3cec1e183651baa3d143ab80c7030e3b5c75781550165014603583590196390477380431cee05740748f3b009e01ac3c9805107160d940868dd48197032c07740fd9fae3582077cee700d60d6402840e986be01aa065c3a507461db2035c06b207a3902035cf41008639dc0238ee7019a05740658f4300d63b5c2548f3b080e3abc07e84b10f0d01ae77380431cee05740358f4081970da406580431cee3d043c980cd02ee057425981a106c2195479d908b04c6016a065cdd501963cfc0218e771baa01043c980ef05b6184434884a91e8203a479d40ef99ae33641c140e984c60e0479e407b80fe1d5c3c986fd0196235c30d86110c2e0874348841f00f63cb4074800f0aea09d40b782e7033e3b9a074cf4709523cfc07480eb86a63cf2074c301114501ee10e80650446304c794405180a20d946ea405180f63cf41df80431cee1bf406880e90c22185c348841f00a2054c0ae87d91c8101461df87930dfa0d7c79d80eb07de3d1412b8f470aea1b7c796867300960142075c793096212f40d081771e8503a606880431cee0104054c79305b501ee0218e770f260d946ea804101a2431c1b28dd501a2010c73b80411dae05c40aa844306d21e4c0d082db0286184468985d902f23aba035c0431cee01ac6ea80d10c6612a479d406b80863abc73b80e70f260d8479d86570c6217646cc805b86b63cf2025c0d50939010e757804300d612c43c986fd009603ac76b8295093e185c20f83db10263b9c0ab8e408097010c02d8ed70096375402a810480973b9c20a8f3b00963d04021806b09621e4c0498617083e055c03d8e4080b702a47a1804b1e82109c02d8f3d082a3cec021806b09621e4c773835b1baa024c30b842108b2100c08440a9882a012c021806b02961f940844093808a04ca02dc41500963d04021806b09621e4c02d840309020c740778eaf0852445435d85d9002e05e43858f4280b7016c1ed806a80b71bf402188131c820cec0258f4100d612c43c98eaf0852016c3a98ee701263ae476b409395b6055a02dc04300963d0420a8f3b00d612c43c984290cc21a5c0db842102f2117476b84db01d63242028c1851e71012e03587a10087010c79d804b1c823b9c0b08ed702e201ac0a984b10f2601446ea804501a2431c0d0405186b601ac79e83db00863cec17e83651e8201bc0258e411dce058476b8171010a016c0a9806b0dfa335c66c80a9012618f411b88dd1f9e3c247948f4300a206ac13186930ee61062049c4b10f26335c66c8f2d01aa068432a908b04c63d0c11e8c4e8087012c7208ee702c23b5c0b8815300d60d4c021807f86c23752021c4b10f2603440d08655083e431403f80431e1101fe31783a919ae336451b8233047a3cb479487531401012e0498ed71dce03a46ea804b1e7601ac03f835f1e8101fe04680cb02a612c43c986fd11ae184c30b90a7083e068403f81751e863ce41e1874d06fe3ca42ed8f2c8127024c03584851a9903a6025809986c23cea025c04b019a3b9a025c06b00963d04757836502a612c43c98dd51dce21f432a90c511ad012e757809908523cf402581530f260d6c6ea8ee70c360b0c542409980d6012c0a9811f0d2e188407480991e7a0e2c1c68744823f054c03584b10f26107c43e8ee681d30bf402584b10f260cf43f083bb1e7e3d1c773887d0ca6429c04c838b070901ae66b8cd900d60e0c074410d91ae032c33b40e99e8a01ac1df86fd07de043472083a702a6105479d879307023cf417e80e91e820d946ea88d70c36184410e869111463d1c2ba822b1e5903a60358381088610fc07483c9087103a60748388821b01ac1df805b075a058c3b6406b9d5e3cfc0358f41021a01540308bd880d71e4c1b283591baa3cf403581390fc2390434b883f17b206dc20290a080d70d6479e83b306ca37547a2806b0112105479d842308563d0c12881531dce02ce1e180451e7a1d5c03587930dfa03440b98a8522ae1ac430884f30166156c08f8f39018e) (ReplayFast.packedGroup 6 0x20cc0038a73129d03a641b88291056139c41780e70ae501ae03583d5098a03a441b883b051e07141ee80dc81d314742e783d500d6131441d80e9051e0714085853b01b903be860883281d320e42d7811d101d014e41880ef106614541c583d50a9603ec41c80e905ea014c41240fb81de20cc1ea854b1062130c7fb882b04da20b2077c83101de148441c85c304be404c8608ff7088620a4417882b1d96336a077c83100d60e2c07483e521823fdc414882f10560dc42738fff19b503a641c80dd0b5e146a046c0e9011a200a074c73b105616cc0778153065a001c07d856f101e03a43a540fb905616cc4138737105e40ac2e8824d0e32099445e40ef9056038c00380eb105e1da441640eb865a1204386846d00c21e9a074c83b01cf150c1ea40db904e036c68d88330b62039c29383d481cf039c1ed902a81cf19a41ed827081b7145c28e88331a3620c206bcea7204608fa06ac80b112d03466a88386819707c46c140c79c7a390c0f78d88818719c439140b38b9a0a5a056c5a911dd02ae7d58a1c81531b8c41840998a860a4204bc44d092a428a046c4891f91022e07c898480f71fb4517807b13ca022c046853f0aa60264189872f209e27d2046ca2f000e34a43888fb70e2619e44d48a0300f627946158a791c6a3fb42468993141e27d404b8369078e023436b8d03090a04dc8434099945e022c29c8ad90aa5025e0458539145e16a41fd82c9001a4364046c8c5145e16bc03d89e5140633ec41b408b8e72022c5078a1900f6279441b807321a1022e045800700f627942288a190bae1c4c0eb86db02d6274c1ea84c514ce1bb40e2831319ce0304814408b80f6279422884b114320074033816b0bae274c389871b0d5619e40eb85550116023418983d5098a1fb4060860b145d023603d89e508a2286400e80670e55022e03d89e508a2286400e80670aa101ee65e8a2f00f62864244808b1f9227d2045c08b141e1fb48088bf10aa501ee03d808b141e023404b89f5003a019c06e81c511520f5204bc08d003a019c0458a0f106e115c2eb87130db632bc049c31304f902360458a0f137e02344fa8837033a115c2b685d70e36155425b848d195e10d41898aef144102364df808b141e20dc0ce87991405022e04582f3011a28643d18313145e16bc048c3d5000e2362046c0ab05e6022e03d8a2f0b5e022c50c82f500ce1a8406e809107a9022e51790070e26075c03d83d501b636bc5108bf10fd901ee65e807b145d01fe003876880f7001c694871303ae1b6c2d783d500f6286453382c5214901ee31587ec80df150c628406b8a5a2092029c0531045017677584c90b960d4c282405b87ea030a029c2cf0e8d014683883d4809f11d4025c3891add010e0258043001e3fdc32d8067144613c401a883f03ee1a7c6f9404b8086003c01a8df103e6196c02087570dfe17347fb915505361bac3a1827f05c607442f4806108223f242098e8680871d5c2d48043099201040d88847006a084487d86851dd60eda021c70500830ef442f80e31fee1ad47fb885f006a2da472e84c903ca038c51c855d0f5900d61b0894b10be2f247fb80e30d69009e1f58fd0802700241528a230a1a004a00ac02f006a1e12009ca8f1ef1004674a8fa11d9a3e447d38f051c8e3e9409281810966009a007cee7001e05dc0288f3f008639dc3c980111e76013c009801506ca0d646ea8f3d01a20b6c8628110804f0e3430f40159e82014479f808900223cec00783b502ee004c03d8dd5008639dc20382ff0f260d6c40e8f3c8027003c00a80131baa0d6c1b28f3d084a3d02009c0ad008639dc0088f3b009e003c3c9801305b6184401386e51e79009e0218e7706b23d043128eae802b02b400a8dd5008639dc0088f3b009e014479f800f076a1e4c16d86110c2e1a4421086611e7a0d647a084b3115500560288f3f00223cec17f800f008639dc3c9835b06ca3cf454a8f40802706dc30b80ad008639dc0088f3b009e02a2008c00f008639dc3c98eaf06c2375402080d105b6184400b80ea801f014479f800f07663cf400883531e7500467a1806b00a23cfc0078f41008639dc0088dd5008204cc309841d07621bf420382ff06360e341b58e410286022c43b8ed68023014479f800f0766016a007c0151e8e009c79c817500d63d047a180511e7e02240218e770dfa003c6ea804101a204cc03f86130c2e092c12a90a7083e3cb43c58011030e390476b822f02aa18cc3178f3a801f00547a380271e7201ac7a08f4300a23cfc0218e770dfa003c037804b04960954796878b0026061c7848ed701ce05541b08f451e76135c17f8869063e124431b400f9e860f440358f41008639dc3c98cd719b2033406a8e411e5a022c029800f0aea18f40c38f450c720d842ac8f0906de3cec46f84d7060e101c431404b802a3d1c0138f3902ea01ac7a080511e7e02240218e770dfa423c606855b0d1a429c32880111c82014c0258153014e0e2c1ad83611e7a1e5479d404b82ea014479f8089181a429c2ad865100223904847868d0f26012c79683611e8a017479d401182ea010c73b879302ba1afc025819f043a3cb4173801080ff01a403f4015804e3ce412c817500d63d040288f3f0112010c73b80151baa01a402080d100ff41a409940158132009c79c825902ea01ac7a080511e7e)) (q (ReplayFast.packedGroup 6 0xfa41f390090252430402a807701620d2c3228fd1020e1adc011801f03ce022c0ba805302b7056c45f88b711920f5445a83b9118905d60c3865882b7157429e815b060a11240f884290c9a3b32066c3e9019a0d843228b9a819b04a421184bf085e00dc86085a70c7e197c02a83e90252108c25f842f0e4600dc860863f11da3fd42c98447019a06bc08440cd825e1adc43d403787d200947e880370642013669f803f825e014a01bc02507d23f441b380038252108c25f842f08360f9c804843f218212c42d382e7009a07a41ad8353006e009418687df176a04bc0bd869b17c209dc17885eb0ac618f43d686b70e66000c42786a9019a05d40d28655218a00fc6c881f11b1d05ee094842306a6013425f842f0e461d8c5cd404da18204a421183d70099022e5a1808b108a2dc40ee823c80ab0f6c0948423094a01520aac90d0bfa249a02ac05502aa02c463c848b04aa0944306415582f604a4029810d089a015431a81d320121d3c0af815504e3097c0f440558252014c086817b201209c408484dd0c062cd402a844d0e9e31140af81930f7909c60948053021a11342118b6704c33a3c76381211dfd05ee0bd848b090e0f6c1308fd51fe9098609490090212014c086844d08462d9c747808b04c2083a0bdc12900a60f6c086844d084605ec5b384a51ad9098e7458b71161a18546e8884484c3108c1fb83150efd095e224844d13b909560848253816202d2128c0b112ce3d440b44155822a05546d6422384463ba2126c6a7176508f628a866280ab042402a83fc8117208404588ae825338c4094825f13e108960f48be0835f34fc31f814721da219c1c3419f83a61b3414e88ca805b1a6c016863e825338c4276900903d210fc0cf89f51fea40244c381dd00a606bc17882251eae3adc0948eec844b164c28a89ef07ce30b40388361205e3f546ed41af833e27d44fc8ff52012261c0ee8053133a0b547a58f490a2a27bc1f3829d00e2114c4ec419f93f240244c3858105aa267203ec07d119503ae058805713a103a6226832280eb40ac1ea8835000e01d41f38443033e173c0758053089e055c07489f880eb01d4418844f13dd01d61ea8225043a20d41268481047a131417a82850886001c12885af1a52150c83890b10e261c441fd86db03ae01d40c182e9035e36aa128c9f9089e01aa112c23d04a208944824251847a245c227881721ae207a074c5af0a8603a2126c23d000e3f74403423da05608d62e783e702ad08be24788fe84570c64449888b0a3a288a113c26104ca2522111ce7b02423aca110d0ff2025083e2268bbc840b0f540038a6683b740947e841cf94ce0f8418841b780ce174a0d5c0071fb906863d38350833f2cd4071418184ca0a2a0bcc2d5208905de19f8052804f015c0134015804200520b9c0f90bf505c6196856e82cb14742b5416189a21f420abc07b1459030e0ed85e3206e104411b9125030a21340ea80c32255055603b854c829b14641a3414b8f4610020a1c58f20a505060338d288273229c61385391dd60aa41a989a6821b06ec6aa810d141e01c44ac813380e2284403381bb1aaa0434507914f0a7e1b9c0388a1105923ef4509411f83d236d46ec81291b4901c60dd8d55021a283c29a8c2507ba3fdc4c58053139627b408a83eb023e282c12f83e5072a0f5422189dd141201c4102411f931606ec6aa810d141e09ac27681dd03d23adc756851503f607fc5048ea31b4a073c7e8410d87aa04346aa8c251422001c7ee8a12821b262c0868a11023e28242728a0b037614e48a1811f14120434508898b09ca282c26481bb0a720dd418982350e261aac47189dd13da063c7f0410d8376047c5048539021a170c56c837d1fe904365058133139604344c541338376047c50485391316159c5b4813315b2282c0f3854103ba14642ae8f5e8267047c1958a08823f262c08f89ed0b82147c099410d821a143a099ca1313420b541cf411f9aaa00747fb8a10823b1aac33c805a81ff3fdc07f4111844244f2086c37313f503f612f853106fa3baa07dc1dd03d2003a077c5470a2e3f9206dd0d90c7a0bda046c70901c501be298820e80a7014c41b806f01de20e40358831011a036c077c0ef12da01ba077c06f01de111c41840ef80a620dc41d80ef106643cc6e840ef87ca01be41d806f01f620a4037882d07ea014c41b80fd104e20ec7fb90c121e620cc5c383d480df01bc2218053106e20ec41c85af04e2039c291880301d31c94300406f81de01bc41d8ff701d243042398b991066171c41081dd03d23d5a077c06f00a620dc41d8ff70a3203bc074406f80a620dc41c8523107620e4029883700de0f5207ec83b01fa0f6c07440fd9fee036e1c58053106e20e403580db106103ee7fb80e880a7014c41d83e701fa03a2029c83b021a03f4029883900d620c41f3914506e240ac07d4053904e111c029410d8c0e20e4035883107ce0ccc7758007106641043888fb7021a20ec1b885ef07a9043641d80fd8e763fdc41c806b106214c41f380fd04e2083c40140fd9fee03f441c806b1062002407fc2ad008503f67fb883900d620c429880fd184e09ac3e982f681fb203c15f882281d320a4417882b09ce0fcc07480fd106203fc765840881ff0c5c1ee882681fb20ac298906f0d563f841898ad910660f542a5857281f7) (ReplayFast.packedGroup 6 0x1e6a02cc7d70dae1fba02ac03d0112021c36e8140809b299c3d586d8807b00f43b882bd0ed501263e382bd0f6100fe2398002807b1e5c3c1803d000611c43bb403d8722000c22180850112021c36b86c30d920c4c2a483d50db21e6c3c4852f15b21e3201dc2f503be08744824033a1361902016c53b00750046570802d002200dc019803f003a1b42016c03d0596004401b8033007e0074016832d1472157415485a0807f00cc008803712b200b4196846307f200fc85e8c80807f15740198011005a0cb401e8669006e16ac20b803f0552026c7c78a390cea0372023d055048900fe0198011008d00ce00889c1006e0022008c463006e004416c402d995e00cc12784630c3a00fc01b82d905561e8c3348379005a252c19f403f88c638c401f8047806e0dea01fc0370f46118c334803f1c6209ac154881504f500fe657824f08c600cc10480370f4619a416c82ab0c3a0de419f802d8556002406a802d1de900ce01b804705b200dc57090050bd219a41278caf007e036412181eb0f46011c89b8032808f00fc334824f0f46118c13582690c5a0d241b3403fa00a17a46578669006e118c12286a51c620aa40bb403d88c600dc33485e3200a3e6400682df1c6242cc2c883f9203e2a1c5f7856506ae453c057403787f200dc01c8463007a173480d403da00a093c65785e315162b84269403b890e0a4a01cc03700722a2c1fc80ad0b9a16ac196814b038d00e62f18fc8806f00e401b828104fe118c1278caf007e041201cc037050209fc01c84870a760ebc0238c5900760414185869c807300dc140827f07f2011c62c810500721e7a01bc03704fe0a043f8832d04fe0a0401b83ed020a00f4380403784fe011c031806500be016401f85e908ca05b401b404787f214ec050833500c244c201fc3f910ea17a424480590e2e0e8407a403d8bd20754047403985020f2c390403789b61b42019c4db055a00b40078edf03de36e2016c191032d00562e685a9069a050c827801502c21a1405e88110871009e00e847a804b43e417c401f8b76112c5b0400384be04a4001801100a6095c8048423003e00945dc91370446129413084e900e2077424a8a6a804b04a402a8003004a108c4709009003e009c7e8802303ce04a400180530022095c32280250ede108c1ad80330f81009e06f801e804b402400f8027004a0fac7e8802303ce04a4001801100a6095c211835b005a1454252814f1f2500b600f8129000600440298257084618b425284e904c1009e00f8531004d009609480030022014c12b8025022a3b22013c0270f39009600f802501d6074a012c129000600440298257003e02c4804820b02be3c8a00fc01f0022000c02a81290846402401281e9005a2f8447088df0abe0f041b3831302a243b40978037007a44a41468764806f21fc442888906822202012d00903d20154001801f006e133c5f0802500a500de7fa8593003e004400180550252108c80485391cba2da41ba8cab006e0d4c470855f007200f44208885111222040ee8547009100f6222886510d612545f54039807200fc01e821f1f4500fe3be8dac807b07dc3e284f480733e547a781f71bed00de09480030022095c00f842320121294271803309ea37fa019c36d0a3213a2012c0110d9a232c097401f80a6402409480030022007c298879d1fea0094097819f04d6138c28081f503fe047a012c25700a5007e00880550252108c80482e7006e0544876802d003e00e4019830303ce2f84097826b015209dc31780251686031c023803e803f015400880370252108c016815121da402417383390046007c01e805f03ce082c063812f015209dc0128353007f2d0c555815d02de458c3c740378252108c008804d0c7d00963dd8dc903ee3c32008c025049a0042012c0110912402420790bd10ea009489b81db05ed009680480251fea170c19082250022122420788751fea0a1c2c985970b22009400180552012169c13880e10aee0fb41f780bb0dc208c40e140258022122401286a7063a13843ee40258022093434d805500ca097c0ea81b1036606a400884890b4e074c10e81290846054c0018ff50b220a1c165864904720d8403c88e10aba108c1bc8025006e102c7b38e03048e0c2201bc42316cd00961468dda8023004401280b100ae0824223845f0c0a06842078376804b00440128ff50b2200fc302841709c21972012c12908461c9c0124011825200441a2861d1142108c012c25f0c7d004600180110252108c804836104e2200c0868b67089a1d92010c42311f6125411740118252108c2528003800612ec00185e901961e748048129006e02c403b8481090a04248608055004202e40f480c91fa200941f3835b0abe0de4131808b019a2dc442287330a2a0042066c24903e239ec21281b48043000c2f480cb0f3a40240948037016201dc24084850212430402a83e707ae0fa41ad8fd1004600840f381490116448c0ad80a8819700dc1f48644809314647af4037800612042428109007d000e25f81290846033400181d3085e197411c82f7031235d2001c107019a00dc00183e90252108c25f842f201210fc86080550b4e3fd431f8595028e0ddc19781e903da012417880db1025012613b8049018f031c0658d8103ee38ea065c1fd0195051e02a8147007d041e0668003097e))) (q (q (ReplayFast.packedGroup 6 0x16ac05fc90b06b231ca03ec5a70b560f9c1c44047803216a42f281b1017d005e03e8017008e00640ff81fd195901f602380191782005c0fd8bb6808f00646908bd7002e07e46634017808e005a027c01903ee07d45e04017817a005c02780190b52162c2c385a70136142c82882f70559013e027801700320d645e8806583fe3462027c017017a110c1b3804f00fa01945d58125175d01f62d485ab00fa013c098812b1811013e2d485a70b5608ac41c834d054e17fa00bc01706b22f5c6b78c530256014a00bc5e70bca2f5c1b3804f0daa005c62940bf913a074a027c0191a4216a436081f319dd005e00c8d2101a6356c09191010c22176400b8d73097a02fc14280e50846013a05fc0bf018a32ac67740c5803207cc69040bf8b16161c811850a80cb16a42d5807c808f019400c85a90b5617940e9869b0d7a0ce41d48046817b02f469b40b58d8a1eba027c5a70b56013a00cc019016a001c69b40b58032169c1548067018900662d388390bce16a42d580bf0032074c0d380c9176e081c12a80b515523042064c0c918ed02fe05e85a71072327405f8c52819b019c15440cb8b52169c0df8d26819316a42d5812d024e302403e8c3a818b32746298053017f179c2f2812702422f5c89b86d4817b169c2d4884a8167069c608404d88a60132056c0f90de90136249804c814f0dcc356408d83ba39fa03cc10d0d16019c67b816b00c1010e3408fa9162500be10b81e080273fdc1f384a507b200bc0098003184a3fdc07e835903d20f9c2b28b6717d61f22007c0ad001d00be0098531005e2a344a98ad9209a0cc40e8402f8a6200bc56c84c9014d00be0098531005e09bc5d4808c8043008447d835d11f100be017804180061fd2017c5310af20f141af8eeb0ac9004e0178ff7205e014c02085990e4614c403c80430aea09040b180130b263fd41b28b69099207946ed8bd3179a04b47014043808213242c98ff50026031c1f38ff706b22da40f28b6717d6214a020c0c711ce0104151835f087d010647385c706be3fd2017c3e70219004e5b480c70a7216a40178013017a03140c48a531a7600347fb80410012143415281e3001e3de402184c901a20ffa021c503144613c47bd40418b52132c05984c903c900d60638c1480270f9c25283e7002613241a784aa802701041f380c7005e2da401a84ab202a0f3438280b3002500d62e282eb03ca0a8c170829e805f2da406383e7006a00bc05f80ff050500d652980c71fee0ab43bd8043006a03b400482df0a1a175441c40bf817a02fc25640a78b86097c1aa850a80471f6c10d8023014e011a063c139017724ec27e40b99fc60052056c7c903ba2392050c98703ba27c2046cd9d0af100a6264802922ba2fc404691430bd201d400a871b0aaa1cf41a1846d0117043481784b48053346c014406183722662014c0150e32182403380290a6214e41ea807b1a8a2412014c067002a022c0c7810d0e261aac030808f00f63bac18983d50142404429f817d190a00a41aa821b08c1028600a87130d5627648a089ea811f1c64304818a8117023c482808f07ce01ec00a87111f6e019c050808b04ba40c2050c3e700f6097474c408f802a1c4c355853900c20f9c03d87111f6e023c4f589d9002a1c4c29c86ab15b20c4c41a9140811f022c19389da811716741ea406193f228fc4f48d0f1fc100560308067036e16c46948a25011e00541fc8228802b023c01b81bb011e00dc03385d71a52115c00a881f0076224200ac08b00ce175c22180148117019c2eb81b70b6234a4045408f80ce34a42eb808f08aa20ea047c0671a5227a2030c06700c1022e5c18457112900f601e82d0811300f42ad4087807a099a042cae715062b3a041c5390ce216d203cc5310381018e17b864680bf2aa403384d880bb0d940014059878621da02ac0a30d6d013608e86fa8093063424c84b6807b0124043804d0f9a00f438985dd00b201e43ea403d809a00f402f82e700aa002202cc087009a1f3404480830bba0e4c33c805d0fbe016202ec04d010a02241f8847f0fd101660248087009a1f3401e805f05ce0024003803b0fe61d840b5805d0faa175c01b87130cf211f2026c087009200f400386d9009a1bbc0e287150bea136c2eb86ed088601d418980590d06018a02cc03d000e012436c86ef0bea1bb4189805f05ce002438a85d700ea0504379854f010a02243d18058810f012401e805f05ce002400383d50db21bbc38a85f50282175c376844300ea0c4c16987d708aa1d42031c03d0eee1144086405d807a017c173800900ea114401b87d480ab05043fe404987aa00f402f82e70012021402486ef0de61c542a78141036e1fdc2be85b10f1a346c3e78fc10fdd012601e805f05ce002402a805f05ce0124031878d0112021c045805d0a7e14aa045c05f057a1ea202ec03d00be0b9c02e800880c7022404384ea80bf00f402f8063007a16bc3cd40638ba6001c01e406180ea175a02fc77100c2017c03140798112020c39a406380c61c4a03bc6db0409018e0eb879080bf1c4c02f803d0b9e055c1f38713026619e404280890f361bdc3c1405f8cf6017c03b876700c61e6a03bc1390f61017e33c80850112017c3d887b507ce268437b87a480c7021404382ba80c31c4c1ea81d7010e0224351879a80bf0afc3ad405580aa) (ReplayFast.packedGroup 6 0x1fc02780a30162016410c85910b360564040900b027604fc090821106e20bc407884408103009481e800480ff178c2f09131206e05a202bc0570412178c17b80b10345015e1088057001a01fc2f18237018605a203fce710bc600ac0518d251559015e2f1804f043a0b9c0d182f120a219bc05182330332020483285f7215e21cc10c80570ace39c404383b50425015e2cd8561142a0f3c3908b66809f013c31584850e46031c29c803f00ae30fc071866d0105015e0278a4102e212143918b19016208dc02b404f809e02c41a586b6809f013c01f82f705f229041f483d70f860aa202bc2f7007e05642c181990bee21cc3008e9308ce242c052404f807e09ac02785910b3202bc02b8359014a141202cc3c90d95015e52086010cb2128c217404f84d229042428057047605a402780590c01013e2428057047605a401281370d6e169411c826b007e013c221846d01ba014c50d8741011213fc03f877881131ecc3df8699100101fe0e280dd0236286a03ec0f9154e11246f4407388d6000a038c493004901ae29d848300ad01961138976802f005c2184063802e0c3a02fc0170bf1011600b8f068067005c86c402d958622c2015c6070cd2009401583db00ca1b44015c3db0d8e121c019802b02da028c0164033805619a425286c7023200cc334802b02321294015832905523b047bf82e70206054c1ef8fd11bde01145428ef880670b7c15581bf1eed00b635a82f5123900ae015885b00560f6c19484870cd213340168033063a0c1c0318251004a074c252805f1072069c3258dcb1e4204ac754405f80ce04343b4805e80c700940e98c6f00ce018c0558f35188a124c27d80a880c712945b380751e4100ce266802b07b6110c012810d0d6a42b4482402d8eaa005c1ef83d322ca1f0c29b802b090e1d8c88185ea8057005c019802b06ca11c415682111e0e3052015c329060e00ac01683fc805700ac3074033890e0ca40198063063900ce1b2844300d614ec26683dd07b619a403880a3013e01cc325836d00ce327c12d803280e7129410c8a7480e3121c194853b075e0f7c1e987c30d72440c53a406b87b61334243853b06520ebc33481cd0c56177c30684430da2005438d855501150196086807f1451018e2cd8a7480bf245c01d89ee80af005c2f54055a00e0e72027c017090a14ec02a8f0701461e7c149903703aa44c2025d0ad004b00947fb8025009611cc21f804b004a11cc00190c30545012e5038025009627ac0388053131217f44cf404b9ab226d46128025933e009415e89b4804b2814503804b003a009405c8a0307ba012c01284c3140a00740338a070b5e454c06e402580ae013c502804b003a005438981d70db6019c50385af004a27fc501809d13b601ac03989c9058a0f5202bca050096007400a87130db61ba4102404b93fa267c88e804b009f28145038007011e34a2025c0c71405009669e899e8033145c4844017802e179c2d582550096009400b80190bce16a42d385e506b615e473e809b1ab6314c04a86d48097009400c85e50af2012c2d38d6f0b52026c01280191a3235bc00b858b0b0e141c48081fb1985012e1b28016804b005c2d485e5004a015c0e986bd03662032012c01706ca012c0278145084603dc01285a70b562aa41c4801701621ada027c025002e00642d485a70bca330c0d380b10489012e00b85e70b5609542f280190096091401285a90b4e02ca023c007185500962d5853f008e123403180251856013c586402580be0092031c0250bce179402780c90daa017e2d380cc808f011c027c5ab002e179c129404b8162005a023c047002e161c2c680c906ca0d6c21b804b009e35cc6b78d5b084a0512027c5ab0b52169c02f404b8bce16a42d385ab0bca30a436a85210169011e00b85e706ca12fa012c017004a0d9469880170b0e169c2d5858d07120d6c21e402587ce02f200bc04f0b16161c00b850b009622940324017804a005c1f3804b0786006464a82f700c6032a012c017003217942bc881b00960f0c00b83e707d6325429f848d003216a42d385e5008e08fc03e875700ce01640d3802518ee316c6568ca9196a0bb415c407d998e16a42d38088809f01f45eb80bf009e2eea03ec017003217942bc807d1a4207f40fb8cad1ee2334a03ec017003217942bc81ff00f902fe00b80190bca08342bc4089834e30ac055407d83e607e46778f71198d012e00b85a70b5602fc02540658032005c2f28578809716342c38089086e16ac00b83e70b4e012c062801900ca022400b858d0b0e10dc03e4089818a005c00c83530112034416485870b1a10ec00c85e50af214fc1ee83e70b52169c2d580d31ade35cc62980b5005e109c18b8b151f7a2122069c0190b0e163421d83dd07ce1d5c5558185070207fc68e8c431a32320c6318d15084e12cc23b4089818a00640448d0d03fe351a044c01906a6031404480d198f607fc6884089802e031406881830b0e163421d83dd07ce01a400c85a90b4e16ac02280d51ade314c6908427025602d401780d304960c5c16d8b1713ba184424b808881ab005c06280d10b0e163421d83dd07ce00642d485a70b5603546218d19084e02d40178317162a019c17a40d583fe0312068c0191a3a07fc6b940c98b560422062c0170b0e16340628bd1087601f2062c0170b4e)) (q (ReplayFast.packedGroup 6 0xec0188027000e00f469487111f6e010c003800b0032002401a803b006200f469487130cf21aac0138539018e238c68d8ad900ea0c4c012836d022e007201ec0270a72001c4718d1b15b201d418985d70e2617743558167071e0092013c02711c601d2013c00714fe174c38d85550e261aac471802713ba2cdc58584b4804f009c012403187aa24140d5890500621fb400580191342001c01d84c90a62241c82683d9042a35c469487111f6e00942498e350a7e413c2944031801600ec26480350032001c15f87ed120e00f4497892d006224aa01eceeb1a521c4480085af05aa29e413c853f0512076447b403b806a001c028803b007a0f74820871105ca0abc7db804f0ff625ca027d0430a8624f40bc8930807b00ec028800b0c56137a01dc051006a0024005803b018e18ac65e803d188100ee81d800707ba410438c87110a8a400402780550076017c49a82fb12f901564bb897b126618a449f404f800e013c15f8abb20fe2af2027d0410e32151481d803b14560afc0274051806a0064004800b000e038c0e28cab006e031c10a805120821c447db805500b2018c15f89ad0a9638d40124063800e0afc51d8abd03ba044202cc00700b225ec49981bd127d016682087190a8a017c02c881912a1017e4a182b71251016626390410e22400438981d7004a0dcc4bc8daf056216fc49b405580aa255c4b8894d006225d202ac2bf05ca0abc5518031153501464d08051057e25aa028c2bf12a9013e15b8ac0806f001c2e790410e32182401b404b87ea0092021c071202d00f68a384e5132900ee01d914710b900d600580350b9e005438c8007007a00a40ab86090df215aa01ec0150e32182400385cf006f055c1ea856b1a8a425a01ac0090016031c00c810d07aa241401a82bf122a0f740128d17122500d608682e7000e00d4012899b08a200543888fb70e2619e435582851ff233fc71a864f127100d608680c7058e00dc48a4009807a002400c800b006a216c3158dbd00c204cc1ea8337006233da01ac03d001600d442d403d80f6002400a87190c12001c1ea8d451b79006601e8019033600640278dbc807b0064482403b8a820a62013c53911c62b6403a906a803300641f3807b1882009c0038706804f305400cc00b0032013c29c83e722ce05c42428253001600642e7804f055a121410887228033001c69487190c1208d483c8027046a002c1f380e3038a001c01d803d0086096c17c82f70592414408983fb003214fc66089708087001c028403d8b5e00244a48065040203bc0ec89710cb600a201dc1ab0469009e11a802720860f52013c235001618ac00380270e0e2482013c9210302244200ec72d0085002e013801d190100060ca8d290e32199400e82c105ae19f48af8589007a01b403480010016072c1014027804e012c01d8007003a0b72025c01d143a009c025807b03020f52025c0270012005438c8609003a001c5718d4515c9009e00e868b003a009c027891c8077007450e402780b2009c01d801d010a04cc012847b215a2872013c009010a009c0048025010a015c022801d00aa1c4c02f804b0219017e004801d160a2e545598b2b095e0ad202cc01d123900ee00e868a806f009422890070e36155438986790d5616b2018cd170049007617a80150e261b6c10280310b4607142cd85950076018c17a8067004a00742e7807f07aa0dcc1568f8680630bd400a87130db6019c02f803b00b2136c0188093176500c602f803b00b2136c03c81010e8200c401b8077002a1c6c2aa87111f6e1c64304806700a61f7c0868081057a26cc1ea805f1b7a351450686a1013a35da040c997133a06743878dbc80f3017c01d805909b6005438986db00ce024c6f2401d80f2007400a87130db6020428e803b01ba071407940818102017c01d80310106004403d809d010a001c5668ac5158e34a43888fb71592009424d85ee810b015c1654083816e019c01d84db038a005438986db14ce2a7401280b7002a1c4c33c805f006200dc01d89d7138e1a5445a408185ce01e202fc05f05e901e601d806080bf00ec03c805f00c2005438986db00ce020202fc079002a1c4c36d806700be020618b871d0af6024202fc03b01ba00ec03380150e261b6c02f81c514ce2a7203fc03b01b9017e03c805f002a1c447db871303ae00ec03b807f0b5e020404182bd15961f8c158822c81070af45644081862e024203fc0770c4601dc01d8067002a1c4c36d84d50dda0af4042407980be005438c860900ce27940c589e880bf0164018803b09b601dc29a85cf00f2017c156821101620d8c7ef824480f300ec03b84d500f101de01d80dd00b3071400a80770e2500ee17a80150e32019c018853b07aa00ec19282f5002a1c4c36d8205038a075c1ea8031098a019c3768313018214ec03d810b033500ee17a80150e261b6c10281c503ae0f5401884c500ce1bb418980c1182900c61ea885b003a005438986db00ce135453380ab0076009442d801d00ce005438986db14ce01643888fb70cf2135448782c1188a01fc0868e3519fe3774159803112723c6203fc05910b6007403380150e261b6c0e7405980b201ec42d801d002a1c4c36d820501ce3eaa02cc85b003a005438c860902ca01ea02bc0570bc2016412280b100ae178402c823f103606b40cc405980ae) (q (ReplayFast.packedGroup 6 0x600080068017009c011800b001a00bc221803b003a001c086803120de1aac66d83dd0059001e029801b001a007c003802b021a00540088013005100460038015008200ac086819d000e0b3c00889a8802b27e401882cf1339004e02280228023025c1ea4007800e00340088013002a043451789e508a6005c00d89f4802f10b409087e68023003400a810d002227a40118453002d004600a8011003604340748031002f09940104011802200d401c4015802e00544724017807e009400b8015130d009600a8994802f003400b80151309005e1ea85b9002e17c401e8d08802f112401280151326005c4c140258e52010c33c86ab00b6009200cc7b70049004e0078019021a00cc0ce800b003a011c0098b7f19e1011e006871e8067003c0198023006e00340178019021a0074018804581ce0e6a01cc443006d00ce006800f005227945178019021a06741cc8024805700540084021833a0bbc378400f806a0042003c00f050a001a009c68700610046003800f801e0044009802101f600aa009c0390066004c02280fb13c1011601c80331309004e01c801d008e004c0228049021a014c25086d30d561d2451940498026043401c801d0092265407d8a2480931254023c9f101f6261a022c3650071004e01d80388007000c030400180260002021c003182901060018dbc807f11a4000403da182000201dc473000100e621f8000806f3fd400040358b8e0002019c471000100c600189b2805f000c4d8402d800626ba015c003137500a600189be804f000c4dc40238006270a010c0031301007e0018cf6803b11ac000401b9fee000200ccb99000100568618000801f043c000400d8002000c2388220800f000c15140058b6e16e44f84003800200140018007154a003c4e785c701f6260a003c00100060014029803f021a001c4e2800d13ae12541f982a1041e260a007c2eb0001000e00083d5001a00fc086800308864064012400d800200fc0868007000a0034001844313b2271c007801313f227bc18b83d5014e0092007c001001a27d4612898707aa003c4f884c70a820532007c00d001e0c4c00389d9000a271c18b89ef002a2b62007c001007e043400689f5000e2764029800308860d941ac835f001e27bc28f873f1bea3b1436981270971003e000800d001e30944d380158a720062007c001001a27c428c8003184a02840f4835f1e9900160078015000a1fb4000800f002a007400d803f121e04340298c2502a900760078635002a2474000801b00a6003c31a8015057e074c61281c90a3e25fc08a8eaa8037003c00a800d0033267415f8916800b00040028532802b015c022400f80020034003800f00a6042400a801d002630945ce885f098232ac1ea801913b222e44fa89f1130e03e428c808c8033014c003801913c227944c28519022a077475b40198002014c01f810d003223144608541003500660008053007e0434001844303262a9c03e86af131e264c2a285bd0a32150400c84f6803b0004029803f021a003400389ef13be22fc0568a1c802b0004029803f021a003c00680071a3630944f789df117e00544c6400f87ba003a00dc39b1191003e000800d000e00fc0868053001e27d44f288c5015a28ba00cc0f903262a9c35987f90aae10ac09a4015832601f2007c0010006001c08480530a3e0d9427c400d80e60002002c001000e000c012847300e612940028109001a0864067813b005a04f4586400d80ba0002002c5e3000e094c0008073004a000c23984a5000e086409f800f02b2048409d8d3f1ac600348778004800f001c0004011954a0002007c00f21e22222007c49b092621b2005c0410001002612f8001800200da003c47100050006000800f02ad00060058021004a159c0048001002200541ea80071096006a005c025001600d401c805700d604340158015009a00ea008c0210016159c004800107aa001c2628011004e09b4012401790f20092004c017004a14e400581570012043401a803900ae00ca007c00f007100261ea857f00420024315801c801300042bf80210ace006416080091096026200ec00907aa007400a8173007500762bf802b0041005e01c8037001f0f548a7817f018e0004262826b0a6a02ec1f3914f07ba14fc011808500ae0bdc1648873001e0d342e485f3087211042cf80d7002d003e0128029003e00c423c801d005e285c00740238a6a0fac13583dd004500060008a1a8077000441c401f8002007a01cc001138100de00086b4806b0004368403180020f8a014c0010c95009e00089f6804300044ea401d80022c0a00cc0011355005600089e6801f0004584400b800228c2004c001118d001e0008a3101ce055a000c019003a002c000800f005200e400a87111f6e04cc01289050df238d2000c00b003a0004004803700de031c3ae400183360094010800f002a1c6c2aa87111f6e0a1400e800905ce00640058007081a087401c8075026633fc71a87591caa012412c800080431034007801d0012006400580c7007200842a98046801f00240058027001e031c01b400f8016007401580e3004e32ac2e782a9001d009e005801d228a2fc42e78009055209ca00ec019003a2774005803b006214e4003802700ea175c38986ab0096343c20440278076002c01a88e3006100760058019006a) (ReplayFast.packedGroup 2 0x2c00180010bd9000e003802b00a6043400d800900160674007803708860034002800313e229cc00c400d801a003c01b8443003600244f489f9144a130c28a8a631d6900260208009003600f4005810d057a2674001c00d088641bc35583dd003e336c001400b8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33600 : (runProg 6 (evenMask 217) (s33600,get4 s33600 0) p33600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h75 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4734 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 Z2125 121),Z6092,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,(R Z6879 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z194,(R Z4884 u76 76),Z194,Z194⟩,⟨(R u121 Z1277 121),(R Z5507 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),(R Z6304 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7126 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z473,Z5037,Z473,Z473⟩,⟨(R u1 Z1672 1),(R Z5724 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6472,Z2657,Z2657⟩,⟨Z3827,(R (R Z7484 u80 80) u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5314 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u109 109),(R Z5842 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),Z6717,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4282 u26 26) u90 90) u109 109),(R (R Z7752 u28 28) u116 116),(R (R (R Z4282 u26 26) u90 90) u109 109),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1078 30),(R (R Z5409 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2188,Z6136,Z2188,Z2188⟩,⟨Z3376,Z6898,Z3376,Z3376⟩⟩,⟨⟨Z292,Z4922,Z292,Z292⟩,⟨Z1427,(R Z5544 u93 93),Z1427,Z1427⟩,⟨Z2432,(R Z6346 u80 80),Z2432,Z2432⟩,⟨Z3668,(R (R (R Z7200 u75 75) u80 80) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z547,(R (R (R Z5204 u26 26) u90 90) u117 117),Z547,Z547⟩,⟨(R u100 Z1740 100),Z5771,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u20 Z2681 20),(R Z6526 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3868,Z7561,Z3868,Z3868⟩⟩,⟨⟨Z780,(R (R (R Z5333 u26 26) u90 90) u93 93),Z780,Z780⟩,⟨Z1957,(R Z5868 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R (R Z6749 u75 75) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4330,(R Z7842 u116 116),Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4806 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),(R (R Z5430 u93 93) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2241 u75 75),(R Z6188 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4947 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5585 u93 93) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,⟨Z3732,(R (R Z7254 u28 28) u75 75),Z3732,Z3732⟩⟩,⟨⟨Z620,(R Z5232 u93 93),Z620,Z620⟩,⟨(R Z1789 u36 36),(R Z5791 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2826,Z6580,Z2826,Z2826⟩,⟨(R Z3998 u76 76),(R Z7593 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5350 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5986,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3034 57),Z6793,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4861 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1195 20),Z5478,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2269,Z6248,Z2269,Z2269⟩,⟨Z3505,(R Z7069 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4975 u93 93) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5638,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2605,Z6422,Z2605,Z2605⟩,⟨Z3782,(R Z7407 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z683,Z5283,Z683,Z683⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5816 u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6652,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z4239 u117 117),(R Z7643 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z958,(R (R Z5377 u26 26) u90 90),Z958,Z958⟩,⟨(R u104 Z2070 104),(R Z6036 u75 75),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3197 126),(R Z6829 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4746 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5397 u26 26) u90 90),Z1032,Z1032⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6102 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,Z6885,Z3335,Z3335⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4888 u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5513 u93 93) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6316 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3632,Z7154,Z3632,Z3632⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5051 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5752 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6492,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3833,(R Z7491 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5851 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2950 121),(R Z6729 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4291 u26 26) u90 90),(R Z7763 u28 28),(R (R Z4291 u26 26) u90 90),(R (R Z4291 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1087 30),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨Z3385,(R (R Z6915 u75 75) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z296,(R Z4929 u109 109),Z296,Z296⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5561 u93 93) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6354,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3707,(R Z7212 u75 75),Z3707,Z3707⟩⟩,⟨⟨Z553,(R Z5208 u93 93),Z553,Z553⟩,⟨(R u100 Z1749 100),Z5777,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R Z7568 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z811,(R (R (R Z5337 u26 26) u90 90) u93 93),Z811,Z811⟩,⟨(R u104 Z1963 104),Z5956,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6754 u28 28) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4819 u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5435 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,(R Z6200 u75 75),Z2246,Z2246⟩,⟨Z3443,(R Z7037 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z334,(R (R (R Z4951 u26 26) u90 90) u127 127),Z334,Z334⟩,⟨Z1553,(R Z5604 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6396 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R (R Z7288 u75 75) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z646 u93 93),(R Z5243 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u100 Z1796 100),(R (R Z5795 u109 109) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2833,(R Z6596 u116 116),Z2833,Z2833⟩,⟨(R Z4038 u76 76),Z7601,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u71 Z2018 71),Z5996,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z6802,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,(R Z5485 u109 109),Z1222,Z1222⟩,⟨Z2274,Z6260,Z2274,Z2274⟩,⟨Z3519,(R Z7079 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z398 1),(R Z4987 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1608 30),(R Z5646 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2611,Z6434,Z2611,Z2611⟩,⟨Z3789,(R Z7419 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5290 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1871,(R Z5821 u109 109),Z1871,Z1871⟩,⟨Z2885,(R Z6668 u116 116),Z2885,Z2885⟩,⟨(R (R (R Z4258 u26 26) u90 90) u93 93),(R Z7688 u28 28),(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5381 u26 26) u90 90) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6046,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u126 Z3207 126),(R Z6837 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4770 u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1047,(R (R Z5401 u26 26) u90 90),Z1047,Z1047⟩,⟨Z2166,Z6114,Z2166,Z2166⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4893 u76 76) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,(R (R Z5517 u93 93) u117 117),Z1376,Z1376⟩,⟨Z2403,(R Z6324 u80 80),Z2403,Z2403⟩,⟨Z3642,(R Z7168 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z497,(R (R Z5195 u26 26) u90 90),Z497,Z497⟩,⟨(R u65 Z1704 65),Z5756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,Z6502,Z2667,Z2667⟩,⟨Z3858,Z7500,Z3858,Z3858⟩⟩,⟨⟨Z770,(R (R (R Z5323 u26 26) u90 90) u117 117),Z770,Z770⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5855,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7817 u116 116),(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1106,Z1106⟩,⟨Z2217,(R Z6164 u116 116),Z2217,Z2217⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1449 30),(R (R Z5573 u93 93) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2454,(R Z6362 u28 28),Z2454,Z2454⟩,⟨Z3713,(R Z7220 u75 75),Z3713,Z3713⟩⟩,⟨⟨Z561,Z5217,Z561,Z561⟩,⟨(R u100 Z1754 100),Z5781,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2809 126),(R Z6554 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3898,Z7584,Z3898,Z3898⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5342 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5964 u75 75),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R (R Z6762 u75 75) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4830 u76 76) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),(R Z5439 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z6224 u75 75),Z2254,Z2254⟩,⟨Z3469,(R (R Z7043 u28 28) u75 75),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z339 7),(R Z4958 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1558,Z5618,Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,(R (R Z7297 u28 28) u80 80),Z3758,Z3758⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5267 u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1817,Z5799,Z1817,Z1817⟩,⟨Z2840,Z6620,Z2840,Z2840⟩,⟨(R (R Z4047 u76 76) u127 127),Z7615,(R (R Z4047 u76 76) u127 127),(R (R Z4047 u76 76) u127 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6806,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4872 u76 76) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5491,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u100 Z2282 100),Z6284,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3525,Z7091,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z430 65),Z5012,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z5652 u127 127),Z1637,Z1637⟩,⟨Z2620,(R Z6444 u116 116),Z2620,Z2620⟩,⟨Z3806,(R (R Z7442 u80 80) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z707 7),(R Z5303 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1877,(R Z5829 u109 109),Z1877,Z1877⟩,⟨(R u104 Z2907 104),Z6700,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4263 u26 26) u90 90),(R Z7734 u28 28),(R (R Z4263 u26 26) u90 90),(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5385 u26 26) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4648 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4777 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5405 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2183,Z6128,Z2183,Z2183⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨Z269,(R (R (R Z4900 u76 76) u117 117) u127 127),Z269,Z269⟩,⟨(R Z1390 u75 75),(R (R Z5534 u93 93) u109 109),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2411,(R Z6336 u80 80),Z2411,Z2411⟩,⟨Z3649,(R (R Z7189 u75 75) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z515,(R (R (R Z5200 u26 26) u90 90) u109 109),Z515,Z515⟩,⟨(R Z1733 u36 36),(R Z5761 u109 109),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u20 Z2673 20),Z6518,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3862,(R Z7520 u116 116),Z3862,Z3862⟩⟩,⟨⟨Z775,(R (R (R Z5329 u26 26) u90 90) u93 93),Z775,Z775⟩,⟨(R u104 Z1952 104),(R Z5863 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2958 121),Z6741,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4310 u26 26) u90 90) u127 127),(R Z7830 u116 116),(R (R (R Z4310 u26 26) u90 90) u127 127),(R (R (R Z4310 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5426 u93 93),Z1115,Z1115⟩,⟨(R Z2237 u75 75),(R (R Z6176 u75 75) u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3422,(R Z6942 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4943 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,(R (R Z5580 u93 93) u127 127),Z1461,Z1461⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6370,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3722,(R Z7244 u75 75),Z3722,Z3722⟩⟩,⟨⟨Z605,(R Z5222 u93 93),Z605,Z605⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨(R u126 Z2816 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7588 u28 28),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5346 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z5976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4836 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z5468,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2264 u36 36),(R Z6236 u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3473,Z7055,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z363 71),(R Z4962 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1578,(R (R Z5628 u109 109) u117 117),Z1578,Z1578⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6412 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3763,(R Z7358 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u30 Z655 30),Z5275,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5806 u127 127),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2857,Z6644,Z2857,Z2857⟩,⟨(R Z4092 u109 109),Z7629,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z917,(R (R Z5373 u26 26) u90 90),Z917,Z917⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6024 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6814,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u57 Z1248 57),Z5500,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6296 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3579,Z7098,Z3579,Z3579⟩⟩,⟨⟨Z453,(R Z5028 u127 127),Z453,Z453⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5715,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2635,(R Z6456 u28 28),Z2635,Z2635⟩,⟨Z3823,(R (R Z7450 u28 28) u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z716 7),(R Z5308 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R (R Z5836 u109 109) u127 127),Z1893,Z1893⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6710 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4277 u26 26) u90 90),(R (R Z7739 u28 28) u116 116),(R (R Z4277 u26 26) u90 90),(R (R Z4277 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2112 121),Z6068,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,Z6866,Z3319,Z3319⟩,(R Z4706 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5394 u26 26) u90 90) u109 109),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2136,(R Z6094 u116 116),Z2136,Z2136⟩,⟨Z3325,(R Z6881 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4885 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5508 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2388 126),(R Z6306 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R Z7128 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z484,Z5040,Z484,Z484⟩,⟨(R u65 Z1689 65),Z5736,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6480,Z2658,Z2658⟩,⟨Z3828,(R (R Z7486 u80 80) u116 116),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5316 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1920 u117 117),(R Z5846 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6718,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4283 u26 26) u90 90) u109 109),(R Z7753 u28 28),(R (R (R Z4283 u26 26) u90 90) u109 109),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5410 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨Z3378,(R Z6899 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z293,(R Z4923 u93 93),Z293,Z293⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5546 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2434,(R Z6348 u80 80),Z2434,Z2434⟩,⟨Z3671,(R Z7202 u75 75),Z3671,Z3671⟩⟩,⟨⟨Z548,(R (R Z5205 u26 26) u90 90),Z548,Z548⟩,⟨(R u100 Z1741 100),Z5772,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u20 Z2684 20),(R Z6528 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3875,(R Z7562 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z782,(R (R (R Z5334 u26 26) u90 90) u93 93),Z782,Z782⟩,⟨Z1959,(R Z5869 u117 117),Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R Z6750 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4334,(R Z7849 u116 116),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4812 u76 76) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5432,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,(R Z6190 u75 75),Z2242,Z2242⟩,⟨Z3430,(R Z6969 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5586 u93 93) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),Z6386,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z621,(R (R Z5234 u93 93) u127 127),Z621,Z621⟩,⟨(R Z1790 u36 36),(R (R Z5792 u109 109) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2827,Z6588,Z2827,Z2827⟩,⟨(R Z4014 u76 76),(R Z7594 u28 28),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨Z859,(R (R (R Z5351 u26 26) u90 90) u127 127),Z859,Z859⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5988,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3046 121),Z6795,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4862 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1199 20),Z5479,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u100 Z2270 100),Z6250,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3509,(R (R Z7072 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨Z387,(R Z4983 u109 109),Z387,Z387⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5639 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2607 u116 116),Z6424,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3784,(R (R Z7409 u80 80) u116 116),Z3784,Z3784⟩⟩,⟨⟨Z696,(R Z5284 u127 127),Z696,Z696⟩,⟨(R u100 Z1859 100),(R Z5817 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6660,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4248,(R (R Z7650 u28 28) u116 116),Z4248,Z4248⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z2071 104),Z6040,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3198 126),Z6832,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4748 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1038,(R (R Z5398 u26 26) u90 90),Z1038,Z1038⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6104 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R Z6886 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4889 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5514 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6318 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3633,Z7155,Z3633,Z3633⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5053 u117 117) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5753 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),(R Z6496 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3835,Z7494,Z3835,Z3835⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5320 u26 26) u90 90),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1924,(R Z5852 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z6731 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4294 u26 26) u90 90),(R (R Z7764 u28 28) u116 116),(R (R Z4294 u26 26) u90 90),(R (R Z4294 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1088,Z1088⟩,⟨Z2207,Z6158,Z2207,Z2207⟩,⟨Z3386,Z6919,Z3386,Z3386⟩⟩,⟨⟨Z297,Z4934,Z297,Z297⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6356,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3708,(R (R Z7213 u75 75) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z555,Z5211,Z555,Z555⟩,⟨(R u100 Z1750 100),(R Z5778 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6544 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3883,(R Z7576 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1965 104),Z5958,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6755 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4820 u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z5436,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z6208 u75 75),Z2248,Z2248⟩,⟨Z3445,(R (R Z7038 u75 75) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),(R Z4952 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z5605,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R (R Z7290 u75 75) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z647 u109 109),(R Z5246 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2836,Z6600,Z2836,Z2836⟩,⟨(R Z4042 u76 76),(R Z7603 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5366 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2019 71),Z6000,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6803,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4867 u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,(R (R Z5487 u109 109) u127 127),Z1223,Z1223⟩,⟨(R u100 Z2276 100),Z6264,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3521,(R (R Z7080 u80 80) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z418 65),Z4989,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1609 30),(R Z5647 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2612 u116 116),Z6436,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3801,(R Z7420 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R Z703 u94 94),Z5293,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1873,(R Z5823 u109 109),Z1873,Z1873⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6672,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R (R (R Z4259 u26 26) u90 90) u93 93),(R Z7693 u28 28),(R (R (R Z4259 u26 26) u90 90) u93 93),(R (R (R Z4259 u26 26) u90 90) u93 93)⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5382 u26 26) u90 90) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6048,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6839 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4774 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1049,Z1049⟩,⟨Z2171,Z6116,Z2171,Z2171⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨Z247,(R Z4895 u76 76),Z247,Z247⟩,⟨Z1378,(R Z5518 u93 93),Z1378,Z1378⟩,⟨Z2404,(R Z6326 u80 80),Z2404,Z2404⟩,⟨Z3644,(R Z7170 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z500,(R (R Z5197 u26 26) u90 90),Z500,Z500⟩,⟨Z1712,Z5758,Z1712,Z1712⟩,⟨Z2668,Z6508,Z2668,Z2668⟩,⟨Z3859,(R Z7512 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z771,(R (R Z5324 u26 26) u90 90),Z771,Z771⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5856 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4300 u26 26) u90 90) u117 117),Z7827,(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5418 u93 93),Z1108,Z1108⟩,⟨Z2220,Z6166,Z2220,Z2220⟩,⟨Z3413,(R Z6933 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4939 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1450 30),(R (R Z5576 u93 93) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2461,(R Z6364 u28 28),Z2461,Z2461⟩,⟨Z3715,(R Z7223 u75 75),Z3715,Z3715⟩⟩,⟨⟨Z564,(R Z5218 u117 117),Z564,Z564⟩,⟨Z1755,(R Z5782 u127 127),Z1755,Z1755⟩,⟨(R u126 Z2812 126),(R Z6556 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3974 u76 76),Z7585,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5343 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z6779 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4833 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R (R Z6226 u75 75) u116 116),Z2255,Z2255⟩,⟨Z3470,(R Z7049 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z340 7),Z4959,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,Z5619,Z1560,Z1560⟩,⟨(R Z2556 u117 117),Z6406,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3759,(R Z7300 u80 80),Z3759,Z3759⟩⟩,⟨⟨Z652,Z5268,Z652,Z652⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5800,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2848,(R Z6622 u116 116),Z2848,Z2848⟩,⟨(R (R Z4048 u76 76) u127 127),(R Z7616 u116 116),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5370 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6016,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6807,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4874 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5493 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u100 Z2285 100),(R Z6288 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3550,(R Z7093 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z431 65),(R Z5013 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5708,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2623,Z6446,Z2623,Z2623⟩,⟨Z3808,(R (R Z7444 u28 28) u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u7 Z710 7),Z5304,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,(R (R Z5831 u109 109) u127 127),Z1879,Z1879⟩,⟨Z2908,(R Z6702 u116 116),Z2908,Z2908⟩,⟨(R (R Z4271 u26 26) u90 90),(R Z7735 u28 28),(R (R Z4271 u26 26) u90 90),(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4778 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5406 u26 26) u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2185,(R Z6130 u28 28),Z2185,Z2185⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩,⟨⟨Z270,(R Z4901 u76 76),Z270,Z270⟩,⟨(R Z1391 u75 75),(R Z5537 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2413,(R Z6340 u80 80),Z2413,Z2413⟩,⟨Z3651,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z517,(R (R Z5201 u26 26) u90 90),Z517,Z517⟩,⟨(R Z1734 u36 36),(R Z5766 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u20 Z2675 20),Z6520,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3863,(R Z7522 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z776,(R (R (R Z5330 u26 26) u90 90) u93 93),Z776,Z776⟩,⟨(R u104 Z1953 104),(R Z5864 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2959 121),Z6744,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4311 u26 26) u90 90) u127 127),Z7831,(R (R (R Z4311 u26 26) u90 90) u127 127),(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5427 u93 93) u117 117),Z1118,Z1118⟩,⟨(R Z2238 u75 75),(R Z6178 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3424,Z6946,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1473 u61 61),(R (R Z5581 u93 93) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u104 Z2482 104),Z6372,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3725,(R (R Z7248 u28 28) u75 75),Z3725,Z3725⟩⟩,⟨⟨Z606,(R (R Z5227 u93 93) u109 109),Z606,Z606⟩,⟨Z1765,(R Z5787 u127 127),Z1765,Z1765⟩,⟨(R u126 Z2818 126),(R Z6568 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7589 u28 28),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5347 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z5978,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6789 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4837 u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5470,Z1182,Z1182⟩,⟨(R Z2266 u36 36),Z6238,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3491,(R Z7058 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4966 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1579,(R Z5629 u109 109),Z1579,Z1579⟩,⟨(R (R Z2582 u54 54) u58 58),Z6416,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3776,(R Z7359 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z657,(R Z5277 u109 109),Z657,Z657⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5810 u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6646 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4191 u26 26) u90 90),(R Z7630 u116 116),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6028,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6815,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4602⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4881 u76 76) u109 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u57 Z1250 57),(R Z5502 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6298 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,Z7103,Z3591,Z3591⟩⟩,⟨⟨(R Z461 u26 26),(R Z5029 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1659,(R Z5716 u127 127),Z1659,Z1659⟩,⟨Z2638,Z6460,Z2638,Z2638⟩,⟨Z3824,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5309 u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R (R Z5837 u109 109) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6712 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4278 u26 26) u90 90),(R Z7740 u28 28),(R (R Z4278 u26 26) u90 90),(R (R Z4278 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z983 20),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2117 121),Z6070,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,(R Z6867 u116 116),Z3320,Z3320⟩,(R Z4707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4742 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1023,Z1023⟩,⟨Z2140,(R Z6096 u116 116),Z2140,Z2140⟩,⟨Z3326,(R Z6883 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4886 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5510 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R Z6308 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3618,(R Z7133 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5041 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5742 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z6484,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3829,(R (R Z7488 u80 80) u116 116),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5317 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5847 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6720,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4286 u26 26) u90 90),(R Z7755 u28 28),(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2194,Z6144,Z2194,Z2194⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩,⟨⟨Z294,Z4924,Z294,Z294⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5555 u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6350,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3672,(R Z7204 u75 75),Z3672,Z3672⟩⟩,⟨⟨Z550,(R (R Z5206 u26 26) u90 90),Z550,Z550⟩,⟨Z1743,(R Z5773 u127 127),Z1743,Z1743⟩,⟨Z2735,Z6532,Z2735,Z2735⟩,⟨Z3880,Z7563,Z3880,Z3880⟩⟩,⟨⟨Z783,(R (R (R Z5335 u26 26) u90 90) u93 93),Z783,Z783⟩,⟨Z1960,(R (R Z5871 u117 117) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2964 121),(R Z6751 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4391 u93 93) u109 109),(R Z7851 u116 116),(R (R Z4391 u93 93) u109 109),(R (R Z4391 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4813 u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),Z5433,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,(R Z6192 u75 75),Z2243,Z2243⟩,⟨Z3439,(R Z6990 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4949 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5599,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,(R (R Z7270 u75 75) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z623,Z5238,Z623,Z623⟩,⟨Z1791,(R Z5793 u109 109),Z1791,Z1791⟩,⟨Z2828,Z6592,Z2828,Z2828⟩,⟨(R Z4026 u76 76),(R (R Z7595 u28 28) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨Z864,(R (R Z5363 u26 26) u90 90),Z864,Z864⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5990 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3047 121),(R Z6796 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4863 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1200 20),(R Z5483 u109 109),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2271,Z6252,Z2271,Z2271⟩,⟨Z3512,(R Z7075 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z389 1),Z4985,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5640,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2608 u116 116),Z6426,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3786,(R Z7412 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5287 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5818 u109 109),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6664,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4254 u26 26) u90 90),(R Z7683 u116 116),(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5379 u26 26) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z2072 104),(R Z6042 u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3204 126),Z6835,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4632 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4749 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1044,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1044,Z1044⟩,⟨Z2163,Z6108,Z2163,Z2163⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4891 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,(R Z5515 u93 93),Z1369,Z1369⟩,⟨Z2401,(R Z6320 u80 80),Z2401,Z2401⟩,⟨Z3635,(R Z7156 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5193 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1700 65),Z5754,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6498,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3837,Z7497,Z3837,Z3837⟩⟩,⟨⟨Z762,(R (R Z5321 u26 26) u90 90),Z762,Z762⟩,⟨Z1931,(R Z5853 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6733 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4295 u26 26) u90 90),(R Z7765 u28 28),(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R (R Z5415 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z305 7),(R Z4936 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u127 127),Z6358,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3710,(R Z7216 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z557,Z5212,Z557,Z557⟩,⟨(R u100 Z1752 100),(R Z5779 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6546 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3885,(R Z7578 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1966 104),Z5960,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3018,(R Z6760 u75 75),Z3018,Z3018⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),Z5437,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,(R Z6212 u75 75),Z2249,Z2249⟩,⟨Z3446,(R Z7039 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),Z4956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1555,(R Z5607 u127 127),Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,(R (R Z7292 u75 75) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5263,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1799 100),Z5797,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2837,Z6608,Z2837,Z2837⟩,⟨(R Z4044 u76 76),(R Z7610 u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨Z897,(R (R Z5367 u26 26) u90 90),Z897,Z897⟩,⟨(R u71 Z2021 71),Z6004,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),(R Z6804 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4869 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1224,Z5488,Z1224,Z1224⟩,⟨(R u100 Z2279 100),Z6268,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3522,Z7086,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z421 65),(R Z4990 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,(R (R Z5649 u117 117) u127 127),Z1614,Z1614⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3803,(R (R Z7421 u80 80) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5296,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1874,(R (R Z5827 u109 109) u127 127),Z1874,Z1874⟩,⟨(R (R Z2900 u54 54) u64 64),Z6692,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R Z7695 u28 28) u116 116),(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5383 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z2076 104),Z6050,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3231,(R Z6844 u28 28),Z3231,Z3231⟩,(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4775 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5403 u26 26) u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨Z3353,(R Z6891 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z267,(R (R Z4897 u76 76) u127 127),Z267,Z267⟩,⟨(R Z1388 u75 75),(R Z5519 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2407,(R Z6328 u80 80),Z2407,Z2407⟩,⟨Z3645,(R Z7172 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z503,(R (R Z5198 u26 26) u90 90),Z503,Z503⟩,⟨Z1718,Z5759,Z1718,Z1718⟩,⟨(R u20 Z2670 20),Z6510,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3860,Z7515,Z3860,Z3860⟩⟩,⟨⟨Z773,(R (R (R Z5326 u26 26) u90 90) u127 127),Z773,Z773⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5859 u117 117) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4306 u26 26) u90 90),(R Z7828 u116 116),(R (R Z4306 u26 26) u90 90),(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R (R Z5423 u93 93) u109 109),Z1109,Z1109⟩,⟨Z2223,Z6168,Z2223,Z2223⟩,⟨Z3415,(R (R Z6936 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4941 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1455 30),(R (R Z5577 u93 93) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6366,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3716,(R Z7224 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R Z569 u28 28),Z5219,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1756,(R Z5783 u117 117),Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R Z6560 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3976 u76 76),(R Z7586 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z5972 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6780 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4834 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R Z5442 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,(R (R Z6228 u75 75) u116 116),Z2258,Z2258⟩,⟨Z3471,(R Z7050 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z342 7),Z4960,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,Z5620,Z1566,Z1566⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3760,(R Z7303 u80 80),Z3760,Z3760⟩⟩,⟨⟨Z653,Z5270,Z653,Z653⟩,⟨(R u100 Z1846 100),(R Z5801 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2849,Z6628,Z2849,Z2849⟩,⟨(R (R Z4058 u26 26) u90 90),Z7627,(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5371 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2058 104),Z6020,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4875 u76 76) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1232 u87 87),(R Z5498 u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2291 u76 76),Z6292,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩,⟨⟨(R Z436 u75 75),(R Z5021 u109 109),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5710,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2632,Z6448,Z2632,Z2632⟩,⟨Z3820,(R (R Z7447 u28 28) u80 80),Z3820,Z3820⟩⟩,⟨⟨(R u7 Z713 7),(R Z5306 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1885,(R (R Z5832 u109 109) u117 117),Z1885,Z1885⟩,⟨(R u104 Z2914 104),(R Z6704 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4274 u26 26) u90 90),(R Z7737 u28 28),(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z5387 u26 26) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z6861 u116 116),Z3317,Z3317⟩,(R Z4670 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4782 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1076,Z1076⟩,⟨Z2186,(R Z6132 u28 28),Z2186,Z2186⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨Z287,(R (R Z4903 u76 76) u127 127),Z287,Z287⟩,⟨(R Z1392 u75 75),(R (R Z5538 u93 93) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2425,(R (R Z6342 u80 80) u116 116),Z2425,Z2425⟩,⟨Z3663,(R (R Z7198 u75 75) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z518,(R (R Z5202 u26 26) u90 90),Z518,Z518⟩,⟨(R Z1735 u36 36),Z5768,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2677,Z6522,Z2677,Z2677⟩,⟨Z3864,(R (R Z7529 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z777,(R (R (R Z5331 u26 26) u90 90) u93 93),Z777,Z777⟩,⟨(R u104 Z1954 104),Z5866,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2960 121),Z6745,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4316 u93 93),(R Z7838 u116 116),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4799 u76 76) u93 93),Z35,Z35⟩,⟨Z1121,(R Z5428 u93 93),Z1121,Z1121⟩,⟨(R Z2239 u75 75),(R Z6180 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3425,(R Z6957 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4945 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u104 Z2485 104),Z6376,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3727,(R (R Z7251 u28 28) u75 75),Z3727,Z3727⟩⟩,⟨⟨Z609,(R Z5230 u93 93),Z609,Z609⟩,⟨(R Z1787 u36 36),(R Z5789 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2821 u117 117),Z6572,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z3990 u76 76),(R Z7590 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z5980,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6790 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4857 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1187 20),(R Z5472 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2267 u36 36),Z6240,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3501,Z7061,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),(R Z4968 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,(R (R Z5631 u109 109) u127 127),Z1585,Z1585⟩,⟨(R (R Z2585 u54 54) u58 58),Z6418,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3778,(R Z7398 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z663,Z5278,Z663,Z663⟩,⟨(R u100 Z1853 100),(R (R Z5813 u117 117) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6648 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4192 u26 26) u90 90),Z7631,(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5375 u26 26) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6030,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z3120 u128 128),(R Z6816 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4603⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4882 u76 76) u109 109) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1251 57),(R Z5503 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6300 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3609,Z7104,Z3609,Z3609⟩⟩,⟨⟨Z462,(R (R Z5032 u109 109) u117 117),Z462,Z462⟩,⟨(R u1 Z1663 1),Z5718,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6464,Z2652,Z2652⟩,⟨Z3825,(R (R Z7466 u80 80) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z720 7),(R Z5311 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1895,Z5838,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6713,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4279 u26 26) u90 90),(R Z7744 u28 28),(R (R Z4279 u26 26) u90 90),(R (R Z4279 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z986 20),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2119 121),Z6076,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6870,Z3321,Z3321⟩,(R (R Z4719 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4745 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),Z1027,Z1027⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨Z3333,(R Z6884 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z5512 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,(R (R Z7135 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z488 u76 76),(R Z5047 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1694 65),Z5750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),(R Z6488 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3830,Z7490,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5318 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5849 u117 117) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),Z6727,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4287 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),(R (R Z4287 u26 26) u90 90),(R (R Z4287 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1082,Z1082⟩,⟨Z2196,Z6148,Z2196,Z2196⟩,⟨Z3384,(R Z6904 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z295,Z4928,Z295,Z295⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5558 u93 93) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2449 u109 109),Z6352,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3675,(R Z7211 u75 75),Z3675,Z3675⟩⟩,⟨⟨Z551,(R (R (R Z5207 u26 26) u90 90) u127 127),Z551,Z551⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6534 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,(R Z7566 u116 116),Z3881,Z3881⟩⟩,⟨⟨Z784,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z784,Z784⟩,⟨(R u104 Z1962 104),(R Z5872 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6753 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4392 u93 93) u109 109),(R Z7852 u116 116),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5434,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R (R Z6196 u28 28) u75 75),Z2245,Z2245⟩,⟨Z3441,(R Z7036 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4950 u26 26) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5603,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6394 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,(R Z7287 u75 75),Z3737,Z3737⟩⟩,⟨⟨Z625,(R Z5239 u109 109),Z625,Z625⟩,⟨(R u100 Z1794 100),(R Z5794 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2830,(R Z6594 u116 116),Z2830,Z2830⟩,⟨(R Z4030 u76 76),(R Z7596 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5364 u26 26) u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2016 71),(R Z5992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6799,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4459⟩⟩,⟨⟨⟨Z87,(R Z4865 u76 76),Z87,Z87⟩,⟨Z1206,(R (R Z5484 u109 109) u117 117),Z1206,Z1206⟩,⟨(R u100 Z2273 100),(R Z6256 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3517,(R Z7078 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z392 1),Z4986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5642 u127 127),Z1606,Z1606⟩,⟨(R Z2610 u116 116),Z6428,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3787,(R (R Z7413 u28 28) u80 80),Z3787,Z3787⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5288 u109 109) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5820 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2878,(R Z6666 u116 116),Z2878,Z2878⟩,⟨(R (R Z4255 u26 26) u90 90),(R Z7685 u116 116),(R (R Z4255 u26 26) u90 90),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5380 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6044 u80 80),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z3205 126),Z6836,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R (R Z5400 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2164,(R Z6112 u80 80),Z2164,Z2164⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,(R Z5516 u93 93),Z1372,Z1372⟩,⟨Z2402,(R Z6322 u80 80),Z2402,Z2402⟩,⟨Z3641,Z7167,Z3641,Z3641⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5194 u26 26) u90 90) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z5755,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩,⟨Z3854,(R Z7499 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z765,(R (R Z5322 u26 26) u90 90),Z765,Z765⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5854,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6734,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R Z7768 u28 28) u116 116),(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R (R Z5416 u26 26) u90 90) u127 127),Z1105,Z1105⟩,⟨Z2214,(R Z6162 u116 116),Z2214,Z2214⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4937 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1448 30),(R Z5572 u93 93),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6360,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3712,(R (R Z7217 u28 28) u75 75),Z3712,Z3712⟩⟩,⟨⟨Z559,Z5215,Z559,Z559⟩,⟨(R u100 Z1753 100),Z5780,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2745 u61 61),(R Z6548 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3886,Z7581,Z3886,Z3886⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5341 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1975,(R Z5962 u75 75),Z1975,Z1975⟩,⟨(R u57 Z3019 57),(R Z6761 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5438,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2252,(R Z6220 u75 75),Z2252,Z2252⟩,⟨Z3447,(R Z7040 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z337 7),Z4957,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R Z5616 u127 127),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6402,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z7294 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5266,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1808,(R Z5798 u117 117),Z1808,Z1808⟩,⟨Z2839,Z6614,Z2839,Z2839⟩,⟨(R (R Z4046 u76 76) u127 127),Z7614,(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨Z909,(R (R Z5368 u26 26) u90 90),Z909,Z909⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z6805,Z3071,Z3071⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4870 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5489,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2280,Z6272,Z2280,Z2280⟩,⟨Z3524,Z7088,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z422 65),(R Z5011 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5651 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2619,(R Z6442 u116 116),Z2619,Z2619⟩,⟨Z3805,(R Z7440 u80 80),Z3805,Z3805⟩⟩,⟨⟨Z705,(R Z5297 u127 127),Z705,Z705⟩,⟨Z1876,(R (R Z5828 u109 109) u117 117),Z1876,Z1876⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6694 u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4262 u26 26) u90 90),Z7727,(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5384 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z2080 104),Z6052,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4647 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4776 u76 76) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩,⟨⟨Z268,(R (R Z4899 u76 76) u117 117),Z268,Z268⟩,⟨Z1389,(R (R Z5520 u93 93) u127 127),Z1389,Z1389⟩,⟨Z2409,(R Z6334 u80 80),Z2409,Z2409⟩,⟨Z3647,(R (R Z7188 u75 75) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z514,(R (R Z5199 u26 26) u90 90),Z514,Z514⟩,⟨Z1729,(R Z5760 u127 127),Z1729,Z1729⟩,⟨Z2671,Z6512,Z2671,Z2671⟩,⟨Z3861,Z7518,Z3861,Z3861⟩⟩,⟨⟨Z774,(R (R (R Z5327 u26 26) u90 90) u93 93),Z774,Z774⟩,⟨(R u104 Z1951 104),Z5860,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2957 121),Z6739,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4307 u26 26) u90 90),Z7829,(R (R Z4307 u26 26) u90 90),(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5425 u93 93),Z1114,Z1114⟩,⟨Z2236,(R Z6172 u75 75),Z2236,Z2236⟩,⟨Z3420,(R Z6939 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4942 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1458,(R Z5578 u93 93),Z1458,Z1458⟩,⟨(R (R Z2477 u46 46) u64 64),Z6368,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,(R (R Z7225 u75 75) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z599,(R Z5221 u127 127),Z599,Z599⟩,⟨Z1758,(R (R Z5785 u117 117) u127 127),Z1758,Z1758⟩,⟨(R u126 Z2815 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z3985 u26 26) u76 76) u90 90),Z7587,(R (R (R Z3985 u26 26) u76 76) u90 90),(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5345 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z5974,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6782 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4835 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z5461,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,(R Z6232 u75 75),Z2261,Z2261⟩,⟨Z3472,(R (R Z7051 u75 75) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),Z4961,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1574,Z5622,Z1574,Z1574⟩,⟨Z2576,(R Z6410 u28 28),Z2576,Z2576⟩,⟨Z3762,(R Z7322 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z654,Z5272,Z654,Z654⟩,⟨(R u100 Z1848 100),Z5805,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2850,Z6632,Z2850,Z2850⟩,⟨(R (R Z4060 u26 26) u90 90),(R Z7628 u116 116),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5372 u26 26) u90 90) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6022 u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6811,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4877 u76 76) u109 109),Z141,Z141⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5499 u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2310,(R Z6294 u80 80),Z2310,Z2310⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z440,Z5022,Z440,Z440⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5714,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2634,Z6452,Z2634,Z2634⟩,⟨Z3821,(R (R Z7449 u28 28) u80 80),Z3821,Z3821⟩⟩,⟨⟨(R u7 Z714 7),(R Z5307 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1888,Z1888⟩,⟨(R u104 Z2920 104),Z6708,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4275 u26 26) u90 90),(R Z7738 u28 28),(R (R Z4275 u26 26) u90 90),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z5388 u26 26) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2095 57),(R Z6064 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6865,Z3318,Z3318⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4783 u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z3375,Z6897,Z3375,Z3375⟩⟩,⟨⟨Z290,(R (R Z4921 u26 26) u90 90),Z290,Z290⟩,⟨(R Z1393 u75 75),(R Z5542 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2427,(R (R Z6344 u80 80) u116 116),Z2427,Z2427⟩,⟨Z3666,(R (R Z7199 u75 75) u80 80),Z3666,Z3666⟩⟩,⟨⟨Z519,(R (R Z5203 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1736 u36 36),Z5769,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u20 Z2679 20),Z6524,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3866,Z7535,Z3866,Z3866⟩⟩,⟨⟨Z779,(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),Z779,Z779⟩,⟨Z1956,(R Z5867 u127 127),Z1956,Z1956⟩,⟨(R u121 Z2961 121),(R Z6746 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4318,(R Z7840 u116 116),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4800 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R Z5429 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2240 u75 75),(R Z6184 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3427,Z6960,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4946 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6378,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3729,(R (R Z7253 u28 28) u75 75),Z3729,Z3729⟩⟩,⟨⟨Z618,(R (R Z5231 u93 93) u117 117),Z618,Z618⟩,⟨(R Z1788 u36 36),(R Z5790 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2825,Z6576,Z2825,Z2825⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7591 u28 28),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5349 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5984,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3033 57),(R (R Z6791 u80 80) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4859 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),Z5474,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2268 u36 36),Z6244,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4971 u93 93) u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5636,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6420,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3780,(R (R Z7401 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u30 Z666 30),Z5280,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5815 u127 127),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6650,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4224 u109 109),(R Z7632 u116 116),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z943,(R (R Z5376 u26 26) u90 90),Z943,Z943⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6032,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6817,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4883 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z5505 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6302 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3610,(R Z7105 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z5035 u109 109) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u1 Z1666 1),Z5723,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6468,Z2655,Z2655⟩,⟨Z3826,(R Z7483 u80 80),Z3826,Z3826⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z5841,Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z6714 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4280 u26 26) u90 90),(R Z7745 u28 28),(R (R Z4280 u26 26) u90 90),(R (R Z4280 u26 26) u90 90)⟩⟩,⟨⟨(R u20 Z989 20),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2123 121),Z6080,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6878,Z3322,Z3322⟩,(R Z4730 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33600 ok33600)
