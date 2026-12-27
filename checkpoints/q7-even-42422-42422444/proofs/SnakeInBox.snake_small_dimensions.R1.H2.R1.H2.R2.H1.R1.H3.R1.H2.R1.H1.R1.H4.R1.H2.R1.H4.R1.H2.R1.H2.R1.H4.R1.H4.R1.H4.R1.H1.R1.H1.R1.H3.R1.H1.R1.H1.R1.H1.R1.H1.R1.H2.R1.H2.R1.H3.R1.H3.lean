import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s20960 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105565196386358) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 8191029983444245594120) (lf 12416589961) (lf 12416589961)) (node (lf 132505178579089) (lf 7453250302382673575962) (lf 132505178579089) (lf 132505178579089)) (lf 3391835)) (node (node (lf 7527046280383705464964) (lf 1080990366486626406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 8781541966586139164680) (lf 12550824083) (lf 12550824083)) (node (lf 9371954918371161129118) (lf 7010555471708161441828) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 102266661453835)) (node (node (lf 86871553228934) (lf 1117004870659440704) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 792710507210866700) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144046262788341966) (lf 104465953390654) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 136352864723016)) (node (node (lf 10671579287) (lf 87970325725196) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 720658410730946582) (lf 57729796874249) (lf 57729796874249)) (lf 3195149) (lf 98966516351004))) (node (node (node (lf 1597587) (lf 102266661847098) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 720650714149552136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 117112149942421) (lf 6493992592248802672672) (lf 117112149942421) (lf 117112149942421)) (lf 3539307)) (node (node (lf 1433759) (lf 116561117970486) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 6051207673089068548108) (lf 16711688377) (lf 16711688377)) (node (lf 15101198496) (lf 891813892429758502) (lf 15101198496) (lf 15101198496)) (lf 12080701546)) (node (node (lf 85231410240267290920763402) (lf 1117024661869035584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 909804097522712588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175186128) (lf 130854232637544) (lf 16175186128) (lf 16175186128)) (lf 119856096428122)) (node (node (lf 123708011454609) (lf 12349390886) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410282221763) (lf 8191120063133374562326) (lf 120410282221763) (lf 120410282221763)) (lf 3293473) (lf 1116998271173656604))) (node (node (node (lf 1105927) (lf 1035937877538422856) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 828755799051681800) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 7305703374689027883040) (lf 52232909840411) (lf 52232909840411)) (lf 3473791)) (node (node (lf 10805715081) (lf 131956697071670) (lf 10805715081) (lf 10805715081)) (node (lf 1532061) (lf 693631315408535564) (lf 1532061) (lf 1532061)) (node (lf 61029808136231) (lf 8781559997477323096102) (lf 61029808136231) (lf 61029808136231)) (lf 15301926966)) (node (node (lf 18143888236565) (lf 1117015866581188684) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 6051252713483388846100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040054) (lf 7674737355146901635140) (lf 2040054) (lf 2040054)) (lf 126459139154022)) (node (node (lf 12013887651) (lf 5903588682303826657288) (lf 12013887651) (lf 12013887651)) (node (lf 114362968211596) (lf 7305766419586253045782) (lf 114362968211596) (lf 114362968211596)) (lf 3244337) (lf 136354743943196))) (node (node (node (lf 221195) (lf 1035947773143072858) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 999900281473581064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510338139) (lf 891800693055733792) (lf 6510338139) (lf 6510338139)) (lf 136349911965724)) (node (node (lf 14161240211) (lf 1117002671233499194) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866527) (lf 6272640659568023879692) (lf 140200551866527) (lf 140200551866527)) (node (lf 1630363545428901930) (lf 891806191687614506) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1144016569262653498)) (node (node (lf 10537312397) (lf 1117024664016519264) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 855785094202769428) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204243140798) (lf 8781650087062056714310) (lf 140204243140798) (lf 140204243140798)) (lf 16644137066)) (node (node (lf 8412526040113556504708) (lf 6493920521460625080328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845519) (lf 6051252716781923729434) (lf 16040845519) (lf 16040845519)) (lf 3408193) (lf 136350985011244)))) (node (node (node (node (lf 1106053) (lf 123157382692918) (lf 1106053) (lf 1106053)) (node (lf 101166882275464) (lf 7305604282303086018568) (lf 101166882275464) (lf 101166882275464)) (node (lf 132506252353681) (lf 909828290133966874) (lf 132506252353681) (lf 132506252353681)) (lf 3539291)) (node (node (lf 81605370723245044590002182) (lf 16644472938) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416622757) (lf 936823496263729160) (lf 12416622757) (lf 12416622757)) (node (lf 53332690018385) (lf 855785095276511268) (lf 53332690018385) (lf 53332690018385)) (lf 112162266251275)) (node (node (lf 2214780949) (lf 1026943873228472384) (lf 2214780949) (lf 2214780949)) (node (lf 106115288670369) (lf 101164465717260) (lf 106115288670369) (lf 106115288670369)) (node (lf 9372026984762097385646) (lf 936857586492899398) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1035940073810214988)) (node (node (lf 14966579351) (lf 114358605185036) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614601) (lf 738672808166719510) (lf 114912455614601) (lf 114912455614601)) (lf 3244303) (lf 864776894657511452))) (node (node (node (lf 2483101701) (lf 116561118920768) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 7305649318299359805448) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112082825364) (lf 7674584212968361459744) (lf 117112082825364) (lf 117112082825364)) (lf 3457393)) (node (node (lf 1140957193) (lf 136352327270454) (lf 1140957193) (lf 1140957193)) (node (lf 172627486793770) (lf 675616915825278988) (lf 172627486793770) (lf 172627486793770)) (node (lf 15504007363) (lf 1071957877524906022) (lf 15504007363) (lf 15504007363)) (lf 16644472843)) (node (node (lf 120407060603027) (lf 1008922878186094664) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 5903633724897170210836) (lf 125907840311491) (lf 125907840311491)) (node (lf 16174940336) (lf 8191246185913173721150) (lf 16174940336) (lf 16174940336)) (lf 1144034161448697946)) (node (node (lf 8265006124671624773776) (lf 11812012080) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981896882577490058) (lf 7453277321781414592534) (lf 981896882577490058) (lf 981896882577490058)) (lf 3211559) (lf 8043681221830785957916))) (node (node (node (lf 581639) (lf 1144024268595511368) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 765686710423339016) (lf 11879702695) (lf 11879702695)) (node (lf 190221619118106) (lf 8781442900588476366880) (lf 190221619118106) (lf 190221619118106)) (lf 16644136967)) (node (node (lf 14027071633) (lf 136354877718582) (lf 14027071633) (lf 14027071633)) (node (lf 1482925) (lf 6493974566855176880140) (lf 1482925) (lf 1482925)) (node (lf 131407143297191) (lf 7010555475006696325162) (lf 131407143297191) (lf 131407143297191)) (lf 16644104246)) (node (node (lf 1279039888305635348) (lf 1144050658485190732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5302198343) (lf 7010483405318030360596) (lf 5302198343) (lf 5302198343)) (node (lf 2089087) (lf 936856481612562500) (lf 2089087) (lf 2089087)) (lf 16644866183)) (node (node (lf 1315075282931302404) (lf 6493884492663606050824) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989323) (lf 8781505945485701529622) (lf 6375989323) (lf 6375989323)) (lf 3408183) (lf 1144050655263965212))) (node (node (node (lf 1269899) (lf 125359359426656) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 7674701293364533772296) (lf 132504104607919) (lf 132504104607919)) (node (lf 8523604059) (lf 909815092638990368) (lf 8523604059) (lf 8523604059)) (lf 94567328563244)) (node (node (lf 117110136283283) (lf 1144030866067931194) (lf 117110136283283) (lf 117110136283283)) (node (lf 9371810785588751483038) (lf 8191102043237306908684) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856929895) (lf 1071957878195994672) (lf 62129856929895) (lf 62129856929895)) (lf 981890281211904064)) (node (node (lf 4228128799) (lf 136355549839472) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 891794097059708948) (lf 44535120453641) (lf 44535120453641)) (node (lf 3195139) (lf 1071967769371410506) (lf 3195139) (lf 3195139)) (lf 1144046255204073483)) (node (node (lf 15503515811) (lf 666607518621007880) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192781) (lf 7010483408616565243930) (lf 62128917192781) (lf 62128917192781)) (lf 3522881) (lf 9371783753541599313964)))) (node (node (node (node (lf 1597573) (lf 131953475846198) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 6272613635771236352008) (lf 58827831861283) (lf 58827831861283)) (node (lf 8855446076609906966672) (lf 8191210137324945391642) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3490145)) (node (node (lf 1433745) (lf 139654621200510) (lf 1433745) (lf 1433745)) (node (lf 828761849185206420) (lf 999873891047030792) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1585320401457315920) (lf 891802893152731172) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 123157382692871)) (node (node (lf 5972959255) (lf 1117015865775882304) (lf 5972959255) (lf 5972959255)) (node (lf 13624713411) (lf 7453340366678639755276) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913457) (lf 936859785516154954) (lf 62129856913457) (lf 62129856913457)) (lf 16644735111)) (node (node (lf 6509830173) (lf 93468555034646) (lf 6509830173) (lf 6509830173)) (node (lf 110514207752328) (lf 747680007421476886) (lf 110514207752328) (lf 110514207752328)) (lf 3277083) (lf 7084387479601361141788))) (node (node (node (lf 11074084997) (lf 1035933479491911744) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 828753600028393480) (lf 11611234469) (lf 11611234469)) (node (lf 5973270551) (lf 747685504979615776) (lf 5973270551) (lf 5973270551)) (lf 3449251)) (node (node (lf 3288473609) (lf 119860995244086) (lf 3288473609) (lf 3288473609)) (node (lf 12819325099) (lf 6493947545257412608012) (lf 12819325099) (lf 12819325099)) (node (lf 15369781412) (lf 8191210143922015158310) (lf 15369781412) (lf 15369781412)) (lf 139650057461886)) (node (node (lf 120409073901723) (lf 136354744303688) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377215173) (lf 675621313871790100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859795) (lf 909831585313407038) (lf 1859795) (lf 1859795)) (lf 1035951068926492768)) (node (node (lf 2885984291) (lf 122058542137406) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 8781442895090918227990) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162411) (lf 136353670201372))) (node (node (node (lf 1630343) (lf 123159530864736) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 7453277314084833198088) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 7674701306558673305632) (lf 122610245001371) (lf 122610245001371)) (lf 864776899690758172)) (node (node (lf 10134659219) (lf 1144046255204073526) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 7674566187574735667212) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 855785095679164458) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 864793387331960843)) (node (node (lf 88521223397517) (lf 136354878619750) (lf 88521223397517) (lf 88521223397517)) (node (lf 927851487757353094) (lf 720657311219318804) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 210015244501054) (lf 8781560015069509140550) (lf 210015244501054) (lf 210015244501054)) (lf 139653278687358)) (node (node (lf 15369281699) (lf 7453115184498247565320) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 891795196571336726) (lf 14027448519) (lf 14027448519)) (lf 3359035) (lf 981883686356729900))) (node (node (node (lf 42333143932933) (lf 136354475704416) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953460881) (lf 7674728314962298044424) (lf 12953460881) (lf 12953460881)) (node (lf 123710025195679) (lf 87967910264864) (lf 123710025195679) (lf 123710025195679)) (lf 981879286095626284)) (node (node (lf 810733704834072708) (lf 1117019163908161594) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356162593) (lf 7453250294686092181516) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291535) (lf 8191246178216592326704) (lf 69826438291535) (lf 69826438291535)) (lf 105560230330379)) (node (node (lf 6375596059) (lf 1117024664419172454) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 8191048005539336503318) (lf 48933703852101) (lf 48933703852101)) (node (lf 3482023) (lf 122052770775128) (lf 3482023) (lf 3482023)) (lf 7379472334386467536924)) (node (node (lf 12416508069) (lf 6124994647185017716744) (lf 12416508069) (lf 12416508069)) (node (lf 132505178595533) (lf 828752501724708890) (lf 132505178595533) (lf 132505178595533)) (lf 3293511) (lf 1117004869317263404)))) (node (node (node (node (lf 1204363) (lf 116560716267578) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 7231844327605877866504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916739) (lf 891797395594592282) (lf 14295916739) (lf 14295916739)) (lf 3342697)) (node (node (lf 1695883) (lf 125356808290358) (lf 1695883) (lf 1695883)) (node (lf 170428463505430) (lf 7305577262904345001996) (lf 170428463505430) (lf 170428463505430)) (node (lf 123710025113761) (lf 8191120071929467584550) (lf 123710025113761) (lf 123710025113761)) (lf 15302295563)) (node (node (lf 5972860937) (lf 1144039662563606592) (lf 5972860937) (lf 5972860937)) (node (lf 14161600707) (lf 8191246158425383026700) (lf 14161600707) (lf 14161600707)) (node (lf 1657386792662138928) (lf 114361558171728) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008926172627337306)) (node (node (lf 123705863954589) (lf 114359947362336) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979623499) (lf 7010528442413815775254) (lf 58829979623499) (lf 58829979623499)) (lf 3522845) (lf 1026926278626246684))) (node (node (node (lf 13221601413) (lf 1144019870549000256) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 747672310840082440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 794713) (lf 765699903489130528) (lf 794713) (lf 794713)) (lf 3359103)) (node (node (lf 9731940489) (lf 125359358738486) (lf 9731940489) (lf 9731940489)) (node (lf 855786745484361882) (lf 7305604284502109274124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 891803991590617126) (lf 1892455) (lf 1892455)) (lf 105562444922934)) (node (node (lf 8043618172539944263818) (lf 1144024264971468872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840311429) (lf 828747003763834900) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114800375) (lf 104460584681534) (lf 17114800375) (lf 17114800375)) (lf 136354475335776)) (node (node (lf 15235063971) (lf 14899019870) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 101165136805910) (lf 114912724033677) (lf 114912724033677)) (lf 3440941) (lf 1008892085552283676))) (node (node (node (lf 13490069641) (lf 16644735156) (lf 13490069641) (lf 13490069641)) (node (lf 16040583343) (lf 855785093397463048) (lf 16040583343) (lf 16040583343)) (node (lf 122060489179290) (lf 7305793446681575456800) (lf 122060489179290) (lf 122060489179290)) (lf 1035913685531148316)) (node (node (lf 10403111059) (lf 8265006138411358617658) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 7010501415318493364236) (lf 69823216705591) (lf 69823216705591)) (node (lf 197919610052680) (lf 7305766430581369323562) (lf 197919610052680) (lf 197919610052680)) (lf 1035930178205564986)) (node (node (lf 10537361549) (lf 136354744451162) (lf 10537361549) (lf 10537361549)) (node (lf 1035941177349128326) (lf 6494019607249497178132) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140204310257855) (lf 999907975236354118) (lf 140204310257855) (lf 140204310257855)) (lf 136354877988966)) (node (node (lf 15369347237) (lf 5903624711100845686792) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 999881586957287446) (lf 14966972619) (lf 14966972619)) (lf 3506491) (lf 136351522848812))) (node (node (node (lf 81000834017453136398098442) (lf 131956697628784) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8855301943827497320592) (lf 7674737322161552801800) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202699612319) (lf 7010528450110397169700) (lf 140202699612319) (lf 140202699612319)) (lf 136350985707564)) (node (node (lf 7822230220957683957892) (lf 9372026955618059157562) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575609) (lf 828759097855049740) (lf 12953575609) (lf 12953575609)) (node (lf 132507192058031) (lf 96764003287088) (lf 132507192058031) (lf 132507192058031)) (lf 1144019867797536832)) (node (node (lf 10805829787) (lf 1144050660901109872) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 7010483406417541988374) (lf 48933166948361) (lf 48933166948361)) (lf 3211529) (lf 116560313417756)) (node (node (lf 12416508041) (lf 7010438362724686807048) (lf 12416508041) (lf 12416508041)) (node (lf 123709085556937) (lf 7674593216869081333786) (lf 123709085556937) (lf 123709085556937)) (lf 3359063) (lf 136354744074284))))) (node (node (node (node (node (lf 548869) (lf 109963242962998) (lf 548869) (lf 548869)) (node (lf 101166882275492) (lf 675614717875765256) (lf 101166882275492) (lf 101166882275492)) (node (lf 132506252353737) (lf 7674611231267590848538) (lf 132506252353737) (lf 132506252353737)) (lf 3440987)) (node (node (lf 7527046286980976582794) (lf 136354878357606) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 837768498751226002) (lf 909801897425715208) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1144037465621381278) (lf 7305703376888051138596) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 105565196386315)) (node (node (lf 86871553228934) (lf 136353670496320) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953526449) (lf 855785093665898508) (lf 12953526449) (lf 12953526449)) (node (lf 1144046262788341934) (lf 999903583229689918) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 136352864755784)) (node (node (lf 12819095707) (lf 96766418878476) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 8781370837496880168982) (lf 57730333745161) (lf 57730333745161)) (lf 3260685) (lf 1080962877085319196))) (node (node (node (lf 1597603) (lf 136351925567546) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 6125057697579801018376) (lf 1417261) (lf 1417261)) (node (lf 14295908548) (lf 828752502127362080) (lf 14295908548) (lf 14295908548)) (lf 3285391)) (node (node (lf 1695903) (lf 1008911876090232886) (lf 1695903) (lf 1695903)) (node (lf 136352328261812) (lf 6272568601973985820684) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504023779) (lf 101166210547750) (lf 15504023779) (lf 15504023779)) (lf 12080734314)) (node (node (lf 85232590831888008332066826) (lf 9372026958916594040896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 999876089399148556) (lf 1613893) (lf 1613893)) (node (lf 16175186096) (lf 7453376422963449479230) (lf 16175186096) (lf 16175186096)) (lf 1080983766665396314)) (node (node (lf 864779649745649808) (lf 104465013653546) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8043708269824413548682) (lf 765694407004733462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195173) (lf 9371810766343270563868))) (node (node (node (lf 73735) (lf 109963243241544) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 7010528434717234380808) (lf 3154468903) (lf 3154468903)) (node (lf 190221820584010) (lf 7674638256163890004000) (lf 190221820584010) (lf 190221820584010)) (lf 3506559)) (node (node (lf 11879456905) (lf 16644866102) (lf 11879456905) (lf 11879456905)) (node (lf 1581237) (lf 8781343810401557757964) (lf 1581237) (lf 1581237)) (node (lf 131407143526567) (lf 999890383721447462) (lf 131407143526567) (lf 131407143526567)) (lf 15301959734)) (node (node (lf 18143888236557) (lf 136354744336460) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 6272613642368306118676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712122552) (lf 891820484265033796) (lf 16712122552) (lf 16712122552)) (lf 15301689355)) (node (node (lf 15235113123) (lf 6051162634893771505672) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 855766398478565398) (lf 5436465223) (lf 5436465223)) (lf 3260721) (lf 1117019161894895644))) (node (node (node (lf 352267) (lf 1080983769416859738) (lf 352267) (lf 352267)) (node (lf 11216124835161333678096) (lf 101164197412872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701915) (lf 891800694129475616) (lf 69825498701915) (lf 69825498701915)) (lf 1144000076588236828)) (node (node (lf 7748434236364146507923) (lf 9371846811632964010042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144299262110) (lf 828753600296828940) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 199018785882154) (lf 8781541985277836836906) (lf 199018785882154) (lf 199018785882154)) (lf 900825487650652224)) (node (node (lf 720662262378037388) (lf 1144050659827368032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 891813891221798932) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203706269886) (lf 1071965570348154950) (lf 140203706269886) (lf 140203706269886)) (lf 139646433312779)) (node (node (lf 1368103) (lf 828743704423596040) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 6272613645666841002010) (lf 1712209) (lf 1712209)) (lf 3440961) (lf 1144008871808253996)))) (node (node (node (node (lf 1138821) (lf 15302295606) (lf 1138821) (lf 1138821)) (node (lf 101166882259080) (lf 693629115311538184) (lf 101166882259080) (lf 101166882259080)) (node (lf 8855446076609906966728) (lf 999900282681540634) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3277151)) (node (node (lf 1187979) (lf 139650057355370) (lf 1187979) (lf 1187979)) (node (lf 12416622741) (lf 999873890375893000) (lf 12416622741) (lf 12416622741)) (node (lf 53332690018337) (lf 1071957877390688292) (lf 53332690018337) (lf 53332690018337)) (lf 14228553739)) (node (node (lf 1543675913) (lf 8486511185782886891584) (lf 1543675913) (lf 1543675913)) (node (lf 869299194036617376) (lf 101164465848332) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144045712428351662) (lf 108863999901766) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 136353133191244)) (node (node (lf 14966841503) (lf 9395961868) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 738672809240461334) (lf 114912455598217) (lf 114912455598217)) (lf 3260687) (lf 900805692213346332))) (node (node (node (lf 2483134469) (lf 981890283963367488) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 738665111585325064) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295793812) (lf 738678306798600224) (lf 14295793812) (lf 14295793812)) (lf 3482023)) (node (node (lf 2214731789) (lf 136352864206902) (lf 2214731789) (lf 2214731789)) (node (lf 172627486793754) (lf 8781325796003048243212) (lf 172627486793754) (lf 172627486793754)) (node (lf 15504007331) (lf 7305766428382346068006) (lf 15504007331) (lf 15504007331)) (lf 16644472971)) (node (node (lf 120409073885339) (lf 136353670561864) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 6493929535256949604372) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023651) (lf 891817186803892286) (lf 2023651) (lf 2023651)) (lf 125359358738443)) (node (node (lf 1008911880453079184) (lf 1507416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 792716003695263766) (lf 981897982089117834) (lf 981897982089117834)) (lf 3227943) (lf 900805694495195164))) (node (node (node (lf 1122439) (lf 1080976072835465292) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 828759097586614280) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224209946) (lf 855785095008075808) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 774704907143184412)) (node (node (lf 14027202705) (lf 1144040757645852726) (lf 14027202705) (lf 14027202705)) (node (lf 1482909) (lf 828750301761896460) (lf 1482909) (lf 1482909)) (node (lf 1108016365720846534) (lf 7305703380186586021930) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 16644137014)) (node (node (lf 1279039888305635340) (lf 136354073313370) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6912811079) (lf 7231844334202947633172) (lf 6912811079) (lf 6912811079)) (node (lf 69826438225983) (lf 107759119564868) (lf 69826438225983) (lf 69826438225983)) (lf 16644866187)) (node (node (lf 1315075282931302404) (lf 828739306377019400) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989319) (lf 882787996242837526) (lf 6375989319) (lf 6375989319)) (lf 3424567) (lf 98967589666860))) (node (node (node (lf 1400971) (lf 1035951071677956192) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 855758701897170952) (lf 12953460909) (lf 12953460909)) (node (lf 105785658228184424664121374) (lf 936836690403262496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 837764098019508268)) (node (node (lf 117108525670533) (lf 9371954898024021098554) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287591070) (lf 828755799320117260) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826572574827) (lf 855780692129726512) (lf 69826572574827) (lf 69826572574827)) (lf 1008911876090232843)) (node (node (lf 6375612447) (lf 1144046262049292400) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 81370840498196) (lf 57730333745223) (lf 57730333745223)) (node (lf 3252619) (lf 999913472794493008) (lf 3252619) (lf 3252619)) (lf 1144046256076603504)) (node (node (lf 15503581351) (lf 5682272789415183171592) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192777) (lf 7231844337501482516506) (lf 62128917192777) (lf 62128917192777)) (lf 3547567) (lf 8265006130714777223212)))) (node (node (node (node (lf 1204359) (lf 16644472886) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 6493974564656153624584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906933904) (lf 855768598575562778) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3514795)) (node (node (lf 1695889) (lf 900822184887795766) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1071931485487693832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315872) (lf 7010528451209908797478) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 123157383012448)) (node (node (lf 5972877321) (lf 9371954901322555981888) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 855760901994168332) (lf 14161584323) (lf 14161584323)) (node (lf 62129856716849) (lf 111063023157322) (lf 62129856716849) (lf 62129856716849)) (lf 16644735115)) (node (node (lf 53330676293661) (lf 111060741341206) (lf 53330676293661) (lf 53330676293661)) (node (lf 114362699792520) (lf 8781397859094644441110) (lf 114362699792520) (lf 114362699792520)) (lf 3375389) (lf 7379535384781250838556))) (node (node (node (lf 13221568645) (lf 105565196730432) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 7010510420318724866056) (lf 11879686309) (lf 11879686309)) (node (lf 6375923735) (lf 6494019613846566944800) (lf 6375923735) (lf 6375923735)) (lf 3187075)) (node (node (lf 3288604689) (lf 16644735030) (lf 3288604689) (lf 3288604689)) (node (lf 12819325083) (lf 828747003226963980) (lf 12819325083) (lf 12819325083)) (node (lf 125909249589412) (lf 855775195645329446) (lf 125909249589412) (lf 125909249589412)) (lf 102258474139659)) (node (node (lf 120409073868947) (lf 1035937872572366920) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 8191029990041315360788) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859763) (lf 936853182003937342) (lf 1859763) (lf 1859763)) (lf 123152416636939)) (node (node (lf 11208532131) (lf 130854635290686) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 855785094336987158) (lf 114912724082885) (lf 114912724082885)) (lf 3195179) (lf 1117012564825030684))) (node (node (node (lf 1122313) (lf 15302557876) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 7674638242969750470664) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 855771896036704288) (lf 120410684874907) (lf 120410684874907)) (lf 981870486713761803)) (node (node (lf 10403094675) (lf 139654620758070) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 720652912099065868) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720617126) (lf 891813892698193962) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 864793392365174842)) (node (node (lf 10805813403) (lf 16644735082) (lf 10805813403) (lf 10805813403)) (node (lf 8486430125394151096454) (lf 6272631656766815633428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1720444884026638398) (lf 936857580050448454) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 126450951569419)) (node (node (lf 125905692565667) (lf 630578720528236552) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 8781541974282720559126) (lf 14966989007) (lf 14966989007)) (lf 3391803) (lf 1008905284121002028))) (node (node (node (lf 42334217805837) (lf 1144037462735044704) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 882780299661443080) (lf 16174817457) (lf 16174817457)) (node (lf 140202833862863) (lf 1071944679627227168) (lf 140202833862863) (lf 140202833862863)) (lf 1008900880973791243)) (node (node (lf 954848892909928580) (lf 9371981919621785370682) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 765688908372852748) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291503) (lf 891809490222497840) (lf 69826438291503) (lf 69826438291503)) (lf 105562445267008)) (node (node (lf 4228112407) (lf 1144050660230021222) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 693636812966674454) (lf 57729796874309) (lf 57729796874309)) (node (lf 3547567) (lf 1071978764487606360) (lf 3547567) (lf 3547567)) (lf 8264916049926136627228)) (node (node (lf 11208532105) (lf 6272568599774962565128) (lf 11208532105) (lf 11208532105)) (node (lf 123709085573321) (lf 6494001596149522546714) (lf 123709085573321) (lf 123709085573321)) (lf 3342667) (lf 136353670332460)))) (node (node (node (node (lf 1335435) (lf 981886985428484154) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 7305631303900850290696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 84669375381530) (lf 14295916691) (lf 14295916691)) (lf 3391851)) (node (node (lf 1302663) (lf 1035930175722176566) (lf 1302663) (lf 1302663)) (node (lf 170427993604118) (lf 666609716570521612) (lf 170427993604118) (lf 170427993604118)) (node (lf 15101313232) (lf 8781415882289246978086) (lf 15101313232) (lf 15101313232)) (lf 126455917895782)) (node (node (lf 5972959241) (lf 1117019164310814784) (lf 5972959241) (lf 5972959241)) (node (lf 15235342531) (lf 891789699013197836) (lf 15235342531) (lf 15235342531)) (node (lf 1657386792661942320) (lf 122058139484248) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 125358956437594)) (node (node (lf 123708011454623) (lf 10738139168) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 7305676347593705472022) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3211553) (lf 8486367050803601473564))) (node (node (node (lf 11074183301) (lf 918844287226576968) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 747672311913824264) (lf 1433647) (lf 1433647)) (node (lf 729161) (lf 765699904562872352) (lf 729161) (lf 729161)) (lf 3383707)) (node (node (lf 10805715085) (lf 1144037459110920246) (lf 10805715085) (lf 10805715085)) (node (lf 1581243) (lf 7453178237092054122508) (lf 1581243) (lf 1581243)) (node (lf 61029942616135) (lf 8191246172719034187814) (lf 61029942616135) (lf 61029942616135)) (lf 109960223064118)) (node (node (lf 8043618171440365453450) (lf 1117024662405906504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182341) (lf 7305604288900155785236) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712130791) (lf 999903577860980798) (lf 16712130791) (lf 16712130791)) (lf 136354475368544)) (node (node (lf 11476983971) (lf 5460866824533992112136) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260804) (lf 999900282413105174) (lf 114362968260804) (lf 114362968260804)) (lf 3457325) (lf 8855446047466539712540))) (node (node (node (lf 900799099506311300) (lf 139652205281406) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 891813890416492552) (lf 1450033) (lf 1450033)) (node (lf 120410617757850) (lf 882793494874718240) (lf 120410617757850) (lf 120410617757850)) (lf 85769020735499)) (node (node (lf 12013723795) (lf 1026926280639512634) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 7305649320498383061004) (lf 140200686117051) (lf 140200686117051)) (node (lf 61030076604459) (lf 7453340383171314171946) (lf 61030076604459) (lf 61030076604459)) (lf 102261695397899)) (node (node (lf 88521223348365) (lf 1117024663613866074) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 765693306419363860) (lf 1646665) (lf 1646665)) (node (lf 140203773386943) (lf 108858631192646) (lf 140203773386943) (lf 140203773386943)) (lf 136354878021734)) (node (node (lf 12148056197) (lf 6051198663690790535176) (lf 12148056197) (lf 12148056197)) (node (lf 16040714443) (lf 82470352125974) (lf 16040714443) (lf 16040714443)) (lf 3522875) (lf 1144013272942362668))) (node (node (node (lf 112711552835717) (lf 16644866228) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 891787498916200456) (lf 12148170915) (lf 12148170915)) (node (lf 1144037465621479630) (lf 7305676355290286866468) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 1144008871808172043)) (node (node (lf 954862087519248516) (lf 1144050657277231162) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575601) (lf 7010555458514021908492) (lf 12953575601) (lf 12953575601)) (node (lf 140203907735759) (lf 1071953475720118320) (lf 140203907735759) (lf 140203907735759)) (lf 116561655423048)) (node (node (lf 10805829783) (lf 91268592222216) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 7305631311597431685142) (lf 57729259970569) (lf 57729259970569)) (lf 3227913) (lf 981883685282988060)) (node (node (lf 12416589989) (lf 7305586267904576503816) (lf 12416589989) (lf 12416589989)) (node (lf 132505178579145) (lf 8191102050933888303130) (lf 132505178579145) (lf 132505178579145)) (lf 3424599) (lf 1117019162968637484))))) (node (node (node (node (node (lf 548899) (lf 14228553782) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 5903651732698609958920) (lf 96768164659336) (lf 96768164659336)) (node (lf 123709085524113) (lf 8191120065332397817882) (lf 123709085524113) (lf 123709085524113)) (lf 3473755)) (node (node (lf 7527046286980775231620) (lf 1144040761269928038) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170901) (lf 909801898499457032) (lf 12148170901) (lf 12148170901)) (node (lf 1144036915530023070) (lf 792723700276658212) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 109963243479112)) (node (node (lf 10134634630) (lf 1144030866470584384) (lf 10134634630) (lf 10134634630)) (node (lf 12953526433) (lf 891813890684928012) (lf 12953526433) (lf 12953526433)) (node (lf 1080995317645164718) (lf 104465953521726) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1144024265575612488)) (node (node (lf 14966579355) (lf 12349177868) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614661) (lf 6272631657866327261206) (lf 114912455614661) (lf 114912455614661)) (lf 3162383) (lf 136351522717724))) (node (node (node (lf 7158066364012550996100) (lf 1144016572014116922) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 6272631650169745866760) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295908500) (lf 7010501426313609642016) (lf 14295908500) (lf 14295908500)) (lf 3375473)) (node (node (lf 1695919) (lf 125357210992694) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 6493929530858903093260) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 999900283486847014) (lf 15369789635) (lf 15369789635)) (lf 131953475846155)) (node (node (lf 85232590957989897410068490) (lf 1144050657679884352) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 8781650055176219508748) (lf 117111478853827) (lf 117111478853827)) (node (lf 132507124760752) (lf 7674737351848366751806) (lf 132507124760752) (lf 132507124760752)) (lf 136354072715354)) (node (node (lf 1008894837821505680) (lf 104465416306736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 828759098526138390) (lf 927853687049044106) (lf 927853687049044106)) (lf 3227941) (lf 7527172387765978988572))) (node (node (node (lf 188423) (lf 1080973873812209736) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 7305676339897124077576) (lf 7449468967) (lf 7449468967)) (node (lf 190221820583962) (lf 792721501253402656) (lf 190221820583962) (lf 190221820583962)) (lf 3539327)) (node (node (lf 14026940553) (lf 139653278580790) (lf 14026940553) (lf 14026940553)) (node (lf 1581229) (lf 6051252709085342334988) (lf 1581229) (lf 1581229)) (node (lf 135805726941383) (lf 8781650069469870669862) (lf 135805726941383) (lf 135805726941383)) (lf 126453166161974)) (node (node (lf 15944730714125) (lf 136353132920908) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 6493974571253223391252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712122552) (lf 891820485338775620) (lf 16712122552) (lf 16712122552)) (lf 15301959786)) (node (node (lf 8338730055520019054755) (lf 6124949611188743929864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 8191210135125922136086) (lf 6376005711) (lf 6376005711)) (lf 3309873) (lf 136349911695388))) (node (node (node (lf 614411) (lf 136354073051226) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 7305766411889671651336) (lf 12953460911) (lf 12953460911)) (node (lf 8523620447) (lf 8781541979780278698016) (lf 8523620447) (lf 8523620447)) (lf 98967589584907)) (node (node (lf 1220629) (lf 1117004870256787514) (lf 1220629) (lf 1220629)) (node (lf 1144019871287689390) (lf 7010510422517748121612) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1630363545428901930) (lf 855785096081817648) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116561118552128)) (node (node (lf 2214846491) (lf 136354878750822) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 101165002588180) (lf 48933703852103) (lf 48933703852103)) (node (lf 1148553160883421374) (lf 111057654448202) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 139647305891946)) (node (node (lf 10847144907794593103878) (lf 7305577260705321746440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395977) (lf 6493974574551758274586) (lf 53331750395977) (lf 53331750395977)) (lf 3473729) (lf 7084387488397454164012)))) (node (node (node (node (lf 1204357) (lf 126455917625398) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 693629116385280008) (lf 58827831877675) (lf 58827831877675)) (node (lf 8265082710607389065360) (lf 7305766421785276301338) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3375457)) (node (node (lf 1187975) (lf 136355549446256) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 74773770731528) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 855774095059959844) (lf 53332689952801) (lf 53332689952801)) (lf 14228553867)) (node (node (lf 5972877333) (lf 1008911876761583680) (lf 5972877333) (lf 5972877333)) (node (lf 5033746499) (lf 1071957875780075532) (lf 5033746499) (lf 5033746499)) (node (lf 1974385) (lf 108864000032838) (lf 1974385) (lf 1974385)) (lf 14228217962)) (node (node (lf 1318945) (lf 122055186694156) (lf 1318945) (lf 1318945)) (node (lf 114362699792580) (lf 7010510428015306260502) (lf 114362699792580) (lf 114362699792580)) (lf 3326223) (lf 136349911269404))) (node (node (node (lf 9463472261) (lf 1008911881727639616) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 738665112659066888) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376071239) (lf 7305658338692754096160) (lf 6376071239) (lf 6376071239)) (lf 3539313)) (node (node (lf 3288473613) (lf 1144024264971190326) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814563866) (lf 6125012663782550487052) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 7453340380972290916390) (lf 125909316706469) (lf 125909316706469)) (lf 139650057429118)) (node (node (lf 102815008776339) (lf 1117012567777820744) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111747322053) (lf 828744804740546580) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023635) (lf 8781541996272953114686) (lf 2023635) (lf 2023635)) (lf 125359359090784)) (node (node (lf 1008911880453062800) (lf 15973417070) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1679437) (lf 8191147084731138834454) (lf 1679437) (lf 1679437)) (lf 3309863) (lf 1117002669220233244))) (node (node (node (lf 1237127) (lf 136353133527116) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 7010555456314998652936) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 101165807894560) (lf 122610245066955) (lf 122610245066955)) (lf 98966515712011)) (node (node (lf 1204243) (lf 16643866678) (lf 1204243) (lf 1204243)) (node (lf 1417373) (lf 7231844329804901122060) (lf 1417373) (lf 1417373)) (node (lf 1108016365720846502) (lf 792726998811541546) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 139646432886795)) (node (node (lf 1279038238836817932) (lf 136354475966560) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 7305631310497920057364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 210015244632158) (lf 909835982286176326) (lf 210015244632158) (lf 210015244632158)) (lf 139653278654590)) (node (node (lf 11611185315) (lf 7010393326728413020168) (lf 11611185315) (lf 11611185315)) (node (lf 7449731143) (lf 882787997316579350) (lf 7449731143) (lf 7449731143)) (lf 3506487) (lf 900818893063913516))) (node (node (node (lf 1663115) (lf 123157382774880) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 8781505937789120135176) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195727) (lf 8781587015776552484896) (lf 123710025195727) (lf 123710025195727)) (lf 864785695783780396)) (node (node (lf 117110136348821) (lf 136354744188986) (lf 117110136348821) (lf 117110136348821)) (node (lf 1144019321196232862) (lf 7010528436916257636364) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69826572574823) (lf 7453376415266868084784) (lf 69826572574823) (lf 69826572574823)) (lf 125357211574336)) (node (node (lf 2080595991) (lf 139654621593726) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 7010456384819777716246) (lf 48933166964745) (lf 48933166964745)) (node (lf 3318163) (lf 114356189331536) (lf 3318163) (lf 3318163)) (lf 139654620864638)) (node (node (lf 1035923583015338118) (lf 5903633718300100444168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298454544) (lf 7305631313796454940698) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3162439) (lf 1116998272247398444)))) (node (node (node (node (lf 1335431) (lf 139650057355318) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 828750301493461000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8855446076609772716176) (lf 891797394520850458) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3539297)) (node (node (lf 1302667) (lf 116560715268150) (lf 1302667) (lf 1302667)) (node (lf 1396149973036613654) (lf 5534689831825006821388) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 12986944728738332016672) (lf 7305676356389798494246) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 123157382692875)) (node (node (lf 2214764553) (lf 1080989267780304960) (lf 2214764553) (lf 2214764553)) (node (lf 15235326147) (lf 7453376395475658784780) (lf 15235326147) (lf 15235326147)) (node (lf 62129454063665) (lf 111063023288394) (lf 62129454063665) (lf 62129454063665)) (lf 139652204912766)) (node (node (lf 6510092321) (lf 93468823470106) (lf 6510092321) (lf 6510092321)) (node (lf 114362699776136) (lf 6494019608349008805910) (lf 114362699776136) (lf 114362699776136)) (lf 3391773) (lf 1116994972638724124))) (node (node (node (lf 10000375941) (lf 1080969475765698624) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 7305658325498614562824) (lf 97318390243469) (lf 97318390243469)) (node (lf 188022797303830) (lf 7010528447911373914144) (lf 188022797303830) (lf 188022797303830)) (lf 3219847)) (node (node (lf 5436088337) (lf 139652204838966) (lf 5436088337) (lf 5436088337)) (node (lf 12550824091) (lf 7010456379322219577356) (lf 12550824091) (lf 12550824091)) (node (lf 125909249589412) (lf 8781505954281794551846) (lf 125909249589412) (lf 125909249589412)) (lf 102263909990454)) (node (node (lf 6862900449933387776138) (lf 9371981927318366765128) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377247941) (lf 675621314945531924) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728691) (lf 8191291221909447508030) (lf 1728691) (lf 1728691)) (lf 1080987065200279648)) (node (node (lf 11476967587) (lf 122059347443786) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 891813891356016662) (lf 114912724082829) (lf 114912724082829)) (lf 3244331) (lf 1026943870812553244))) (node (node (node (lf 9740205138888510980100) (lf 126458065748070) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 792708307113869320) (lf 12819226791) (lf 12819226791)) (node (lf 122060489244874) (lf 8191210140623480274976) (lf 122060489244874) (lf 122060489244874)) (lf 1008892084880637963)) (node (node (lf 12013707411) (lf 7379562422871689527354) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 8191075021639542636556) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454243913) (lf 101166478983210) (lf 62129454243913) (lf 62129454243913)) (lf 981886982677020730)) (node (node (lf 86322065875085) (lf 136355549708400) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035937878814244998) (lf 6493992585651732906004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140204310388959) (lf 936857581124190278) (lf 140204310388959) (lf 140204310388959)) (lf 126453166194790)) (node (node (lf 12148121765) (lf 5534689829625983565832) (lf 12148121765) (lf 12148121765)) (node (lf 16040730831) (lf 936831191771381782) (lf 16040730831) (lf 16040730831)) (lf 3440955) (lf 125356406571052))) (node (node (node (lf 80999653353768227677749252) (lf 126459139489894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 882780300735184904) (lf 16174686353) (lf 16174686353)) (node (lf 140202833862815) (lf 7010510435711887654948) (lf 140202833862815) (lf 140202833862815)) (lf 1035922481624170540)) (node (node (lf 954862087519248530) (lf 136351924961338) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 175926223028256) (lf 8191120057635816423436) (lf 175926223028256) (lf 175926223028256)) (node (lf 140203907735783) (lf 8781541988576371720240) (lf 140203907735783) (lf 140203907735783)) (lf 136352327884864)) (node (node (lf 6375596055) (lf 136355548889194) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 6493974572352735019030) (lf 44535120437257) (lf 44535120437257)) (node (lf 3383707) (lf 130849266532440) (lf 3383707) (lf 3383707)) (lf 1116987276057215004)) (node (node (lf 12416589991) (lf 6493929528659879837704) (lf 12416589991) (lf 12416589991)) (node (lf 132505178595529) (lf 7010510430214329516058) (lf 132505178595529) (lf 132505178595529)) (lf 3457357) (lf 1117012565898772524)))) (node (node (node (node (lf 1597579) (lf 1008908583192756282) (lf 1597579) (lf 1597579)) (node (lf 837765199746654346) (lf 7674566185375712411656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698569923) (lf 8781650062872800903194) (lf 14698569923) (lf 14698569923)) (lf 3457387)) (node (node (lf 1433735) (lf 136351924568118) (lf 1433735) (lf 1433735)) (node (lf 12953526453) (lf 5682272791614206427148) (lf 12953526453) (lf 12953526453)) (node (lf 15101313184) (lf 7453277330577507614758) (lf 15101313184) (lf 15101313184)) (lf 126455917625355)) (node (node (lf 1269787) (lf 9371981922920320254016) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8781541968785162420236) (lf 14161633475) (lf 14161633475)) (node (lf 1657386792259289136) (lf 12348883032) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1035947770391609434)) (node (node (lf 123705863938193) (lf 122056528871456) (lf 123705863938193) (lf 123705863938193)) (node (lf 113813212455107) (lf 7453250300183650320406) (lf 113813212455107) (lf 113813212455107)) (lf 3244321) (lf 864776897476165660))) (node (node (node (lf 13221666949) (lf 1008916279774150728) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 8781397851398063046664) (lf 3288719403) (lf 3288719403)) (node (lf 6510288969) (lf 828759099197227040) (lf 6510288969) (lf 6510288969)) (lf 3408255)) (node (node (lf 11879456909) (lf 126459138850870) (lf 11879456909) (lf 11879456909)) (node (lf 1532085) (lf 693631314334793740) (lf 1532085) (lf 1532085)) (node (lf 61029942616103) (lf 8781541983078813581350) (lf 61029942616103) (lf 61029942616103)) (lf 119856096297014)) (node (node (lf 8043618172539877081226) (lf 136353670594636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172896167502018) (lf 693635712381304852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114783975) (lf 8781650082664010203198) (lf 17114783975) (lf 17114783975)) (lf 1144037459110920203)) (node (node (lf 12013854883) (lf 5534653800828964536328) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260748) (lf 101165136936982) (lf 114362968260748) (lf 114362968260748)) (lf 3178801) (lf 1117015863359963164))) (node (node (node (lf 1138699) (lf 1008926175378800730) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 936849886690279432) (lf 62126769446957) (lf 62126769446957)) (node (lf 999919527894007962) (lf 7453376406470775062560) (lf 999919527894007962) (lf 999919527894007962)) (lf 85771235967004)) (node (node (lf 14161207443) (lf 8486367067296275890234) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117039) (lf 738667310608580620) (lf 140200686117039) (lf 140200686117039)) (node (lf 199018987479114) (lf 855777394668585002) (lf 199018987479114) (lf 199018987479114)) (lf 136351925231674)) (node (node (lf 10805813397) (lf 1144050659424714842) (lf 10805813397) (lf 10805813397)) (node (lf 44535120453701) (lf 765693307493105684) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204243271902) (lf 1071965570348023878) (lf 140204243271902) (lf 140204243271902)) (lf 1144040758518464614)) (node (node (lf 15369412773) (lf 6124985639985762959368) (lf 15369412773) (lf 15369412773)) (node (lf 14966972615) (lf 1071939182068957206) (lf 14966972615) (lf 14966972615)) (lf 3350935) (lf 837764092583657516))) (node (node (node (lf 6346382602072256233604) (lf 139653279023230) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 8191246156226359771144) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708908190) (lf 765702102512386084) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1144008872681259052)) (node (node (lf 1237015) (lf 954873085050814528) (lf 1237015) (lf 1237015)) (node (lf 12953575585) (lf 7305703363693911605260) (lf 12953575585) (lf 12953575585)) (node (lf 140203907735727) (lf 891817192172601406) (lf 140203907735727) (lf 140203907735727)) (lf 1008916276754251848)) (node (node (lf 12819112095) (lf 108860778528776) (lf 12819112095) (lf 12819112095)) (node (lf 57730333810761) (lf 720658409657204758) (lf 57730333810761) (lf 57730333810761)) (lf 3260681) (lf 1008905283047260188)) (node (node (lf 11879620745) (lf 7453160220494521352200) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353741) (lf 828755800259641370) (lf 132506252353741) (lf 132506252353741)) (lf 3490135) (lf 1117024660526858284))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 119858847760438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 7010456377123196321800) (lf 101166211170440) (lf 101166211170440)) (node (lf 132505178546321) (lf 8781415875692177211418) (lf 132505178546321) (lf 132505178546321)) (lf 3490139)) (node (node (lf 385055) (lf 131953475846250) (lf 385055) (lf 385055)) (node (lf 99517816152213) (lf 936823495189987336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 792723701350400036) (lf 1843297) (lf 1843297)) (lf 109963242962955)) (node (node (lf 10604437638) (lf 1117012567240949824) (lf 10604437638) (lf 10604437638)) (node (lf 12953460897) (lf 936849886958714892) (lf 12953460897) (lf 12953460897)) (node (lf 1144046262788145326) (lf 1071961177267748926) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 125358016913484)) (node (node (lf 12819095703) (lf 108861046964236) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 6493992586751244533782) (lf 110514274869385) (lf 110514274869385)) (lf 3211535) (lf 837755296490635292))) (node (node (node (lf 872488965) (lf 900825490670551104) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 6493992579054663139336) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112082825364) (lf 7305649331493499338784) (lf 117112082825364) (lf 117112082825364)) (lf 3408241)) (node (node (lf 7600842271574581133446) (lf 1035933474257109046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 828744804203675660) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 101166210678822) (lf 15369789603) (lf 15369789603)) (lf 16644472967)) (node (node (lf 120407194837147) (lf 1117004871196311624) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 5682272796012252938260) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507124760752) (lf 891817185730150462) (lf 132507124760752) (lf 132507124760752)) (lf 1144034160575987723)) (node (node (lf 1008911880453079196) (lf 114361021104176) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 981897982156300426) (lf 7305703369191469744150) (lf 981897982156300426) (lf 981897982156300426)) (lf 3162407) (lf 954873082634895388))) (node (node (node (lf 319495) (lf 136352865091656) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 765686709349597192) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224209946) (lf 792721502327144480) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 94567060045835)) (node (node (lf 11879587985) (lf 1080990361923141686) (lf 11879587985) (lf 11879587985)) (node (lf 1581213) (lf 6272613637970259607564) (lf 1581213) (lf 1581213)) (node (lf 135805726941351) (lf 828759099868315690) (lf 135805726941351) (lf 135805726941351)) (lf 9329000502)) (node (node (lf 18143888187405) (lf 1117024662674341964) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 828750302298767380) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2039992) (lf 936856480538820676) (lf 2039992) (lf 2039992)) (lf 131956697260144)) (node (node (lf 1351717) (lf 6272523563778688778248) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 855766399552307222) (lf 5302214727) (lf 5302214727)) (lf 3359031) (lf 1117024659453116444))) (node (node (node (lf 1155211) (lf 1144034164200161370) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 7453340364479616499720) (lf 16174686383) (lf 16174686383)) (node (lf 6376087631) (lf 909815091565248544) (lf 6376087631) (lf 6376087631)) (lf 98967590363180)) (node (node (lf 117108525670547) (lf 136353670447162) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287689374) (lf 7453232280287582666764) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1957999) (lf 936849889374634032) (lf 1957999) (lf 1957999)) (lf 981890277923356683)) (node (node (lf 2214846487) (lf 16644866154) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 891794095985967124) (lf 57729796874311) (lf 57729796874311)) (node (lf 3187075) (lf 8781650089261079969866) (lf 3187075) (lf 3187075)) (lf 136355549110384)) (node (node (lf 11745419427) (lf 666607517547266056) (lf 11745419427) (lf 11745419427)) (node (lf 62127843418185) (lf 828750302701420570) (lf 62127843418185) (lf 62127843418185)) (lf 3506497) (lf 1116994973712465964)))) (node (node (node (node (lf 1335429) (lf 12080463926) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 6051252706886319079432) (lf 58827831894059) (lf 58827831894059)) (node (lf 8855378520966094717072) (lf 7453340374375221149722) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3408225)) (node (node (lf 1302673) (lf 1144046258828066928) (lf 1302673) (lf 1302673)) (node (lf 12148056213) (lf 1071931485487562760) (lf 12148056213) (lf 12148056213)) (node (lf 53332287299617) (lf 855774096133701668) (lf 53332287299617) (lf 53332287299617)) (lf 119858847760395)) (node (node (lf 2214780937) (lf 8855446067257749012544) (lf 2214780937) (lf 2214780937)) (node (lf 13356277955) (lf 7305766414088694906892) (lf 13356277955) (lf 13356277955)) (node (lf 62129856913489) (lf 1071965575314260038) (lf 62129856913489) (lf 62129856913489)) (lf 131955623518320)) (node (node (lf 4362346525) (lf 87970996813846) (lf 4362346525) (lf 4362346525)) (node (lf 936859236700815496) (lf 7305658333195195957270) (lf 936859236700815496) (lf 936859236700815496)) (lf 3195163) (lf 1144000075715231772))) (node (node (node (lf 10000343173) (lf 125357211942976) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 6272640657369000624136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376071191) (lf 7674593220167616217120) (lf 6376071191) (lf 6376071191)) (lf 3252619)) (node (node (lf 5435957261) (lf 136353132675126) (lf 5435957261) (lf 5435957261)) (node (lf 172627285327898) (lf 6272586616372495335436) (lf 172627285327898) (lf 172627285327898)) (node (lf 15369781444) (lf 855775194571587622) (lf 15369781444) (lf 15369781444)) (lf 139650057355275)) (node (node (lf 120407194820755) (lf 1117015866312753224) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840344261) (lf 7010438369321756573716) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023603) (lf 909831584239665214) (lf 2023603) (lf 2023603)) (lf 1035951068658057312)) (node (node (lf 2617548835) (lf 111063425695806) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 792716004769005590) (lf 44535388921869) (lf 44535388921869)) (lf 3326247) (lf 1117004868243521564))) (node (node (node (lf 1368199) (lf 119860995981402) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 7305703361494888349704) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 999900283084193824) (lf 122610245066907) (lf 122610245066907)) (lf 85771235541020)) (node (node (lf 1812127763) (lf 136355548889142) (lf 1812127763) (lf 1812127763)) (node (lf 864793395117523100) (lf 7305631306099873546252) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1071983720075411622) (lf 792726999885283370) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 139647305891894)) (node (node (lf 88521223397525) (lf 16644866260) (lf 88521223397525) (lf 88521223397525)) (node (lf 127007083520195) (lf 720657310145576980) (lf 127007083520195) (lf 127007083520195)) (node (lf 210015244632126) (lf 909835983359918150) (lf 210015244632126) (lf 210015244632126)) (lf 139653278580747)) (node (node (lf 12148056227) (lf 7305541231908302716936) (lf 12148056227) (lf 12148056227)) (node (lf 14027448523) (lf 891795195497594902) (lf 14027448523) (lf 14027448523)) (lf 3522871) (lf 116560313548844))) (node (node (node (lf 1155085) (lf 1080987067951743072) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 7305793433487435923464) (lf 16174686381) (lf 16174686381)) (node (lf 140202833862875) (lf 999887084515426336) (lf 140202833862875) (lf 140202833862875)) (lf 116559776374828)) (node (node (lf 117110136283269) (lf 1144039662160953402) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 7305676342096147333132) (lf 1581121) (lf 1581121)) (node (lf 69826438324327) (lf 891809489148756016) (lf 69826438324327) (lf 69826438324327)) (lf 1035933476740448320)) (node (node (lf 4228112411) (lf 136354877751398) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 693636811892932630) (lf 57729259986953) (lf 57729259986953)) (node (lf 3449251) (lf 1071971067906162768) (lf 3449251) (lf 3449251)) (lf 7084324429206577840156)) (node (node (lf 11879637157) (lf 6051207670890045292552) (lf 11879637157) (lf 11879637157)) (node (lf 123709085573325) (lf 720660608680460314) (lf 123709085573325) (lf 123709085573325)) (lf 3227975) (lf 9371810775139363586092)))) (node (node (node (node (lf 1597575) (lf 864793395116638266) (lf 1597575) (lf 1597575)) (node (lf 102816082649251) (lf 7010483398720960593928) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 8191246166121964421146) (lf 14698586323) (lf 14698586323)) (lf 3228009)) (node (node (lf 1433739) (lf 1008908577555300406) (lf 1433739) (lf 1433739)) (node (lf 170428463505446) (lf 828743704692031500) (lf 170428463505446) (lf 170428463505446)) (node (lf 1585320401054597152) (lf 7453250308979743342630) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 123157383045216)) (node (node (lf 5972959253) (lf 136354744238144) (lf 5972959253) (lf 5972959253)) (node (lf 13624729795) (lf 891789697939456012) (lf 13624729795) (lf 13624729795)) (node (lf 1657386792662138960) (lf 114361558040656) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 139652204945534)) (node (node (lf 87046201075363972919820304) (lf 104464342564896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 828755799991205910) (lf 1663051) (lf 1663051)) (lf 3490077) (lf 9371783744745506291740))) (node (node (node (lf 11074117765) (lf 136352328220736) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 7453232278088559411208) (lf 11611185293) (lf 11611185293)) (node (lf 6510288969) (lf 7305676353091263610912) (lf 6510288969) (lf 6510288969)) (lf 3416479)) (node (node (lf 5436219409) (lf 125358956036150) (lf 5436219409) (lf 5436219409)) (node (lf 12550758555) (lf 7231817308207136849932) (lf 12550758555) (lf 12550758555)) (node (lf 15369535652) (lf 7453376409769309945894) (lf 15369535652) (lf 15369535652)) (lf 105557411676171)) (node (node (lf 8043492070650799079562) (lf 136352864485448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289221) (lf 8781325800401094754324) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255098540210) (lf 999903577189843006) (lf 135255098540210) (lf 135255098540210)) (lf 136354475016199)) (node (node (lf 12013838499) (lf 13959364688) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 936849887629803542) (lf 112713566560397) (lf 112713566560397)) (lf 3391789) (lf 8486511165991677591580))) (node (node (node (lf 13490004101) (lf 131955623886960) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 792708308187611144) (lf 16040452263) (lf 16040452263)) (node (lf 122060489244826) (lf 855771897110446112) (lf 122060489244826) (lf 122060489244826)) (lf 125354794778635)) (node (node (lf 14161191059) (lf 954868686601584698) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 720652913172807692) (lf 69823350956087) (lf 69823350956087)) (node (lf 1621357445551800392) (lf 101166479114282) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 1035930175722176523)) (node (node (lf 10537361557) (lf 1117015867520712794) (lf 10537361557) (lf 10537361557)) (node (lf 1035941177416278150) (lf 738671709728833556) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140204310388927) (lf 8781587036667273412678) (lf 140204310388927) (lf 140204310388927)) (lf 1080990363735162982)) (node (node (lf 11611185285) (lf 5682263782215928414216) (lf 11611185285) (lf 11611185285)) (node (lf 13893198023) (lf 936831192845123606) (lf 13893198023) (lf 13893198023)) (lf 3473723) (lf 98967590092844))) (node (node (node (lf 81000834017446539126980612) (lf 15302295658) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 7453376393276635529224) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202699612367) (lf 828755800930730020) (lf 140202699612367) (lf 140202699612367)) (lf 94567328989228)) (node (node (lf 954862087049461892) (lf 1117024661466382394) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926222913568) (lf 765688909446594572) (lf 175926222913568) (lf 175926222913568)) (node (lf 132507192058063) (lf 936845485422542896) (lf 132507192058063) (lf 132507192058063)) (lf 1144019866924613643)) (node (node (lf 6375858207) (lf 139654620758122) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 828750302432985110) (lf 57730333745221) (lf 57730333745221)) (node (lf 3178761) (lf 1071978764487688286) (lf 3178761) (lf 3178761)) (lf 900818891990171676)) (node (node (lf 11879637129) (lf 828744803935240200) (lf 11879637129) (lf 11879637129)) (node (lf 132506252353743) (lf 7305658335394219212826) (lf 132506252353743) (lf 132506252353743)) (lf 3244369) (lf 1117015864433705004)))) (node (node (node (node (lf 1335443) (lf 125356809289786) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 720650713075810312) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569875) (lf 6272631663363885400096) (lf 14698569875) (lf 14698569875)) (lf 3506539)) (node (node (lf 1695879) (lf 900825483422728246) (lf 1695879) (lf 1695879)) (node (lf 16711622837) (lf 5903633720499123699724) (lf 16711622837) (lf 16711622837)) (node (lf 123709957996704) (lf 855785095410728998) (lf 123709957996704) (lf 123709957996704)) (lf 126455917928550)) (node (node (lf 50031738724379) (lf 136352327614528) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 8191264172823892541452) (lf 15235375299) (lf 15235375299)) (node (lf 132507191877809) (lf 1071978769453793374) (lf 132507191877809) (lf 132507191877809)) (lf 119853881704459)) (node (node (lf 123708011454621) (lf 10738270240) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410416455883) (lf 765694405930991638) (lf 120410416455883) (lf 120410416455883)) (lf 3277089) (lf 8855301932278463594524))) (node (node (node (lf 13221798021) (lf 125357748813896) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 6494019600652427411464) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 7010555469509138186272) (lf 1794139) (lf 1794139)) (lf 3441023)) (node (node (lf 14026940557) (lf 15301689398) (lf 14026940557) (lf 14026940557)) (node (lf 1532077) (lf 8191048000041778364428) (lf 1532077) (lf 1532077)) (node (lf 57731273252903) (lf 909818391173873702) (lf 57731273252903) (lf 57731273252903)) (lf 123154362794038)) (node (node (lf 1286173) (lf 1117012568046256204) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 8191048004439824875540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139654621749478) (lf 1071961172301643838) (lf 139654621749478) (lf 139654621749478)) (lf 1144037459983581280)) (node (node (lf 15235080355) (lf 5682227753418909384712) (lf 15235080355) (lf 15235080355)) (node (lf 112713499443340) (lf 1071957876451164182) (lf 112713499443340) (lf 112713499443340)) (lf 3211569) (lf 9371954881531346681884))) (node (node (node (lf 106507) (lf 125358956773466) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 101164197281800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 7674737335355692335136) (lf 1826911) (lf 1826911)) (lf 1080949679992307723)) (node (node (lf 12013756563) (lf 1116998273186922554) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117023) (lf 738667311682322444) (lf 140200686117023) (lf 140200686117023)) (node (lf 199018987479082) (lf 8781505956480817807402) (lf 199018987479082) (lf 199018987479082)) (lf 1144016568389681163)) (node (node (lf 10805813389) (lf 136354744500320) (lf 10805813389) (lf 10805813389)) (node (lf 48933166964805) (lf 792714905257377812) (lf 48933166964805) (lf 48933166964805)) (node (lf 140204243271870) (lf 999907975907491910) (lf 140204243271870) (lf 140204243271870)) (lf 131950724382826)) (node (node (lf 15369281669) (lf 6272559592575707807752) (lf 15369281669) (lf 15369281669)) (node (lf 16040714439) (lf 1071939182069088278) (lf 16040714439) (lf 16040714439)) (lf 3375425) (lf 864785690750533676))) (node (node (node (lf 7526974222789667537028) (lf 126455917658214) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 891787499989942280) (lf 12550824099) (lf 12550824099)) (node (lf 1144037465621479582) (lf 765702103586127908) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 12080037899)) (node (node (lf 450583) (lf 9371846814931498893376) (lf 450583) (lf 450583)) (node (lf 106115691389105) (lf 792710506137124876) (lf 106115691389105) (lf 106115691389105)) (node (lf 140203773452495) (lf 936853188446388286) (lf 140203773452495) (lf 140203773452495)) (lf 1035937874518523976)) (node (node (lf 14966595743) (lf 81373255860236) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852041) (lf 8191075027137100775446) (lf 48933703852041) (lf 48933703852041)) (lf 3326217) (lf 125356406439964)) (node (node (lf 12416491657) (lf 675614716802023432) (lf 12416491657) (lf 12416491657)) (node (lf 123709085556881) (lf 7010528444612839030810) (lf 123709085556881) (lf 123709085556881)) (lf 3359067) (lf 1144050656337707052))))))
set_option maxRecDepth 524288 in
private def p20960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3936126851f07aa14126c1c44f1b05392e04980910a0d06de29b81b7004a12940f04e4981a605e40a781349c8f04d409c80e108a93916052840e9c8705f40d54e4187a6120a71fc24b04f10c6e18d83190a6d38f61e883529c770b041714e3989f6157271bc52b0a8538d60be82e29c6712640d54e318142068a717c0a5081938b624c81a89c5705f40d14e298496062c3f74d9f8316367a713c1e5000a0d32712c3dd06b1367e12c8d9e9c470f741ab4e2187ba0d4270fc3d11c352c5658a84bf164138761e883509c370c3c1a84e1980460d026d9c23f097a14446d981e49c2f0bb415d82ea9b5b36b41714e15861e0d62709c1b703c115ee2bd80549be30f7c18783529b5b09642ae463787a20d6231ac4030a5118ce1fd8528846f00dc05d82370c63057c03e462f817e0ee4040421580c608940d882148c5717a417a4315862a0c4c29b46238c22124230bc0ad005608ac30b461d8192103230cc0d11b49085611e82148c2f017c6f8456b847e15aa001c0490005098e12082628c270dfc6d6405580860152090c061024101de02f807682470184091412580c204921a6c04906990e6e032839a80f3017c03c45fb8c6217ea2e5c6310b9516de31b85b68b2b18dc2ca45eb8c5e185a2c2c6330b0917a62f585e88bb717ac2ed45998bd61662308c6130c21181e30986068bfb184c2fe45978c26165a2fac62b0c39177631585f48b47177430c459f8c46167a003c635000d15a631a85a2800f15a40034dc380d6370a6ddc06b1b7536f60358dbc850f00ec1434d99819236621d1c06d0745021603380848103019c04043a580da0e921d4c06d075107b602781ec844301ac110421980d6086210dc06b04350876035821c9b1701ac6c5421f80d6087a1a9c05106a5016e025805a80ff019c03f407d80ce01f2041c0670105040e02681029b0701a46c1413780d204da09ac069026904ee034813a86ab01441aa435780a20d5a6d4c53b0a8135f618b8da88b63013c6be42158b6208526f5c17b1bbf01346ef45bb81a2041602681048b6b18ac2dd45a58b4a16d2083c04d02f6041a2d9cdeb0b65367624c8d9c86b301441ac4e1182fe120a707c0c9081d17ce2ee85f29c1b0fec1dd407580be02b4115802b00e9169631785a50395382e01083449b8f01a40c287ee9b230084006838b068536360358d8c8c1700cc6c8446b84a6142a0f2c04703c9022623580891b8e182a2c5c58b01111fbe065879187a6029a3c3c78705ae1e422f6c267014d15de2f685768c5b18b42f585e905ed0e9e03683a6875701b41d547e587a612122b5c0b1079612fc2b5458d8b1a02222b5c36f008615aa2c2c58501111f7e3f287ef05b21f7a6d2c03b1b49098e17882629bc3001c0448de10ad138260688e049c0f09342854e05809a0624081410181a204022c3c5870111380e12685209c031184222421380c6084a6ffc2d505e518f631e85d38c6e174a2d6c067017a08d42d64dc78c46162a6d8c63d0c0318dc30045d19b8e17422d8c5b11b62097a2bac2f30aea17426fec4650aa137ee16c82aa9bcf02ec6f34dd788d21fd26d5c3d5014d159e05c85668c53023c04a8628820301340c381008b5718bc2d5457b8c5e15ea31dc63b0ba117c60178daa8b0318d42c045ef9bae09822d6c03700f9169e31a85b28adb02b411582608acf019c016807c8007169c2d685670ada15dc2f880028b131624044456b811216142c485670ad615dc2f78003800601526fcc62f0bdd37de0c38df5809a041a6f9c0a70032040a6f8c0751bdf097c6f6c5811bd718d42df4de980da0f3c05345c58ada1712001c0030699379e033815b0c51164631185909bcb0954176458f8c6a163a2f6c6330bd9378e044858f1bc318d42c3413980d204e26efc0d10201376e0358dda9b4f01b46d34ddd8c7a186e31b861a9bb7094410e4dd984be375e04485bd0c661612314c03500f915c62b88628827b01a409e42e787ba126a172c2e701420b926eac4f50abd173e19684228ae715cc2e74dd3837a06fc29b4bd397a62e3c25e8bd09ba30a842a14dcf8322124a6e6c11f0291372e06481a89b9306dc01245758aea177a6e3c5750bbe0bd22e3c5df0c76171a14cc0ff053117fe2ff863b0b25176630386130bb1371631d85fe8adf15bc2e582988bf318ec2fc426984ee09a40534dc38386094c10d4dc1887236fe07f84349b7b094410c4dbb849e086a31cc335077518962958540882b18e431d86248817102c04984149b730034010833e850f0a1c06a80f09b6f03440784db59b6a2a1c1b38a7a9b6b36b4544836b14f136ce13085a71b6318cc2de4daf811e024c23e4dad86fa0d9453f435180a20d426d5c04b0182016a0dcc099013e00920dbc1b7037214da6d4c05107ae0d426d3c3d90755369614680f09b4701442a0853b06b136862908529049a367e1f080a69b3b0f4c0d6c17f08f9069e0d6808f034d366e29c85449b3312641e984129b2f0c1c6cac0c704f1364e0ee84b69b1f01b41888d8e88ff0f440288385061e0d4a23dc47f014611ea6c8c04b018a0e2c02d4d8f87660f3c1d14d8d84a608726c5c1bb043136261cc84489b0f0fcc20280a69b0b18ec31c4d8381c204da6c0c419083600926bfc2d3055134f669e8d29098232c26bec1bb049e07b26bdc461088535e61f383eb1281) (ReplayFast.packedGroup 6 0x2f3a637c051009a2f446bb8c6e9e072804780c34b0eb13bfe04f809b09a53bf60288eef96d20e0c5b344d39376120a267c4d30a56133a5f6cbed07060db46864bed9a160dbc68e4a05940a2fb40a28ace940b051c0a08ab8937f28141c0837f137e01446ad4a05886e01444df804b14f526fe025836706d20d9454649bb8a7a3bba1a6c00513b226ec0a189d6800b00144e08145140900160a38141137d00060028001069931be0878c6297b3043c6304a6180a2012c54784c114f528065008a610a812dfe027804d009628e45c8810f18611bf621c843b0df9298604f809b1df9280653082a116fe01345ec8a01013602340d5810f18dd2dfe77f8f011402013404d808d0356046c5bf4f018542298277fc11314030144026804b151628042188a7c94c3027c04d804d14c23c040898eff17753c0604f809b1a363bfe2a28efd8a72120a530c09f0136012c2a285390906298277dca5f022227da77cc10913ed358600980091ac12d1e5a3810f022a2cb25a3cb4702162dda6bbc09b011a06ac16381a49ac303cc16580f69987190c6618cbb09763312321c6431abe12f46b04643897e13046bb46238c46190a77bc2d70aa23bd61798ef38bd219126e0c25b040917e62fc8dc09de30d2c5e84eef80a2013c27a84d29ddb01440278eeb894613422fcc5f90c19000e00181e49dd3171c17a4ee7805a02e402d4ee58022005c00e80231dc73604213435383720d4a770c3df06a53b7e051809303553b6618883a29da7113c09e412588820492765c08d01160c4401e80249d9300f41c983409d8b03740814ec3867600ec25a4ebd87b60c7c1d24e0b8bea18126f9c1730779375608f8ec299a301346f94c0b8bfe052a5fec5390a812e5e27a853d0ab918de1c8863707292bae20b849908ae392473a47139d1e1c4a38bc4a3095d1c4e23184428e1b003470546c785ae0bd235ec039010919de162829c8cbb0a74033806b04d6075411c429d8cba1b7414e85468cbb0a7435e86c70e2619742a286770132025c04a853b0a7219d428582ed0cfa13bc16c8d068cbb0a741638eb50e1a1974106806b01fe2e5a386c29d01320254034870d087e047c2a28539090a302c38b820d08d21d9238bc06b00d22ff2386c29d0e2e2bac1068721164e1c3238bc2d91baa334476787169bab2c9c668cd9b1d792bae04b809500d633446cd82ec8e271b1c16386bd053a026404b809500d619e433087131da21d9c57587251d9e0bb43b685071db21d82575c679058e198408f8ed30ec11c4e38580731d92019c0358aea8d8f1b1c38987610cf2083459387251d8a047c76547138d8e1c4a5d0c53d1ba91c661158aea8d8f0a7438c845f0e7e366c363473f80da01a422c4719853a1af46cd829d1d6a026404b809505da120c38c47298a76150a38cc06b00d2302c68182a701fe2e82363c6c70e32119439446c788c211a439f46bd8d960a7435e82c70c9e047c36386688d7b0a7403680690d7a116c29685448d8f01ac03486c717f93b76212853109612fc6559822917e13b6e1fc84a09db30b647454ed784e614a2700c11f1c013b5623e8562991f139c2a74b3983ba12c254bcb471672050c54b429d85420a72640c1d904711b1e10686c696272c4c1148c8e95f708a41128afa95b32b641138c809da708347624ed180da019c1fe83bc9d9f01b4034846f08b13b1e1cc8442964f01b40348ec6952b2c9c54a814316513b363928c9780da01a422d84170e252e76106839919b62e741498c969d970b1c3304ec9841a1d82763c41708b50a7614e86aa9d8b01ac03489949d87083415784df1d8317d42eb4ebf85b21be275ec72905b21af22bbc3c70aed3aee2e985c89d7315bc31f4eb7866a078275ac019012a040a759c14515a53ac601c80809d5f07040e185369d5b180430784929d5739ec166807e9d53120c04784109d4f02b405989c09d4b031c751c17d014d3a860638e9f82fe029a74ec3df06ad3a6e0be824b06020b8a74cc03100b53a5e2d882049b6336c42224e95844a084a5e5c37f06ea2f2a570c23d047e2b82748c03b01ed15e60158e90800f001c2bc4261844e0982749c03f004916ce11e825f0b66084a748c3af045601dc6f682608303060406cc0d9020539fe1eb8e7e9d1f18142fa84eb09b93a3605e80809d1708342758cde9d130a842a340fb81a604d207ac0fb001a03d2743c4eb0a9d3a1629884ae9d07105c2e74e81882e108a73fc31706a50d1e14f8546867b0cf400883469cfb16dc3134e7b817e020273cc5411cef14ac2584e75882e1092225c469089539ce20b84289ce30b541564e6f84e6148a736c331085539ae20184a0862714c425884af007e0c4c19f4e6983a20092733c3350969399627584e09cc7129c0124e6188c6111a72fc4a7094a009272ec41708a9396e0c6849c9cb313f40534e57833a06640534e55818e068a116c25d0459394e19884228ea7018403284488daf18ec2c9469d8ea60184032806309c61a7431082bd0bb60abc36b45dd8bba1812728c1b504353046030805f0326052a5b8c3d30812029a5b6c0670176029a0bac03900fd05ce1d383ab06220f020b7c16f02da39420b7c16f16da05d4608416f82e605bc0bb8b709c5b03247164e5182e205bc5e24577861a0dbc1a6c34d0aee01523c8c17f01921e42727c02d00fd)) (q (ReplayFast.packedGroup 6 0x3d761d583cf07813d360368f4d00493d6e0c887989eb3028c1754f4d86223d327abc01106223d562148f5381a603c27a8ce4909391c0600a87008dc700543714f4f865a3d3607884288bb317641574f4b88020f027a4c01f0042088405283aa9e7b02840518f3c9e8f09447a2c18305d13d0600b8f409e870ff424d4f41813e0eaa18fc31f07553cfe1fe85209e730c7c79c424f848e093a79ec22100460eaa79dc2d7101d3ce618884ae9e6f0cbc791462789463cda28bc61b0c4e145a79bc53b09953cd641382d7100536d627584ef1101184e6da86129e670f6c2924f31814206aa272c4ef09c93cbe04e80249e5b0fe424d4f2b87fa14a2794c3fb065e0e3a793c4ed0a9d3c960bc80a68d0b00543424f2383b212da37dc0150df53c860c98148849f094c29141bb8376093c1104f1f8122023c110801f02693c7629c85609d53034c07c4ea59cee15826ecc63d0a9d2bee129850695b32bec56c44d387a63aa221bc5331bb101de015807682e310dc269412582e204926f2c24b1d49098e0598262890306142404187830e3792753c0b11d4d3c6e16b85509c5b05fc71640e1830a03826c1c1851b05362e1278d8a9e330e9c1d28417062210a278bc2010a4d3c5626080009e2704ac22c4f1187c2094c0534f0f87d21242786c02303d93bbe0958f0a9da714ec6e84eb38a5a15026ecc2b9057e370a318c0bb0c612fbe058800092cb02fc041400387b6094c28240018002000a49cc03b01f118463088eb317dd24d626a8964926724cc49a84e9127124ce27684eb126536d66ec8db48c2737645448613151937666ec8eee81c303847694e4f8172393a785c41708ad3c260c280fa9b7714dc18a8d778956009255ec1bb1b7512061ec84510901140e0d981ec8a03140405285028dfb00e403e46478872253200ac04d0dfa0054323836d06de2f6a323c04d009627fc1b58a028c23051c0a08abc802b184408580148c23191c21886fc85ef0bdc24b86110bcd191e37e80150096042450f8647009635dc24c8dc188662a2a37ec0150dfa042c028804d1b813c0e12e82f694fb07ec25846fd8096014437e8a790c2629ea37ec6fd0096014402689fb002a29f47814f078a5a109253ec04b00a201344fd849914fa10bc53d4f058a6210a237ec04b00a20d6c37e8a7a9e07042450d4077845601da77fc4ed1dfb0b5c2a74eab8136004c09e82c1026d37065e7838317a1345e1b5837714dd0d26182849c802b01440258015069227945f6c9e706d627a21a4c015137e3bf200ac01500a2345c5f6804d069237041b7836d1bdf10cc5ed4dc180a201346e083831bdd345e028804d0096345c53d842f13f5345e026804b085a10cc4ff49d186fe3422323c0510096376432344d389a6350c1c18d4489a70de477f443786c60dbc1b68d4a802b00544e8836d06d2134c21b8eab1a2e0d242504eab89a610dc00a89d106da3aac1b7804d18e23ade0878bda9d5712641a48d1a9bb30db41b783691ad9274600a80511dde10dc00a89d100a2013424c8dd91bdf2f645e74dd9802a0e0c21b89d1093237060288c63009a01440878bd095c31b9412e870e93a301446ac83831abd0056028804b002a36d453f80510096191e6da8a8d00a2012c6da836515110d26009800905160574078401580a20134025801514b627dc2188a5e802b10dc2698f0309320144026804b0c8e00541a4836b13f6044450d49c182ae03c21a4c01500a2012c1a48a7e8b7f15a42df4349809a012c2188a02808329fc1af8a74802b012c046835b013e103c4e889d3151a0a2c009800915c2013c0258a3900a229ec25f8499143e00544e0851f099e1a6a00ac04f009628e40288a7b0156017c02689ff02ce027400a823f0082089c10d8a468083143402083490bdd274604680091d55191e028804b0c8e27446b0ca7b14e60d8454649d18c8e014402589d114de0ddc53f49d180960d7c1b58a748c8f134c14586470026002400a8d611d6e03c2323c4d3086e3c0c1d683b30772191c14583fd013a0234009800913a2270413c8ae1859a03c24e0c051009627024e8c04f00963702323c49905762744323828d0026002463749d180a2012c18189c194ae293c1b58a548c8f0bbc1628f0500963a9c04e804d002a086432389c113a22b844f78a2b0222283a570c02b1bde01da4e8c04f009608fc11e8a2e9383012c7538051009e013402089cf138227444de8ae102ce0f1c6ec4f05813a012c00a822304323c144e18225138d3c16113822b14493c0e028804b151629f41b58a90886f10dc50087389dff0dec6ad4eef9dde0dfc1c08d5a9ddf354c1c18d5489a7134c02580511dde2792269c4d3137f0dbc1b68b6a89a7012c02689d50862279a21bc04b090e134c21b89e7086e121c2698051009626fc53d4c6f858e03c24dfc437137e134c6378eff06b6027c046804b0026002400a8a8714562a34206828d1d220d840788a731d6f0b3475b4eff89a6012c52f4c6f838e134c1ad809f011a013c0258c6f08263bfc28f82049e03128c2584eff9402013c02884cf1e0131be4df804b086e2a1a269c9bf06b631bc7818eff086e134a77fc35b013e02341b68d6d1ae23bfc2094f0386b60e0c1b784d3813e026c04680511ab2354c269841298df01447818c6f07063c146bb8c609e0b0e0c028804d021e) (q (ReplayFast.packedGroup 6 0x395c21d870286a7058c7558b0884873be442c832b03fa07ec772827503be02040f781d1058240ac68980e703720d4c7b782429a27020468981991bea3ee2772cef903a2077c133827510b23cc42578531094a10a407381b91dc93cc677c868503a2077c133827510b20cac7fb80991dcb142c7724ef984ce09d41398859096e12c419d84a703da0a8c02d82069b8f0a8c7f04d1382c6060463b4cd5812a120a651c4c70a6d2c26250849d1b8e058a174c18b05d1090e68e8d0b19aa2c2452f8d1319460f1c1b784bf0152090c0004ee5881a148246bc28311ad33360488f30998f00f407b4c85a026249263ec4390fed31de5a38a151df2278a57fc32b1dc91c66663871918ed2b6656c8cc915da08ac63c4af380da407256ecadd199a2bfc1148c8495bb2b74112822b15e52b7656e822718f91f7616b82d50fb940b61698814a057091c10e502989061162813c2470431409610682a89fa3023c7e850239fea3ffc2914c8999ca2c0c1158c88a04306d410f501f830604f280ec3110049406e1d484a5062212d280ccb7d169e279c0878b3096fb405c4ff811516f9405e084810b143d401e80387d892af11a423289569f17023c7c5501584b2142a75bcc711d6e2a32802d0050ffd404e47d82d311a5404616a82f4a01f38f47708526a017107c094900b201b3f0c22d500b88aa115c1d2812903713ff609384569feb14a47fe852299ff3fd467f489385aa224a804c0dd0a6d401e411820d111140164bb820d11f5400e1b3838114b5400613d827d004918be01c862e9fff0244049850a9ffb0f542064ffb87a610327fcc3d30a4d33fe46f82d91151123e67f848f189523d616a85510c7a0ab2478c8f509de23c27fbcd81004a039c2124ff39dfa3fcc2a748d78a7e14da450c8d705b222827fac2d71fe70b5444e455385aa0aa431e85529fe3172c31f4fef81aa035c29b484b90960f9442248fd887623f27f6c41d07493fae1ee8392873b0ef40b9839d1b4d3fa621d892a9fcf14b42114fe58122023c1754fe3861e0d527f0c2091d32080a7efc403072536fe2348dbe9fbb092c1754fc19de6153a6d8c2d70c563bf22a6c4691b6215327c5c093090938a61ff83ef014d382e7058d889aef13747058446895312a46bb4e0d865a3832255c4ab1f812e5e19384288bc3073c0ed80248b6f16dc2f045dd89ea2e5c2918e290a4110d621a8444876317741d84ef785ae13ac7c54ead84ba3bd26bdc4391d5a35ea316c25d1ded17ee316851c886b17ec21a4fdb87b211f27ecce0b09b93f5e14f8d9a9fab14a40fe838e9fa7094c10d4e8f9d1e116a2f2c5710bc93f46051840c8bf3037408244918bf212427e7c53d0abd3f3606481ab1f97028c20843a787b20e9a7e4c4eb1df9146612e85189f8f024c2414fc59e723f0e1ec83a49f8307a42684fbf806608127dec1df096d3eee1a884ce9f732ee452f810b16c920ee1f483eb10753ede27484de9d1f0f642414d6789aa220a69ac46508c2219a62ac3991d1d314623184ef0732359a0d6c3e1035912262448d35091e3152244c48b0912314264ecc531a66123469b427f84fe0a040124ba997520a4c64e4fb5894e07127aecf5d077d3ece123821a9f630cd47d7c31107493eb613f84a70a6d1c4e1cc87129f1307c42a14f7d873237727bcc4690a993dce26884cd1ee30f7c1a84e8f88d23a3c2214f5789a20f6c12b85069eab0cd438b4f4d8a6213327a5c4a309653d062328dce8c070c441d445fb8bf6180a777c03500f9124e0c984929b770f3c7b742b3866a12ba0dbc50b0a4d002600481b71e820b047b883ab00460084008831d1e9900267bc81b7082e115c0048539056500260db841708ae00247778f571ee500260db841708ae3de415a85cf073e04c47b68eef00da3e2429d8d7d1efa002419b86851b7500267aa8429001200d47a580a69f1306dc20b839f1f12108a7bec4f9099e09242914f799ef23df443d4fab806a02f403e4fa9814a028c70b4fa786fa0ddc1b58d409f4b0f042b3838e9f47105c2118e751f430c4401e83409f3f129c0e884b09ef321ec0db8f79082e3e7619a842285670acc2b04f799ef221ea7cdc4a703a612c27ccc1930d8d3e5e20b8f95807e00ec21441b7836e3df44294f778a5e13426eecf771bba3e427c9c03f06853e46277854c9f1f02ec03e4f639c063d8a7c6c52f0a66132a7becf391ee20eaa794c4650a9939a609882e108ae1de629685608df709d429441b7836e0b043bc41b790a601b415f8f7d1eda3ca437d83a11cc639a41d984af0a6214cc29581df036d39a637d8e63027e14a42d68e690781398e25b84b10672398a701ce030a513e2e77a8efc9f130ecc703c5211c0e14a2794c2c11e513e1e53e85429e530cbc1fd83c1095e159c2998f2900a23e1a734c3391cd13e1e19783c1095e12dc298852b006e06da7c2c2730c653e0e29a82b88bdb09d42f64f818a7215727bfcbfd11113df67bc88529ef700dc04241c7838e3c027bccf391ee53dde27784dc9eeb0f6c053424f849e086a7b9c3a51ee30f3c1ed85209e673ccc1d24f6f9e720e92799c3cf1e653db620f813308ad3dae1e783a49ed3100c24d4f6792da0b5c4614f3b9e76222a7b2c31707ae0e927b1c3db0a1518ae31586448b2b16542f04f6187660f3c2118419082e0eaa7afc3cf0935) (ReplayFast.packedGroup 6 0x27d607f82d705e615bc2f149d781823a621dcc1af047e07920bac3b902e9247600e835891bb007c0f648a789fa148a3dbc0b90a411eae20385288f5313e46d547a589f2148a3c9c3991aed11366538bbd0526341218ec31d089a0eaa3c5c45b1e1211522dfc00f1c31097e01a80848393076425840b987c24072022c043008a01244fd4029816208f40d88029044a097c2df81c8805b00b405c4771806e39ea2e2c03d0845065e16c82a882cf17140b381968c2f034c06b84568b8b051c0cb45c399fa12fc64f45a1923a237416c88a6879b0f3478a4055815201522cfc253044116761e883568aeb35fc16985748b37404c2b0458f9de61b1a2c1c49b019212722bec145197e353c2608d68828b051465b84bb1981051625f84bd1aa105062be814502822b322becab7028e2faa118c23115310bfe54d8b3d02862d3a118cb4d02862cea0cbcacb02822aca0b3c14517cd01d616382c500e905960cb859f0b8501d63db859d019a01d40b28086819b418477d4075890e02ac3db89d70b3a01d401580cd02ce043c088830314bd059e0b3830313ed059e177811b17720bfc02a8bc30afa05a42e240758b3a275c3db82ef090e048403a818d0f6e059c24e803d02ca0c2c16182bb031603c400f904f04123fbc12a8ca082cb03340b3859d084200f44eb828d01e2007c0698bef03e20cd4198878b0f4a2cc43b882bb0462116c3c982f90f522e743d540cd831a1edc0b3859d094212744eb848706b6033470f85828243048408d810f1755048683189f4819b00f405582ef06060bec16182bb01e23c2400f80cd13d605940cb859b0b1e0484830902714820a9c52c4583a0ae063424e84870b4101d603a80879456046c5c44075815601d430b8583010e17162cf81968b4300f405582ef05760b0c78480f113d6007c0b281970b42171410f905b20bd415e82b810f20c7044452a505fa0be046c0878b9e945728ac08889eea0c3046c0878bb8a0bf291c522836b1491417600f80f0a0af2eac4fa836d174d2cfe00e83409663063425089e78766415a4dfcfef01e116760c681671c1212720b3c7b7031a059c08b849d166640622bdc01f0209059e0c684a10f6e279c598857b02ca05ac0b38181167d15ee05587b713ae26fc4f3802705de121c0cb857b0b392cc60878b3302362cc24f3c18d093a2ccc4f38bed822227524dfc35b1c3e1edc4df89e502362d9a4dfc7b7137e2fb2599c189084a106c081416782d6059c5994137887e04da82dc227047a097a59ac10f16692dbe1a0802101e1000625f800094170e1470f49d7831a275c24e803d027e1edc15d8f090586050c09f80f101a227ae505811b022227aa505ca0b021e2dba4ebc9d70849416604780a3081d275e0c687b7028e050c09f849d1b06275c08d8b3ca0af0f3c7d75055826a412e006904aa0a7061409a4d13831237d2595cb2b1a262782828c06300c22aba827c4ad17dd16ce0d882250b65413607f88aea09700841a04ca18ab20bb23dbc18d0f6d3276650829319f91ede30584a08f371edc0ca879a8913122464e40f7805e03da824c0c103550f5e6fa8105011e003402d431787ae0c5c1ac47bf8f7e244c0c887a28f7f06540c787bea08f0c447e1504588de115a821c46d1ebe115275cc2570a0538de27a84ca97df00fc0f045f3853e077471b84b08b4f3604211458d84e63c042948523096e0f542858fff04ae0814019838b00b5145e28b84dc8b0f130425e8d0c8b0308fc5f7439b9d721542109c1790269004e0a88179026a004c5b64079861a0f1c024806502da16342c385f30b4e16041cd8213023e01e2595c115021e2caa5c4c10f1711280675c8dfc8d5b3bcc80846a78d261a9c500853908ca1ab25e4c051009e01345e48b8d09822f0239cc331095d1cbe15d82c702691afe085810914411a4e3498738800f001c02a469380a2013c0268a010d261afc5c7842d17211afe07f86be8d271afc07f8693053e01440268bbd176a12fc394872ea0830b4c14b503f80a2013c267503d86621c5a03bc0ad00ed08c61189020a07714e42ae82591e3940e623a849ca06f07647805035805e016a819cbfd119940c61a58d0a9b5703246d5502f8582068a811c1a12025396627d8e58a03b0934750501385be0b740534fbd88de127a59cc4a316713cc605080a30a0d090e16582431b8e3e7c42c8335161212bc298842901ce3cbc34280249e5f019c03683be9df301a4036845a9ac305c46b04ee59ae235641b78a8a9d5709642914dc786723ef2121c2cd048502e605c80809613129419584ae867f12dc25884a5067d090e7cf88590486235c584871706563aac2948409058e1aac7fb804f1b8d3aae58488590e2e0cac46b82431f3e3aac3428ff69d57022c7fa4b0990b2235c1218f9f1612148c29483f71d5612bc29884a50852142c07380971e5d3aae58482430a520fdc291885911ae3e7c195850b012e02747fb4d13822a04244fa4b098486408a46bc33b1f79090e42c827504861c5c78084a306560cec0e881fd03de235c7b9852d084a039c0ae81b90942147c7dd48d79ee614b4212868501ce3fdc0dc840d06a2184c381424390b2090c25783538a62108a121cef910b20b040e884ad0486039c21088d68487090c42c832b1df23b9413a81df0102074413384251cea106c0dc83530e02)))) (q (q (ReplayFast.packedGroup 6 0x2ff410882310cc61944081864f05d60b5c0b64231812a019c00c806905fe044c0818a948423025400c82a102062d1a0b6cb49021e2cba021c4bd097e28ac0878bc0800f010c036806700ba01ac0348c9317ea2b946568b8d195631d40d880a9004e033c1b7830d000d051604c809700d601a429d850b028a32ec64c8cb1198a2fec15384bb0db1051604b80990a1605143ae84690e390516036806b01ee05140b68cbd08662e4a0b6c0690976136c5fb84410e41048e36a820d0e4103de07b84bd0976325207bcce3097e326a038c4bf1501001607b8071000a048c0fe8f008247128c0e482110576048c78081ef02d90846251821103920a72108c4a3012e025417181c90247025c04582791e022e840fd84d10d961bd45a6876c800b01c407b809700ce01ac00d81ed0246084451f80050d1a117411881fb0b1610dc2c88627045219a4335872d0cd9189e51484bf1445164652284bf145d162e346806b0db21b1437787550cea08341698a4288bb0844002868d01ee01c40918099012e142c33386c30c4d001607b8071024601ac03480050e460ae429785331f0d001607b808b012e08440388a3f05820af4091801b03da02540338019001601a4175823103f603c40d1845d0dde1964002818f13b11176033806b00d210dc2c584bf148a28a422e89e48b17019c0358069145e288c4ee845d84520014325423181ee01c40918097003607b46cd875b146212fc52d421181ee01c40918099012e025416281c904de14ac28282bf05c6157c33386f30ddd048e09182c50392080429582bf0461048e04b801b03da07f410081230be60af436586dd0eb61a3414e82110de9048e51f84b10a6614ac09182318a86025c04a82e3003607b436586f50dba1d6c108c2d30b85048e04b809500d601a415c812305d5083e502823080e301c410882bd0d562ff41074437939e12fc4e24211812e0254384420f971201c20b6c097012a3bac29e8e168247366c3554079938e01e44e18225139101e61138229144d01c607b806d00ce01740358069147e117438986490d961d8437a8723086e3ad436e867d05a6281c52189cd14ce29344fc820f041a084405683c7061a05b406780790b1637841cc859100e2048a21bc06700d60afc21b86791e0207c452089cb044e292a391c09700361d6c0f687228e5b19f416984bf14651c4e07b845d147e1c4c26886ef17fa199a389cbfd0e251c8e4be84bf12f51c4e07b845d0132025c268850b0cce148c3794667812e0264285801b03da199c59846f3812e026428587570eba1b143aa84eb05ae29b2361c9fd0cce1d5233ec06b00d2291459d8a088ccf12fc4f844d1894614ec2688f891e01154e1028f0103d9117622e85530e26366a2a9c5530de601ac33e82d50cce17cc351820d1345199e2f986c30ccd19f636787230d8619f2391c2d30eca019c035820d15da33241158c7903ba1ac2379c5530de61ad404b801b0e26366c2a186e10a760b5c0f685c30db1154e3798a3f0aa61b4a379c06b00d20ae429785330a8607fc2584553947e1ae436186f30cda08342a9871383fe39e22a9c6f30132025c0358d9b0a861be429d82d9144a1bba22ec097003611740f681f31e0111763618679147e1bd43b086cb00d611743ad84a3086e133c2688eb50dba139c29e82d3041a1db466c8b990866154a22ec6f500d601a4389845d05a61b7415c871b8a6612c2389c1dd0d551b0e033806b190103de07b86c288bb019c03585c303fe1172384c2e3058a1a3207bc0f70e951a3604b8095053a0b8a22ec23915b219e221bc4cf00d601a415c84371eed03de1a385470016022c02d845d00320804150868d0e2603dc2a0852d0e12108a389c00b0116016c04a806700d2058c31a90488d1b1174005808b00b60064078868d0a8214b4213870994ee0e2c78b45af8b4616ba22ecbfd08b91c1e03680690a5a116a22ec06d00d21504296845d08b62cf222ec019012a15040818097003614ec0f6850100d201ac2978e17057214b4045806d00ce002c22e8547040207fc14f823900b61c4c79687090afa1c1c3a283990e351c2604b801b03da01b4035871d0db21b143848755173a19d2389c00b0116016c036852d00d2117429d87130b9e1a32389c5010e621c1c03687130ed61cd43af8c510e451c4e3a8872d0e8a1c4c38d47318eae1cc43aa875d0e3a1c4c3844a258a1613bc66f474184de08e2361ca250e821b0a51bc0970132142a4f8c0970132142c04b801b03da01b451b806b17ce28f425d87548e8327c425f874093e3006404a8097003607b45de810313e12ef604b801b03da10c451c49fd9d6a025c00d81ed013201ac28589fd177a2f9c25f86c50eba0b6436c4be7945e136c51e4bbd9486136c53649fd812e006c0f6806d14ce27f451b814505261b125c4c097012a385a5a7c09919a92d3616b8a58947f0b1415d829c944b36a43a549c7938e28941158a3e967b026404a848496770a9c53249fb80da019c767872507321c2c1fc83bc8d87025400c81030d8603fc4fd4b31950212f451a4a778132025c5fe8da90a15189e0358a4500da29dc54084db0ec2189c3aa45ad87f60cbc1e084b70b5a18ca566ce7f1c7a0ef255bc3351e0a399a559c021083a2a6e22d905308a92a661cf846d08a9074e25381d31ccd28ae16a8fc12021) (q (ReplayFast.packedGroup 6 0x12742a08e790e76068c2978e5102f205f415c48939042224c44cc833112f3a24444489391160b54445880f01fe27d42b7825b0c7e323c2914039807218c23f4c8890fd2210e5fe888a8fd336a42a488931086388c43b8e790a8e1fa41fb889703f6148a44bcda910fe0d2c80a8e89106610ec79d8d269127100c3f4c52107c2381a0b2c0b302c9190e3218d528fc7160c207849a8fbf1f7c4b884ef12e91f7e27584ed12dd1f764b9897909d225da186c30d14b11ede11c82bf0b3d1e9e3db85288ed710e421d89288e97057418281a68b1f1d2c2c78aa2891f123c680476584aa07b236bc11f031e0b4c6e686d705551516296828b0a891d7e07f898e8ebb0e6470584dc8b8f171c14b47579066208416a8dfc82cb059413147558ab60f8480a4751821e04444e944ff8a7a11cc27f855c865f0cbc25b4135826a04ec0c284548e9701bc2c78b8504562e5218dc31b06a11d16007801f01e51cee0488e308e6b02ec04147318a7a1582396cdad0ac11ca64ef89e1044a276a2d9c2d305b223fa178c0b305e20a9c2d94723811602540d44721841a3eda154c4df1d820aa238ec0bb006a01fa389c95712c51c26498893512d117ee1f385fa8e0f11c47fe46f984ce229a379c337085109b613682048ddf008400880f08dd301b402782571ee91b8603683d91d3d1b662308d7a8bef17dc5808adf044a2bda36ac1851fb504667dc86d5165a04644fb46d5822604344f146438cc60dd453d43b187320ec476340cd819a190a369c32d085517be05985ee832f08340cb46cf8316120a362c3bf0d8702fc03e46b984b23a8a2fbc5f7199e08a464345f78456089c63f45ab849a147c13c43b5876a39ec0088f6a876f0edc75843ed8766103a1e1c23f07860d9c25f83ed0bee37e42d58e268d6b0c6421443c987b211441d54249849207b2092c1250792378a358c4c319451a7e008805a8cfb0084082467587663f421efc3df06b1036e08180db201119c602580c3014d16160b482410b0919b618a8e9287db02dc28a83ec83cb12fc0f2425384a60f6c1d280230cd7088415f821a863b0f6418e416585e205a40b24669814e39647fc8e388ccf09d429480c50415198e3318a7306d2351a331c35d06c62a1a0b3c167152d197667f86588b43168447982d311951966462891905a623ba328c651114a0b6446d465185ae0b5444c464f8b420b5c16a889a8c971f7c3ee87e305a61fa2324c5030415190e6268a1502262dda313ccff1909168e45182d911b11646089811902362ca22c7c58f04520894552458f9542089c5c344c989920f7c12b8f0d06b1162e01181bf09620d122bfc4731c7103e601e80f8828305045a5457d85aa0b5c44b4577818a40d22bac43b0f4d150e16b889289a322d447482d31209132e0c78db088870b0c16380f4886f030c17fc03300b50a761b98d528247128c27a853d0246132a0eac5310a5a38da0d2c25d0ae905b630882fe804f0cd479740078b1e3c6a002c0051d9a00140038661059600143554007800a1d8400280070e76064404a808b027e06940358069004e2f8c35582bd0dba08341648678804f047c01386dc828b0e647ec844281ef026404a806d00d240a2002c005013200746d1401b8452089c5aa4007800a026400e8da3000a026400e800701ee001c00d84f51da21c2c3b0876d013202540368c970e4a12141cc84691369048e04c801d09ea03de290840306a1001e00d80050132025400e801906a2040c51f80068087047c60440078ec21d9c04c809700861db428384eb000d010e37a86cb0ece025c045806d0a7a010c2af84c901ee0b4c36e82bf0cf209e412e89fb175103de3b386f5012e022c029867904f209744d2405385921aaa021c097012a0b8c013c2bd0d55006e00280991239001e3b686cb012e025437a82eb05ae26ca002c29d00860af404b8095003607b401382e3000a1b7436986d9053e366c370816d0b8500160218027053a001402980070dea03dc3774027857a1972003c29d012e006c0f68043057a3ad40028053012a0bbc171802701ee1b2c1698123000e12fc07f8bc08247010c0ee874a81ef025c04a82bd05c6006c0f6809900da01ac034829f1b36081c21b81d5028a150c38384850a1615f407b8d3d0882048c3384027812e025402182bd05de0b8c14e801b03da0014029875b0d8a0a7c1698207004e075433a820d0ea90a76021829d08bb0a7c3944437886e3afc35c443782da0b4c367402780ce01ac013429d8972010c15e800500ce01ac36e86cb05920a7433c868d0dea0b4c3b0820d004f2bb401380a900da01ac66d857719b1015601384d900aa168c2bf4211841a15d2021c0050086014c1088a3f0016006407880950206022c15181a318ed084600280430d96025400c8103012e28fc37a82a304220b0436e82e305a60c36625810f1765084615186f50d96025400c810304220b040ae86dd05a62ecc118c10b16c105b616a82d70d69051660684bf17e9010e0b68a3f0132025c04a80190036040c1088bfd0582150429d870703da142c2428145061a010c37486f904621bba186c0950132121436a86e10db208c623486428087010c16982d50d9d010e35880430d3d084604b80951c7505b651f80950116068c04c8097012a022c0b68cd100a604645be416d801600640788097012a) (ReplayFast.packedGroup 6 0x408a3c8c0151b551d6600a8e588e9b00545794749802a3fda3a3c01520011c5600a8e288bc300542f0427f802a09fa388c0151cc51c3e00a8ea08e0b00546f24701802a2db237fc0151cad1bb600a8b708dc700543c846c9802a367a360c0150fdd09a600a82688d7700546d040a7802a029a353c0151b0d009600a80248d3700546c0469388de41147f684588cdf391c22c46318a7a0c9a2cdc0150a7a13fc2cd459f8442167c128855e8bcb0ff47a184a1073a02ec31886fd0022369a2c0c6ed1ae1125604286bd006a10a21d1c31308a90c9e00a846f1d9e271c122c46f0ab9056e78185e50a3102a6237849c813f05e40a781a2813b0c9c211404b8e3a056c07880f501ae173a00ac01500960a842a3804a80a30914054404b80a2012c38083910e220cc43a4409b80f22b74089858e811b3c1c2a04081887e0e8a027c535085101360408162802f065424a4015802e0054502853d1dda2ff43a44017809a1d6402686c9053e1a6a00ac04d0d92027400a8a150e010056380804d013e0144027804b002e0e4c1fd8759099e0e9428f809b011a06ac349804d002a1b8c0ca843900a2012c5bf8a1f18c2319c62283c70b01027600a8da9013a1bfa026c6c9002a1c3c5fe866f009a1c1404eca150d4d013604e809b0e1e2ff433782eb0d9200543718051009e01343538a150d760b5c07f8b8d178212fc5e3466f8e1e2ff433784b90dc6027c04e809b0a121d343a386c105d60b5c3158bc90222043c511470f8cde1d22342c9ed021a2762337c05100961a141c883310e221a14028804b07220cc4513870f009601441c885410a562ff419881c9011a027413c84b90e2a19bc5044a278d0a0144025839106621b2450a87110d4f150414f86a68d0b1b24380829f0d09289669f8cb5097e34b2511c04f0096298451c49dd93ba2f12337cae10cdd2856028804b1fbd282604f809d00a201342a484ed0a122822364c5470d920234026804b019a285402880ff176a2ee42168bbb114e0e4a50ac5470e0128265d88cf5086233ea503c3311b25281604f809d0a0e40fa4fec43317b91bb65ed84331ab51b964ee8bc28dc71b8c028804b07221bb419886e493f71f7469f49f79a2637dc78e49f58a5a394a410cfef084220824e1c4a7036612c2287c50f0a2a33ea42ec0691e4902de69a89c310b902be0578b07016e2be2057c0ad015e339a4f2c38700660c3c4f2805a93e3157417649e581260d4214ec36105390d766a58d5b06ba35b205ac0b70169278e02f8065157502d605a8c4093c31f2423487b293bf10c42178cf093bb2774219842f1a4d277669484311a6d276e1a78f8c93a714dc4e7c41f083a00924e6c8cf12420b4c47b49cb8abe12124e4c4a102fe126a4e3c561093a226c24d49c5881214923cbc79714ae144c54447978a1e14445294231846229621e6c06b1e2102a605483cc8f13023c051841283af075c3c48796938711a443949bb8012397200dc01b12fd26d66b7851119ed02e62af80b90ac126ce06584128fbf10e449747dd8fbe1f724d2c06300be2bba4d1c3fd131f14a41de80bd0df918ae3158f2692fb10b42178bc08dfb0ef437e83ba92f7047c3ae4977893e25be04980a303452576211842b12af106c07849199f3a14c4733490d859a0b243c247a392321e822e3c5c705e9174613785d10a4515b608f856c8ba30b340ec87a31e4515b616985d1121901de03b8ded0ad9238e2a188e2926b002c59f47b783b209bc25b85230f473e6c29481750f6d1e3e0be872c85cf0f441734787803203c20ebc7890f0d07360e681d700491e263c787890f4503e66dc80f88f130b643c449298b06068c24e491da05a209248cc1950f79243616982aa8f1f0b54169878e920b2d4435f8b8091ff23fc621851118d923fe28a850f189123ce2778a2a8eff21a43bf8193105d23be110823891d3412c21447b99e3e08e23cec79d121a063c3dc46599d7a1152328c6510cb1236e16c8dfc91b30b642a843b188c20f941d848cb92ae257244dc0c9113522d61d08ab2914f05fc7194887803e221a2eec5dd174116ae06585aa912f0f6c57d471d82b61c72445c05f20a105d605f8174911314ec2664579815a15e2443c00d201517764dd85dc90ef043480b486d88f239a235ac30f0d69210e6be8e1f077920ce32482088dab114436a482180763722407c0f101ea00f474046638076009474881e10656169a1f6c3cf07d9190e321866306da0d941af8a708c87190c407837906e229e2407cd4106fe29ba321c6431a851e760c881950f3918b6316888885ef064c17b478185a60a62356ceb30b9d18b63c082c10c5a21b444b8833032a1ab442147818f02150444b88330c5a21b429c888b101e119435047e988c23804300860f0872373a3ebc4771c711d5e2038395872a38541c946ad906618b443688210d5a1d5a350c193000d18b644486a108be1fa444388a70a5614e4407888b10ee072474487d70c5a20ca453c5411111228e16a8dff1de6154244cc0d111270374212487f9d8a377c212451b8a76128c7808f891ee510562a784150a351a8644c86a111161fa44438e5b1112150429d880f10fe13b46d846a39d02279c72e46a19126126c24e85830d421a8c44d8f811111226e1ea86b891273c7444447e99efe1fa4449889705820afc44488770b06))) (q (ReplayFast.packedGroup 6 0x2e4a52bc0a1011e09e2524c7b111ce1fcc49e894b190201cc08f8a9c920b25b427589668e2711ec38942a9841a13bc15448cb9d1e115a389cd1b06fb1c4c23088ca86f337c4309423184622eca1bbc44115090dce4828115166905c61bc837307060ddc1be8a70808335840b88d17008127565e68a02828f27b44ea8147137928b65168a57044a29221bcc37314e60de41b88a8894e729d41bf8d488ea32f545e589fe86eb2aa43a88ad286e729cc543837306ea2a32543ca8706f635b25ebc93b124e0fa449746bf8d7e280a5e6cbd706ea2f3210ac20d042928f64a48469127d28d66eb87fe8fbf10ec3ef407180e228d425d8a3c992f29ec6e089fe94e7352c6a3838114e5325601e834280e312f40384bbb9a062eec1498ca4990f008400880f2808305c40204b8987a612723cbc7971525136e6b18d4f09b6338252ecb89190d27464e88a5d06ca296a4e8c36d13a1324e19a840a8a1f143c6ba8cf90a2635b2647c4331a1d321e5318d1906d23432190c5330641321607f88c2990303fc4594c7f9bee344c2b04c798f6225340c8899a974b08343f94aff87ca251a55bcd0f195212fc6904a2381fe2efc5db8513174918e62f6852886a7100c73589c91ca9074e1988352817f02fc55b40e18836038205fc027066a2bfc7ae80371446074c03e8093017e0eac31c4c75882e3124188845a98db2a5c42441279ede1a4c22a852d024d319e6f3807d07fe1282628c2570abd313619a8e728eaf024c3ab4c49882e40347854a05865a28123f5c1910fd531160c7879e9817369c0044c0981d6039c5044bdb9392068a5b6cb6d10e52e5e39d8700865f07741974b718cd60ae25b5cbdb1bea16ec1eb817b16d62a3408a8c70809b37d40c085bb011e05ec0264a0587f2108c1dd831d09351df60c7877c85330b5c14c4909869633823ddce67004e2dc455b479f8f3e06543dd47998f32063c7ad890886330d5418c84228b170b6c50241b38366162a5bbc42116ed048e09185dc914f032445348878042221a194c4a50651278e03089e28b4b10645cb4585835e1692000c36f000102ce05985848b17003c2c547b5a0b237d23ccc799032a1ed23bec1950ef901ee008807b007a3d721ecc78b074a028c07d83d8960f028c5834ae187fa3b4457045e18a6a106c20c85e10521076e0e781db051a2a52379c535172e09ec47186f30e8d2fde3238d1c936b0b6414c478f8f1e1582254c4a917ed143e28789b497ef07a41018207038a091c02c827897df09e44194235846a3a3244cc89902092fae7408e83082e410c5cc832507492f9e01083a497bb034c40744978322125a4f8c3d307aa27c25e4c0050a5a12ac34d4bc59766044c52c4bc3866212da5b0c32d0781193e52c8c4b022a2d822d0c13108b50b8632785a085030a8c419412d85020b8409682b896630fec1968b311c192f06139820b0412140c12b8522977b0ccc1928746977311c42f64bb1899e3d9422a852d1e992ea60c786c69743083461a4b9d88be001a3c8cfd10f211966295865897331e2c73a4b959f16127a5c4d00314ba0dbc6844a4d800a2e22093ca4d024e11bc39646598a6211bc32c82449727024c13c4b899712029a5c6c3df1c4a1572194c329095d0c3e2518eeb061e3dca5c4c5ed170f10242944b85866200141a9c42306a6106420d8b7c96ff273c22a4b7d83be07440124b7781ae331a1a9c35309652dc625284a711c5104604880a508212db640e82d510592d964858b55831e1e6a5a8cfc300112d367e88dca9697001425b84b116930cec5044b4794be2d9408a8c4c967f0cd47428f9c8e2312dc1948710967b10041f880a696773cfc1fe8f6313452cc618b8fa4965f0f4c2904b2d864a1d221eccf0b07b21e2a594c40d0c3a032c1854b079ce64154785478b882e1e2a580c08f1f8d2bee20b8536880f0fd420380a695f3107420f83a504261162471c0ef11c52bde241818508b517162e2842495e70ff4570cf430f4e227a56fc03f1f7d235620b88d486370f4418d4a018316029a471c0e9004923567cb8e1284db016413648ad8d36027203ac14900ea053244fc3fd09410e6e07f82d907360a622d9c0ff14010e6e2e4839b0ba6117c155811d1e15150e2a1889f0a8616cc46a454391c60b4c2a188ac95b32f0c535810f18a51126106844895773abc10f4ab380e626022ecc47d0e5911261cc811f0bb2112236cc3990db12a9660584489543163c0898078952f2ff44984a958d3610924e3c9c70ab929e620b8e75208a11bc7a846178c2e203a519c18f146529be07186f30049299e0488e4494c338d42b14a538e62294a525c96f0a0903860708a4b0ac128163468a0494a714142b14a4da03e04f423a8560835b15840d6855e9497397480f4a4582423112521c539138e3e02520cebb053128e6169819514673ba414c4a31840e28c41014437840e10dc1014a318186016a517c419084528a60518504944f02f4041482180e62b4a00ac0151041288e00a8ee2879b00541e6485d802a21724e9c01513a5273e00a89ce938f00544e340b9802a02e20e6c0150399226e00a889a8f4f00543d34663802a198a2f6c0150bd91b8600a86e0895300542544a15802a37a2336c0150cd91ae600a86b88cd300543344a09802a397a2d3c0150b4d1ea600a87a8940b005480947ef802a) (q (ReplayFast.packedGroup 6 0x1f0e3f180a312511dce07788ad11c5168e00e806d01163cbc37e83fb068515f62d5820a85d33d14174845684f329b413c44cb9f162e4a179c19505e50c9e23780a9064e160c39d896f0a5a217482242f3831e1dca154c2c9058603cc14f82bd05e615f40ee86271f3e2ce425b82e5043e0b2c2d18b3b0d7a22a415487ff0f9240144a4807315d90aa626582a90f1a2334464818f11e50aa64558a330f8a0aa43e148ab8fc228cc3ba44cb913a1e5447584ca9153189c3f6891b123e249415488de8b4703cc14f82c30afa3e7c15e821f0c4e0b940d385a3132e1a9e0ca818f0f79168e0d387ed123e237c2478ba08afb0b0c07982bd0afa0a7c313457d859603cc14f88c30afa03cc14f8a330f8115f616482c301e60a7c45482bd124a2904353435f86be15f42d147fb94721f9a3d1c8c3147223b23a2ca9d0f451afe7ff89c48bab100c5c9448f953a1e821a0c465000d0bce079829f05860d041798975124225e415e88f7091e1f74515818f05961f1a247c8f7119e40dc3fe81970baa172c3c042f385860d04079829f057a0bcc35f8a070592123c31387fb0fe61d1412e86fb9dea3c9a35fc2c301e60a7c1a081dd05e60af43138f4b206e0cc424787fb0d7e1fcc7568ff285e70b2c17946bf89d6254a179c2c301e60a7c15e88ab0592189c24787fb0e8a3c9c32285e90df60bcc26a825d0d7d22ae59c83408ff7247c35384eb1bb11d9e49b8927073224b23a2c8c912e61fec16b8eac8df722ac5d487ac8d7f1fec3ba84ed0df61afc3f046fb85ae151235fc18f02b50d0616483408d4f247c45487ed032e237a247c7ff11f625e449288d3200a06921a0c2c301e60a7c1a0848f12d21fe4461896d122e3ab477e46678cce046c08889f88ccf285c0898b788a8b063c315448f9ece245a1b9c1e904090d162c7810b00f10d0648289688643063c003431586e61afc4f442859d3a167429040f381e60a14186c1dd096214cc14842858a8e253c07982c3057a0b942a38285084a341400285e0850b0af4161862683d73a640fe8b8681e70c3416182bd05ca0b2c1478545050a151c0798bc31f3e09243138747151103ce1658545007a0b240f5828f050a199c03e8547061a0b0c15e82e5062a321c3a280f3068a09246c88633070e1d1c0fb90270c4e1fcc1908b1319b90c56165854503d60a142a3830d05860af417283530cba0c5430583870a5207dc6828321834e123c2e18b6518950c5618685450a8e10841478207049214fc6e942858a8e0b2c2a281eb061a0a3c01e864f17b60c8448981eb061a0a3c2a2803d0c9e0c8414282c905960af41618931007a0b943138315004616fc1fe8c67159a274218ac0e9007a14fc18a83411da20092327cf9f0cce016c124432185860af417282cb064115160f582c30596193c1a9828f03d61514017866700b5151614782cb0a8a1d1418682488c9f151416182bd0a8e193a2a2c28f03d612dc18682cb058603bc35383530a8a24c4333805b0492008c1aa80408d4f0af416185470d4d0c3622e830d1672253a186c30d08ba07ac16182bd05ca0b2c81e8627151a0d4e1a986348d4f3a04543464f8c4e193a1a7c0330c161bec02d430d85860af422e8b3914e509f60bd887e83d70b0c15e82e50a8e07ac53a42318e8e09220f5c2c305962f3413e834f0e8e151c16482bd03d60a3c11841eb8a8e189c3b382e5040e082c0f58a571b2a1a9c24f8d1306191d1e02c860b17250d3e2a3834e89533ad45ea434f85860d3c25482bd0c9f0b9454444a985860af4268434f858609f45e682bd05ca0b2c19883218c4e2a3213ec54717ae0b0c15e82e505921d9c31384a9174a09f419081fd19290c8616182bd095208c631382e5046237d40bd864e84fb12a416182bd05921d9c5e682910a5e14cc13e8c9900ae1d1c1a789db1eae0c8264cc62705ca081c10581eb14ae365c081830c89530b0c15e82c90ece2f346c98285051e12a44a74c958fe6240c672825d12a912a616180ef01d212a407785a685cf0b9c1ab4bdb990e32525e6c547179915162a28422979b2f345ebc2c3057a0b9453a4bcd88ba2f340ee8bd7129d1b1636283ba97af2f3414782c3057a0b2422e876717ab17842124767812e02643b34bcd9e0211741618bcc922717c44894bcd857a29ca027c04f05212e962f0842884f309e410545fb92861f044b487f9122e063c12e85fa960f23b410687f894db159c2bb83c084f33eac13c80cb078127ee3019047160e3c62489c57709411d9e283876684630b94118476d814a3d623b3c06b05ca1d8433c86dd0eda1d9c3138e8a91e334fc696836f14d923ae47888fa9177254c5d288e686e312f425d8caa864314d4190435f91d6244c16988ba86bb02440498508853b0a747d3835f1a920d946a2429d86ba0a746a383671a850d7e1b8835f1aa922860658278912b1c244fd44d189a2228416a82d7112909261058249040d25ce3ee897312363bf44644bcb8cf2083436e4bc59af22f5a5c9cbdb09410f0e69c8ceb195e34cc1e18d26966b2f146804a8d834e2a3254ec191031e2442546c799132d2a263238d00950f11ec172862706fa26c2542c0ff119d20ce0508a57106529d628086270fba341a49fc93f0f5d29ce17289310c4e10ec68049d193a234cc53583691a4d24fe47288af127e1b5c4804a71814a) (ReplayFast.packedGroup 6 0x1e4a09cceaf0b3d03be0b6849a817f313405f40e381961032027c2bd009e117402782a90a7a31fc59c82c90fea04ec6428990809f0d1c15e804e812f2cf4294404f85960aa4164804f012e038c07782c30ebd013e04b804f05860c9c2f240ef809e07741978dc70c9d025e16481db05861d7c0ed894f01c6013c16180ef039e281409c8097116a11bc20b88e31cba2a6421483b3038a3ef209cc0ef039e013c07182c3041e025c14785e10de604e204bc08b012e3a645f7420f811e3a6441941398b4a37d409c8a6e81df076c071804f058608c40728a0501de2c9c36540ef84622a5c0778a31009e0b0c1078fe312261dcc419820b0c26079c3608928841f29b413c81e70491076e027832f03ba1eec7f489ab01c70b2414480e303b6253a0f5c34f0409076e02782c303b62cc4145842b084a39d419b852d18fe17940d387df0ada016c80c41db81c60b0c02781db0da616ec502856483b7038c161870903b629e40d387df1191076e0718709058622b416180e3152e245c38481eb0dba1dd412e828b009e0b0c2128b5f05ce14b40ed41eb91320b0c0718a97122e1c2402780e5084a0b9c296820f03b607aa107ca851de225c20f5c7f904ba26a20edc20114ae184c49483ef07fe16ac71f89ca838b1cec2828a6081c71c6c027832f0f76038c16181a71fd231e2071c04f065e1eec7f482c305160c9c0e286cb01c50716071806900ce022c04a866103461842071c4b10e2214c42958c7f0fc6038a0b6cfeb0729051e81d850481e7022c02d404f85960af402740dd92a20d2c495404f81ba013c07941418996126a09dcb0712cd03a61ed855c809f3f5c0a0813b009e191c16182c9034e097c37a81db038a0d4c3538820809f0504027841707b203a4077878b00461d3421141419fae0b0c164804f0276069c73a864702da159c042800d0f4504ee02782c3028d013e0a0804f01ba366c16180e50592123c12f813b0ee9050602781eb1fae0b0c164834d028107ae06e804f1b36037416482c3034e05040ed81c50d4e0d4c039857f1ef62b2a027c0dd1b3608644a7804f01ca086416180dd1b361b5a027c2c3050a013c02cc20f00b21752027c04f04320a1421580dd03d6412c0828118809f0374148804f0a5e09ec10d42858592086406e8d9b05860a146cd86d8850b086406e82c3050a10ac254874702310a1654b87090bf508c61618291009e14bc13d82310437086c21b4219843203741868c87075217cc2dd829e843307742f980dd05860b242ec830d096212dc46b8bc31cee3e7c454828501d2406c5a5821914121c0c30987610eb615f426dc34b09b5176606e85d90b760b0c2f98a0703ba244c3e180cd01ca1b2c3e345d983ba03742bfc2910a6a10922b6c08f0126176206ec2cb01b90d3645988e71472253214fc94b12a6320449e83991325037616480dc843707b43b28c5081bb0a2c06e41db8fc21fec3fb413b927e069c0e286a71565037615e829f043622ac16182a901ba04ec0a38647034e05b64818353038a1a9c56980730fe5051e054846f12de2be4349845517ce084a09dc7b11206063c4b3894b0fe624f44738399023e01cc55240dd81ba224c08240dd85860a7c06e856d115604ec0ff8e75034e050435381c5203216444ec8877028d04ee73a842b053e0b0c0a081c50d4e069c15486030276076c0028425177a14b43fa816c838b1e343ca8a390f7905b619984250a5a14c434d80e1038a05b40fc859106990d4e4a088e5062b28e445741db862a2b5c5c08c69071641341d78c6a82771f7c1a7901881bb086c2b6813b1a26041406e8f6911d104ee154821b058615b43ff829f028204ec0ff820f03b610aa107c7570ba9076e49a81da82831fb43d0890111be241c224891e8277086c2b682a9053e0b0c45586f906a60874142857f0cb21f041a98a97031e04ec214852d0fc6083c1b08140827722a4825813b041e0dbc1a6465991560c5410085f70ff115fe783878e84370a2c0ee856d09620aa42958c7f053e0b0c15e8edd0962129c37c821b096e240c2bf8647034e1a9c45d8c388aff1be429586590afe1e3c454831520722932454c747069d1e3e3c784751b3a068c04587a68adb0a7c2b6894f053e15b416189031152191c35381a7133523263a28c70915315b445582a9053e22a46898df71bea158c0508a2891530aa40ee82bd096214ac32c87e3149115b6145856c8f8f11cc39d870f0be222a237ac1a70de91b6607286d78f82245c46189590dae23b22b6c2a90db215b415e87c70fff39cc2378beb0ffd1f1e36c87c68adb1b6473a82c3053e0af448b87990ad922b60d38799133d22ae7bd8a270ace020c04282050122003c0f647c785860a7c48b82bd0f8d1b660ee8edc891f247c480848f12221b6448348a992de097c0728e4911521a4c3ba48a98e76087404d47ff93f639723facd8d1bb6157a3e3c7c1031e15b64ac87c111da15b446147a3820a1ffa3afc7a3122d1bd63fa87ec8acb069c3cc875f1185086610c8dbd1b86028405289cb0ac91b763e388f711522482365c6610dba1b2c37a86d70e491fd63d08901091e2aca3bac7ed0fce1f843ba86d70fe91e8e3d1895e9153233c36b895a8fff191c80c47e38272060c0c2856087772cac5a28a1302162dd218fcf5d006a1b0c03e83bb01260c7a3e4c01b16a5))))) (q (q (q (ReplayFast.packedGroup 6 0x2de0fa808503f218cc05b80370a460fd412b850a816f149c12b84c903da06cc1c74059809e02ec02c808503ea18cc01481f903e2150429584b1016d01fe0ba82a900fd02de0858403034e03d405b86370cfa045a05bc403034e03d43868105022d016605d808503ea00dc01481f9009e0c442a080590a5a042c1fa810f07220ccc21281a701e2007c06981ed0142117424180b704610a5640a8781104908c63bf899c821f11fc1ac86ef0cb1042e29384c9072502ee027887b009e02140f88bc310b1021601b81f503f207c402780bb108e359c43d888d048612c4252900f10b2013c3c288d7123221343db80850fb22af403c807306de261a05dc037005207d40f8804f021e0a5405d81bf10f102ee0f881f5005200dc087829503f2013c48c8f9f03da02940508091081e02ec2a0808d093614b42508423090a027c11840bb8a0218b40f687650122028405281ab06ae042c2f280bb09aa209c0ca883c852b078c0278e7905e231b4413884110060b5c07f82950ae619141a242f185e221f4417880b05ae03fc2b7863f068b173c2a742f1901a221441882d7087603fc14a85cd0ae617f43228dbf0aa237f4430845f10d6105c22a8f2b1f45043e087829b809e214a114c04f107d06fe41f84d510e9043e0f88e788217223c408883511020b6427782d711e10426416886f04ba1f4a05dc831032a21aa01bc02917fa1b2a014c5b1054207d40fc81f1009e06fc16287d905e200a43a48037020e163a01bc04f03e207e40fa82a1037e0b14178802901761aac1638735006e1c6a00dc34500361f2207ec00f20b900a63ec85b105de0a6c01480fd021e1c0c03c40fd8fb216c40848c21186630fc1148ac90c52055415d80fd17c904263ec85b10212307c1158703158d04263ec8227044a2b14612862902aa0aec5f080fd854e208a014c0fd07760424087810b168200a45a1410981fa0eec394810914220894507429b8fb2204c2d887470af60a6c0f6874d0eae0eec4f7822513e50a6e3ec888303c6003c15d88230536172430d86c3111a1c8431646c38a520b1c361475784ae1d341dd87570a22148c44647579706045459b474d81420244081800d058e01f22bdc5b10b1e15ec0508df48af715ec0f647478fb216c4381858f1bbe02840f6800f058e36da381c2c70c5300d477780f101222372178c04f05420b143ec81bf0b620bbc0fa81f903e228b42fb874d0e061d1c08a8757058e16ec15d862901f62f1c5c58ba3175e0bc45b9474d8b621d343ec475796ae2d741128b5e8e9b204c08380ff17162e8c1128bae837f1d940df81f109621c6a3a4c04f054203fc40947478e06043c516471b85421c46027887a8e0728846158c47005230ea37ac43f08f50ebe68a83af16151bce6458ce904562c3214bc2971fe2154216cc04f1089065e0cb82d91bb10ea62168dee81e7002c07943539e720ea46dd85291e720d4c2c486f309021bd438181ef074a0f6c5d847038b1236ec7b185208deb36ec2588ebd0a411bce37a84b11e7201b47e286f28deb3ce42988fc308ad0a4e553829315c51bce22b841f16f91b8613f82b886a736ec03685290a42380c1ed8ebd095e12c476c803f0dc211441a9849e8dc32ee422b81d1139d15ae6578a6b1a4e34dc69c856b19d51b7665c842f171d162679c83a51f860f6c2b14049809201941e38588861b1e6c186819112151b663cf8191188a243a36bc2c104391ad601f83310d691b2e02782a28d8304440898a2080a3327c52c8cfd16060144683469f9dc238f4290437b858240821b0c69f06c20dec50d46b5836a013c0f040b187f22d82000c0b1047e00022c8c9df175a10b45d34117a032164435a8877022e27b235ac59117da2762333c66715b10c6e4be89dc808305c418d80408d4f2d6c523810b173d1a7e62c836f14311a4e04d864a8d0b36bc7fd46599d66109a090c0911c5d021e08d8111010e048411589bc8aeb406447e85910aea063c342464f86ae0d54049869e8afb15f41aa461187aa14222fdcc890e320a9c5f8401d813200741ac800500d61d6c38185f31211136e04c801d06b20014036806b0ec21d6c26d87028be72f2c3b045e591fe31ac6398513188d1786198827b095d051e0a38f808bb311840a2403780fa003401b8710827721943c2884d104604ec31645d59f3e371c19480248b9f13bc31645ab806e3e3a2d2c2291995167e5a4827a8aff0ff46f9401b92fe006c1158b588afb1bbc35a456d8dde1692247c47b06fa102c24787df1ad515962018e6b0f4e3da2265c09d0e920cdc075842a896700dc36144a99afa210c1df448f978a258457f893a88bb105c46544379b6a18b21ffc0a10146142a1f7cb2d0b4d0f662e789570da50d4e063885c81d31b84074434f9a561304659434d826600921a3c07307322c82197c27104ca28fc0534327884a17145b78422813b106404e431193ea1502186c2ef16a9012e01a804a85cf185c73a425f8d7a259439a825f010639cc5ca42cb818a3fd2154c0110c6d0a7e3a68b7e852309ec259428f97121282145c7b7059d0a160998c7484f714c4604842884f30cec0124235973239d4740831107b108c622d904708ad038629680e08437150c1a582e0843310e47a0420f811e3f2a0eeca0913a5076e05183a4839f0f541e98562838b00dc11a413b823e) (ReplayFast.packedGroup 6 0x4ec02783a700a63c0438b8da903be06d404b818503161b2c07c8b0902df1b8416740f981f23a647f48b468277013c03e845f1d1239bc12184e7057604ea056c3ff0a45025e7c587e50d7501f644f805380fa025c02984990f4e14a4033806d000a3b440fd870b075e3462029cf430936100c6dd80ad02de05f417e81991136096471d8097046e01f402981b5800a19e433087610e160d1c392419982de0bf40be852304960b8c160892882df05bc24d84030b06025c74c819903360c1c15d85230cee1ea45e04199812e07640da849b0806160c0cc804f059d066603e81990486048c2b1801d0eb106d604b849b0806160c74c816f07ee0b0415f873b034603dc42e817b05720a1c08c416f80fa025c1448305054501f60da83fd1b76025c11b8da907ee2ff43128547080612641a48a7d0a4611ac75c83ff202a07fc2578a0b0a1a24a408382c102ba054c05d816f05c2150c21d86a7069601f41538c14836b148453b87a70935025e73c8096824b340467e836d14b102b635180ac819f129425a40ad9b760e8a04bc097015a0c2436540ad819e02b404b80c71e02100c1fb851f093212c425b85330a56129c23f855d0486136c39d870510ba19ac15c81ed07ad033e2908f01019e1d5424d40cf812e3c040678e0707c2126a067c4b104de370c2958533049a031c2b084fb017205fc526885d19ae0ae42f940ad84e6025e04b8305096e14a4305820a812f148c780809709f613f405682c102be1bfc1668d8d000a0fb2056cb871e02025c0d1847502fa3a9204bc63504861afc1ff81a280fb278c2b58581012e2aa403e8b22812f02b404b8a8a815b011405683cb08662e444ff8001175502b66778bcf1a9a305412080ad019e049204bcee500a901f62198b1680d70b040dc807d00d60afc15e809709920f241cf80f70382235442940f7836a093a03ec1b9057e025c0f5806b057a13244d1898f07e203dc20b807d06f106e603582bf057a025c26480091376263c07bc3fb1f2612cc1df4097812e1cfc7b685d4812f0afc03581d1049e0ca42d681df012e14d420f844f063a273c0dc83510572268c07b8bfd03aa156c26d4097865201ac0ef8ef904fe1754099845b05720e7c0c585ed1d56025a035c2bf00d612c425b8dc70a6214cc29584a7049e3be40ee81331eda116c15c839f13ce062c31c418980ca0f1c059406b857e0624160806b0df221b44c78b3d03d7002c59385a280d7062415f806b0582268c07b81eb04ea099c37e8b3d07e204c415886cf08b107ae15f806b058206244d180f70c66148c294821705622cf412b82050ace07ac1df42b182623e0c2d0421788021b2412c845902622cf20c4c06b057a0e7c004845103120706004806d0a5e0ae40c585590bda07043aa852507fa39020e0c0970bda1e920c4c2bd0a8221ea03ec4790df2025a035c2bf00fa093c10b81c3038201ac158831d031211e459e85210aaa14da0c4c2bf058201f41d082b1063a093c00f800f073e06247038343057a3d3c429434383860afc55e82bd06863dca0c4c2bf058201f4158831d049e085c1cf806b07f60ecc59e82bd1d5e06241a1c53b10f5062612782170386070400f800f00d611ac0c4852285630af40044189863a1c3c0c482bd057614dc0788e730a7e151c100857480fb0afc15882b708b6105c20e807d077a0efc1fe83fb07e20d0c007857a80fb0afc16082b7056215cc03e86fd001e0ff41f8857b9fa6116c29684590abe19ac05084828ae702f42008528865f11d4197456f84e60c2c294852305be09642ab80c50cd1153e2dd85f9085109ee0278810804f0acc19a802704f5055601a80d302aa03c2293c531095a10a2264c0230022078222ec04f10a10d160c08d130689101637f83ef88de091412c856087db17dc33c43d78462189c1ce43bb9342161c55b439d8b8634121c7c4991ff502ce13180b30b790de657b847a868b17e422b433d887e363a18dc52903fa12c2178c0f501e2035c21142a985ae1bea04bc5ed012d0a461ce89771be50376166804f206e1edc0ec8f37039214ac2a08919096e3f8c7f4829101ba356a148c231108e13544aa4231809e220a0f3c3b31b1e0fb42df833d20963b2c73a41e39a3e323c5df41b386f205c208ac1fb0a8d042e79a884881770c6c37240b788ca188c7944085809e18b203fc3d31401013607f804c80b30d6c3278fe306aa167401081050ea101361ad804d0c9e3f8c1aa859d004204144ea404d97a2041c2dd83d718c62da408a8a7e805300a414d81f11cf202ea01bc04f10b100a6027808503e202dc01482c1009e16c42a0808d0a5a14bc2e280f1003e034c3b282b8805301340428037005207d40fc81f103c6013c02c810b062216c40f38541011a03bc44c852d080a0fe42e2807f01e208e400f81b30e7607b20f3c87d10ea079c40888350db20b5c2e341e7905e1dfc328862a8217013c05bcbc310f50166042800503e2013c02c887b06620a4202cc1f9000a0214188803700520b9402c808d01de0fcc44c80eb07de079c37f86510ccd01661668037005207d40fc81f10b62150429684250b761d2c0b081b2809b021401b802903ea07e40f8804f017618cc2d88059059a02dc2a0810b0a5a17142018e7b009a0b0404d87cb0fb6192c2d987d283670b943498666821f0b9441c891d0ccd)) (q (ReplayFast.packedGroup 6 0x1364388bfd009a0afc054404d90e620b402688091dfa034631f85cb0531013602d882d101221cc16b804d01521a4434a84ed09e213cc25e829705ae088c82085c70b9605ac2f185ef1bfd013643880d1107a0d2c40484b90099034622e831110d102a640480a910e618b4068886f10e203a476981091dee20b2074c86b10e2034443780e905422024416810905522ff443940e990d60344437862d09d221c46cd85011359034643880d110d621a422e83111612146a068c86908ba21c47cf824f101212e431687d30d2e0c4458488d7107a1a7c07f834b01a2083402d82c1057609fc41681a70efa2dec0c08df70571034640480ff0d2e2e6c66981811bee27dc1508cd90dc22db2054cbfd10e102262f0824280b7013c40e4047869613540264039808e00e43c2818f106d00e60c68417164e008473a80390dde0b9c21184a1208638246d184710c1605d4172866713d6075c044814306e9011e0108417164e016c73a880f05ce108c37780d108be11b423880471b460224054883910020e6c40b40a985ea178c2ef85cb1b0a154414a40898a8214ec044843b0942150c30581d3021e202c16b882e80b7016c01c80211e16117c2368471008e39d42a085470dde368c29d82e10052022463084bf1861022624c81a3018203bc309810a80b7121c01080391e16117c2368471008e39d42a085470dde368c29d82e50052314c24c81a3018e0f0a023c823111a20dc44888a30a2228aa01ccbdd1ce9008631880a91d9e11bc0108039033a053c82284590a5a0fbc074840480730084027846f0c2d0086767846f1486016c01c846f009e08c4010817d01120914023852d08aa002418b82e304aa0a8c2c389a0811300840be804f00b600e476784fb04b21d6438280c10501011e027805b08de09142968455208a0c5c0c082a303c5008602780391d9e11bc2b08563025614b427d84fd08aa411437f80090426008479583a4807300e402d846f028e3c742b085630a5a139c22a9045072e0c5c0c0817903721ba41188047011205dc4d084bf16c62ed40868d0a82ef0f8c22690330a2e233a044cf1d0d95011e23785610a5a115418b824108de158c2b0852d08aa0f6c0cf823b00b641140bc86e903023c74027843f03d60a8c0238bbb1185011e4d08047015e152424381df176e2a9c5d983c500be05dc04441df8866327446141b988de032424d4147848211bc0ef8091012603040a381b8842f013c14041df82fa016c767846f03be1ae412c83db042e0b8a0efc17d03be09542378f81009e016c15182450a5a115418b83bb0461077e23782450a5a411402d8ecf03be029a120c05b018e04ac74d817d205d085e78981a28257031c23785610ac614b4126845507b6067a01cc05300b611bc01c845908aa05e4296872d07de09140958a4a807311bc01c8f8100b6158c122852d208a08c418b804f0546077c10b80c110ba09541dd421780b611bc01c82450a5a41147c0804f0546060408c41eb82a22e5a0efc0a512de04ac530403980a60f6c01c85048373013c02d8280833f3b3c237885d0d721de4822403987b60fbc296904500720b3415f8213004203741d2403987b602441f7852d208a11bc81d805b062e14ac297825704b20284029800309ce0e5c01c8f19033e04ac0d1419f80b608c40278053031a0a8c316839d09ba273431085e9106e3c0c3f94039809e016c767846f0742054c1678f6d0072067c4f38b7d096900e62d580390969067e767846f07820ce414f81d11f69016e237849b037211bc054819f0576066c3378ecf0fde06842b0852d208a084c01083a5001a392478e834515d60fe41a48fe900b63ee20eac7e70b1e03fc44e41b988de0aec05181b91f7a0f3c163866e8373028c23782bb033e3d7c337419998c6316c1b18a20824f01ac60540b7816e025e275862c80fb0cc4736803b05e1014e0298e6b0332025c03e81b908aa11bc04b807d0372066422d845508da11c477c812700a606040ea8023004200442528b0915361cbc19f84af057a0ad449c866d0bda14a429186ed09f214fc2a381ff0ae9075604b807d0372066422d8ef9024e3e7c0ea88d7069a08d20eac09700fa06e477c819908aa11c423685ed0a521bb429182570812116c0c0812700a607543058e99096d0756027820503be3aa408b41999e720662093c0530942049c04b807d110e014c20183f704863dbc0dc870708b6040c0ab8e790a8e07fc08b40019a5e33ac5358d27195e0f1c00041c1978e34ac2188d388373105c1894127812e01f444382c70582014c7de846f07ee049a0ccc07d00a63f0c7b5849e82df2b545678433153d025e0298097093904ee3e287b307321eba091c04f108d03e6027828a8133278451a80731479025e04b80531cd5025e03e83a7012e11cc23a8bfd01321edc07c85ed144e06d207cc07d074e025c04c87b70df22ff423a85290dda25940da409988ea1be40918bfd00a60b0416684a1003a1bb204bc0970132090c056c5471cf236a40fd80ac8133025c0c5818502763e2c7cf804f0f6e093c0cc816f07fe03e42918a7d059e14cc15c4097812e026424240f98a8e3e7c03e87b7049e013c029818503160b3c15c8533096203e4257416f9f3e1edc127813b009e014c46b8b0909421f9404a8185031605ba0cccf8b00fa1edc0418f9f049e) (q (ReplayFast.packedGroup 6 0xed406b8c0281b301840318c0501620b34273888b00c2018c1da8c0301aa035e246815f17c50356030806500c61bac39e805b0e6639c476084e08163018403180b1059a265429c87f4816302c436a8f1d2076060c17140b1859a14e4030806500c602c43fa8c0081630b340ac853900ca017c03187f515e1000e1668002815f2ba459284c1163100b679e8f490279000e05c804f016203546d4869d00ba019402f80630582159406b83f301d21274001815702b2061406c811707122ff4242845115e206ec0574003893a0b046d4800302c200b473d800d1c0a045a001c69d00c2017c0318aaf13c6362c0018aad158612f456040e987e601742b2806100be018c24c815f02a61bfc5218abf155e278c1288247112e2ad45588ac30a9619ec3b4825d0ded035e160869d00c2017c03184a1093627240ce815f02a62abc4f183cd1b162b0c55684c1062e2ae2058c0d51db6057c058868a81ab017c03186830d0e1994160868101aa1a2406b86a5045a16e42e587810cfd035e02e8af281ab1a6402f806300a636a4352869d07ce08b412e84d51cfa1472066c22d0b6e3c0a05cce8905861aa2057c06500be2c545734095809e1aa202bc1490bfe1112017c2bb005d00c62bb860b0851002e0058786805f19dc139852300ae17741398095058a151c27b85290c16031438b802f04063f8401884c91f0a100c1c481e11e6612ac2968379084611543238712805f00bc04ac057058a09cc105820903d219dc2ee8e6f0a52131c261809506161ea40bd81191fde198a04ac1871136033202bcbc104e602541398547015e08c402b81f313420b1c294863507120e2c4ae8bf70c8e12fc68540af84e603cc0578e9913ae024404980c50ade06da057c273012b00bc101407b98221932025c16702761eb43d787bd07ca3442021ceb70d82010a017c02f009e3a2451f807b0096216203dce8913861c4202cc04f0071012e2158033152900e67448858805f07dc0fc804f005e016401c830b00960b1c221895d01fa2ddc30587650d621482025c1f703f200e4185810100b200bc02781f31d120bbc16382bb058a110c4ae80fd024e36f45bb860b0eca1ac4250807b15ba163c0ea8111015e1c646118215187900e6017804f0072035c637403983ee07e402785f1009637ac02c81f31d120b1c15d82c508860bf421180fd007239246c58bc30c16279429480950d6207542fd87e114461ff204acd8b03da095c3fc82310bee1bcc3e08943097601cc582407b9d1231f428787fc80b3013c0de80d505760a0a028cd830b8a3d4c21240439406046c5c0403981ea00bc1ec40198c263f8c0b84013869610ec02c8bcf0b762d9a008c7050171003e00782cd058a069c00884250832106c0098b9301160732009c2c5034e1264494809503990046008800f046e0b34162873b12de069c1648deb0076257400984990c16282c494817d00860b3416282c9007603c400c895d04660764825857f00720b340ec82c512520afc798807b1b52140c0f1805080f703a426781f103d5010e16682c5059200ec4ae8a0b0c1603c400c823300fa00e415f82c503bd00e65218731042d004e16482cd001e0b144b780110dde0eac0728237034e06341de814117fa0afc164890d10ca075c4114011801e08dc16682c50e7625bc0d382bf17d62bac73a89d71bd60b241668e81057e08d45f584a9082e0b1401082e9046600440f885290c2600e428382d9099e24cc287879702262f7a008c547066a12a415f82c503d5003e16682c50e7625bc0d382bf0592004c0078b271e1611c43878701047239d4110801f101d003e008804303720b34162873b034e0afc1648b9312ba031c00788ee8023010c0dc82cd058a1cec0d382bf059212644ae842b084624a4007800b002200bc6f5807b0a5a14c40be8221138e08e409290591e6205e4266863682f314b415f82c503ea15043138b34824b0afc1108740808706e416682c5034e010c24c892902f605f40d881790362081a028c0510a860b84102903080a304940284207859a0b144948a0b0c160afc0b9820704de416419a81e3812a078c36542058876150a074c65d01d105e616682c512520254505860b057e0b240dd823904de07d482c8547066a0cdc102852d084a03c400f817903d508164e381eb9262189c09241b19416182c1988333059a0b144948095057e05cc0d881e39486077e32880ba83630b1415f82c903621b2c10341b183ea2cd408c80f1003e189c0bcc731049105ce11c81bb0409010e0dc82bf059a0b140d380431726031c11c81bb04d9010e16282cd02f206e415f896f0e76004c0d381731c36010c0d88bfd0281075e08f81490b2621343168dc51b11010e16682c505220afc0eb890d14ba010a0ebcd9b028105e60bc81a680871d9c4708043125906e616682c50e7625bc380817f058a0b340d382c9093605d4215895d00f61c720d8c2c50d95004e42e8013018e1ee20d1c3050d95067e027888c8333013c026417981822e4a0bbc2f30fd61dba0b5c04f104d051e21c8490825708f40d88e94824f393c01a80f507b23b9a05fc887059d01ae035856d017e0cd4084831f1d861b12087ced305c904361b081988213049c5a840a9814602a2077c0c9071d03a62808894815302944f8404d809a0b14054404d809a21ac054903710d1) (ReplayFast.packedGroup 6 0xc05480e30a42026458483a506a20044057806709ce016c0138b09000602a41d2805301c6289c2908e03009629743f181fd063619c425b84a71b8604b413c406780ce2c9c0504011804e014c00180a901c6148427a80990016004439182c1003902be00580990d9502a627d8b2f1c710286034816303690266001854080d728240968758804f002c027802700d60b3a001c53d0a7208c4295873905662c2425784b10d3e0c8c05086030006148c29081fb015d000e29e85390aae014c11884e700b613ec286804f0132393430e886500b618b41a5884d028a0ec439b875d0882119c6768d2300063172050c52b161212c425782b30016013c5938b7d003f0a1405f400b80160cd4198801f0a560284053c4b100a607f4165831a8143007c005852b096214e429e852d058e2f040098424803f002c05c8335058e0cac1988053147e028462487d7057602cc09a812f04d202c400f85231fea14a425684fd018a154a050c0cd05b6033416f8053014228fc2ee80a704ee14a406282f91781029e053875901521482066c00b0662014c19a85610d0a3b5a05cc32b0a62106c25882bb0cee2df2059cf3305f61622058c3350656312457d87d701be3ec409a400b9d0239bc27d82c701621c5c059858b1dae031425b84af0a62109c6e8800b178102ce0588053035a39bc1638ed70a3e0c2c25b84af0a82002c29340b18a5612ba050c0a1014a0b7427e8ed4815f07bc28f83ba813314a40fe81fb14b9000e00180b2812b25143f8820d11c901f641d884a80f7013c432407380ca013c5fe886480cb013c4334063844e08ac63d40619ec20e9202fc04f10f1017651d8a7f09822a4a01dc84d0f0a01cc3ec400b851a002c01d801301ea03f42d3405b924e24b449b85d9125d004e14680f5066207fc25680fd066a00b401d80f101a6186400586ef01ca3fbc009840b03e2016c29e805d0c2613147108bb1091d0176198884680b70cc419a840b0032211a009c331066a07643ef81ff03f6016c29e857d0d96148c18285550462211c1a58c9717b2004a02dc69b092a1f7c624847b0d9639bc76b83d51ee218741ba80991dca211a016c28d01ea014c03e81ff00b61864016405b851a00ec25180f50dde014c03e8f5503e203c47f7853d00b6387426783d51c96103a02dc6cb060a1282016c231108e223426a81a30085000e06b802d0006013c332400380ba013c02d80950006063c026807b0b2e19fc2f386c717fa1aba02ec04f00b6063c06686a500a61a6202dc00301a900b6001804f0c9a00b402780af01720184032805f0d1e1a0c074804c805b025402d8539009e02bc02e806100ca271c22f802d0c12111c347402d809e000c05c806100be1664341802d0c99016e07980af01b2018c3108599017202c402d86e68163018c30f86070ea5018e04a80af0202018c030806508961c7a031c06500c602c2080c09500ca018c08080b10e85040630485db0172018403181010de239c415f86da8203019403184e5206e1a7206cc0d9000601940318655020218142fa865b1cca197c0298656820302bc001865300c2019422540d98006035405c80af00c2019402f80d90e4e1bdc074c1931549036602780af00c2019406c8c110b263714730868e81b302e434140af815e013c15f8680815f000c06a80af01b203a4079c2c90d5d03a602780210099036606b806100c630442c9863b055a0b44057809501b2013c35740d99822166430a8f1d08be10e424940d78172013c34140d5809e1932057c0af059218b2057c2bf01720354030806301ae39c405740d785921a0206ac09500ca018c2eb85f5016313946d4869c815f0b24341405b80c2017c016c18f0295000e04a80b900060b0401680b100c2019402f82e500b602bc36f86b305ae0352057c0b1005a016c172806100ca017c05786cd05a603566078159162102be058802d00b60b9403282d5135d016e03086d10dee1bac35b8dfb0bb6191446d402d80c200b422f805b015e1b4435b8dfb0c7a2362057c04f00b600b422f806100c623d4340405b816200b4240873d0dbe1bdc030805f05ca1b341698ab502be06545f4402d80be018c06b802d00b6056457a405b81620b3406a80d900b61194339405b8162035406c80af08ca016a057c0d5015e1a74030805f00c60ab42eb85b501d208bc0e3872a81d302c406a846501b3018403280630dbe0ab42eb85f509c61d8a06ac0b101d211942a580d4815f12e401680d70162017c031831701b2035423280f3015e2692079c6f702a203a41728063032a30d206cc4b9062e00b405880d901e6018c66c84bb19b9036605882e4815f10cc0c08aa2805b035c05882cd00be362c6c68f470dae00b4050812908a62aec29d8103062e1a740ac80af01b203cc57284c1161d03ce2a580e98dee1b7c16986cc81b32c742198aaa81af0b3406b8d8d059a035c6c580b100c2017c36b837b043e02440e188890d3a0c5c06c810101d203cc26083b51559040610f81c300c2017c56180d5076e12d4232874e81e7376c8158d8b00c203a42608bf917e62fd4289854b0a4a1da2074c21f0386376c030805f157230341db854b096a1d3a06ccc1d17f6130460b40cd80be018c06640d780c2018c60280d900c6018460380b101ae1cf4399854b09de2ffc087869c81af0184031888b059a)))) (q (q (ReplayFast.packedGroup 6 0xd747f28143008a046c25d8123151d050e4b5891511820b5c333404583920112088c4990192027c04540458c5e16ec2bb8bfd009e121c23f828f081e032c1ae8fe500fe001473c8f9f03e2198c022801d01a6044460a8c61162e29140a18164829711fc118871100fe014c59f894706560cec0028f9f0d36009454a80d3021e043404289e71a9a0e64081414980a60cd43da41478c16051c0a48a5f0246282c68541498c16051c088811b1416296a0a3c1470c16298c68e8127141634320a3cd19028e34340968d1c828f386c0498d191a3a044c17f8a6281030f3c040414588d211844b1414188ca01f4249413d81b21f64071c2bb015302a4071412f902604bc411413b81120262099c813025e04c615d8822825f00843c2811f14820aaa02ac36700a904b61b2805482530da402a412786da0152092c38100a9048e1b7805482370dac02a411587d60152089c37f00a904461c18054821f10ec02a410d86960152085c43f0909011e22b80468207116c02341018262011a07cc3a1008d03d623b804681e704cc02340f182421e42030c3cf00c101061808040805f013c017401f8002007a075c0030b1903a600181b681b31c4444885d101520b1441b82cd0f0a063c51580d881c722440428823032e204a070c3e91099037e001824281b30afc41140bf80762622031c0bf00c62bbc1128afc80c7018c2d240d78fba14043848d6281ab40d421440cf9a7210c45e34027804e03540678bd281ab12ec1d44027804e2f4c2178d5c819f1b7421784bd1ab50336086805481870e3414e80548033006402a400397fa013c42c804f0186000c43d40c3809e174443d40bf98f62b6c1138c82817b0f9402a40b980a603242038243035102ce02987108163117c4dd837c815f04a402340ad8d46011a055d037046102a64488097111902866098d3b088234c2044c417008d007e00f808881331154023408b9e16011a01ac64300a90086010804680471ab40278e83008e00d40118a05009a1e143f4882280470cb4215808b02c2008c741832d1eb9022e1968f2f099500d6160803480f71b2c3a281a7189d00d6027856d1d060cb4369895d006a3d72023c047011501962768414808f013c03d885f0002218c4038065008e40dc3e8862d04ba0844050404781320154403807b10be0004431804710c10286160881a8133217c03d8311109d01fe26a805480fb10f402a407387ce0152032c07d009e20ac03280a100f602a402a406580ca01fc0c7807b1b5201cc02782d7013102a645b83111161019603f818f014201540328073009e218c2018807173a126a050c04f10ca013c03280a100a6217a050c04f10c6013c40380ff08760d6c2a08b6b0a76135443040998c562182032c04f00ca01ec000885e811701f4027882a80cb013c026804f0c5a01fc045807b00fa013c41588630326217c427831100aa0fac04c82f50bbe36145fe8fc900c9026603e804f10560b4416b80651e3a117c0a3408b809e201a03fc04f0ef501f60278e8910c901c6027882e80d7013c43e406786b6135a02ecf990b2a3c8202ac04f024601546d4884080b706541a0405580b60b1403582d900aa019c02e804f0216209c2a2877680d7048c000822880cf0b3402d405d80aa013c424405b824608a400082d900b6017412e8055009e200c154884880bb013c3e6405b82d63a24091405597fa048a025c07d009901266b28d710882306a000cbfd0002014c0568b4f1602390435d404580e20172013c42d13f9007600e8a248003009c000404182fa3f72013c1151cf10006294852307aa1744029850d1cf236a474485410a8e2ff40ff852d0a5612bc317847f01ee40541ff8fff0a16279c6fa81ab047600040138ff51f3a1daa013c35b0176010c26c85eb0b82009c0b782630b21009e26c85eb0b8201540138a1114263a9c13040278b8205a413180ab14a2012452740018a5236a42a0852b095e11fc2a38e7903fe148c5fe83ff1bea01140298fff1d1206ac4f383d5202a174431781f10a1a0dd40008eb7004e0d6c02a8a55143e2a0c0c48a7a804f148c6d48bfd07fe37d40298fff1d1206ac2a38e7903e214a41ea901503fe150429584af13ce11fc000804f0a5a3fd47ce802705821342013c0f5022d00060008d38803f0b34001401d86e20d3a00acd3b0916315a008c04f1051002e19580ce8007013c04c86ab0022000c29187391b861eac00585e10e72235c03580f880070044013800b16123ccc001841708b6105c0278e810b8a109400f89c080070044294802700a63fd4062852309fa000c25884a70aa5000e02980110a52009c3428ff5018a023c045852309ce000c58480990016235c7cf869b002a14dc256804100b5005613f872c8023000c0298b090152004481e833117862e347ea851f0196157c2ae818b049601fc593847c8023009c584800301520e940278011002a105c22d80511cb90056008804b004e014c00180a901c6148427a84e70132016c0d980c3206900460138053000602a4071852109ea2c2404c82c1002203ac073801d141212c400a84ae8023004401380a100ce058a050c1c5017a3ac425b40678006009c0548b09074a012c16080e10849012e027800b004e0264584800301520e9400880670096105c22d8e73003e0b3c15a833b1f5a0772025c02700a6) (q (ReplayFast.packedGroup 6 0x27459f8355021a035a02bc08515ea015c58f4025804a03cc02340598112016402340218042121c001804f087201ac01c878500ca125a035c2c700d90196307804f00060194446861b0ba601b415282c50fb20214803902500d6137a036c02100de01c4036860f0c021184763808480db01c4010806d00de118421c8f0e80e300dc038804f0112394c43d40718042121c036806f00fa000c20583e9136d01be0328021062a2402010c02100db000c0cf402180da0664388804f109a0b3404280ab0042013c03284e912f61e12036c06d009e20dc03282a5200e1f640d2881280d70b44035406d80360662035c4e709d201b2032c04f00ca01ac160878480d701bc027806b027e000c3ec888d106e1aac01d825d10f621640e9803f00e2289c4b289a680e3000c0278983017e032c71f81cf081d01be15d806480db3f3c118406b857e01960278822808f040c7e1804680b3034c09a81db01f500e601c804c80af0e6404a403981c22232017c06d020500b624e828f02150076069813680370b1c01682c5003a3a24027802f000604cc00d82d10122024c529402f9d12013c16287d90166038a00dc0210006021435587d9111a166c00d402d9d12013c3c2401d858a3a2405980571d12013c42687d9003a008415d8823058e1e142248084803b0b1c744804f0fb21aac01c8057005e016400e803b10b2097c0e9897f007e00b405f8a6720b21b8c2bb8ddf1302021c4c54057858e3a2402b804f1025015e02b8e8908be013c3c280ff10b2008c0878435023e04c202bce8905760b1401080b300c500be02c8e89005e0b1c03282c50616063415d806308be013c00e80210f0a208c08f805680cb019402c8e89005e013c0c582c500d60aec16e855b1bea1a3438a888d1446204a035c04f1d1200bc09e406580b20194048808f03420c2c15d82d11d120b1c027812f05d9019674482c7009e0b14041803b1309016615d8e8900b209ac1398063809e02a43ec405980b209c413584ff0b160cbc398405980b23a24163826b04e2020c132804f003a00ec4bf881306060bec07e85bb160607b414940599d120b1c027878500b20c0c15d804f04d63a240108231003a208c08f881301fe018c2c9814d00de21640118075095204342a78bb480c7208c31d9007055d0166744803900c601641188b8500fe09cc0cf40639d1209cc28087dd0606348201cce890e210076027801d007100fe446807310990076072801d00c600fc0d0819b0856109417f852d0a62036c08c40339b3200ca031c305007d016e5488377141901160228c5f18d6048c50e4045808a04a402a8a20808b286c0928c62807f0394019c42b094212743058b33022d00760728e891cda1c4200dc23109d20aec6ea8822802701e40918062800f00346d48006801b003419d8710801b013c3888335001a001c81b862f0662299c82c84a30656001400980cb0192031401f869b0066007416380450a7a31fc16d8139137e3dcc63b81f10035011615d82ec803b0cc4019800701960324006801c807f07441b940338d96051a00ec09306560cc41858f0103e23eec725853d061d004e0068711066a0cc400390370c5e004c20783d107aa133c55e81490c16051c0fa81f101361f62009c065001b004c019803f003a05d400682bf04de05ca006c0070026282c035803d006600fc006801d02ea016c082804503ea051a022c04f157a006e00d87d8802702cc0038a0b179201c403d87110006016c0908fd105da390400e800709463c041a98099008a3f440028e6f014e0f540788df51652004c08b4045800601143138469136101ee001807100b63f44720804f01620aec00e807a80e30cd4388406b899e147c56f401d800a013c00f887a800f005c00e800700cb0194388401d809e007400b800311210116001804f1121007600e80070331007600b8007008a01ac388833500ca1524090804f106e0074737406b802e016a022c017008a016e1988710808b005c0278711066a001c03280df1fa200141778549024202e40ba85d100531e1401d8193130100761ea850a802f00740008017000e013c3058045000620bc43e805b00990076744800700d61e2423f801d17fa01c47208028803b00740038065122a005c16b8bfd12d501c67f2876d082501ae0038065003a0e2c011820f08222ff474482eb1bea3f340a140658662324a00bc01d04f6005c305804585422f0200bc007008a0194000800307c6229446284650872005c3068d851f2222fa032c0011171011600e88c7000222f200ec01d008a0074286800700fe102c19a88bc803b1434003801d08160cd403f804f10e90076003847f07160cc400e405f81121092014c87f017500765fe850d1d12008c107841105d6143430883e300e2013c035887505ae0074032802904b6192200ec01d05ae01aa003c0070662046c3888e8900be01c40278bfd10ea21f40688efe80bf100c02f411b800e0116198804f1015001e23f814b011a15dc2dd804f000e014c08d880a800f052c027808d0b7615dc003847f021e011407f880c8237043c07f8045979e048c4ff400782963a242a3804f011a16ec5fe862508fe01fc08d9059008a063424c8e0f022224a43b682c1000e248c47c88d105a602ea003c83504f611a4003411b866a21e2022c28f00fe16ec2bb8bfd081e) (ReplayFast.packedGroup 6 0x5600a8d38805f00bc042801f094201b402b85770b76016429680718846010e003804280db00bc042801f0942016402b852d0b76108c003838b0085007e032803b0016016402b852d003e108a032c00d008d00be028802f00ca2264035c0590a5a108c1c2800703810196017805100c9019e1e98e410cea0de2032c0590a5a014c21184250016001c69585bb019d00be032802f0076126c04b80570186003400f402f80ca014401d827d005e003400580bb00da2c0417f402f8076108c04480630dea00bc05d406589420662019c667087200f40208049070e00ca026c07b0bc9011e7f38058806f013c2e74033995e34cc69c8c8d19d6349c25f83b90a2a00da006c057064a00ec006835908fe389424d8062801b0c9421080330716005c0608079008e057400640478046011a012cda5004901260fc802480830804012403d83fe0092019c01f00460c9403a80331d9203240338079011500ce00f8325004600cc04083928067009400f8023064a01d401981f5018e01e400b8deb00763b2403380591c9a14bc0138041009e0afc15c82c101fa3eca019c01f00460c9438e80751bd600ec00b8ec90192001c0338079009200f41fa8403009a023c160803301da0b3428580a100d6026c10e8aa0807b016429780670192013c01d80170a0201e46f5815d00e203f404a81ed16e2009a00fc03d009e027400f83350be200ec04f801901de0cf4032409f8076022c0338018813b053c7a9401f807617c400f8018801b0134006849a803f007c2f8842101920ecc003806700f2016c081401f8be2013c2108fa1064e053c081801f01de0196003805b8092016c0938064803f17c400f4013802617da014c05f0052022a032cd4f1abe110460c402d805a216a001c0030f0500ce0328032813713242818359004f0144013406d813601b4089812d14c9026e5348d25024e34ca036ca6b0252349a013c0bb00da009c661409988c2066204bc3dd005f0d6470a8a2e800b00bc10d40018002001204ac02f1c55023e0178ccc811b00bc0bb4087805e0c32042c02f06bd020e017879c80f700bc3cc4079805e027a03ac311000901ce01786d880e300bc39d406f805e1942036c02f05c101ae017864a80d300bc3df4067805e229a032c02f1fc9018e0178ede80bb3acc00240598a820012029c53b00090046017801080a300bc172404d805e069a025c02b045616a42b481ca807f00bc5384029805e00a2019c02f1c8500b6017801105ae201200dc0a3012602941e9802c801f001c00f400b9fc60c62001c00b0006006c0c78017111e00ec442803300fe0434007802f110a0434447807f021e25bc1ab8d5a806700140058017062221f200dc02f001620e400bcbfd0009000e00580050006000443e400f8afa318a005c00b002e2b84017800b167e20bc0058b3f10f2025c002800b002e2cfc01f8da9037e00cc02f805300a2063c00d815b1b62128400787ca80673de42a68641023e15c440f8519057e1f5200bc00b007e013403e8033009605043068d851e52005c21b404b805e01f441a8115016d00ce002802f000208643068d851e52139c290852307c6096c17b882e802f18b42758f5510f10036017896f02fe042a005c02f000a00ec01f804b00b2003482c892910fe00cc716800b011215dc211801700850036006800480b300bc2508b9301820062025c03f009600140178001009a119441783211015012e017804d0322069c205804b133100fe002802f007e013c188882e807f00fc02780050622202a01fc03f009e0134190845f00ae11a40294057811a0012029c02f0936044424e403f8d42117c231808b00be0474072805c807736a40024039800a0a6c000804f10ad00de2d78066805f3a24002402d942a04ea014c14f034d00962a380048043001418880010815007e00285410a76006200dc08902063e740f38422801b00047598326801700145fe84a120b200b2002c711000a013c00580dd0041002e06c8005809e003441b8711006e0014044801b003e014c729803f0036002c01d87d90e22007c029802504ba067a012c01b0e22007c0298037000a0224729800b092a00344c4898314ce228200fc0050036002c00f803701121254006884d009a00ec05e8029169a262200fc037011200bc38887391786129c25285271f2a009402c400b800a007c01b8711011200bc00580af0b3e12c2005c0050036007c01b87110112002c023401f803e1c445848036803f00dc002805f006e0014044801f005f01a4017401f806e039c5be871080370014388803701123e72002c711006e019400d80050072007c010871100a6051437a884d112200ec02b898d0d7a1c5a01cc0650042213401c889080af00843888053028a08c47be808480370194010884d1122006c01cc88d18aa021200dc89108d21c4402986f51371003601b8039001a015c010400d8036013c06c82bb00c6003401c803700af3d54388400d8e2200dc01c903d09461c5c0538e6f1dae13dc7e8861d001a37d40214039809e21ec0328039006e0b14001801b009e03ac7378ed71b7603dc3b88a3707fe390400f82bb0276051401d805680cb019401b4039806e00e40108065967e1c4201cc04f0036019428087dd007210e4026403980d600e46b7406b806e134c6b981450159019611880370046))) (q (ReplayFast.packedGroup 4 0x26027800900ba001400b85c5084a1bd400582c11ea5002e006800b001a002402e84230032003c010805a801b002402e800508461094192800d072a0e4c05183df05820074290801700b23ea4297805d0846001415f82b9007e1ad474b400d803e017421285bb00e10026006813b062e00241c8832500c20e4a004c00d02760c5c002808b01e6001c00f804f002a006400d8021019a00940aa82bf0012023415b89b3002500861d980211f41006e02e89e70851005600d8018801b001c00f800d07ba006c07a83e102da01140348087021a00dc6b18d57024a2a02006c45f00ba00340818317002e2c04241801500463ebc1c84023862e10347d78034802b0c5c1cb8005057a001c00f802301f204243c4804500d2021c6ee8082801b001408080170905001e1608005802e001c0328007005e121c0318e11020e001401d805106ae02ea002c047005e10e4003803b090e018c70a8e11001a00a400280991ab1001e0138015004e00bc24380070dea017c2dd805100d602240198422800f00bc0288007004e005603a806e800f122402c80150a5a001c21140538716011a013c02f090e01642968053084a002c2dd80670032010402490350122024c58080e90a12009a033c05900a6002c2968423005e121c0288067000e0054002807d1ab5) (q (ReplayFast.packedGroup 3 0x7c00184a100ba108c30580570b76010a001c0030012001c0208004800f017401840058012000c01e8ee700160d5c0038005001e021c006810d19222c6c679822b057e0232007c009000600f4773800b06ae007c00980151852310c62f8ad10092003a00ac009000600f4773800b06ae007c00282a500aa2b3c6138c41016a00ac1158515009230b42c2823f035e04ac03b85791b6630dc1d68c5d04a63192009c01f133d003e617823f035e012c0f2400d80fe01cc000807a8017000c004805d01260bfc06a4003801201040298075000e007c005800d001e0134001400f857a0012006c0170a01002e02080530a51) (ReplayFast.packedGroup 2 0x4f0006000400440038006013c4028003009e005c002862d0016001c42b8e870c7e172c4da82bf1031002e001802c8013000c4294005809e000c0088003100a0024002803b0006002c12e87ce8017000c15488548013005c003c00310b5001601c80038076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20960 : (runProg 6 (evenMask 217) (s20960,get4 s20960 0) p20960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s20960 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5314 u26 26) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z6761,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2072,Z7337,Z2072,Z2072⟩,Z3735⟩,⟨⟨Z296,(R Z5409 u26 26),Z296,Z296⟩,⟨(R u121 Z1280 121),Z6868,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2451,Z7513,Z2451,Z2451⟩,(R Z4259 u26 26)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5606 u60 60),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1640,(R Z6990 u116 116),Z1640,Z1640⟩,⟨(R Z2872 u117 117),(R (R Z7737 u28 28) u108 108),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4506 u60 60)⟩,⟨⟨(R u71 Z742 71),(R u58 Z6041 58),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,(R Z7200 u116 116),Z1837,Z1837⟩,Z3373,(R (R Z4948 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5336 u26 26) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u117 117),(R Z6791 u116 116),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2171,Z7400,Z2171,Z2171⟩,Z3809⟩,⟨⟨(R u71 Z330 71),(R (R Z5433 u42 42) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1438 84),Z6903,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7590 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,(R (R Z4298 u26 26) u117 117)⟩,⟨⟨Z620,(R Z5650 u60 60),Z620,Z620⟩,⟨Z1706,(R Z7025 u116 116),Z1706,Z1706⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7768 u28 28) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4636 u117 117)⟩,⟨⟨Z804,(R u58 (R Z6409 u28 28) 58),Z804,Z804⟩,⟨Z1902,Z7235,Z1902,Z1902⟩,Z3473,(R Z4989 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z5358 u26 26),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z6819 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z7437,Z2310,Z2310⟩,Z3884⟩,⟨⟨(R u71 Z365 71),(R (R Z5496 u50 50) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6930 u116 116),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2632,Z7622,Z2632,Z2632⟩,(R (R Z4346 u50 50) u91 91)⟩,⟨⟨Z653,(R Z5736 u60 60),Z653,Z653⟩,⟨Z1761,Z7068,Z1761,Z1761⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z7798,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,(R Z4676 u50 50)⟩,⟨⟨(R u65 Z854 65),Z6716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7258,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3547,(R (R Z5045 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5392 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),(R Z6845 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2402 43),(R Z7470 u108 108),(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u65 Z431 65),(R Z5530 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1595,Z6959,Z1595,Z1595⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7671 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4420⟩,⟨⟨(R u94 Z695 94),(R Z5850 u60 60),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1821,(R Z7128 u28 28),Z1821,Z1821⟩,⟨(R (R Z3260 u125 125) u128 128),Z7831,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R Z4716 u60 60) u117 117)⟩,⟨⟨Z915,Z6737,Z915,Z915⟩,⟨(R u71 Z2023 71),Z7293,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3615,(R (R Z5220 u60 60) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5320 u26 26) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6772,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2076,(R Z7356 u28 28),Z2076,Z2076⟩,Z3741⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1325 94),(R Z6876 u116 116),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2459,(R Z7522 u28 28),Z2459,Z2459⟩,(R Z4271 u26 26)⟩,⟨⟨(R u12 Z547 12),(R Z5632 u50 50),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1649,(R (R Z6997 u28 28) u108 108),Z1649,Z1649⟩,⟨Z2876,(R Z7749 u28 28),Z2876,Z2876⟩,Z4536⟩,⟨⟨(R u71 Z749 71),(R u58 Z6081 58),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1851,(R Z7211 u108 108),Z1851,Z1851⟩,Z3385,(R Z4953 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5342 u26 26) u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z6799,Z1082,Z1082⟩,⟨(R (R Z2187 u110 110) u122 122),Z7406,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3829⟩,⟨⟨(R u7 Z335 7),(R (R Z5441 u60 60) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6913 u108 108),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7596 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4307 u26 26) u60 60)⟩,⟨⟨Z632,(R Z5665 u42 42),Z632,Z632⟩,⟨Z1744,Z7038,Z1744,Z1744⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7779,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,Z4648⟩,⟨⟨Z808,(R (R u58 Z6525 58) u116 116),Z808,Z808⟩,⟨(R Z1922 u117 117),Z7242,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3500,Z4994⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5362 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6827 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z7443,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,(R Z3966 u60 60)⟩,⟨⟨(R u71 Z369 71),(R (R Z5501 u60 60) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6935,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2658,Z7634,Z2658,Z2658⟩,(R (R Z4362 u60 60) u91 91)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5752 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u43 Z1770 43),Z7073,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z3211,(R Z7810 u116 116),Z3211,Z3211⟩,(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6720,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1992 7),Z7264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3574,(R Z5056 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5397 u26 26) u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,Z6851,Z1217,Z1217⟩,⟨(R u43 Z2413 43),(R Z7477 u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,(R Z4196 u91 91)⟩,⟨⟨Z476,(R Z5550 u42 42),Z476,Z476⟩,⟨Z1603,Z6968,Z1603,Z1603⟩,⟨Z2826,(R Z7696 u28 28),Z2826,Z2826⟩,Z4440⟩,⟨⟨(R u7 Z713 7),(R (R Z5860 u50 50) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z7156 u116 116),Z1825,Z1825⟩,⟨Z3319,(R Z7842 u116 116),Z3319,Z3319⟩,Z4727⟩,⟨⟨(R u84 Z947 84),(R Z6746 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2044,Z7298,Z2044,Z2044⟩,Z3619,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5324 u26 26) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z6781,Z1041,Z1041⟩,⟨Z2080,Z7367,Z2080,Z2080⟩,Z3762⟩,⟨⟨(R u71 Z321 71),(R (R Z5417 u26 26) u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1338 u122 122),(R Z6881 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7550 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R Z4285 u26 26)⟩,⟨⟨(R u12 Z553 12),(R Z5636 u60 60),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1692 65),Z7003,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2885,(R Z7754 u28 28),Z2885,Z2885⟩,(R (R Z4582 u42 42) u60 60)⟩,⟨⟨(R u12 Z771 12),(R u58 Z6185 58),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7223 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3446,Z4966⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5347 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1107 94),(R Z6808 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u43 Z2198 43),(R Z7419 u108 108),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3861⟩,⟨⟨(R u7 Z340 7),(R (R Z5465 u42 42) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1475 94),Z6921,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7602,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4312 u26 26)⟩,⟨⟨Z641,(R (R Z5696 u50 50) u60 60),Z641,Z641⟩,⟨Z1752,(R Z7049 u108 108),Z1752,Z1752⟩,⟨(R u121 Z2961 121),(R Z7785 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4656⟩,⟨⟨(R u1 Z817 1),(R u58 Z6589 58),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7247,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3517,(R (R Z5019 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5375 u26 26) u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z6833,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,Z7456,Z2336,Z2336⟩,Z4072⟩,⟨⟨(R u65 Z415 65),(R Z5507 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6941,Z1553,Z1553⟩,⟨(R Z2663 u116 116),(R Z7643 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4371⟩,⟨⟨Z680,(R (R Z5781 u42 42) u60 60),Z680,Z680⟩,⟨(R Z1813 u107 107),(R Z7080 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7822,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,(R Z4692 u50 50)⟩,⟨⟨(R u84 Z894 84),Z6725,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2010 71),(R Z7276 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3589,(R Z5200 u26 26)⟩⟩,⟨⟨⟨Z265,(R (R Z5401 u26 26) u60 60),Z265,Z265⟩,⟨(R u84 Z1225 84),Z6858,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2431,(R (R Z7484 u108 108) u116 116),Z2431,Z2431⟩,Z4224⟩,⟨⟨(R Z487 u76 76),(R Z5579 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1614,Z6976,Z1614,Z1614⟩,⟨Z2842,Z7715,Z2842,Z2842⟩,(R Z4455 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5866 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,Z7185,Z1829,Z1829⟩,⟨Z3335,(R (R Z7849 u108 108) u116 116),Z3335,Z3335⟩,Z4925⟩,⟨⟨(R u84 Z998 84),Z6751,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2059,(R Z7310 u28 28),Z2059,Z2059⟩,Z3649,(R Z5266 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5330 u26 26) u42 42),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z6785,Z1070,Z1070⟩,⟨(R u121 Z2117 121),(R Z7381 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3800⟩,⟨⟨(R u71 Z326 71),(R (R Z5425 u50 50) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6894,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2489,Z7575,Z2489,Z2489⟩,(R (R Z4291 u26 26) u50 50)⟩,⟨⟨(R u12 Z561 12),(R Z5642 u50 50),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1700 65),Z7019,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7761 u28 28) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4624⟩,⟨⟨Z788,(R u58 Z6329 58),Z788,Z788⟩,⟨Z1879,Z7229,Z1879,Z1879⟩,Z3458,(R Z4985 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5351 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),(R Z6814 u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7430 u108 108),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3880⟩,⟨⟨(R u71 Z361 71),(R (R Z5488 u50 50) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1499 u125 125),Z6925,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,(R Z7614 u108 108),Z2613,Z2613⟩,(R Z4320 u91 91)⟩,⟨⟨Z649,(R Z5704 u117 117),Z649,Z649⟩,⟨Z1757,(R Z7058 u28 28),Z1757,Z1757⟩,⟨(R u121 Z3045 121),(R (R Z7792 u108 108) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4666 u60 60)⟩,⟨⟨(R u65 Z847 65),(R (R u58 Z6701 58) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,(R (R Z7253 u28 28) u108 108),Z1963,Z1963⟩,Z3530,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1175 71),(R Z6839 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7461,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4104⟩,⟨⟨(R u65 Z424 65),Z5514,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z6950,Z1566,Z1566⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),Z7653,(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,Z4404⟩,⟨⟨(R u94 Z686 94),(R (R Z5826 u50 50) u60 60),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1817 u107 107),Z7107,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3256,(R Z7827 u108 108),Z3256,Z3256⟩,(R Z4702 u60 60)⟩,⟨⟨(R u84 Z903 84),Z6733,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2018 71),(R Z7287 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3595,(R (R Z5206 u26 26) u60 60)⟩⟩,⟨⟨⟨Z271,(R (R Z5405 u26 26) u50 50),Z271,Z271⟩,⟨Z1232,Z6864,Z1232,Z1232⟩,⟨Z2443,Z7503,Z2443,Z2443⟩,(R Z4248 u60 60)⟩,⟨⟨Z491,Z5585,Z491,Z491⟩,⟨(R u94 Z1633 94),(R Z6982 u28 28),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2858,(R (R Z7728 u108 108) u116 116),Z2858,Z2858⟩,Z4468⟩,⟨⟨(R u71 Z733 71),(R Z5872 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,Z7193,Z1833,Z1833⟩,Z3352,(R (R Z4942 u26 26) u42 42)⟩,⟨⟨(R u84 Z1004 84),Z6755,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2067,Z7327,Z2067,Z2067⟩,Z3716,(R (R Z5301 u50 50) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5315 u26 26) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6762 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2073,Z7338,Z2073,Z2073⟩,Z3737⟩,⟨⟨Z297,(R (R Z5410 u26 26) u60 60),Z297,Z297⟩,⟨(R Z1282 u91 91),(R Z6870 u108 108),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2452 u107 107),Z7515,(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R Z4263 u26 26)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5615 u42 42) u60 60),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u94 Z1643 94),(R Z6992 u28 28),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2873 u117 117),(R Z7738 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4508 u60 60)⟩,⟨⟨(R u71 Z745 71),(R u58 Z6057 58),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,Z7201,Z1838,Z1838⟩,Z3376,(R Z4949 u26 26)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5338 u26 26) u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6793,Z1076,Z1076⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7401 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3823⟩,⟨⟨(R u71 Z331 71),(R Z5436 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6905,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2535 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4300 u26 26) u117 117)⟩,⟨⟨Z621,Z5651,Z621,Z621⟩,⟨Z1712,(R Z7031 u108 108),Z1712,Z1712⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7776,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4640⟩,⟨⟨(R Z805 u76 76),(R u58 Z6457 58),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1919,(R Z7236 u116 116),Z1919,Z1919⟩,Z3489,Z4990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5359 u26 26) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z6820,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7439,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3885⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5497 u50 50) u60 60) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6931,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2652,(R Z7630 u116 116),Z2652,Z2652⟩,(R (R Z4348 u50 50) u91 91)⟩,⟨⟨Z654,(R (R Z5741 u50 50) u60 60),Z654,Z654⟩,⟨Z1762,Z7070,Z1762,Z1762⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7799 u108 108),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R (R Z4679 u50 50) u117 117)⟩,⟨⟨(R u65 Z856 65),Z6717,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R Z7261 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3548,(R Z5049 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5394 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z6846 u28 28) u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2404,(R Z7472 u116 116),Z2404,Z2404⟩,Z4120⟩,⟨⟨Z436,Z5531,Z436,Z436⟩,⟨(R Z1600 u91 91),(R Z6961 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),Z7672,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,Z4422⟩,⟨⟨(R Z700 u110 110),(R Z5852 u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1822,(R Z7130 u28 28),Z1822,Z1822⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7832 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4719 u117 117)⟩,⟨⟨Z917,(R Z6738 u28 28),Z917,Z917⟩,⟨Z2030,Z7295,Z2030,Z2030⟩,Z3616,(R Z5221 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5321 u26 26) u50 50) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6775 u108 108),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2077,(R Z7359 u28 28),Z2077,Z2077⟩,Z3754⟩,⟨⟨(R u71 Z318 71),(R (R Z5414 u26 26) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1326 94),(R Z6878 u108 108),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2461,(R Z7530 u28 28),Z2461,Z2461⟩,(R (R Z4275 u26 26) u42 42)⟩,⟨⟨(R u12 Z548 12),Z5633,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1657 u128 128),(R (R Z6999 u28 28) u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2877 u117 117),(R (R Z7750 u28 28) u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4548 u60 60)⟩,⟨⟨(R u71 Z751 71),(R (R u58 Z6085 58) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,(R Z7213 u116 116),Z1857,Z1857⟩,Z3386,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5344 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z6802 u108 108),Z1088,Z1088⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7409 u116 116),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3830⟩,⟨⟨(R u7 Z336 7),(R (R Z5452 u60 60) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6916,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7598,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4308 u26 26) u60 60)⟩,⟨⟨Z635,(R (R Z5670 u42 42) u60 60),Z635,Z635⟩,⟨Z1746,Z7042,Z1746,Z1746⟩,⟨(R u121 Z2955 121),(R Z7780 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4651 u50 50)⟩,⟨⟨(R Z809 u76 76),(R (R u58 (R Z6553 u28 28) 58) u108 108),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1923 u117 117),(R Z7244 u108 108),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3501,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5370 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6829 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z7444 u28 28),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z4056⟩,⟨⟨(R u71 Z370 71),(R Z5502 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6936 u28 28),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2660 u116 116),Z7636,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4364 u60 60) u91 91)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5766 u42 42) u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u43 Z1773 43),Z7074,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z3231,(R (R Z7813 u108 108) u116 116),Z3231,Z3231⟩,(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z6721 u28 28),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1995 7),(R Z7268 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3575,(R (R Z5193 u26 26) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5398 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1219 84),(R Z6852 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2425,(R Z7481 u116 116),Z2425,Z2425⟩,Z4200⟩,⟨⟨Z484,Z5571,Z484,Z484⟩,⟨(R Z1604 u91 91),(R Z6972 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2827,(R Z7701 u108 108),Z2827,Z2827⟩,Z4443⟩,⟨⟨(R u7 Z714 7),(R Z5861 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,(R (R Z7168 u108 108) u116 116),Z1826,Z1826⟩,⟨Z3322,(R Z7843 u108 108),Z3322,Z3322⟩,Z4728⟩,⟨⟨(R u84 Z950 84),Z6748,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2047,Z7299,Z2047,Z2047⟩,Z3620,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5325 u26 26) u60 60) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z6782,Z1044,Z1044⟩,⟨Z2081,(R Z7368 u116 116),Z2081,Z2081⟩,Z3763⟩,⟨⟨(R u71 Z322 71),(R Z5419 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z6883 u116 116),Z1358,Z1358⟩,⟨(R (R Z2477 u46 46) u64 64),Z7569,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4286 u26 26)⟩,⟨⟨(R u12 Z555 12),Z5637,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),(R Z7007 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2888,(R (R Z7755 u28 28) u108 108),Z2888,Z2888⟩,(R (R Z4584 u42 42) u60 60)⟩,⟨⟨Z774,(R u58 Z6209 58),Z774,Z774⟩,⟨(R (R Z1869 u108 108) u116 116),Z7226,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3451,Z4967⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5348 u26 26) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1113 94),Z6809,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u43 Z2207 43),Z7423,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3866⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5471 u42 42) u60 60) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1476 94),(R Z6922 u28 28),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7603 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4315 u91 91)⟩,⟨⟨Z644,(R Z5698 u117 117),Z644,Z644⟩,⟨Z1753,Z7050,Z1753,Z1753⟩,⟨(R u121 Z2962 121),(R Z7787 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u65 Z840 65),(R u58 Z6597 58),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,(R Z7248 u28 28),Z1951,Z1951⟩,Z3519,(R Z5034 u60 60)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5376 u26 26) u42 42) u50 50),Z141,Z141⟩,⟨(R u71 Z1171 71),Z6834,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,(R Z7457 u108 108),Z2339,Z2339⟩,Z4091⟩,⟨⟨(R u65 Z418 65),(R (R Z5508 u60 60) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z6942 u108 108),Z1554,Z1554⟩,⟨(R Z2664 u116 116),(R Z7645 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4372⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5784 u42 42) u60 60) u117 117),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1814,Z7083,Z1814,Z1814⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7823 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4695 u117 117)⟩,⟨⟨Z897,(R Z6727 u108 108),Z897,Z897⟩,⟨(R u71 Z2012 71),Z7277,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3591,(R Z5201 u26 26)⟩⟩,⟨⟨⟨Z267,(R Z5402 u26 26),Z267,Z267⟩,⟨(R u84 Z1226 84),(R Z6859 u108 108),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2435,(R Z7488 u116 116),Z2435,Z2435⟩,Z4227⟩,⟨⟨(R Z488 u76 76),Z5580,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6978 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2843,(R Z7716 u116 116),Z2843,Z2843⟩,(R Z4456 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5868 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z7186 u116 116),Z1830,Z1830⟩,⟨Z3339,(R Z7850 u108 108),Z3339,Z3339⟩,Z4930⟩,⟨⟨(R u84 Z999 84),Z6752,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2061,Z7321,Z2061,Z2061⟩,Z3670,(R (R Z5275 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5332 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),Z6786,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z7393 u108 108) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3803⟩,⟨⟨(R u71 Z327 71),(R Z5426 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z6897 u108 108),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7577,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,(R Z4294 u26 26)⟩,⟨⟨(R u12 Z564 12),(R Z5645 u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1701 65),(R Z7020 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7763 u28 28) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4628 u50 50)⟩,⟨⟨Z794,(R (R u58 Z6333 58) u108 108),Z794,Z794⟩,⟨Z1893,Z7231,Z1893,Z1893⟩,Z3470,Z4986⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5352 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z6816 u116 116),Z1129,Z1129⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7432 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3881⟩,⟨⟨(R u71 Z362 71),(R Z5493 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6926,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2619,Z7615,Z2619,Z2619⟩,(R Z4322 u91 91)⟩,⟨⟨Z650,(R Z5705 u60 60),Z650,Z650⟩,⟨Z1758,Z7061,Z1758,Z1758⟩,⟨(R u121 Z3046 121),(R Z7794 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4668 u60 60)⟩,⟨⟨(R u65 Z849 65),Z6713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7254 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3531,Z5039⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5381 u26 26) u42 42),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,(R Z6841 u28 28),Z1182,Z1182⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7466 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z427 65),(R Z5515 u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,Z6952,Z1583,Z1583⟩,⟨Z2735,Z7654,Z2735,Z2735⟩,(R Z4407 u117 117)⟩,⟨⟨Z689,(R Z5835 u60 60),Z689,Z689⟩,⟨Z1818,(R Z7114 u108 108),Z1818,Z1818⟩,⟨Z3257,(R (R Z7828 u108 108) u116 116),Z3257,Z3257⟩,(R Z4704 u60 60)⟩,⟨⟨(R u84 Z904 84),Z6734,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2019 71),(R (R Z7288 u108 108) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3596,(R Z5207 u26 26)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5406 u26 26) u50 50) u60 60),Z292,Z292⟩,⟨(R u121 Z1270 121),(R Z6865 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2448 u107 107),Z7505,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z4251⟩,⟨⟨(R Z492 u76 76),(R Z5586 u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1634 94),Z6983,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2859,(R Z7729 u108 108),Z2859,Z2859⟩,(R Z4474 u42 42)⟩,⟨⟨(R u71 Z736 71),(R u58 Z5977 58),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,Z7195,Z1834,Z1834⟩,Z3353,(R Z4944 u26 26)⟩,⟨⟨(R u84 Z1007 84),Z6757,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2068,Z7329,Z2068,Z2068⟩,Z3719,(R Z5305 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5317 u26 26) u42 42) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6764,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2074,Z7340,Z2074,Z2074⟩,Z3738⟩,⟨⟨Z298,(R Z5411 u26 26),Z298,Z298⟩,⟨(R u94 Z1320 94),(R Z6872 u116 116),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2453 u107 107),(R Z7518 u108 108),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z4266 u26 26)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5616 u42 42),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1644 94),(R Z6994 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2874 u117 117),(R (R Z7739 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4510⟩,⟨⟨(R u71 Z746 71),(R u58 (R Z6061 u28 28) 58),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1845,Z7203,Z1845,Z1845⟩,Z3382,(R (R Z4950 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5339 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z6794,Z1077,Z1077⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7402,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3826⟩,⟨⟨(R u71 Z332 71),(R (R Z5437 u50 50) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,Z6906,Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z7594 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4303 u26 26)⟩,⟨⟨Z625,(R Z5652 u60 60),Z625,Z625⟩,⟨Z1740,Z7035,Z1740,Z1740⟩,⟨(R (R Z2928 u118 118) u128 128),Z7777,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4644 u60 60)⟩,⟨⟨(R Z806 u76 76),(R u58 Z6497 58),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1920 u117 117),(R Z7238 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3491,Z4991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5360 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6822,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z7440 u108 108),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3886⟩,⟨⟨(R u71 Z367 71),(R (R Z5498 u50 50) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6932,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2656,Z7631,Z2656,Z2656⟩,(R Z4352 u91 91)⟩,⟨⟨Z657,(R (R Z5748 u60 60) u117 117),Z657,Z657⟩,⟨Z1763,Z7071,Z1763,Z1763⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7801 u116 116),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,(R (R Z4680 u50 50) u117 117)⟩,⟨⟨Z859,Z6718,Z859,Z859⟩,⟨(R u7 Z1986 7),Z7262,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3550,(R (R Z5052 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5395 u26 26) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1213 84),Z6849,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2407 43),Z7473,(R u43 Z2407 43),(R u43 Z2407 43)⟩,(R Z4191 u26 26)⟩,⟨⟨Z440,(R Z5540 u60 60),Z440,Z440⟩,⟨(R Z1601 u91 91),Z6962,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2745 u49 49) u61 61),(R Z7688 u28 28),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,(R Z4430 u42 42)⟩,⟨⟨(R u7 Z707 7),(R (R Z5855 u50 50) u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,(R (R Z7133 u28 28) u108 108),Z1823,Z1823⟩,⟨(R Z3263 u125 125),(R (R Z7838 u108 108) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4720 u117 117)⟩,⟨⟨(R Z940 u20 20),Z6741,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2041,Z7296,Z2041,Z2041⟩,Z3617,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5322 u26 26) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z6777 u116 116),Z1032,Z1032⟩,⟨Z2078,Z7363,Z2078,Z2078⟩,Z3758⟩,⟨⟨(R u71 Z319 71),(R (R Z5415 u26 26) u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1328,(R (R Z6879 u108 108) u116 116),Z1328,Z1328⟩,⟨Z2463,(R Z7535 u108 108),Z2463,Z2463⟩,(R (R Z4276 u26 26) u42 42)⟩,⟨⟨(R u12 Z550 12),(R Z5634 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1672 1),(R Z7000 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2878,(R (R Z7752 u28 28) u116 116),Z2878,Z2878⟩,(R (R Z4576 u42 42) u117 117)⟩,⟨⟨Z758,(R u58 Z6089 58),Z758,Z758⟩,⟨(R (R Z1865 u108 108) u116 116),Z7218,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3390,(R (R Z4964 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5345 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6804 u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u43 Z2194 43),Z7416,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3832⟩,⟨⟨(R u7 Z337 7),(R Z5453 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6919,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,Z7599,Z2596,Z2596⟩,(R Z4310 u26 26)⟩,⟨⟨Z637,(R Z5685 u60 60),Z637,Z637⟩,⟨Z1749,(R Z7043 u28 28),Z1749,Z1749⟩,⟨(R u121 Z2956 121),Z7781,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4652 u50 50)⟩,⟨⟨(R Z810 u76 76),(R u58 (R Z6565 u28 28) 58),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1924,Z7245,Z1924,Z1924⟩,Z3505,(R Z5000 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5371 u26 26) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z6830,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,(R (R Z7449 u28 28) u108 108),Z2332,Z2332⟩,(R Z4059 u26 26)⟩,⟨⟨Z387,(R (R (R Z5504 u60 60) u91 91) u117 117),Z387,Z387⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6938,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2661 u116 116),(R Z7639 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4367 u91 91)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5772 u42 42) u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,Z7075,Z1788,Z1788⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7819 u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,(R Z4690 u50 50)⟩,⟨⟨(R u84 Z891 84),Z6722,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1996 7),(R Z7270 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3578,(R Z5196 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5399 u26 26) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),Z6855,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2429,Z7482,Z2429,Z2429⟩,Z4204⟩,⟨⟨Z485,(R (R Z5575 u50 50) u60 60),Z485,Z485⟩,⟨(R Z1605 u91 91),Z6973,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2830,Z7712,Z2830,Z2830⟩,(R Z4446 u50 50)⟩,⟨⟨(R u7 Z716 7),(R (R Z5862 u50 50) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z7179,Z1827,Z1827⟩,⟨Z3326,(R (R Z7844 u108 108) u116 116),Z3326,Z3326⟩,(R Z4732 u60 60)⟩,⟨⟨(R Z969 u91 91),Z6749,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2055,Z7300,Z2055,Z2055⟩,Z3642,(R Z5245 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5326 u26 26) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z6783 u28 28),Z1046,Z1046⟩,⟨Z2082,(R Z7379 u108 108),Z2082,Z2082⟩,Z3764⟩,⟨⟨(R u71 Z324 71),(R (R Z5421 u42 42) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1362 u25 25) u28 28),Z6884,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R Z2479 u64 64),Z7571,(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z4287 u26 26)⟩,⟨⟨(R u12 Z557 12),(R Z5640 u50 50),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1695 65),Z7016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2897,(R (R Z7757 u28 28) u116 116),Z2897,Z2897⟩,(R Z4586 u42 42)⟩,⟨⟨(R u12 Z777 12),(R u58 Z6245 58),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1870 u108 108) u116 116),Z7227,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3452,(R Z4977 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5349 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6811,Z1114,Z1114⟩,⟨(R (R u43 (R Z2212 u41 41) 43) u59 59),Z7425,(R (R u43 (R Z2212 u41 41) 43) u59 59),(R (R u43 (R Z2212 u41 41) 43) u59 59)⟩,Z3868⟩,⟨⟨(R u7 Z343 7),(R (R Z5472 u42 42) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1479 94),Z6923,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7604,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4316 u91 91)⟩,⟨⟨Z646,Z5701,Z646,Z646⟩,⟨Z1755,(R Z7051 u116 116),Z1755,Z1755⟩,⟨(R u121 Z2963 121),Z7788,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4664⟩,⟨⟨(R u65 Z843 65),(R u58 Z6661 58),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z7250 u28 28),Z1954,Z1954⟩,Z3521,(R Z5036 u50 50)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5377 u26 26) u42 42),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),(R Z6835 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7458,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4095⟩,⟨⟨(R u65 Z421 65),Z5509,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z6943,Z1557,Z1557⟩,⟨Z2672,(R (R Z7648 u28 28) u108 108),Z2672,Z2672⟩,Z4392⟩,⟨⟨Z683,(R (R Z5786 u42 42) u60 60),Z683,Z683⟩,⟨(R Z1815 u107 107),Z7084,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3254,(R Z7825 u116 116),Z3254,Z3254⟩,(R Z4696 u117 117)⟩,⟨⟨(R u84 Z901 84),Z6731,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2013 71),(R Z7283 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3593,(R (R Z5202 u26 26) u50 50)⟩⟩,⟨⟨⟨Z268,(R (R Z5403 u26 26) u50 50),Z268,Z268⟩,⟨(R u84 Z1227 84),(R Z6861 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2437,Z7492,Z2437,Z2437⟩,Z4236⟩,⟨⟨(R Z489 u76 76),(R (R Z5582 u60 60) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6979,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2856,Z7717,Z2856,Z2856⟩,(R Z4464 u60 60)⟩,⟨⟨(R u7 Z723 7),(R (R Z5869 u60 60) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z7191,Z1831,Z1831⟩,⟨Z3341,(R (R Z7851 u108 108) u116 116),Z3341,Z3341⟩,(R Z4935 u60 60)⟩,⟨⟨(R u84 Z1001 84),Z6753,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2062,Z7323,Z2062,Z2062⟩,Z3675,(R Z5290 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5333 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1073 u117 117),Z6788,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2126 121),Z7396,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3806⟩,⟨⟨(R u71 Z328 71),(R (R Z5429 u60 60) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1431 84),Z6901,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7582,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,(R Z4295 u26 26)⟩,⟨⟨Z599,Z5646,Z599,Z599⟩,⟨(R u65 Z1703 65),Z7021,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4632⟩,⟨⟨Z799,(R u58 Z6337 58),Z799,Z799⟩,⟨Z1898,Z7232,Z1898,Z1898⟩,Z3471,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5356 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z6817,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2260 12),(R Z7434 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3882⟩,⟨⟨(R u71 Z363 71),(R (R Z5494 u50 50) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6928 u108 108),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2620,Z7617,Z2620,Z2620⟩,(R Z4340 u91 91)⟩,⟨⟨Z651,(R (R Z5715 u42 42) u60 60),Z651,Z651⟩,⟨Z1759,(R Z7064 u108 108),Z1759,Z1759⟩,⟨(R u121 Z3055 121),Z7795,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4671⟩,⟨⟨(R u65 Z851 65),Z6714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7255 u28 28) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3545,(R Z5040 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z5390 u26 26),Z194,Z194⟩,⟨Z1197,(R Z6843 u28 28),Z1197,Z1197⟩,⟨(R Z2347 u125 125),Z7468,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z428 65),Z5516,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1588,(R Z6955 u108 108),Z1588,Z1588⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z7658 u116 116),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,(R Z4416 u60 60)⟩,⟨⟨(R u94 Z690 94),(R Z5837 u60 60),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1819,(R Z7116 u116 116),Z1819,Z1819⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7829 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4708⟩,⟨⟨(R u84 Z905 84),Z6735,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2021 71),(R Z7289 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3613,(R Z5208 u91 91)⟩⟩,⟨⟨⟨Z294,(R (R Z5407 u26 26) u50 50),Z294,Z294⟩,⟨(R u121 Z1271 121),Z6866,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2449 u107 107),(R Z7508 u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4252⟩,⟨⟨Z493,(R Z5588 u42 42),Z493,Z493⟩,⟨(R u94 Z1635 94),Z6985,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2860,(R Z7734 u28 28),Z2860,Z2860⟩,Z4486⟩,⟨⟨(R u71 Z739 71),(R u58 Z6001 58),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1835,(R Z7198 u108 108),Z1835,Z1835⟩,Z3355,(R Z4945 u26 26)⟩,⟨⟨(R u84 Z1008 84),Z6758,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2070,(R Z7333 u28 28),Z2070,Z2070⟩,Z3722,(R Z5310 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5319 u26 26) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6770,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2075,Z7342,Z2075,Z2075⟩,Z3739⟩,⟨⟨(R u7 Z314 7),(R (R Z5412 u26 26) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1322,(R Z6874 u108 108),Z1322,Z1322⟩,⟨Z2454,(R Z7520 u116 116),Z2454,Z2454⟩,(R Z4267 u26 26)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5630 u60 60),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1646 94),(R Z6996 u28 28),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2875 u117 117),(R Z7740 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4532 u50 50)⟩,⟨⟨(R u71 Z748 71),(R u58 Z6073 58),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,Z7204,Z1848,Z1848⟩,Z3384,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5340 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z6795,Z1079,Z1079⟩,⟨(R (R Z2186 u108 108) u122 122),Z7404,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3827⟩,⟨⟨(R u71 Z333 71),(R Z5438 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z6907 u28 28),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨Z629,(R Z5661 u60 60),Z629,Z629⟩,⟨Z1743,Z7037,Z1743,Z1743⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7778 u108 108),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4647⟩,⟨⟨(R Z807 u76 76),(R u58 Z6513 58),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1921 u117 117),Z7241,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3498,(R Z4992 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5361 u26 26) u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6825 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7442 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3907⟩,⟨⟨(R u71 Z368 71),(R Z5500 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6934,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2657,(R Z7633 u28 28),Z2657,Z2657⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨Z663,(R Z5750 u60 60),Z663,Z663⟩,⟨Z1764,(R Z7072 u28 28),Z1764,Z1764⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7808 u108 108),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,(R Z4682 u50 50)⟩,⟨⟨Z864,Z6719,Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7263 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3572,(R Z5054 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5396 u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1215 84),Z6850,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2412 43),(R Z7475 u108 108),(R u43 Z2412 43),(R u43 Z2412 43)⟩,(R Z4192 u26 26)⟩,⟨⟨Z473,(R (R Z5549 u42 42) u60 60),Z473,Z473⟩,⟨(R Z1602 u91 91),Z6965,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2825,(R Z7692 u28 28),Z2825,Z2825⟩,Z4439⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z7154 u108 108),Z1824,Z1824⟩,⟨Z3318,Z7841,Z3318,Z3318⟩,(R Z4724 u60 60)⟩,⟨⟨(R u84 Z944 84),(R Z6744 u108 108),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2042,(R Z7297 u28 28),Z2042,Z2042⟩,Z3618,(R Z5233 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5323 u26 26) u91 91) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z6779,Z1038,Z1038⟩,⟨Z2079,Z7364,Z2079,Z2079⟩,Z3759⟩,⟨⟨(R u71 Z320 71),(R Z5416 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1331 94),(R Z6880 u108 108),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2472,(R Z7537 u116 116),Z2472,Z2472⟩,(R Z4283 u26 26)⟩,⟨⟨(R u12 Z551 12),Z5635,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1689 65),Z7002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2884,(R Z7753 u28 28),Z2884,Z2884⟩,(R Z4578 u42 42)⟩,⟨⟨(R u12 Z770 12),(R u58 Z6173 58),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1867 u116 116),Z7220,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3443,(R Z4965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5346 u26 26) u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6806,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u43 Z2196 43),Z7418,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3854⟩,⟨⟨(R u7 Z338 7),(R (R Z5462 u60 60) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6920,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7601 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4311 u26 26)⟩,⟨⟨Z638,(R Z5691 u60 60),Z638,Z638⟩,⟨Z1750,Z7044,Z1750,Z1750⟩,⟨(R u121 Z2957 121),(R Z7783 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4654⟩,⟨⟨(R u1 Z814 1),(R u58 Z6577 58),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z7246 u116 116),Z1928,Z1928⟩,Z3506,(R Z5010 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5374 u26 26) u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z6832,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,(R Z7450 u28 28),Z2334,Z2334⟩,(R Z4064 u91 91)⟩,⟨⟨(R u1 Z398 1),(R (R Z5506 u60 60) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1547 94),Z6939,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2662 u116 116),(R Z7641 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4368 u91 91)⟩,⟨⟨Z679,(R (R (R Z5777 u42 42) u50 50) u60 60),Z679,Z679⟩,⟨Z1794,(R Z7078 u108 108),Z1794,Z1794⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7821 u116 116),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,(R Z4691 u50 50)⟩,⟨⟨(R u84 Z892 84),Z6724,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2007 71),(R Z7274 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3579,(R (R Z5198 u26 26) u42 42)⟩⟩,⟨⟨⟨Z247,(R Z5400 u26 26),Z247,Z247⟩,⟨(R u84 Z1221 84),Z6856,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2430,(R Z7483 u108 108),Z2430,Z2430⟩,(R Z4214 u42 42)⟩,⟨⟨Z486,(R Z5576 u50 50),Z486,Z486⟩,⟨Z1606,Z6975,Z1606,Z1606⟩,⟨Z2836,(R Z7714 u108 108),Z2836,Z2836⟩,Z4452⟩,⟨⟨(R u7 Z719 7),(R (R Z5864 u60 60) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z7184 u108 108),Z1828,Z1828⟩,⟨Z3333,(R Z7845 u108 108),Z3333,Z3333⟩,Z4924⟩,⟨⟨(R u84 Z997 84),Z6750,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2058,(R Z7303 u108 108),Z2058,Z2058⟩,Z3645,Z5246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5327 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1060,Z6784,Z1060,Z1060⟩,⟨(R u121 Z2115 121),Z7380,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3795⟩,⟨⟨(R u71 Z325 71),(R Z5424 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6891 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7572,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4288 u26 26)⟩,⟨⟨(R u12 Z559 12),(R (R Z5641 u50 50) u60 60),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1698 65),(R Z7018 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7759 u28 28) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4588 u42 42)⟩,⟨⟨Z782,(R u58 Z6313 58),Z782,Z782⟩,⟨Z1871,(R Z7228 u28 28),Z1871,Z1871⟩,Z3456,Z4978⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5350 u26 26) u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1119 94),Z6812,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u43 Z2247 43),Z7427,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3875⟩,⟨⟨(R u7 Z344 7),(R (R Z5482 u50 50) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1481 94),Z6924,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7612,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4319 u91 91)⟩,⟨⟨Z647,(R (R Z5703 u60 60) u117 117),Z647,Z647⟩,⟨Z1756,Z7052,Z1756,Z1756⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7791 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4665 u60 60)⟩,⟨⟨(R u65 Z845 65),(R (R u58 Z6673 58) u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R Z7252 u28 28),Z1957,Z1957⟩,Z3528,Z5037⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5379 u26 26) u42 42),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1174 71),(R Z6837 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7459 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z4099 u50 50)⟩,⟨⟨(R u65 Z422 65),(R Z5511 u42 42),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,(R Z6944 u116 116),Z1560,Z1560⟩,⟨(R (R Z2691 u20 20) u60 60),(R (R Z7650 u28 28) u116 116),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,Z4403⟩,⟨⟨(R u94 Z684 94),(R Z5821 u60 60),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1816 u107 107),(R Z7093 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3255,Z7826,Z3255,Z3255⟩,Z4700⟩,⟨⟨(R u84 Z902 84),Z6732,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2016 71),(R Z7285 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3594,(R (R Z5204 u26 26) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5404 u26 26) u50 50) u117 117),Z270,Z270⟩,⟨Z1228,Z6863,Z1228,Z1228⟩,⟨Z2441,(R Z7502 u28 28),Z2441,Z2441⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z490 u76 76),(R Z5584 u60 60),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6980 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2857,(R Z7723 u108 108),Z2857,Z2857⟩,Z4467⟩,⟨⟨(R u7 Z725 7),(R (R Z5871 u60 60) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,(R Z7192 u28 28),Z1832,Z1832⟩,⟨Z3351,(R Z7852 u116 116),Z3351,Z3351⟩,(R Z4940 u26 26)⟩,⟨⟨(R u84 Z1002 84),(R Z6754 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2064,Z7325,Z2064,Z2064⟩,Z3691,(R Z5296 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5334 u26 26) u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u117 117),(R Z6789 u108 108),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2128 121),Z7399,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3808⟩,⟨⟨(R u71 Z329 71),(R Z5431 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1435 84),Z6902,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7588 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4296 u26 26)⟩,⟨⟨Z609,(R (R Z5648 u60 60) u117 117),Z609,Z609⟩,⟨(R u65 Z1704 65),Z7024,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2914,(R Z7767 u28 28),Z2914,Z2914⟩,(R Z4635 u117 117)⟩,⟨⟨Z800,(R (R u58 Z6341 58) u116 116),Z800,Z800⟩,⟨Z1899,(R Z7234 u108 108),Z1899,Z1899⟩,Z3472,Z4988⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5357 u26 26) u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z6818,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,Z7435,Z2295,Z2295⟩,Z3883⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5495 u50 50) u91 91) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6929,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2623,(R Z7621 u116 116),Z2623,Z2623⟩,(R Z4342 u91 91)⟩,⟨⟨Z652,(R Z5730 u60 60),Z652,Z652⟩,⟨Z1760,Z7065,Z1760,Z1760⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7796 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,Z4672⟩,⟨⟨(R u65 Z853 65),Z6715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7256 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3546,Z5041⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5391 u26 26) u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z6844 u28 28) u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2401,Z7469,Z2401,Z2401⟩,Z4111⟩,⟨⟨(R u65 Z430 65),(R Z5519 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1589,(R Z6957 u116 116),Z1589,Z1589⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7659,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,Z4419⟩,⟨⟨(R u94 Z692 94),(R (R Z5841 u50 50) u60 60),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1820,(R Z7126 u116 116),Z1820,Z1820⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7830 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4712 u117 117)⟩,⟨⟨(R u84 Z906 84),Z6736,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2022 71),(R Z7292 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3614,(R Z5209 u91 91)⟩⟩,⟨⟨⟨Z295,(R (R Z5408 u26 26) u117 117),Z295,Z295⟩,⟨(R u121 Z1279 121),(R Z6867 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2450 u107 107),(R Z7510 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R (R Z4255 u26 26) u91 91)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5597,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1637,(R Z6988 u108 108),Z1637,Z1637⟩,⟨Z2868,(R Z7736 u28 28),Z2868,Z2868⟩,Z4494⟩,⟨⟨(R u71 Z740 71),(R u58 Z6029 58),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1836,Z7199,Z1836,Z1836⟩,Z3359,(R (R Z4946 u26 26) u50 50)⟩,⟨⟨(R u84 Z1010 84),(R Z6760 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2071,Z7334,Z2071,Z2071⟩,Z3733,(R Z5312 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20960 ok20960)
