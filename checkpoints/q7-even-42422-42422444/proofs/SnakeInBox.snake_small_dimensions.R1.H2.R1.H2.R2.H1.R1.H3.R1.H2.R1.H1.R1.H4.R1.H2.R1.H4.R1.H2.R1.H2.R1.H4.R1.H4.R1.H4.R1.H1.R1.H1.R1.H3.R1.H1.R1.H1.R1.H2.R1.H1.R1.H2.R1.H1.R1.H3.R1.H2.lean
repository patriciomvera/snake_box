import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25232 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102265050841116) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 15435874390) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 972878685722574886) (lf 15503843527) (lf 15503843527)) (lf 1080995317913600174)) (node (node (lf 112711552835717) (lf 125355869110316) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 134700106858516) (lf 7449485359) (lf 7449485359)) (lf 16174915729) (lf 2007277)) (node (node (lf 117110136283283) (lf 112162400469046) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 134704670638122) (lf 30239992635415) (lf 30239992635415)) (lf 1810645) (lf 3162431)) (node (node (lf 720662262378037388) (lf 125357211287616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 999903577189629960) (lf 105015911309487) (lf 105015911309487)) (lf 61029942616103) (lf 12482723851))) (node (node (node (lf 1597575) (lf 1035913683047989276) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 131956428636256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198019) (lf 108864000032838) (lf 13893198019) (lf 13893198019)) (lf 1153054011731837104)) (node (node (lf 1695889) (lf 7822338320538517733428) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 1103489670912180246) (lf 62126769446957) (lf 62126769446957)) (lf 48933972369429) (lf 3178761)) (node (node (lf 10671546515) (lf 8855446061760190873654) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 134703731900490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321375) (lf 3342667)) (node (node (lf 10805829787) (lf 123158993305676) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 666609717644263436) (lf 141300197744801) (lf 141300197744801)) (lf 66527500755045) (lf 125351037157387))) (node (node (node (lf 13221601413) (lf 9150666010240467468316) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275492) (lf 134700106678280) (lf 101166882275492) (lf 101166882275492)) (lf 121509793849485) (lf 1859763)) (node (node (lf 11879456909) (lf 1080962874132316212) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1103486373048336416) (lf 16174686353) (lf 16174686353)) (lf 52232775720983) (lf 3195157)) (node (node (lf 118757994446996) (lf 954865381355978810) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953526453) (lf 1103500669249847366) (lf 12953526453) (lf 12953526453)) (lf 9445746397716005191840) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 1080980466318360660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 7010438369321756573716) (lf 14161600707) (lf 14161600707)) (lf 130857723322570) (lf 1080990363466727526))) (node (node (node (lf 145136138895364) (lf 105564659515436) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055082509) (lf 134706147213320) (lf 26941055082509) (lf 26941055082509)) (lf 1827023) (lf 16577781943)) (node (node (lf 12013756563) (lf 128654940913716) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 134701181108260) (lf 12550824083) (lf 12550824083)) (lf 1777877) (lf 3227941)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 12752216242) (lf 792710503452475400) (lf 12752216242) (lf 12752216242)) (lf 57731139264549) (lf 1080962875676033076)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 972862187813290010) (lf 125908377182403) (lf 125908377182403)) (lf 61030076833839) (lf 9150359765465805717532)))) (node (node (node (node (lf 286731) (lf 8633995046589074866204) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1117024657037197398) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253893) (lf 7969849215037097885734) (lf 14564253893) (lf 14564253893)) (lf 62129856913457)) (node (node (lf 918828891648401540) (lf 9150666019036560490540) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243495) (lf 1103489670777962516) (lf 4228243495) (lf 4228243495)) (lf 16175079569) (lf 17249018097)) (node (node (lf 12147925125) (lf 8634031089679745056822) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 134702523875376) (lf 101717107957927) (lf 101717107957927)) (lf 15101305037) (lf 3350935)) (node (node (lf 990879889489035404) (lf 9150666030031676768320) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 864796144299327646) (lf 5903624713299868942348) (lf 864796144299327646) (lf 864796144299327646)) (lf 131407143526567) (lf 1053954470104891403))) (node (node (node (lf 873787397950718084) (lf 10469687324) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 9150639028225121796196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576194228418) (lf 122058139566174) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 811091)) (node (node (lf 1433759) (lf 8855355988668131672116) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1103469879971020826) (lf 11879702701) (lf 11879702701)) (lf 48384216547348) (lf 3293449)) (node (node (lf 819742003734659206) (lf 8855464076158700388406) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 134706147819630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510329944) (lf 3162463)) (node (node (lf 10671579287) (lf 9150611993433217990732) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231119008) (lf 7231844329804901122060) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1621361843598311524) (lf 136347495612427))) (node (node (node (lf 882795696851353733) (lf 8412526040109193527340) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12349472934) (lf 134701180551176) (lf 12349472934) (lf 12349472934)) (lf 14832738445) (lf 2007269)) (node (node (lf 1450129) (lf 8486511179185817124916) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 1103500666699710496) (lf 3959857203) (lf 3959857203)) (lf 4353827965996922093590) (lf 3277079)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 1103500669518282826) (lf 1581241) (lf 1581241)) (lf 6778806339) (lf 1116978478555529244)) (node (node (lf 123705863954589) (lf 8855446078252865290324) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 8191048005539336503318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906726117) (lf 15704342539))) (node (node (node (lf 352267) (lf 954857684774584364) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 1103472078054785036) (lf 26391299260428) (lf 26391299260428)) (lf 16040714443) (lf 66528373178456)) (node (node (lf 29139004465171) (lf 7822257256844736544822) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179428) (lf 134702523793446) (lf 3557179428) (lf 3557179428)) (lf 2040025) (lf 3260711)) (node (node (lf 18143888187405) (lf 8265096213702441074752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 891795194289242120) (lf 1564735) (lf 1564735)) (lf 57181383442468) (lf 12080021515)) (node (node (lf 3422871587) (lf 1026943867054456918) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 8191210137324945391642) (lf 14295801989) (lf 14295801989)) (lf 13503521126143398363182) (lf 8855247889082935050268)))) (node (node (node (node (lf 548899) (lf 954848888681562140) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 8855464099248444571744) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 891817184522125354) (lf 1663051) (lf 1663051)) (lf 7584153648)) (node (node (lf 647185) (lf 7822239241346715402292) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 134700107366420) (lf 12819243183) (lf 12819243183)) (lf 5839151171) (lf 17248952513)) (node (node (lf 117110136348821) (lf 1026920777310191670) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 1103492971191943216) (lf 135802102669479) (lf 135802102669479)) (lf 14832738461) (lf 3227975)) (node (node (lf 4228128799) (lf 8855392030659290234956) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 6493920523659648335884) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 1026937272333533268))) (node (node (node (lf 2483101701) (lf 8634103132980131954716) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 136354743648356) (lf 15503581351) (lf 15503581351)) (node (lf 5167988748) (lf 8191246185913173721150) (lf 5167988748) (lf 5167988748)) (lf 2023669)) (node (node (lf 1187857) (lf 8265096207105371308084) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 1103490770692259866) (lf 12953460909) (lf 12953460909)) (lf 119311307415701) (lf 3244301)) (node (node (lf 12416458903) (lf 9150620988537844842550) (lf 12416458903) (lf 12416458903)) (node (lf 136901614297269) (lf 1103503967247908926) (lf 136901614297269) (lf 136901614297269)) (lf 15101321433) (lf 3342697)) (node (node (lf 14966579351) (lf 126457528238156) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 101164465340428) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 1117015861950873696))) (node (node (node (lf 319495) (lf 7822239236948668891180) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 16443179016) (lf 58827831877675) (lf 58827831877675)) (lf 5302214727) (lf 8121147495)) (node (node (lf 1812127763) (lf 8486529193584326639668) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 1103478676735262756) (lf 12282405043) (lf 12282405043)) (lf 66526963769431) (lf 3195163)) (node (node (lf 10671595675) (lf 12482953274) (lf 10671595675) (lf 10671595675)) (node (lf 1531963) (lf 134704670769240) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 1053936877918584843)) (node (node (lf 12953329821) (lf 8855464092651374805076) (lf 12953329821) (lf 12953329821)) (node (lf 55530505150469) (lf 972878684648833046) (lf 55530505150469) (lf 55530505150469)) (lf 16175177933) (lf 16643981323))) (node (node (node (lf 42334217805837) (lf 1026915279752052780) (lf 42334217805837) (lf 42334217805837)) (node (lf 129754184655012) (lf 1103489670241091596) (lf 129754184655012) (lf 129754184655012)) (lf 1695949) (lf 1153058410315284696)) (node (node (lf 10182836931262867980292) (lf 7822284278442500816950) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 1103500667102363686) (lf 99517816152213) (lf 99517816152213)) (lf 14966939803) (lf 3195179)) (node (node (lf 17594132365324) (lf 1008911876090413120) (lf 17594132365324) (lf 17594132365324)) (node (lf 96111964126363120197550110) (lf 96760244813832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1099008066820260036) (lf 100064618528822)) (node (node (lf 15235063971) (lf 1117015860944044118) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 855785095276511268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192090799) (lf 7822239228152575868956)))) (node (node (node (node (lf 1335429) (lf 9150539909450900865052) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 9150621011627589025888) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 909831590682116158) (lf 129206509478091) (lf 129206509478091)) (lf 141303419363505)) (node (node (lf 81605370723245044590002182) (lf 100067638165556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 134700241076246) (lf 16040583343) (lf 16040583343)) (lf 1728707) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 1116992771199778870) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 1103512762401538096) (lf 135802505322663) (lf 135802505322663)) (lf 12913153249393488019486) (lf 3162443)) (node (node (lf 6375596059) (lf 1080976068271849548) (lf 6375596059) (lf 6375596059)) (node (lf 4362469408) (lf 7305577262904345001996) (lf 4362469408) (lf 4362469408)) (lf 1071983720075411622) (lf 1117009263874179083))) (node (node (node (lf 4630683653) (lf 8634112140179386712092) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 9150666053121420951658) (lf 11879637157) (lf 11879637157)) (lf 14832738507) (lf 2023651)) (node (node (lf 2214731785) (lf 9150539922645040398388) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 1103473178908606496) (lf 132504104607917) (lf 132504104607917)) (lf 9002984002601856041108) (lf 3260687)) (node (node (lf 14563942549) (lf 9150666024534118629430) (lf 14563942549) (lf 14563942549)) (node (lf 1515703) (lf 1103503967650562116) (lf 1515703) (lf 1515703)) (lf 141302345490593) (lf 3309935)) (node (node (lf 53328528777233) (lf 136353133035596) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 972878683977744396) (lf 13624713411) (lf 13624713411)) (lf 131407546245323) (lf 1035953267681312868))) (node (node (node (lf 1630343) (lf 9150404810258172526636) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 134703730999304) (lf 1417261) (lf 1417261)) (lf 7449731143) (lf 7986798647)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1103490771363348516) (lf 12550856883) (lf 12550856883)) (lf 1549304248956297300) (lf 3178785)) (node (node (lf 10671579283) (lf 125356808634426) (lf 10671579283) (lf 10671579283)) (node (lf 34088820293658) (lf 666609712007053320) (lf 34088820293658) (lf 34088820293658)) (lf 15504007331) (lf 837768490630152203)) (node (node (lf 123708011454621) (lf 9150621005030519259220) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931139) (lf 972859989864153110) (lf 13758931139) (lf 13758931139)) (lf 15906480301) (lf 7822194192156302082076))) (node (node (node (lf 95117487743109) (lf 9150593961442522431532) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 134699570495500) (lf 1433647) (lf 1433647)) (lf 1843405) (lf 1153058410180837560)) (node (node (lf 12147925139) (lf 8412634131997808754742) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 134701985955882) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122060556288154) (lf 3211569)) (node (node (lf 88521223348365) (lf 12885606464) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 108863999754248) (lf 106115691405487) (lf 106115691405487)) (lf 1099008066820014244) (lf 1116992772206690358)) (node (node (lf 1351717) (lf 1117018059967332438) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 855785095410728998) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407411994799) (lf 8855256896282189807644))))) (node (node (node (node (node (lf 155653) (lf 9150449837458353291292) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 1080992560946430038) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 999900283486847014) (lf 127007486173379) (lf 127007486173379)) (lf 1080995317645164718)) (node (node (lf 112711552966797) (lf 9150620983040286703660) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 1103478675661520916) (lf 3154468903) (lf 3154468903)) (lf 1974497) (lf 2007261)) (node (node (lf 10537312389) (lf 954863182332723254) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 134705073340458) (lf 34638307581975) (lf 34638307581975)) (lf 1810637) (lf 3244351)) (node (node (lf 990879889489084564) (lf 9150620994035402981440) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309471) (lf 1071961172301299720) (lf 105015911309471) (lf 105015911309471)) (lf 57731273252903) (lf 1116998268757737483))) (node (node (node (lf 1335443) (lf 1053928081825906716) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 136354475212896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 1071965575314260038) (lf 129206509461699) (lf 129206509461699)) (lf 974947)) (node (node (lf 1302663) (lf 918833285802065972) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1103490770423824406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 46734814781461) (lf 3211529)) (node (node (lf 12282159251) (lf 9150593966940080570422) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 134704671424600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123160269275294) (lf 3178841)) (node (node (lf 10805829783) (lf 8486529206778466173004) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 8781316788803793485836) (lf 141300197630113) (lf 141300197630113)) (lf 66528037642343) (lf 126452897726550))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 134700240912392) (lf 101166882275492) (lf 101166882275492)) (lf 14832738501) (lf 1728691)) (node (node (lf 1187981) (lf 1116991671688151092) (lf 1187981) (lf 1187981)) (node (lf 8855301943827497320592) (lf 1103489671583268896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 48934106488855) (lf 3162391)) (node (node (lf 118759605059732) (lf 8265096210403906191418) (lf 118759605059732) (lf 118759605059732)) (node (lf 1515701) (lf 1103503967784779846) (lf 1515701) (lf 1515701)) (lf 1859683) (lf 136348502523915)) (node (node (lf 10625756967207516225552) (lf 1117009263874195540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 828753600833699860) (lf 15235342531) (lf 15235342531)) (lf 129758144512202) (lf 1117019160485757030))) (node (node (node (lf 145136608681990) (lf 8633995055385167888428) (lf 145136608681990) (lf 145136608681990)) (node (lf 26391299309604) (lf 1103463281961631756) (lf 26391299309604) (lf 26391299309604)) (lf 1958095) (lf 136356019617974)) (node (node (lf 14161240211) (lf 9150666023434607001652) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1103512761596231716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16711885013) (lf 3162407)) (node (node (lf 18143888236565) (lf 9150503900445091135552) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752216218) (lf 101164465094664) (lf 12752216218) (lf 12752216218)) (lf 55531981545509) (lf 1116991672695062580)) (node (node (lf 2617548835) (lf 9150666041026793046100) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 999883785980166170) (lf 14295867589) (lf 14295867589)) (lf 13503521126143666995246) (lf 94568469331996)))) (node (node (node (node (lf 548875) (lf 8855355975473992138780) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 16107044950) (lf 125906229436579) (lf 125906229436579)) (node (lf 1777863) (lf 111063023042602) (lf 1777863) (lf 1777863)) (lf 7584202856)) (node (node (lf 918828892453732493) (lf 131952938975276) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449468967) (lf 1103490770289606676) (lf 7449468967) (lf 7449468967)) (lf 1080987069697327248) (lf 17249018081)) (node (node (lf 14295408773) (lf 8855392018564662329398) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 1103486374122078256) (lf 105015777091751) (lf 105015777091751)) (lf 15101304989) (lf 3195205)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 6051198665889813790732) (lf 864796144299262110) (lf 864796144299262110)) (lf 127008828350631) (lf 13690830859))) (node (node (node (lf 1089541) (lf 8855446047466539712540) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 128658162139236) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 8781532989073698357310) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 1695903) (lf 9150503893848021368884) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 134702523695130) (lf 132503030849709) (lf 132503030849709)) (lf 46734747664404) (lf 3326217)) (node (node (lf 10805764245) (lf 9150611981338590085174) (lf 10805764245) (lf 10805764245)) (node (lf 106115288719541) (lf 1103489673596534846) (lf 106115288719541) (lf 106115288719541)) (lf 53332622901280) (lf 3277151)) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231053472) (lf 738667311682322444) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1621361844068098150) (lf 1106006))) (node (node (node (lf 1105927) (lf 8633886968994110799916) (lf 1105927) (lf 1105927)) (node (lf 12349472932) (lf 134701314785288) (lf 12349472932) (lf 12349472932)) (lf 15906480269) (lf 2007253)) (node (node (lf 1204243) (lf 8855446060660679245876) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1103503965234642976) (lf 3557187603) (lf 3557187603)) (lf 1777753) (lf 3293463)) (node (node (lf 85231410240267290920763402) (lf 1026922976333447226) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 134703731245130) (lf 16711688377) (lf 16711688377)) (lf 7181492323) (lf 1116978477548142603)) (node (node (lf 12953329823) (lf 9150593983432754987092) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 7305631311597431685142) (lf 1613893) (lf 1613893)) (lf 15906726093) (lf 1117024658043895920))) (node (node (node (lf 614411) (lf 8855392013067104190508) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 134699569987596) (lf 97318390243469) (lf 97318390243469)) (lf 14966972615) (lf 8121139304)) (node (node (lf 46732801122323) (lf 837769592020877366) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557179412) (lf 1103486373450989606) (lf 3557179412) (lf 3557179412)) (lf 14967087307) (lf 3309863)) (node (node (lf 17594132414484) (lf 8855392024062220468288) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244535) (lf 90162772344840) (lf 35738356244535) (lf 35738356244535)) (lf 55531914428452) (lf 954863182198259719)) (node (node (lf 6644097059) (lf 1035951066443415638) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 828753601639006240) (lf 15369543813) (lf 15369543813)) (lf 13503516619794991923246) (lf 9150395794262824747036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096193911231774748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 9150612004428334268512) (lf 12148056197) (lf 12148056197)) (node (lf 12175202411205714526218) (lf 1071961172301299754) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194349)) (node (node (lf 385055) (lf 819754093999734836) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1103469879702585366) (lf 16040468655) (lf 16040468655)) (lf 1745107) (lf 17248821441)) (node (node (lf 117110136283269) (lf 1035927976699150390) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1103500667773452336) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3260743)) (node (node (lf 6375612447) (lf 9150539935839179931724) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 828743704692031500) (lf 35738356162593) (lf 35738356162593)) (lf 135805189808295) (lf 1035944471588290644))) (node (node (node (lf 4630585349) (lf 8855464061865049227292) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 9150666050922397696102) (lf 15503646887) (lf 15503646887)) (node (lf 42336164282380) (lf 8191327250706466537534) (lf 42336164282380) (lf 42336164282380)) (lf 2007267)) (node (node (lf 1140957193) (lf 8412670159695316156468) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1103500666297057306) (lf 11879686289) (lf 11879686289)) (lf 121510330671253) (lf 3260685)) (node (node (lf 14563942551) (lf 126456051843126) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 134702925938750) (lf 12953526455) (lf 12953526455)) (lf 123710025179297) (lf 3162479)) (node (node (lf 14966841503) (lf 9150639015030982262860) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 909804095509184524) (lf 5033730115) (lf 5033730115)) (lf 60480320979018) (lf 1117015860944044043))) (node (node (node (lf 581639) (lf 819749695953223724) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 134702925594632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6375989323) (lf 8121147479)) (node (node (lf 10134659219) (lf 8634103146174271488052) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 134702523777060) (lf 12550840499) (lf 12550840499)) (lf 66526963769429) (lf 3244315)) (node (node (lf 102814874558611) (lf 9150593969139103825978) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 1103512765085892696) (lf 34638576115739) (lf 34638576115739)) (lf 15369789603) (lf 11543085067)) (node (node (lf 15100813469) (lf 9150611997831264501844) (lf 15100813469) (lf 15100813469)) (node (lf 11953868503918561476612) (lf 999900282413105174) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175177901) (lf 6641602571436743295004))) (node (node (node (lf 80999653353768227677749252) (lf 1053936877918928940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129754184654988) (lf 1103490769752735756) (lf 129754184654988) (lf 129754184654988)) (lf 15101190349) (lf 1153058410315284664)) (node (node (lf 10182981046450943836164) (lf 9150449851752004452406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973625493) (lf 1103503965637296166) (lf 101716973625493) (lf 101716973625493)) (lf 14161633435) (lf 3244331)) (node (node (lf 88521223397525) (lf 1026926274868330560) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 104457765732360) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1099008066820260004) (lf 1026920779659116598)) (node (node (lf 12013854883) (lf 15033172054) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8781505953182282924068) (lf 1630279) (lf 1630279)) (lf 132507192058063) (lf 8412535038512355262492)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 126458870415456) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980291) (lf 104465953521726) (lf 13758980291) (lf 13758980291)) (lf 16175194289)) (node (node (lf 1187975) (lf 9150422829054728552500) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1103478675795738646) (lf 1450033) (lf 1450033)) (lf 1728659) (lf 3195139)) (node (node (lf 10256777031044682629126) (lf 12214517814) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 134702926594110) (lf 135802505322647) (lf 135802505322647)) (lf 1576312652513787934) (lf 3195211)) (node (node (lf 4228112407) (lf 1117004865827684428) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 7453151215494289850380) (lf 106115691389105) (lf 106115691389105)) (lf 1108012517094375590) (lf 14228185172))) (node (node (node (lf 4630814725) (lf 8855473069064303984668) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 136355146301546) (lf 12416508069) (lf 12416508069)) (lf 15906480331) (lf 2023635)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 134700912164896) (lf 132503030833297) (lf 132503030833297)) (lf 9003002017000365523092) (lf 3293455)) (node (node (lf 14564139157) (lf 131953610063926) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 134703328591940) (lf 16711622839) (lf 16711622839)) (lf 15101304993) (lf 3342703)) (node (node (lf 53330676293661) (lf 1008922871206690900) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 7305766414088694906892) (lf 14161584323) (lf 14161584323)) (lf 131407411962059) (lf 1080989263955099748))) (node (node (node (lf 1188959098322862084) (lf 100067101294636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 134704670638088) (lf 26941055131685) (lf 26941055131685)) (lf 7449862223) (lf 7986667575)) (node (node (lf 10403111059) (lf 8855473082258443518004) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1103492970386636836) (lf 12282388643) (lf 12282388643)) (lf 15101272277) (lf 3244321)) (node (node (lf 12550660251) (lf 126456320278586) (lf 12550660251) (lf 12550660251)) (node (lf 34088820228122) (lf 738667307118723080) (lf 34088820228122) (lf 34088820228122)) (lf 15772442819) (lf 954862086109429812)) (node (node (lf 12953329809) (lf 126458065109076) (lf 12953329809) (lf 12953329809)) (node (lf 14295802051) (lf 720660605593452570) (lf 14295802051) (lf 14295802051)) (lf 8855504637150434525356) (lf 8412490002516081475612))) (node (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1103512759985618956) (lf 3288719403) (lf 3288719403)) (lf 1974477) (lf 2105589)) (node (node (lf 14295408787) (lf 8486421108292781178934) (lf 14295408787) (lf 14295408787)) (node (lf 1098977826827436180) (lf 16443179050) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 120960373571738) (lf 3244337)) (node (node (lf 121506840682645) (lf 9150593972437638709312) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691405471) (lf 118759604551688) (lf 106115691405471) (lf 106115691405471)) (lf 1892455) (lf 12214255623)) (node (node (lf 55528894275619) (lf 15301640278) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 882806693175001126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317913796814) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 1117021358502264918) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177349128326) (lf 101166210678822) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1076488969238724782)) (node (node (lf 774704907479523460) (lf 126455380754476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243499) (lf 134702523645972) (lf 4228243499) (lf 4228243499)) (lf 1843345) (lf 1941725)) (node (node (lf 12147990677) (lf 8412670160794827784246) (lf 12147990677) (lf 12147990677)) (node (lf 531458844581576742) (lf 16442523690) (lf 531458844581576742) (lf 531458844581576742)) (lf 1810589) (lf 3277119)) (node (node (lf 990879889489084556) (lf 126456722931776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7084410014100092207262) (lf 5534689831825006821388) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 61029808136231) (lf 12886007872))) (node (node (node (lf 1597587) (lf 1080949679992782876) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 9150621013826612281444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 999917876880851032) (lf 15772278987) (lf 15772278987)) (lf 974931)) (node (node (lf 1433735) (lf 8412634130898297126964) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 1103503964563554326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 48933972254741) (lf 3227913)) (node (node (lf 12282224791) (lf 123157516910646) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 134705074077790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3277145)) (node (node (lf 12819112095) (lf 8634103159368411021388) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 693631311247785996) (lf 869299194036617376) (lf 869299194036617376)) (lf 66528037642341) (lf 136347495612423))) (node (node (node (lf 13221666949) (lf 136349911810076) (lf 13221666949) (lf 13221666949)) (node (lf 11812520100) (lf 134700509380616) (lf 11812520100) (lf 11812520100)) (lf 15906480325) (lf 1108019663920054450)) (node (node (lf 11879587985) (lf 12080300084) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1103490771094913056) (lf 1466419) (lf 1466419)) (lf 47834326425623) (lf 3211543)) (node (node (lf 118759605141654) (lf 8855392020763685584954) (lf 118759605141654) (lf 118759605141654)) (node (lf 16711622837) (lf 134703462809670) (lf 16711622837) (lf 16711622837)) (lf 6913040483) (lf 819740903148535836)) (node (node (lf 10625756967207516209168) (lf 14227783764) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161633475) (lf 1071957876316946452) (lf 14161633475) (lf 14161633475)) (lf 130857656139978) (lf 15436144742))) (node (node (node (lf 106507) (lf 9150503889449974857772) (lf 106507) (lf 106507)) (node (lf 26391299309580) (lf 1103466580496564236) (lf 26391299309580) (lf 26391299309580)) (lf 13893198023) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 131953475846196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 134701314818086) (lf 1482805) (lf 1482805)) (lf 1843417) (lf 3211559)) (node (node (lf 18143888236557) (lf 112163071557696) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550815898) (lf 855760899175186440) (lf 12550815898) (lf 12550815898)) (lf 57731139018789) (lf 1116991671687872523)) (node (node (lf 2885984291) (lf 131955623329876) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 855785094605422618) (lf 15369609413) (lf 15369609413)) (lf 110620845065368920025317422) (lf 7527082315773431414812)))) (node (node (node (node (lf 286739) (lf 9150503880653881835548) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 16643981398) (lf 12148121765) (lf 12148121765)) (node (lf 1777861) (lf 12348882986) (lf 1777861) (lf 1777861)) (lf 62129789796400)) (node (node (lf 253969) (lf 136350985551916) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1103492969312894996) (lf 7449600047) (lf 7449600047)) (lf 1728595) (lf 17249018049)) (node (node (lf 14295670933) (lf 9150539923744552026166) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091735) (lf 1103489672657010736) (lf 105015777091735) (lf 105015777091735)) (lf 14832804045) (lf 3162439)) (node (node (lf 2214846491) (lf 954875276960628812) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 6124985642184786214924) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805726941383) (lf 116557292945492))) (node (node (node (lf 872488965) (lf 9150593952646429409308) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 9150666049822886068324) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 7453376422963449479230) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 1695919) (lf 112162266251316) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 1103486372645683226) (lf 12953460911) (lf 12953460911)) (lf 48384216432660) (lf 3178765)) (node (node (lf 12416376981) (lf 125356540198966) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 1103490773108179006) (lf 12416639157) (lf 12416639157)) (lf 6510280736) (lf 3318163)) (node (node (lf 14966579355) (lf 8855473095452583051340) (lf 14966579355) (lf 14966579355)) (node (lf 1153027619828400288) (lf 828753600296828940) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1621361844068098148) (lf 704523))) (node (node (node (lf 73735) (lf 8855247897879028072492) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 16442015752) (lf 32438613270563) (lf 32438613270563)) (lf 8707854107422429315212) (lf 2007221)) (node (node (lf 1543675923) (lf 9150593965840568942644) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 134700912672800) (lf 3959873587) (lf 3959873587)) (lf 53332287348821) (lf 3326231)) (node (node (lf 10404098780955983101962) (lf 1080966172667199546) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 1103512764146368586) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 10469212171)) (node (node (lf 15100813471) (lf 123159530176596) (lf 15100813471) (lf 15100813471)) (node (lf 55530505150531) (lf 828753600967917590) (lf 55530505150531) (lf 55530505150531)) (lf 15906726061) (lf 16107044875))) (node (node (node (lf 1155085) (lf 9150539918246993887276) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1103478675124649996) (lf 130303739076749) (lf 130303739076749)) (lf 16040714439) (lf 8121139288)) (node (node (lf 46732801187861) (lf 9150422830154240180278) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140413874196) (lf 1103489671985922086) (lf 29140413874196) (lf 29140413874196)) (lf 14832722075) (lf 3326247)) (node (node (lf 17594132414476) (lf 9150539929242110165056) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244527) (lf 792723697592205320) (lf 35738356244527) (lf 35738356244527)) (lf 57181383196708) (lf 954863185621057590)) (node (node (lf 11208532131) (lf 1053965465221333078) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 101165808025632) (lf 125908377247941) (lf 125908377247941)) (lf 132507192090855) (lf 98966515908636)))) (node (node (node (node (lf 1106053) (lf 8412670146501176623132) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 125359358771296) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 7969849220534656024624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192107185)) (node (node (lf 647199) (lf 8412535051706494795828) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1103472078725873686) (lf 12819226791) (lf 12819226791)) (lf 14295916739) (lf 1157561459784024256)) (node (node (lf 7822230220957683957892) (lf 1053942375477067830) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 1103503966308384816) (lf 100617327796375) (lf 100617327796375)) (lf 53332690001999) (lf 3293511)) (node (node (lf 2080595991) (lf 116561923440716) (lf 2080595991) (lf 2080595991)) (node (lf 4362584112) (lf 7010429357724455305228) (lf 4362584112) (lf 4362584112)) (lf 1108016365720846534) (lf 1080980467862077524))) (node (node (node (lf 2483134469) (lf 9150611967044938924060) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 131956831289446) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167939596) (lf 972881980096708670) (lf 5167939596) (lf 5167939596)) (lf 2007251)) (node (node (lf 2214731789) (lf 8486457135990288580660) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 134700510019610) (lf 16174686381) (lf 16174686381)) (lf 9003002018649834406084) (lf 3162383)) (node (node (lf 14564139159) (lf 8855491097756464660534) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 1103512763341062206) (lf 12953526455) (lf 12953526455)) (lf 17248821471) (lf 3244399)) (node (node (lf 8191210140627843104918) (lf 9150666036628746534988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 7010555458514021908492) (lf 5033746499) (lf 5033746499)) (lf 60480320978986) (lf 15033491552))) (node (node (node (lf 1237127) (lf 8412535047308448284716) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 134703328296968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449731147) (lf 8121147447)) (node (node (lf 10403094675) (lf 8855464075059188760628) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1103486373316771876) (lf 12148170915) (lf 12148170915)) (lf 1549291054346977364) (lf 3277083)) (node (node (lf 10537361555) (lf 123157785346106) (lf 10537361555) (lf 10537361555)) (node (lf 34638576050203) (lf 134705073422430) (lf 34638576050203) (lf 34638576050203)) (lf 15772475619) (lf 819754097288069172)) (node (node (lf 106113677893777) (lf 125358553464916) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940561512599404548) (lf 7305766419586253045782) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15906676941) (lf 6715389547731715719196))) (node (node (node (lf 81000833945388945089052676) (lf 1080958476085805100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129753983254668) (lf 1103492968776024076) (lf 129753983254668) (lf 129753983254668)) (lf 1843407) (lf 9445854497302812229816)) (node (node (lf 10182981059645083369476) (lf 105565330604086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098979476296319140) (lf 134701315325990) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 122060556353738) (lf 3260715)) (node (node (lf 88521223397517) (lf 1080969471202082880) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 855780690384781320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1099004218327990436) (lf 1035927978913873974)) (node (node (lf 15235080355) (lf 1035953265466703958) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 101166210170918) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192058031) (lf 8486322014807327686684)))) (node (node (node (node (lf 1204359) (lf 1008892084881113116) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 128657893703776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206375243971) (lf 972886383511928902) (lf 129206375243971) (lf 129206375243971)) (lf 16175177905)) (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 134702523662358) (lf 35737416622125) (lf 35737416622125)) (lf 1744981) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 8412724203990356328502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 134703329247300) (lf 135801968320663) (lf 135801968320663)) (lf 1576312102153994270) (lf 3244363)) (node (node (lf 6375596055) (lf 13690912844) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 7969660049559096819724) (lf 106115691323553) (lf 106115691323553)) (lf 1108016365720617126) (lf 123154362794070))) (node (node (node (lf 10000375941) (lf 9150638988642703196188) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 136355548954736) (lf 12416589991) (lf 12416589991)) (lf 13758980237) (lf 2023603)) (node (node (lf 3288604689) (lf 1008905279020646452) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 1103478676466827296) (lf 12953460881) (lf 12953460881)) (lf 9003002018649834291348) (lf 3326223)) (node (node (lf 14564139169) (lf 136351656640566) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 1103512763743715396) (lf 16711622839) (lf 16711622839)) (lf 15101272225) (lf 3252619)) (node (node (lf 10625612834976808796176) (lf 1035944469373567060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 8191210129628363997196) (lf 15235326147) (lf 15235326147)) (lf 1071986469458690250) (lf 1117018060974129252))) (node (node (node (lf 1188959098322862084) (lf 9150422824656682041388) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 134705073340424) (lf 26941055131661) (lf 26941055131661)) (lf 1695947) (lf 16712130791)) (node (node (lf 12013723795) (lf 9150620987438333214772) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1103500666968145956) (lf 12282388627) (lf 12282388627)) (lf 15101272277) (lf 3277089)) (node (node (lf 12550627475) (lf 9150666026733141884986) (lf 12550627475) (lf 12550627475)) (node (lf 32438948806682) (lf 747674506507681800) (lf 32438948806682) (lf 32438948806682)) (lf 15772442787) (lf 98965106901044)) (node (node (lf 15101075617) (lf 8855491114249139077204) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 7231844337501482516506) (lf 15369543875) (lf 15369543875)) (lf 1957999) (lf 8633850931400998748188))) (node (node (node (lf 112711552868493) (lf 8634103141776224976940) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1103472078591655956) (lf 3288719399) (lf 3288719399)) (lf 1679505) (lf 2105581)) (node (node (lf 99516339626131) (lf 8855355989767643299894) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 134702925594666) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 122059885199514) (lf 3260721)) (node (node (lf 121506840682637) (lf 123158187999296) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372719) (lf 891817184522125320) (lf 106115691372719) (lf 106115691372719)) (lf 57731273482279) (lf 12214255627)) (node (node (lf 55528894341157) (lf 1080990361923141718) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 891813892429758502) (lf 13893165251) (lf 13893165251)) (lf 1080995317913796782) (lf 100066027552796))))) (node (node (node (node (node (lf 548869) (lf 7822338307344378200092) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 15704342614) (lf 15369281699) (lf 15369281699)) (node (lf 1630405) (lf 1071957877524906022) (lf 1630405) (lf 1630405)) (lf 1974385)) (node (node (lf 918820095555379332) (lf 9150638997438796218412) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449468971) (lf 1103486372243030036) (lf 7449468971) (lf 7449468971)) (lf 1974417) (lf 140753864851676)) (node (node (lf 14295474325) (lf 8486457137089800208438) (lf 14295474325) (lf 14295474325)) (node (lf 531458844581576726) (lf 134706147213354) (lf 531458844581576726) (lf 531458844581576726)) (lf 15101305045) (lf 3309887)) (node (node (lf 990878240020267148) (lf 9150639008433912496192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144299327662) (lf 5682263784414951669772) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407143526599) (lf 12885426187))) (node (node (node (lf 1597603) (lf 1116978477548617756) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 126459138850916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772246211) (lf 118759604682840) (lf 15772246211) (lf 15772246211)) (lf 974899)) (node (node (lf 1695879) (lf 8633995059783214399540) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 134700241584150) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 48384216547396) (lf 3260681)) (node (node (lf 100615985488019) (lf 8486529194683838267446) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 16443179112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 3342681)) (node (node (lf 14966595743) (lf 8855464088253328293964) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231119024) (lf 7231817308207136849932) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1621357445551800420) (lf 136348502523990))) (node (node (node (lf 13221798021) (lf 7527082324569524437036) (lf 13221798021) (lf 13221798021)) (node (lf 12349391012) (lf 134700912082952) (lf 12349391012) (lf 12349391012)) (lf 13758931085) (lf 2040053)) (node (node (lf 1319057) (lf 8412724202890844700724) (lf 1319057) (lf 1319057)) (node (lf 3691421747) (lf 1103492970118201376) (lf 3691421747) (lf 3691421747)) (lf 52232641372183) (lf 3227927)) (node (node (lf 118759605141652) (lf 9150539925943575281722) (lf 118759605141652) (lf 118759605141652)) (node (lf 16711622837) (lf 1103512763877933126) (lf 16711622837) (lf 16711622837)) (lf 7181475939) (lf 85770967367708)) (node (node (lf 10805829789) (lf 8634085149367948017748) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 7010456384819777716246) (lf 15235375299) (lf 15235375299)) (lf 16175177963) (lf 15435874315))) (node (node (node (lf 221195) (lf 112161729380396) (lf 221195) (lf 221195)) (node (lf 24741830492172) (lf 1103469879031496716) (lf 24741830492172) (lf 24741830492172)) (lf 14966972619) (lf 66528440295513)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1103478676869480486) (lf 29140480991253) (lf 29140480991253)) (lf 16711950553) (lf 3227943)) (node (node (lf 15944730714125) (lf 954868679890862144) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 101165136265224) (lf 104466155454618) (lf 104466155454618)) (lf 57181383442500) (lf 12080701492)) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 101165405372442) (lf 15369674949) (lf 15369674949)) (lf 13503521126143666798638) (lf 8633886960198017777692)))) (node (node (node (node (lf 548883) (lf 112160655638556) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8486529217773582450784) (lf 11611185285) (lf 11611185285)) (node (lf 14497136836) (lf 882809985133166634) (lf 14497136836) (lf 14497136836)) (lf 7584202800)) (node (node (lf 385041) (lf 7527091336166825705524) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1103503964429336596) (lf 11879702695) (lf 11879702695)) (lf 5839167571) (lf 17248952545)) (node (node (lf 99516339626117) (lf 116560447045686) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1103490772168654896) (lf 101717107859607) (lf 101717107859607)) (lf 14832803997) (lf 3211591)) (node (node (lf 2214846487) (lf 8265096220299510841420) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 666609713483513868) (lf 860289795624386718) (lf 860289795624386718)) (lf 135805726941351) (lf 1008922873824018516))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 131956697071716) (lf 12282355879) (lf 12282355879)) (node (lf 5167988804) (lf 7969885257028256448574) (lf 5167988804) (lf 5167988804)) (lf 64877763379250)) (node (node (lf 927837191354318982) (lf 954862082821095476) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686383) (lf 1103489671180615706) (lf 16174686383) (lf 16174686383)) (lf 117112149942421) (lf 3195149)) (node (node (lf 14563860629) (lf 8855473083357955145782) (lf 14563860629) (lf 14563860629)) (node (lf 12416639157) (lf 1103500668712976446) (lf 12416639157) (lf 12416639157)) (lf 15101321437) (lf 3309929)) (node (node (lf 12819095703) (lf 9150621000632472748108) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 7010510422517748121612) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 1026943867054456843))) (node (node (node (lf 188423) (lf 9150395803058917769260) (lf 188423) (lf 188423)) (node (lf 58826892337187) (lf 134701985955848) (lf 58826892337187) (lf 58826892337187)) (lf 1695823) (lf 2023543)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 134701180600356) (lf 3691405347) (lf 3691405347)) (lf 66526426882133) (lf 3162395)) (node (node (lf 10404224882845061103626) (lf 1116994970223034426) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 2039993) (lf 1103503968992739416) (lf 2039993) (lf 2039993)) (lf 15772459235) (lf 918828887084204043)) (node (node (lf 10805813393) (lf 8486529211176512684116) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 891813891356016662) (lf 55531042086981) (lf 55531042086981)) (lf 16175177957) (lf 16644104312))) (node (node (node (lf 42333143932933) (lf 116559775957036) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768634421388) (lf 134702523580428) (lf 96768634421388) (lf 96768634421388)) (lf 16040845519) (lf 8121024600)) (node (node (lf 46732801122309) (lf 102266795671606) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557064724) (lf 1103490771497566246) (lf 3557064724) (lf 3557064724)) (lf 14967005387) (lf 3162411)) (node (node (lf 15944663597068) (lf 116561118134336) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356211759) (lf 101166210138120) (lf 35738356211759) (lf 35738356211759)) (lf 125909316706469) (lf 954863182198259723)) (node (node (lf 12013838499) (lf 1080987063388209238) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 828753601907441700) (lf 125908377182341) (lf 125908377182341)) (lf 132507192090831) (lf 7527091322972686172188)))) (node (node (node (node (lf 1204357) (lf 8855392004271011168284) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 8855473106447699329120) (lf 15369281669) (lf 15369281669)) (node (lf 12175328513094792527882) (lf 891817192172601406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17248952559)) (node (node (lf 647215) (lf 8855256909476329340980) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1103473178237517846) (lf 16040452263) (lf 16040452263)) (lf 14295916691) (lf 3162371)) (node (node (lf 1237015) (lf 1080963973643943990) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 134701986414640) (lf 105015642742935) (lf 105015642742935)) (lf 53332690001951) (lf 3342663)) (node (node (lf 4228112411) (lf 1008918473160179788) (lf 4228112411) (lf 4228112411)) (node (lf 4362584096) (lf 7231790286609372577804) (lf 4362584096) (lf 4362584096)) (lf 1108016365720846502) (lf 1117009264881107028))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980293) (lf 1071961172301643838) (lf 13758980293) (lf 13758980293)) (lf 2007219)) (node (node (lf 3288473613) (lf 8855392017465150701620) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1103472079396962336) (lf 106114751766673) (lf 106114751766673)) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 12416458901) (lf 128655075131446) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 1103490773510832196) (lf 136902151184567) (lf 136902151184567)) (lf 15101321377) (lf 3285391)) (node (node (lf 1318945) (lf 131955086458956) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 855785093665898508) (lf 13356277955) (lf 13356277955)) (lf 58830449360938) (lf 15033171979))) (node (node (node (lf 1368199) (lf 8855256905078282829868) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 134703462531080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6375989319) (lf 7986798679)) (node (node (lf 12013707411) (lf 9150611980239078457396) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1103489671851704356) (lf 12148170899) (lf 12148170899)) (lf 1549304248956297302) (lf 3293467)) (node (node (lf 12550643867) (lf 9150611983537613340730) (lf 12550643867) (lf 12550643867)) (node (lf 34088820293674) (lf 134706147213416) (lf 34088820293674) (lf 34088820293674)) (lf 15504007363) (lf 819754091852234763)) (node (node (lf 123705863938193) (lf 8855473099850629562452) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565910645915652) (lf 8191210135125922136086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906676909) (lf 7527046286976412385308))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641639980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1103500665357533196) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1974479) (lf 1121531563521802424)) (node (node (lf 10537312403) (lf 7822338321638029361206) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319124) (lf 1103512761730449446) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 122060556353690) (lf 3178801)) (node (node (lf 86322065875085) (lf 1116998268757917760) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 104465953177608) (lf 106115691405495) (lf 106115691405495)) (lf 9003074083391570215076) (lf 1080963975187660854)) (node (node (lf 1017911383462019235) (lf 1080989262411497558) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027736546106338197510) (lf 828759099599880230) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411994831) (lf 8633895967397272535068)))) (node (node (node (node (lf 1335431) (lf 1026906483659030556) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9150666047623862812768) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 999907981276201030) (lf 15772262603) (lf 15772262603)) (lf 17248952497)) (node (node (lf 1433745) (lf 9150449850652492824628) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 1103486372377247766) (lf 35737416605713) (lf 35737416605713)) (lf 48933972369477) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 8486511180285328752694) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 134703463465030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321423) (lf 3260747)) (node (node (lf 6375858207) (lf 9150593979034708475980) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 8191020978444014092300) (lf 141300197744817) (lf 141300197744817)) (lf 62129454243941) (lf 125353386082390))) (node (node (node (lf 11074117765) (lf 128653330300956) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 134699569741832) (lf 12416589989) (lf 12416589989)) (lf 112713566560397) (lf 1859795)) (node (node (lf 10805715085) (lf 1026919677798563892) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 134702523744288) (lf 16174817457) (lf 16174817457)) (lf 52232775721031) (lf 3178773)) (node (node (lf 101165808402580) (lf 9150449853951027707962) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526453) (lf 1103492972668338246) (lf 12953526453) (lf 12953526453)) (lf 17248821409) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 1053958868151484500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 855760901994168332) (lf 13624729795) (lf 13624729795)) (lf 130857723322594) (lf 15301640203))) (node (node (node (lf 1188959098322862084) (lf 9150449846254446313516) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 16442523656) (lf 24741897609229) (lf 24741897609229)) (lf 1695943) (lf 16712130743)) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1103503965503078436) (lf 12550824099) (lf 12550824099)) (lf 16711885013) (lf 3195173)) (node (node (lf 837756402579759250) (lf 131953878499386) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 76968632614920) (lf 105015911276699) (lf 105015911276699)) (lf 1876069) (lf 1026919680147488820)) (node (node (lf 8265006124671624773776) (lf 9150639019429028773972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289283) (lf 828753601236353050) (lf 117111747289283) (lf 117111747289283)) (lf 62129856929895) (lf 8855211860285916020764))) (node (node (node (lf 95118293049477) (lf 9150611975841031946284) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1103473178103300116) (lf 4228259887) (lf 4228259887)) (lf 15101173905) (lf 2105565)) (node (node (lf 117108525670547) (lf 9150503894947532996662) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 134703328297002) (lf 1499191) (lf 1499191)) (lf 1843421) (lf 3309873)) (node (node (lf 121506572181645) (lf 9150611986836148224064) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372703) (lf 972881979022753800) (lf 106115691372703) (lf 106115691372703)) (lf 61029942616135) (lf 1116994971229945914)) (node (node (lf 10773132750418740527108) (lf 1117019159478976598) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503777987) (lf 909828290939273254) (lf 15503777987) (lf 15503777987)) (lf 8855513644349823500462) (lf 9150422815860589019164))))))
set_option maxRecDepth 524288 in
private def p25232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a940314ce98d4a33ca042c0c30109339e2e6827299cb339c67943bb877a0eec3224ce399e632146464cdf85320e3266ec2c705d1326e3448c4c8dc307fc37086f2864f02dc01a826119350c7e18f863d064d326e0328c9a98fb014463e4c9580a2325266dc06b19c9334613e8ce28d33014c34c4ccd84fe3332663c06b19b9147622d851c995f014c6574ca188a6328202ec0cf00b91d060328cc68e7f063c687473d80b2341239dc18f19bd1ce60c78cd08e6f01946744061809a01820a5c06702950886028822080ef019403b425580d209520a6c0670299053e033814e87ef014c1fb407380ca01ca20ac06b08290fd602983f487f7014c1fd43f980a60fe2112c051044908a60288228844f0144113411f809e047a08dc04f02350476027811c8233013c08c441380d6104a03ac06500e9095e0348256882f01ac20b46e18e7a1b82399c73f19b51a5e39f86968e631cfc39947198e7e1c62384c7090e751cbe38487308e4f1c24393472d8e5a1ce2395c72d0e5d1c9639b872a8e171cdc39246dd8e6e1b72009c74100251b7e3a0870a8d371d0436f40138d36004a34bc6970025016e05c804d00b531ee0288c7a991b03440278c8c8cf3191c33c4c518c8e3142629c64718a515ce324857285f3193417c42fb8c9a0bea11bc057046d12de32584b68253015409445718c9215c22bcc6490af115d632485748aef19242bb44bd8c9612f225cc64b097112d632584b48977192c25d42f78c9a0bda17ec64d05f90bd632682f48ce7191c33946778c8e19da33ac6470ce9347e32e867098b3193462c4d1d853232ca664c6590c5d016e664805a9a37156c0144d19889614d237cc27f017a0e4c15146f18df21bc2661c19700a20c0c661440580b2101268bc6c70e0534562998707834e148a375c72d0e0d03c607886ea9a2719fc1d347218e121c82367c73f0d9d344603280b704c200d40394d0f819a0462686c02507e1342e0d68d009a1303540144d07834602ba35cc02707e1088e028822281331ae404c4d058192340e22f80ae9a03032467fc461015d33f615680ae99f70abc05741bd872606f267cc70d0d411c3e368870e99ef118c3004cf58186022a679c04d00b533c6350806299bb0ed466e4ce1819202ba64acc95013131ee1418c7a8e371c3c35ac7410e35017e02680990d6a1cfc350805f000a31f264bc2bb015d1c4604c8c9702351ade04c86b50d6e1cfc39e86a10e2233841fa4cef80ae0a3c0574ced8606321a655c303195511f623e80ae99d702ec6474ce9805a01da673c6a50de5339605d84510d39338e05d84570b061a72670c00700bd1af635e809899bf013408d4cd981321ad439f86a119b133762d884168d3b013434e4cdb8d6a026266cc00500bd31f663e822299970c0c6654cd3809a334a66bc6a50df5335605c8063809a018a669c03100b5334605c827d190d333e0268c8e996f013465b4ccd87260a9a665c289190f013464e872d0dd608840068005190d327602686a90d96327264acc95044d1c1639b87048e2f1b1c36946d78e121c5a078c72d0dad0176017804d0172058c02e86c101e1332665681bc998f0134059807300ba331635286b09987034408c4cc185220e2a129c06904a532fe26581408d771aec04c4cbd85920baa65dc339064132e61a483a6996f00cc02f46c18d821d043514cb585920d62659c463015d32c616482e88ddf1cfc3774caf83ce161411446e78e7a1b9a656c6db0d4b1cf43524cab809e026464b811e995302ac1c74ca38de21be415246af8e821aba63ccc790549325664a86e69923014465146e38186111c34fc04101111a6637186eb0d321a7c35087151921329e35b80988d3b026435a86b70d321a7435087111923324402f4ca58e7a1c42651c1e7044532861da84c707f5327e1998242993b016c0018118993701cc15186af0df31d0437c4c9988ba02ba649cc9301311b1e39e86c6992f1b1c64ac73d0d6d324e35c8c5b02311bfe34f86fe9923001c1fb46c38e7e1b0a647c05b18ef026463b86a08dab1cdc36a46d98e1a1b62641cc830dc532360ca811899171cfc37146d18e821b42386c73f0e1932261ce838a8d931b2439b86e8990f046402d8c858d86320e39f86a099031d043604c7f8d3e1baa2d9c5470b6531f637580990d3e1aea63dc1e7044131e604c86f718ef1cfc35a4389807a02121c3c38901520e1a0fac64b07c6143425a41f383e607d43224c6d8c9a31b263ac29b072931ce268866c98e3031c0ef4c6f891e12a2636c2d105ed31ae32386890ce519c632386890ce131a6323833d0ced319e0f8802898cb06ec1cb4c638686192c169810d05ed318606383ac98bf19242b88685096926b624784a69353193419f82f49347268c4d3c9a70b3e16944d749a7936a16844d649a39352269c2d189a28cf31a2c33c47018e7e1c0262ec71318b71cdc3644c5985a60bd262bc0a7005107c60f781f10c89315623780ae98a71a3433c4c518cba19da394c73f0e51313e04d80a303bd31363238678989702a40ef453b8526180a29ac53f0a761a1a297c5350a5e1a1a624c64d042a15e2623c21b041600a2622c5110d0d11d623a8485015d272662289c9099e27ba622c4d109a62702621c6550cd9310624a8497005130fe3368c3d8c4e0ba261dc2cd06d60d5a61cc2a104c5) (q (ReplayFast.packedGroup 6 0x13443c6479d89a6133c3ce4ee1858e18ba749c5851d253b7e0ba80869dbb1b9411141eb83d618ba76dc5ed0b313b660c780bd0e210296052809b06920b0a76bc63b0c860ca276ac19d1da7131c08d4ed185420e62767c19b19953b36298814099d333a436d4ecb80d2079c009407784c201da764c5cf1ce53b1e09e81889877094461d4ec5837614b2761c53502893b060f38c7c9d7f07f41774c918506324275ec05704893aee2e986869d43015c7504eb98c4e0baa75bc5310a453ad62a68572988b1934622459d8d6a1b922ccc59d0c721662759c61d04913ac61da84129c4f06547134e079c0e33ca6bac011000a35d2757c5cf0ae13ab61ea8e5b8dbe1a8a19bc65f066e396a755c5d70d0d35de1d88d769d53335c1524ea7869e13a4752805500b2015c6128c1f17a6300c26186770cba1e8c2c18c289d4b029c05185229d470294051805700aa0c7c32f83251cb60b641c54ea18536091274fc05700aa0b441924e9d80b2015c74dc54d0b3536060c88d809d3309f463e46998d32088a74bc63f0c8607da74ac1e31d270a2c1114e918bee15542ca4e8f819e059c0a64e8d833e0a341ba4e8b878e1912114c28304513a2619a83a89d0f19443344e858d261a1a741cd2b081d3a062a385669cff18942544e7d865e31b273dc5a51cf315a473bc6230cd539d63428185030600f40444e738a9a15c2738c5450acd39be1ee83eb005139b61a181429a1b005c6864e6b89ba3712734c48d0c5d399e32e8e5a9ccb039c1764e63841a0bf233ac68d09c619d2730c3e7081d35666ac8cf29cbf139c6294e5d8cb2152c3174e5b8d1a19ca72cc1dd0759395e0ee83a89cab0f3c2b34e53879e129a728c5cf0d0d393e26d84b49c9b19543354e4b858e0baa724c5e90e5a1aea723c5470ad139162698dac9c87039c1754e41805a36162288d849c7f19541834e3d8c9a1a1a39bc02d19e6331439b4e3b86d60e5a71cc4d3188538de64281189c6b09441ab4e3380d209ec35d4e318a4638be04e848a8e3711441da83fb0e36105a716c0c9091538ae02881e30d2d38a622a83b50b0a0fea713c0d10e21389603584530e65388e08482fc9c43031470fc1a5015d38760628e1b834e02ba70cc5a50ad9385e2a3856a9c2b0a841ca4e139ae60fd2708c25b04a5383e2c882369c1b16c420a4e0b832a03440a54e09998a01ca699c0391a6503ce25280f319e51b0606680d1170d03ce36080f28897112c04485d30915381e00986a28e23013c3884e05808e00a2701c1e504be094a700c5570cc219126ffc0a1013e1802378c27b05461bc41294dfd84f6079412d82549bf711642bf83f69bf306a406d81289bef01c421a4df587160d7c6a24df3818202226f8c3771bdf0b641b04ded9a820eb26f5c4e70cf137460ee85071ba137a624784cd0951379e2a2862e9bcb15142b44c538696314a6f1c3471bc3041417b4ddf841a0bd26eec10d06820bda6edc0d502bd376631f85709baf124c25a4dd58b8e1a1a6e9c0c3091537462a083ad1a820ea26e7c6890d0d373603280691b9707f41334dc98c5615aa6e3c0c3011137162808493096d370e24984ba9b83019403482649b7f1a4415f86209b7b134c3364dbb87ce12f26dcc68f0d0d36de16882f89b6b133c2544db383b20ea26d8c503083e13d26d7c691057e0eb26d6c4a90c4a19b26d5c6230acd36a62a985510051369e24984f4992f0d241d242ab8556325a6d2c4cf1885075e329866c8393075c0e480ae9b47132c3364da1820e12da132c2a104c9367e076816e9b3b133c3364d9b842a0bd26ccc369072d365e164835c9b2b01ac03284309b2701ac03485b69b230cfc17e4d8f8c9e19b26c6c06700ca05b60dd816c8b6f151c2db4d8b80a21c546528c7f194e00241114d8980d611543994d878a0613ea5f4c041010d2f265e481951b0d2f265e48bc7033a2fa25e4c19b032e067c5e44d47818e351a6c3c199032e2f5a6c2c3b51ae9360e0d380c719fd317602784c71942317408f4d8184fe0e4c1b84d7f806635f605d8cf28b7b15542de4d7b816e10b401b80769af3142c0c44d77806635d61fb8d7399f233ca6b8c2930c36118c2ff4d6f8352036c0af4d6d98a619e40ef4d6b8726064402d4d69867204a26b3c19b060604626b2c0d5034205cc0af4d6382be038c27a4ca384b607946514d618d4233ca68dc55d1a35163623085228b0f161c2c686449abf0a441614d5d87860f043224445888a0e8a6adc58300c23566641822299870c0c66186c90441355e18180cd18f61b2408c43a387461a1a6aac2d105e9354e02a81af015d35466798d4f998a01d26a6c5cb0b850e161cd83849a97153c2b84d459a8a0e2a683c0551a0d187e30d82c28c3b187c30e86869a9315142b54449816611226a3c53703bd35161c682d906c9350e1bd80ae9a830a440d98d0098ab06cc62a4d3f8c0618042aa85c29a7b0ec41fa4d3b8bde02ba69cc0d3025134760d780551a3934c62378d3098ab0a6462a4d378b8e170a248c4910c5d11260168cf282ff030c0bf8449010d0d6616683589a6b131c08f4d33894a03ca698c2990c051c5e08d8717029934be1a883849a5b15ec2024d19810e34640ef4d2b88be1012694c4610809349e2e682709a4b0a64691c46d015d328e13d8ca304a934862e586869a1f0d441c883849a0b) (ReplayFast.packedGroup 6 0x85c2ba4fc387da0ee42144fc187ce3efe28781071b853ef633082330a9a165a7ddc4cb0979208e33088229f7306cc1b14f578baa3d5a7c9c2a11f253ede252866e9f6b13a46284db581ce36d27d9c2a11eed3ec60fc85749f5f15342ba4fad84c20bba7d5c1fd0ad524de32a89369cf707f473d4fa983fa38627d3c4cb0cdd3e96329866a9f4717542b84fa189c6314a6cac50f1b293e7e621892c9f3b19443298a009f3319041b04f8f81ce392a77ec553040e15ca4d8c65113613b162a982090ae53afe27084b480df3afc7b6806e9d7f01bc249850109c212d4709c3b91dfd372616c838106c126fe2658ec49357138425b49a59c96310c073887d899612da431c047008612ea425c4d1137d21263968714908f372417448318466384a407c1fd187d202626789f28fcf18c431985948fb7134c46745b38c7a19042ca406f8b663bf403787db10351f762638b9e8fb701bc2d985d108221f6c7cc89948fb7174c437406f8b6617442e785d308223bf4037880f10621f9c3ee87db1011203e2e885cf0ba6269442580ed1d7e03b4431406f8822211c037887d0b66173c77e883700de211c0388411086101be2d98efd00de1744407406f80de211c2d985d10b9e2122316c62d05d9212607689aa908f16cc2e98efd0fc6211c4248f8f00dd219e1e78f1a909321242d94847908e16ca424c5d10ba6219a423c5cf0ba622023e9c4e918a501be7ce85b31dfa16cc2e9841106a2173c2e887d3109201bc4234f9d882216cc2e885cf115a21f446c48c989a623227c9c39904d205a41774f87857e0e9a457c4d1115d3dde0dd83989eab19841924e8b83f215ca6a4c54d0cc23e4a68fc4f30c8933ee0fe8f2c8ce71a24339483d85de0bac31686270956159433545b388f616ca41cc2c119f519ce32f833b0ce5208e1198cba8fdb07f46a447d7899e24422d9cefb0b66206c2d98f77082226547cc886e8b673bec7bb85b30fda1f5c40487dd0fb61b8441847db83fa0f3c3ed883d0ad618a42a284a71072132c68f47db8ad618a441184a68faf1b847bb8efb0b661f5c208880f10fa20da3ebc4110fae1f6c21748a583fa337243ec3cf0b6e10cc12f8eea90e70f14745486390c621f41e784ab091e21ca2d9c6e10b663ddc20888a5082203b47cc89ab9d7e26aa452c8811f0e219a2d9c5b30dc33d5477f45b39eee10442d98f87115916ce20888a480df16dc1e785b3050e10cc775807100de07943708e02914b22947cc88489f3711a40574e138cc2384a4d2c87d134a3e66038843091a707f477548a783fa099e03882669097212c46988a7079e01c42194f97807e021a7c1c2c71f053e5615a82709eef3ddc77d8f889f2708cc2cd4f918036021a7bdc2b51ef53e3e1e78f8d81da3c6a7c5c1491b3d3e2615a827104e6083c06180869f0f0f3c2174f858ca625e27c1c1f905d13c6e78d84aa9ec33d845094f8181da36b27bfc48f1ca53df61df846508513bee2828efa9ef708441384f77887a3dda7bcc4cf10393dde15a82729eeb194c32a891a98d3197c6344f7381560e32684c4b5096e0ee46844f7189c612da7b7c4d118853db624984e103e93dae0d5838a9ed3039c65e4f67899e134c4f44f658b4a3932345c6470d161a1a7b1c29b07313d8626689f89ebf0ad413b4f5d838e02ba7adc2330b313d660768cbc9eab0f1c7aa49ed899e27b27abc3e51ce53d561dc85709ea711a43004823899e208a75cceb90cd53d461f28f2a82e306ec0b84f4f8a8a167c2b34f2785623c9a664c2c719913d361c183229e9719742ca4f4981da05c279ec48f1e79373e3238dce9e8f123c6da4eef9dde05127a2c65318e53d0e32988c49e8303b47224f3f899e075a79ec0ed1b693cee0768e4a9e7303b42544f37843215da79ac84101da278a799c1a1015d3cc60fc82ee9e5f03b41754f2d81da0bba795c2110af13ca610885729e4f084413b4f2586920922791c1bb02d53c8606a81149e3f06840ef4f1d89523c6e31682ea9e33195444c4f179886226278ac4d311cd3c4e2d0879c9e2302e40df4e3188c238c262ec19d18b9355e0cd8d5699870a2466144c98ca6132203bc03500ed3b2e0288eca9e0706640a7444b8186112a710c2911c41333605e8ccc998f1144663451d833e1472657c287195d32860298ca09c9f141c72746758a0a3c0a1a6c34d0ce93c3e2cf8de49c1f0a5c7074f0d8366337a6a3c1a71a8d1cfe027873e9e170b4c1b04e7d820a39f20bfc03d02fd3c2601f821c9e0f10a424983b909753c162c286989e07055c27c4f0180363bfe22e84289dfb1a1477dc1571df313dc77bc64306c9373603380691b2d365608384ba8e9f1d3c3b4478983ba15023a8c6530cd11d3e6ca874f0baa1e2a3a7c7bf1b9a1d3c2e685d90f111d3e3a785cb0ea1384e16c83209b270d3c62647519b261d423c4cd930f111ade35b80010016384a77ac6410b353bce2a785c90ae53bc66428cf29ddf34e40a34d7584b61be234ccd750d3108a60f382289ddb010c08a4eeb879e385a774c3cf1bed1326267848f09913b9e28384b6935f27641e789ae8e8300b43a0411d8d9204723edc7d70fb60f3c3ec4ee5892613da771c55900513aee1b2838e862b142c3478eba83e7015418e831503e619141e380288bfb07b411b45fb8bf602b42fe479d8ca219aa3c7c79d0f1e))) (q (q (ReplayFast.packedGroup 6 0x350c78550ed821a0bf2875c33306420c94124837d057a354a874c0bb1d5233ca873c1d120394396023821c877b0d0c1de50e3a0de00a407c82f6a1c3310408684e109710ef62e782151dfa31242b982f9077a011407c8028a12f193484b50df988212d286ec1cb06fe0e9286dc21521ad3de621384f490273de44094cb9857e1a4465c50d98b22103a195c32b18d9435e1958d54a187151c8618568a1ab011c8444dd3887a374a869c1a1018e3262851c1a102bd05f60be8686991306946445065805e033c0b180b9029a428c6794ef1833a13048434ee588ae34f2753c451076a0fd26a8c42d1aa1363e29381931e2103ce01780f287430e843434d35833a34d2627c54f0b7d30962808ee4983b16e4214479b8166361239fc0b90e7e00bc778434d8f360d325e5c1f9048d1e8e2aa90be869b1f3c2748055069a050c3cfc79b069e1f3a3cdc7ab1e8a1ed21a6c34d0f561e6c1a781d70f9d1e6e3da805900aa13443e78ea7026e130425f852717950d363cd87ab0ece1ed402a879f09a21f3c1a68107189e05123cfc7ab014e028c2918c1d0f3d1e6e3d580e70f6a37a43cd479f80b201545e98c250986307a3c7ce4b0ee11d9e31d878f0ece3dc43da90651b1d1d9e3b38c4f0f1e363c2658055069e05123c7c7670f1e313c3da8d8f0f9e134426580550eba05043cf80e71c961e8c33087708f1f363c3e7863b099636843c74d8fa1a6363c3e74c1d80b2015460e84c717a1434e02c80570cba1f14274834f184e30742c18c00a1a307e412250cf8c7a0d9a6d0c50f1b411d9e3da87671e8a1eaa866c50f020e26aa3cfc05909961e3c20783e71e261e7a7d0c5af0bfd1d9e3b38fa10fa61e9c3cb87b5069237a402a80e701da04fc0e887489f433e843e750cb87ce3aba864c4cb20d9431e1a48144a18b19841968e9e9c57190431c83249ac300c47158d60860b0b341b58304a18707e413842b98ba61a4415c8620a1833e6485fc5cd0b7d42f62e78e7387ce39ca3d8c78f0f2e13343d850958b8e42527b8c50f1ee142ee2eb8f2a80ef02dc03b4ef98a0a3be2762c5d71d89375e2808dd69a33030c68c4c93809e324a6e8c6931ba142e60c790869c4f019c7134db99b723ee27d6cfad073142de1088eb4a16b08c42cb50b38ae23bf473750b1818e32ca7e2c4dd1dcd1e2626e87889d3b0b7416d86611d3a15348138e6f1f8a41a2857c0a901561802856cc25098e3072855c123064942a631d863d01c9429e2a883e10ae1429632086390645428e36886a2a14306046fc813ea13f163c322509d8672092a84dc1b307154266330859aa0ff41fc4c5509785a2380284ac5ed0b7d424e0818048a12306cc1b3508f86d6226277cc1551df1423614985bea1170b4c17b426384a2098a6cbc2511b2d42261dc8028a10f033408d5085820a050a841c2990c0941c6838888ca103131c713507f92c20dac49e507d9fda13ea83dc15109ed41e633090690c8941de1478596a0eb00bc6795073864a037c3225071947609444b040fd81fa00a2837c2d505ae00a2836cfd30cd941a616d9068a0d706c40a2506985ba00a2833c1510b1941963cd84cd0f55418e2878c41005203fc25b4db98a1636e2830c1c70369417e4a48cb11175417608282fc8d6f014c35b40d781ae03643224ec78a1e3b1c25b4f5d839e3d7282dc50509e93ca62a785cd1e51416603d81849df3126c27b4ea59f3a19aa6a2c54f0b9a16fc75281570a0a3be41b182990366351282bc21104e93a962a785cd0b7e192482b8ea49a870de46a14ea5856e055c2828ef906c63a9462a50578b9a3a162858e84856f01ec15b8272a0ab00fc0444021802a008402c83f1081d414e7d289c4a0a316944f2504f88761a1a826c66d2097195449d50499bf2060a46dc5a10b4a236a823c09f013a0e32822c33f1b5d410e336865313394106148838ca07f40a417a503d817233ca81dc66d0cde194c32a85a5122d28165028f7f13653a261bb8e88a03311e47dc4ee18a8e3b8223fc59f0bbe4062239c47f08e602ba81cc54b0b6940de6218910a06b0f2c20750339e8a27ea818c4cb18853b8e2ab8ee29fd715647f543df87be12ea817c3331f0f1a447c3502d89a2134c434502b85de0ba4073862b201a12ea814c205042600a2813c6610466155c812c3ff0b35408e49d88a5111540860fc89a8a03f13444e2501d869236ba80dc6530caa244280cce470c1a096c8045017894a0bba80ac0990e4a1462809c149030540461708364a01f13347bf4345868a19da806c3cb0ad5402e32f833d09d219da7b8c1071ee140262a385b4a00f04b40988182a00b0f8c7df447d88e211f2691c0591a45400e1e78e809fa33f4427d500186d23c2a7ffce2d019202b41614ffd842a0d0c62c4ffb8156122a7fcc3431bc13fde10a85749feb3f7c0c3c041030d3fce66e891a9fe339bc2b84fef8476166a1f5c3eb0ae93fb623384288a53144c2944feb845a166a7f4c5cf1d69265e26789969fcf173c2bc4fe58692051a7f1c4d113193f86621890e9fbf060c0c380bf0111129e3368625094d3f7610b85789fb7195432889069fb3194446f4fb99df6055c7dc858c9faf3f1c1b04fd583ae310c3b84fd38caa19444994fd188ce148a7e7c59b0b2a08c43004fcd87fe16627e5c15306c93f26050869e9f8f0b7c17080289f8b) (ReplayFast.packedGroup 6 0x44146878252a31f02c48be4385870a2e4a8c6cb9304762e2a007c00f0022046c36482228e2b1c4c38a8c5b18fe046c006822282bf05840af5189832209fc3994e05a31238148c5c1311725462609a8b92844f320c113428385062e3a8a2c4631d6d3816091812522890eee1dd8e04a30f015c5318cd319e62e2c01581ed006600a41dd8b96a30b160c5d047dd98aa1f728c1c00d04413b0612d82a49c270c3c5c9471d876a331c38e8ca51bf535661858b928e1301a476045e58b0a116465286e707ee004474945e3886e384a004c58119221bb438485e30b6200245cd45e38c12160413e85e280130254304858104fa2e3c64886ed19161c2435085e50b5e3df421b8b971afe2d62000c001001235628c0cc8b19e145fe29b8522a2fb018c5ac4ced99da2e128bdc23b172545e67498b9883831be41c98191038145de13586e28597174c15a82ca8c0b164487b860492b726144ad836b12652566496898106d625628bac5fd049545ce4b7897d09a6262a8b8c88d205b40b443d5169949e0e4c529496d92da200c076889ea0f7141483d46058b220a5c2368405078634dc3024a9595ba2a5456c916914f945be1d88dfa944b26bc512516d82f245928b5cb57168a161457a5169898601728b3c04707e11cde0598736a2cb00f408a46b98082192432586b8a1f3011408a46b9877243e200cc6490c96006435c5163832a1b540a6512995462d04545912900b92d1e8b185810b062d1a8b1caf70afe2bba8b0c13b14a1457e21e8f7ca2bb003c1fa515b86ca06ac1b05159839a15028abc6411d7545560fc8d26a2a703840af4949921e25241b5896e92a3254448d836b12f1364e3448d92a2a3171c84685f10c41453e81482f8a29b081c779514b880e15c28a4c2c91962451e2b0862ea28b051c6b481409e9308cc1244f27865e36da5b6c233048d2d860388f4896bf08547f44aa98a0e136c6dd472f8bae3c9a2dac2b50439152e2a585df04a216d22d6c02d0b5a2aa439786aa96b72d7c5b68b5b04b62d825b6c25d04be2db277ac63d1de9450e5c58565172d4506291913f89fe13ea5b8c165037d2dae119859b0c820c82387cca10e1e3c0a5afcb5f16d609845b8513d841a41726e7c5d31b9d44ee01284991b0e43fe87f84f4a2730b840ae83649e6f175c1f78f36a26f349c89ac27511b7030404342cb841a09c2074c2cb01d20baa468c8db11a2168c46a513399de165a112c1e3044944c631582e88e471c34391484990920fe2897c06119f333e4753512d83b21502895c2ad074d44360f180eb84fa088a02ec0eb00b91ea667c806080bb039c26581470672050402e8acd0f52058c6fc8ab4a1f310fc1f848c3881e2046061844717d11ea602e8a5f005e018435386dd00ba2b3452f80e70996051c19c81410c9644346fc88c310222ad4269818d1e211e962038b3a83f71924323864d11ae03b441a40eb8c8e43e402e86490c9a27cc89584a509a63c543d287a913f203ac077856d0ace07ec2a480130d46018452f512b80ba191c32589c3164e0ce47268902a1f314dc87c48c38c8e193446150f9a1f209e40e9848500ba11e4895840717d2297c5a28a7916aa115c05986b7033206740cf8ab5154e2ccc6b783811bf144ae02e912b094a2cea895c52500ba135438586a71676297c01c8060a1f3074c0e6912b08e9230e46186470c96270c0768826939720b407689caa16b1924323864b1f53274c4f1859f13b12e9e0e88fe4955f07e465849ef8b46169487c49e98c92192c4f489cf8b4616944e749e98c92192c4ddc9d1103f16844eb405d80ba191c506481d855e08bc124405d81ce44b426984a509961a0c324867b0c9626ec4f4814702820ce46fc8183103a15042428479036204a400b8d0d010e29545618aaf174e29c43a0805d104a3ea440f49e98c9244b4269864d13d216947b388bf03a603b440f49e993de23040e980ed104926ee89684d3225e120c32486330c6227a43da881d0b42071c0e789eb08ee26ec85a80aea25f134c26580e709062074886d10d028e050419c8df8a25b192c4e249bb8bea42c240ec64b0c9a207445e80ed137544ae325864d0f1a1d1c076875ca253130c2608b42a24f0cfc7c350c38536430a892c1fd1cf1448e10891218bae15ca88fc50d07da12d2848c1ad21212da6026804f00a62da288ec04d017609ec04c4327872609fc1935105a20a334a88dc68504e5437e28790dea23300fc6e35117808a12d268fcd1f06c942de2eb90b6a12b155484a51158baa15e2889c43d007a371a06cc0d501b213da888c50f097535561968d54a21f17b42de510d8d06060a782c289044d3ab620d83c897bb11647824ba980660ecc2168ead155302cc6794a678a1a12f2532ca67155205a45324a6782ce058c5334ba7974e059c0b18ba8974f2e9c0b48bdc8dfb0a6430041c183821b7437e4073805a01ca885c29504894426068811a99d303440a641c599d20712883c18f00b5441666b82a2a207130c26a5101876a11441fb50ff835a057a87ec6ff19992e96034806717491bc60f2825b0de143ee2eb8570a1f3283c4e784d3144943de23283bf08093a562c08e950dda1cbc2d34c7d9b160fdc005c00b002231f287ac3b91fd9212642485e4a1e7173c6df4c4f8b92313a76ec45b0bd53b2e7658edca1e3275426e8a14a1df)) (q (ReplayFast.packedGroup 6 0xa34004c009174106e600e828d0e4a02bc100831b174600741468725015e06e422d8b9f08ea11f42438e308373036c5c3818d050e2e642408b9b037215ec87b41b98b122e3402880db170e019c049801d051a1c9405780b101321b540dc8b950196325417f838f06a2053a143c31b174600741468725015e02c42c48b8d01b62e1c049858508b20a1a240c48117320c6c5d18455082200741468725015e02c40dc8b950b122e3406d8b8701be024c0658025080a15ec6469141173d120618d8ba30b122e342c28c7c863700741468725015e06e45ca8589171a036c06f80dd004a298c24085bb173632cc18d84890c8a455c5c782ff18f61b9435a851c86370a3406d80dd03720c6c5ca4cb394c60a3406d80dd01be06e45ca84810b762e6c2bd858718fa2e622ddc5bb06361912240c01d051a1c9405781b9172a037c06e802514c6420c300857b0b0e2e6463e8b9b090210a263ec01d051a1c9405780b10b122e3406d8b8701261144143c28718f9323602880670332325404c82ff0daa0e3c1a88f028a3b16bc2aa851c86370c6c75d472581b6037c230845d09f91c7e04980510e3b329c37ac6a522f9164e0cb80cb232506e60dc86d501b62e1c0cb80cb23262e3a28ec417076a146a244c489173e115c28dd1991731122614686030912148a0dcc1b90d4e036c5c3819700ce024c2c48b8d00a2095c04c801d051a113c8c780ae84af007414680b1196506e606d8b87032e16245c680cb003a0a345d18257016202bc22f846108ba2e645cf8b9b0a3a12fc5ce81b90e3e331c5c741b988c22e7c04886d50e4a053428d81b902662e2228ece291a4a147212bcba30b26036c5c380670126065c2c48b8d00a217ac35d872d0dea2e7c12b85811741095e0498edd0b5e095a37ac5eb004a34a45cc8589171a161402880db170e019c0498197194e1a946528c8d16b117ae22c84552321164e5d18589171a014406d801d051a15ec12b8593089e116c5cf84750a45164e2d7857b17462e1c0cb806701261aec39685ea84af036c5c381970b122e340498b8f03ce0d542c982570b622e6c3848025003a0a34227847d0851164e06586f50daa053a2c4ce1301be03740118a63046e16245cc858b8b16164c322458994c6037c06e8023046e16245d18ccb08ba2e6c5d0871d171d332e5ac801d051a02bc0588a6301be037401182370b122e8c22c857b01b62e1c03380930d3a007414680af050f0634100c0c71711024e0118a6304f2332c1438ba31da608dc0498b8501ba037c2c4409384f208041438ba30046332c76982370bee3adc5cc809301963c14647c28d1daa046c5cf84c3191d3c160478c5b0d4e45f2769cccb21022e4413f91a29d6f332c75b828717453ade012919a8403332c1008ba305024682100c463199609e400e828d015e2e3c13d8b911d6e08048c64eb7858217fa2c4c589213d332e1418b8c998706740c98b850d83462c5c4415f831e032c00186c102be016a376c2931965001e3768c8b0dae1a841fb800700c1323e75b8b9c823b0c0c08e8f04991b33cc00383f6851b2d645d0828d171a323c05c8b89034606840d28b85170e2e541818c8d1986316c00286a700c1323e665828d171a062c6478b990b0631f41448b951da6389e6428062991f0a345c68ccb080e2e5c0198283051a2e34028818b191e019c5c381a90356467a665c09119962e7c22b8b991c4e33c2665c28d171a062c0d881b3170a332c5ca519f99da2e52713cc8b051a2e3471391958af632445c74e2781220a345c6818b232a2e547138b9f0362332c5c2519583662e7c713c45321ee2e6a146d1a1051a1f7605d8b58851b2e4c1468b9504fe2d648d386a90dfe08ec5c591a90d9e1b0c8cf8b8923564654151428da3521b0c713818b035e06ac7698b850d822e64146811b17461f7470751ab8316068c0d081a5191a2e145c386c1172a0dac0a74ed3831606bc0d581b3170a1b047698b9ea3531a848d38b589d330a0474c51a7a342469605d80629c4f45ec5c58e27234132360d181a11919389e5ac803105fe02ec67986a10d8646945c9830f170a338c71351a5835e06ac646cc8d1709468e6ac8b949a4b1c9438943f9898e0fe2146c28d034a34945c4428d851a019c713cb870342467c5c4428d96b22e54146919f171206840d38b87173e116c8d18031171608e471380bb1721468e0d38b9f08b60a34027818b191e02ec8d0d081172134960d98b9f08b606ac5c3806703162d6405c82871a49467e8409104991b32345c3510597222d645ca839304fe02e48bd8b8b220a465612d8b8ea10308f45c94e998c120a9a713c067031646546674d25a10234945cc4287850e2e3a692c0671c4e333c2608033173a10245cb400980b202bc14a8291171e2e345c8806903ce349405d80091d3146762bf87a907f11f765c781ed1716007c8ce859104021f745cc519d804e46645cc84c709862e7c5ce9145836645128cdc591233311b42025197835e04a28cac0312319450e14b846d0bfd3a565c591431d2934962c18581173234945d1519386aa053a18bc18f03222e1418b8b9484032d640f281f90b222e645d0857b016202840188cf31b0a1a843518b9b0dde032434d8b9104b637f410085af22860ee421b84289907320c6795191973643dc5cc4d0f87363c32129c27b04b6) (ReplayFast.packedGroup 6 0x53e00e828d016233fa005c00b171a01445c2819d21022e445c987dd04762d645c580310441002e0a78b8900022e6412b8ba30b0a01445c28093001602e45ac400b833a131c005414f83722e440008b9904ae2e8c2c2831b00a22e1414682a5029e120417f8303070a2e5218dc001173201445c280cb05222e3c5ca8303063634d2152c257174606e45c88001173201445c280cb06a20a941488b9506063a3468b8d34854b00045cc8257174616140288b85033a131c02f8b87012600748698b9b0e2a328212bc1b9172201445c2819d00022e64263809301960a4c12b871103cf01a45c741b98fba053e0288b85033a00045cc84c701264614005cd8b00160fea02fc05f054a2e8c00e828d0526338415284631745017e0288b8500be2e340dc8303172a0bfc0a78149004a005c00e828d071e3f1c75d41b99722053c02f8b8d00a22e1400e828d0372113c05780c716b21ce45c441b997221f740f3414f854a2e8c02f8b8d00a22e140ca809301960a645ca8b8f06aa06e40a742a580be2e340288b85032a00045cc80930b0a11641cd82a517221f7428e830309122e52152c39b00022e6402f8b8d00a22e140ca80cb05222e3c5ca835506060a94657439b80022e6402f8b8d0b0a01445c280cb003a0a3428d858701621f7424080af17220c0c230845d172a2e4c5cf8b9b073634bc387458780022e6422c805f171a01445c2819500ce013c04986bb18fe3a4c66c8b588a3b00045cc845900a22e140ca809300ce017c5c685851929146e0008b9908b2017c5c6858500a22e140ca806701260bfc64a848180022e640288b850196007414680b1015e118422e8b9f18ba2e6a02fc001173201445c280cb003a008c146805f090202c43ee8b91051e33bc3768d01046e11745d18b9f05fe2e6c5d0857f18b912060a4805f090201445c2819500ce00045cc80930a362e8c5d08b590afe1a7228dc06700a22e140ca8093009e052402f84810132316c0658023052e08dc17f8118890300045cc8051004611645d18297046e0b74071c49b01c9017e0a480510002017c0a480e3052a12040288b85032a00045cc80cb08c645f435086c3191d1206000805104ae017a0f3c051170a019c0ca80cb0126324a071c1490002014400e828d00be0a5c071844f015e031c06491051711038e02880010292017c14b82570af601445c2819500ce00045cc80930d3a2d6202fd0a90b66165431f80e4800301445c2804f0126298c240857b03ce00045c6859117462e8402f8b8700ce065407186bb0e5a42045c886090bd1038e2408001171a08c400e828d0162340a02fc0e101c6162a000cb59090215ec000808d00132e3c8c08c90800301445c2800906062e5404984810af6079c24482ff051a2e4c0008b9107360e32000cb5903ce12042bd80930fba000402f448985222e445c787dd0e11079e5ac81e70122018a0f3c44f019602540288b850d421b0c08d800908162e745d084c1173e0dd45c881e7018e05020f3c6a90dfe1a846458091089e1204004801d051a02bc2448b8d0b220a545d18b95171e3a641b581e689134654240437580a22e1400e828d06e912060128d2a86eb35040648b9519de0c0c5c643719c4e046a110c093171e01a4667400988be002462d86a716b208845c887dd00c500260288b85004a0a345318371172a0dd404a818f032a2e245c380e101c62d642028587018e00245d1437580a22e14065811886e301445c280cb03360462110c051170a032c1108293051e0a445d18b8d172a2e3c5d08581045231fc3658d6686371b241144221851a1cf20f3c1e717220884143d081171908860288b85033601a4027809306060a1c227846b08da02645cf8ba30e0a3a320f3c051170a066c034804f012600940f38b8706362e6c1ba8b8d060612041108703194e0dc46c0845307222e245cf81551a8d1206227846b08da38cc5cf848117450dd60f38b8701c603840288b850336013c0118a630b160dd4056844f08d611b411b8e33173e2e8c17f84818dd63a321baca6303ce2e1c07080e30b16120218dc1e7170e038c070802514c6119418d8b8d0b16101218dc465050f01445c2819b0126009418182210e060dd2110c6e71a5a08a20f3c0cb00a22e140cd814f0dea1b4a0dcc6d30dce079c078c303044101460128051174603c428d81b900a22e8c14b8b8d171e079c0498287230a088a143c1b900a22e8c06d8b8705322e545c78355050e032c152c2a50dc903c60dc805117460a5c5c68b8f03ce0a645ca80db170e024c2bd859301e2088a028c1b900a22e441478b8f171a0c6c37284890af63242244c31b0dca06e40288b91051e2e345c781e722f206e40568481804a101218dc0db170e06e40288b9105222e545c78355050e032c152c6d1029d01461528b9900a22e340dc80ad004a08c420242a580a22e345ac804d01b62e1c0dc8295172a1f7414380670126116435d86ff054a0e4c36042a58fba3a645d040518fba024c00b802300a211642f58b990af6101c5cb8b59174218246bf8e950d521bfc39582a50b4e09642af8b9306860872028c7dd16b20a1c02880db170e019c0498ca7037202b4012831b0bca2e6218dc4050af6017a143c1b9015a027c06d8b870126007404680950332065c5cf8b9518aa0a545d18b59171a0a1c5ee8b98850f)))) (q (q (ReplayFast.packedGroup 6 0xfd439184d48b7702f41c983550de10f5e2b280611cb60f5a2cecd8f195a40f22c9c0cf01e5104e22984128b13061401e81828b0f35cc753451d8686141c08684b70c86125424b914e8a3702fc244c03d010d0cc61988c6c8903126c24c8c46889f1a3c6ea444d8c9a41bc32243fb8a4241ea1fcc34320b90fae2e682748737174c1078f5e870b42cc77e8da91cde3f721bac12505b23d32193c5ed0f450c762f88d3a863715341f542f985a20cbc08482f8862f306c606835517cd0c461068d548613015c14b8f9a85f7119c70d42a58cfa0e9a146c6931b650a1e032827b04ba31e2141c3e314cd095e068871684a7133c7bf42298a1e12dc2069110844b412409f42218366148a100c5cd0b8506e620f8d4c810b19fc33e80850899057e32086390641053e14c8e1e816305a419340978526187a04ac43d1e02371a02fc3b31c19002e2fd860308d2170a001c43d011500060008097172209ec5c740018006031c0a78b8900162e6402f918d16b2025c5c88001000602c404f828d19a61a8435486ef0dfe2e3c6ba81b9172900060a7809500022e1400180b116b20bfc0af8c871719057e0018b59018e03240af8b88801700045c2800308ae031c0058b9e83cf0b4c17d41b983ca094a0a7c001170a000c0f3814f031e08020a7c00301622d64026873319e1025e06480028013134426989668007053c0048b990006025c5c6827d16b21f740268b8f00d206e465386a51afe101c5cb41b9837200245cc805908be0a340578299172a117c146819f03222e7c8bf8b8883732e8c0a78003012e2e3413e8b5904422e8439a86090b0217a20a7c0091732000c04b8b8d16b21f745c7814f1746101c5cb803319e61a845d08c8b0b0232420a7c1b9173e000c04b8b8d04fa1f745ac8001029e2e540048b9900b231520dcc003012e2e3413e87dd16b200040a78b9500122e6402c828d08b6114c5d18b9b05323262000c001051a381409440098006025c5c68b590fba2e842c18008812f025c5c782971746000c3ee8b59174218248bd8b8b194602442d785b10df62e6c35285e31afe2e5a04bc057051a32645cd81b9012e2e620dcc057051a340a04bc057051a025c67f8b9e823310ac20a409780ae2e840018b59051a02bc2318ba30afe0a046618cda812309ec760400380062e42007c23904e9000e5d0828700060a342c0858317462e641498d2280072d64048805500ae01645c2800f171a2e6400181190eea0c0c5ca8b93047e2e2c0f1803119e61a843868c8b0452088c5d180971a1e0fe45cf411981222d6402b8b8d00aa003c17f8119171608fc5c9400396b2024402c8057171a01540078ef500060bfc3308325047e2e2c08cc2250062320a001cb930122046402c80570b322d645cc8055170a343c5cf845700060fe208ccb5900ae2e3402a800f172a0a240a74091850e095c5d1828d012202bc5c781191922322c0dc409185162d6414680ad089e024434c873d173102465ac8091001d095e146805082bf0c5c17f8b910fba00041468d59172a0e4c12b8b93061e0c441848b85230e057c71b4257862e0bfc3ee800106a20b646c087030dd61a9464e9187063a2e12114cc8b0e1a3a4c0088dfa84431f74682414f970a066c67640938a9e15da048c0b90d81003e3ee8b91051a046439e8b9901722e245c2800f09862e7409e8b92801f2e143ee8b91051a046439e8b99012202340478093173e340402b8b8d0b06003c38a83f681272e143ee8b91051a046439e8b990122000c04983f900ae160c5c640038e261b5c62d86ab00063b5208ccb5901722e248c58b850fba2e441478b8d05222e541818293174616045c78c9119161a843748c5b011a0464001c00300c1024e14680b10fba2e443768ba30e7a02bc5cc845d1bf60ed45cd405f880e2e5c5ac804d00b20a345c6828300be2e6c0498ba300a22e441248d7f0d42322c0a78b9504422e245c78c7b060604c45c242218fba000414681911ad233b20a7c28d00b201445c887dd08be0a6485880af08fa11d45c48487023e38c45cf411f83263892049c407172e2e845c6858116b200cc049405f971a2d642038b9700662e8402f8ba30b02024e5c78c9119161a84030405f877e2d642038b97051a01640288b911afe1a846458b8f192215ec8cc405181921bb2005c44f051a148c08b8ecc800300045cc805f170e002c22b8451054a2e7a005c05f170e01445c2809301960074146800b173e053c08f82291746079c23780af018e342c5c48ed91721047e0a78221171a002c5cf805f170e01445c28093019613c45cd806b023e08a45d18299172a066c655422980be2e1c0058b9f09e22e6c0a78221171a00045cc85850e3616c45c7411f815a053c0058b9f00a22e14065808d0fba2e441ba8293023e2e8c5c786c50d6a095a0a7c221171a002c5cf800117320c6c3ee814f172202b41ba829317462e3c2c282290b3a095a18dc001173201445c284c3173a002c5cf801d0636063c5c48d83015a345218dc31b04421c7c5c6431b80162e7c02f8b8700d60a962788b9a8443002c5cf8221171e0a5c5d1806901260a3c5c887dd00a22e140278295172a066c35e872104af017c5c38001173213c46638b9a8443002c5cf814f00be2e1c0288b85009e024c00e8d831712063c2788b9b00d61c720dcc6a122f9) (q (ReplayFast.packedGroup 6 0x32fc621475589c239823a4c75d014e1d0c28a804b069e1d243ca87910f2e16943aa474980960d0c1a7805509c2050407387671c9a1d223b3c0e700b2103c25984af0ece1d844d287ca8ecf392c3b3476d8b461ee23b3c7630b4a1d7a1a3c055003a00543cb84e9068e04540a0475d836e1e1402b8f6304891d5672687968137026c053c4830ea9026e04d8ea10e86012c053834f0f2d029e02a84e1020e05040db83990f09026e3a18515014e026c02a87670eba19543ca866b0b4a168c3c890b70f251d9e02580a51d791d762708107200a05040e9848a8eab1e7c025474380960d0c3d585150e860d34025834f00aa13940e9814101ce3cfc3a4ce4b0ec51d1e27487a68e8714543a1874700960d0c79d875c8e871d0c6d285148e8b023467947438a2a1d0c3a4804b06863cec3b14517990a1dd228ac51709ca012c02c85150e8a1dc43a1877909061ddc2078fa50b4a1dcc1a183e70eaa3cf43b64743869e012a28ac7710096145428b84e500aa074c0a081070eda123c6da45178ee21ed4025834f1e8a1de228ac34f0ef10dbe270810d1a5d03be082908a81470854123404b809603bc1b787b501463d143c640a38146026c02a84e11a5e051408381de86df1e1402b805509ca05140db8d9906de145428b84e51a5e039c3c7451789ca34bc086875c8a2b0dbc025878c86df0154272814503a601646a3851506de42b228ac05900aa2f3c5e884bf17a50dbe02c84c30982351c60f40ef9b021f3a025cd810f9e012c3da84e51a5e039c7a387aa8097362c269804b01de3a7c3278dbc81df075c3ae404b80aa0b943d880e718f61d9c0a184cb00963f5402b8055064a0b141b7404b8f0a1ec402a80e7027e06dc02b8d990f0a36043d88c7b00aa039c3da813f0286132c0db852b0f4e2d9c28b851501de012c3bc436f97960ba2025c74300960e5c1cc836f19d5362e6b48dbc98f7039c5bcc4e51a5d2d9e02c805516ce131c5bc47b185ca12746c08dad0f6239143da80551b151ec63c28d811b5a0b9424e8055003a1e9c0a2814318f606dc8b6816103a61ec45bd8bb91f5a1d026c5cd8b028936b62658dad0f4e13946f487b49b33366418f4da78222444432182f69b17074c63d4d819d463604051809b00aa13a484287249b0337ac1a64d7387ce2e320eac1d520b1061e02281869adb0d941b1864105b206cc66f90be9ad3194c32a87709ab3138438d4d4b8d0a170a0edc34903b51c6e08683410e3634be02a81428e37377432183411a5e1c6a69dc0ad071d34d60db901c8e371c6c87183db21c134be16a8ddc87cb0f947d14d2d8a1e12f2695c5d51d69349626d8d238a0e12f268bcc410975343e1e78434986330c426384c1185d30c661884c31865342e1ff85b299ff2f9c25c432f99fe0cba682c6451a07126c24c802899ff0f1484b4cf1834a077a676c341074933861008469217d28264e48a1f141213344f14cdb944228f44728f4113c93366050809d0a45332e6798449005e0002663c15d01c5330e260877486bf06ac1af9152996702ec7548d7e913b22744004caf918a133c45d4cad946e28f42cf8a309107220c444859f10fd32ae21284f909f6315431f85c4994700bc81e4ca188ae325264ec06904f6329a64acd3d00661ea25eac4bf09822f52649c63d0c82165a37ac4e10de9323e26e8f691dcd32362708282991315740fb4c8786d23192641c0e704de01b40b7482f905e134c40d4c7f84220ad47f3881104ed31f6012801b022931ee00a801d18f51b1e36386da98f704540a14c798406083c01446c78d8e1dd244ecc7910090d66847889c83370dac1ac411d8336047263cc36b0ff9319e32082dd1fe10a16144828517e91b2611b8297189d0d5e1ac83570eea1b2464840dd81ba465a62ed0ff09f5303632d893c97cf03ec08580288f1306343c446f58a021bd2376c0c70dd92e960c690648b3b00cc2ce40f1851203c25d1c41b22752e86034911c973f1144758471b89c21c6a374c6930dd11c0e3498702973b17647a84b9b8b22450a04bc0c9012d0f7e28683de97330d0c89e49e993d242d25cbc29119112e5622e8dd2972712fc7724b91866a43725c7c5011b4d146e0bc851a971b17246a54b8b8b8e443a5c4c06517492e1e16e9072970b174c13a4b7189ba37425acc1071d8d299e05d8d8494c745d41244967817e3b7a3eec04318cd1e2605a8b708eeb0654884475183960e92373c6c70dce460c6b3407384ba01ca39ac055035211d2396c19f1c911c966b68eee8e47133c4d6472189c236ea360c4d10ea10ae636082b88e3f1924728471d8926433238dc10b07d212e238bc54d1d36165414b87088e2b08d40fb428d8d2637b4146471187b612d2387c4dd1b411c2623786008e0b039c80947038a1644b2273c4e7069e19e237acdd70bc6369a378c6491d551bb6231814e8dd70a5c12446e98a0e1e22372c6bb06c11b5651b8a3d0bbe28ea197c32f21c6042463646d380e209a2171c0dd05c51b2e2e98f7a8d83118c7c38daf018e053a35ec2c905d91aee14a8236871b06ac1c646b58a8a395230cc105028d076e0ed861881271724049469d893e18ba34cd1310ad11a3e0af85968c3f346c69b4619857a0eb230ac18f037d17ae30c86150d0d17a632082dd05b639bc757445587ca445202fc45500bd179622b8527097e) (ReplayFast.packedGroup 6 0x22f680f89cc9027134c26788131e5a22f2004c00912e2133c4b44dd381ae050a1dec2d107790be67cb82728437086c17c4dd1a14e15c431f855316cd36fe2bc857307de1ed2678c3ed1bb2447a160c24b028a0b0467848618dda0502148c29109062182639c4d109a626f2430cdbf142a36fc430865118e627ea6e1c2b51a4d1e161ed87849b7f1684430c86114023d1450d4db5940213446d9cf9d0cd936b66e28c250a0203646b790a3028936ae1bb902e9b530afc5c88335103a1e7c1d24da58d220a943104d99892614046c5cc5d01aa13ea6c1c041031136061bf837d1a8535a627085970b3218fc2ac8557080e2d9a6b1c4e107d2103a264c3f30991350e23b8487015d350627a86830c8934be1c08383015d1dc619083250702354a089cb970ee10406089810098eb156463a4d1b8a46345e0d684fa98eb18fc2ab87cf096d2e5e88b84b696d71a1433f862092cb1f7425d486185222594241886092cb0ccc15f8f4890c331d41488b6b067208cc813881d1e92091c14d82b503f22e5c40288610da611ec4b24c7585222dac1b4833918e9324e4628f45119d2dae19c82330cc232ec5b5831f192611b409287c31e9131d663a8f48972f19847dc8b9707160494192813f02061de2347c1b3015d0a4634785a5052228d62d08a34995716842d28a34852319841199027067233fc7a48247052220e46558d0981920b0a655c661067208cc7a48cab0c82057c875837f080201447ad48cb91963d144604d0583a60512681c33919fe091c1dd80291a0335742074101820200a2347ca2f0b461a3c5134c4b866607742728145024a11d41be82ad18951a3e3478cfd0cc208cc1998cff03ba409c65584e50c7e18cc12387dd028d1a3e67e90270466198419c8cff1e92091c41c8291090a0b0a148c66105220a4c3474cff85ba42aa67ed033142908d611a909881c705540714cab866a3d24156823319561802418c377066620c2675c4d113ed32fe168832b192e034c19246018cc2165c84c84010c0132ae33082331e92165c15682bd0bee32ac1bf80ae9957092418f82bd024a02ba64cc21305f1325e3bb90d693eb3d144fa4c85906627447a088d498f71a1425a4c79879637da633c34903b11c0e1a487028ec30d243b04c558bda36fa625c1dd192d311e041851103091c0e3498e58851b142434c41d983b20a343814c418bee17e40574c319eea19b2232c5f71d2211942de451d89ba147260fc3cb01ce3eea5f3c10d1e4d2f5e15482b3015d2f4e04f8c4a97a308b474b4129828e050c0e38128979f0a4c37547b1857a1ec2060c0c10115005600a8d16979700547994b79802a34125b8c0151a050cbe00a832e96cf005467f47dd802a1f7241cc01518f11f3e00a8be68f97005465547c5802a319a376c0150dd90a3600a828c8573005415c47c3802a20e230fc0150c3d147600a851c8bd300542f44481802a120217dc01505f51f0600a8ee2889b0054226431d802a0c723dec01519310eee00a83ba8f77005486a4051802a01420a7c015029d1ee600a90788f6b00546d447b1802a33f23d5c01521bd1e9e00a8fd68f3f00548584797802a434a1dec01507791e5600a90ee8f2700548714385802a0e123c8c0151eb91e3e00a90888f1b00546a14785802a418a3bfc01520dd11ce00a84728ef30054834447d802a11f23bbc01520511dce00a8fc68ee30054684476d802a39ba3b3c0151c391d8e00a8e208ec300545b842ab802a0aaa0e4c01503911d7e00a8d828eab005462a4749802a35023a3c0151a011d0e00a8c46815f00540574475802a11d2014c01500511c6e00a8c408d7b0b4c1a18dde8d33176471e460d81da31ba27ccd6309f1123e0fe8698888b129417544438bb2020c13a436fa18618321abcdab0cd50c1e166836b0caa0c1479f8357060d0d3673b8e548697190416c8f0d0b7d0d1e7cc820081fb172c20f81b90b82155469840a3802a340c7bc802880b3005468d405781f2015600a903e8097005410290290ab63412010c5cd0d0d007e00a810f01f9005602580150696360400a401d87620f4a00ac01d00960d2402b8247002a08543b181f9003e039c17686bd058e1dfc6f88778803f012c1a48057048e005410a8b790699005600e874300960afc3e582b10692015c12381f900b2005400f87bd043a0084265836f0e8e1e5c24784a901ce3c3c17b8ef50f85008600a804b0692015c12387430562007c10e864d00aa008200ec743009601543a4801d01461934010c3410e3605140258059081e00842218444814700743a1804b00ae005400f82b106920874123401d8e92028c0258055003a00541a490c71a5e07441a381148147012c02b834101451d263a1874900960d042658057048e1d548628d691b451d563aa8e870f891d5610a804b057e1d7c3aa876d0ebf16842d287c08ebb0d043adc6931cad1d5602582bf042a1eea3a4c4e506991d0e02580571e4914563218ee6814f14046e1409b842a3bca025c04b0672026a052cc3117ad026e04d81f90e8614540258343014a029c28a874301361d24025834f068607e402c84e1081e0f2c3aa8cdd0ec51d5666e87611c321d7a3a4c04b068607e4052834780b21d52052ccdd0eb5026e3a185150096015c02a801d002a026c053875d0e920d0c12280a50bae3cac1f38347022a))) (q (q (ReplayFast.packedGroup 6 0xfbc31f85730f69044600488d303ce232428785fd099604443bd85a1145631fc46c477b8ef62212088c1111b89232600485fd09062322478c343020a4282477cf7d0bc6103a3bdca27114a237a0f3c48303ce20040f384870ef61fc400488d303ce23bc2d08a2b11b2140463f48ef8012234c0f3876b11bd234e071892d0b4224ca400c5cf12d1079e00480e3100217f441788151192173c1c281e7117a134c79d88ce83cf0b840f348c9912a168445acf6713a922564ed84d31435079e10a836501aa079a447c8c9116920fe48f84d3120d20161708cc69003038c332877b0bfa20bc40a917122e61cb46328a1d187625523bdc00901c6199e1a4829e8bfb038c004906c853f0afc12582490bfa0a5c14a8da481d30d7c0d58ddb05ed002600480e91f7e43341f4863b0e36101c7f5429d8222369c17b83e907b61dfa094c10709c2433424b8128821f1a7c0c4401f821e084c102801e8013120c074877b00123fa40fc82150cce038c7dc880520be33743ed400981d21dec14e883f036e20047dc80e300120a7c1cb483f899618661a18618902b2494269890e900b24946de890e8ef7038c3bd8ec90796129c7f0477b88f6038c3bd410f85ea0bf4087877e8ef719b462186250ef624b200fc01f0efe0bda14fc72d053d200687380e88ef72404729890e8ddb0afc3488f87075a06941c7823104910a760748fb901c60a743328c4322e232bc45e88a51ecd0a7644c88ef1c1a32c2074c0e916be1bb414e80e901c620143f187fd107e30ec3bd8800853b120c37680e901c60a743bdc343111d0a7614e86ed102a03a214ec8950dda15ec30380e3053a310c2bd872d18ca273418389548e5b0dac4a4852b89a6255214ec0e311a60a7414f8c6512490a7e4a484d312490a763368627126e1df4496877b10b623bc492829d053e094471a81bb0a56402422d872c91a7038c7bb8924912b1bb407480e3001220561a188148fe30d0c3f8400991ea1954004866c911f0b4c62c908b0fb20d9406a85f504623f343bb4815890e1fc608684e1028e050c0d181de8fb30b4c785838d871a0d92376c0e9208a0cfc89381a5057e09241188d4281d3038c07490bd0dda1f5644c86550edf32bc33646ed81d23fa40fc80e30dda33743fe46ed81d23fa40fc90bd19ba07e40718f2d121d03a6074848319250f365b58d130dda0eb2074c3cd01d21dae1638c4305d6132c0738dc487a30b1c44782e8879b038c49680e310b6038c07481fd05de0ba4073862b0ad60f2c6928269924a3d1448d424f923a3d1448840e98faa22ec3ea80e301d21fc440a88a50fb103a63ea89d50faa11ec2bd80e3112a03a4452886e81d303a442888f711e224243b7876b03fa01c46e58269053a0a7c70b824f05360f441e68cf51c0e3b2c5ae8b6304762d6a44ac7d5057e223c66e8e04911f07e43f7c34904951f563ea847b01c61fbc4478c43099e22fa447c88f08f61f544708eeb1159223e3ea8caf111d1fde1a487f6911f23642b284a68fef0afc12547ef911e225412988928fab384c23d80e30faa337470987e303fa20da3eac7ef0fe61fdc46987d49c273cec07680e31f02133c41e89109c1b216c0fe892c9c0b038c4874ded8cda194c32a891298ff0b1c72e848d134915d61e581f90ae9275e2e98c7e85f30be4138483b93ae20ec50b40bf817e09ca6ccc3491ba134b66cc8dc49a0b13740838d051a590fe610a83f89bbb3d1448b4dd981c641326e8c50f020e36fe0e882249b67030c7cb4da9835a148a6ced0af071d34160e986e31af131ce61f81f918e5340e1e58fae8c5b03b43168f3898e73ebc1e584a698bf0dec785497181c630c2460c0c71795208609c813b075111b605082c28617092c185824485830f9c460429192e2208425a40e381c60b0414883e7171a11b43e248c189b6393c4b88821892a125c63047c587ce13847418551092a317a2bac5750af218fc2a885530d0a1f3c25d40e38f8a340c6d485a305221f14779821501c6237a3e2c0e305820a446d98dbf0f8a168c63d88b48f8b31ec45b47798e462302071c0e31b52168c14887c50ef2276a3e2c0e31b52168c6d989da81c736a46df8d031f3a0a445c683cb1de607e42e48efd0b460e143e280e3099631cc2678f2d13d60ce40918d051041038e6ce8123095a039c07680e3104136fe6d485a31b663e746ce8a009b670b04148846d9f7a19841198e9b08da1bf474e8cba9a070a443bccb8d1de6085c2e48efd0c9219841198e9b08120edc3bc8d029b530b044f282c11e7e282a6c0cb7109e931ee10a8d5490773d0441d4c61842e265e1038028863f0df418f47179f5e103475a86850cfa3ebc7798541080e1c5a4b8c5750af218fc63d4965813e02b424548139c5a318424542c189060b022b8c7cf1f890fbe00b83ef1b7e429c32485710c7e18e44b2457381fe4442160c2c10522173c1c28025217a0f9c6d48e8285830b0414889710b9e0e1419c812301ee36a40a143bd89a6265a160c2910b9e0e144b883bd05820ce40fc8123004a15cc7418143028a0f2c07381b71b02204c45e4d818a5a12b44e6457392e236a2160c2911b020ce42e78385024625c42b990a5058236a62658db29b0343cc6c08da892e30a442e786610a9a08cc8a58e9a92d30f9c2708dd092870cd41bf8125063d25064a084d11285) (ReplayFast.packedGroup 6 0x2426785a513f51dbe1a48dbe8c5f1e4447842c18aae0ffc1ec84991d590a461a18146822304441608e730d0a0f9c148411182221fa22b0c1d1214204fc0448df903b619fc7ef42c18b16003c16083e70a1e0a468188290858300242d18111112a310a0fac4e1021a1a146dd41118b16003c16080e30f4e039c32a8e4b0edd002600480e302221c443ea87df03ea195408880090fb6433424688cb058e310c3eb862f0ac20ba23eac7df03ea04440048343053a1f523efc1f51f821f6a0fac111001e07d4270810d1ab20d0c3f880c7028d0b9e3c9802300a9044600480e30fbe04444858f3f122d044607180090222003c3ef87f907a2225c0838d251f8a0f2c1f483db05ce125a3fcc111001e038c00487df122e038c3fc8f3f12151fe60838aa88fbf13940718111001e074c28587db020e13223edc00913ca002462184cf14151e9e28581d309ca13260a081471bf2401a088c4e501c6044408281d30a16060c6fc8e6c8223162c28e8479043e002426480e302223cfc40f877a8b1708542c5834305e91d7651a8a2e8e233774490458b8c820b5416b876d1fed09ae1358df2899327dc2d089fc843f003c2b8821e860f051407d9196843f003c2c5821f09ca169407183050af627542d2834301c613243d384cf12e60c1c4a582d30d7a0d944388df91da206dc0a244c9899240da10fc0090b161394071904b001e0c1410f40578686015c8454305868607743ae8eef035e431a10fc34300121c443bd87df123e27744b5821f10d630ec3ed8944843f0d0c10686bd048e251410f83048fbf0d0c2bd800901c6133c48b8a0312ea0c1c4a687dba116316407c81f90eee385c1ff90348e23002407187110fb613267a389ad01ce0f2c0a1840f022e1322388cc43122d162e00787110ae315341a187df1fee366c1ee877e83eb00244e481f48a8f084c0848d9085cf136c2838c752096192c49a89290a8e385c0fc82e705d60b143fc85710b1607da3fccbd10e350b9e07382e71cd23f123fac3cb1f191f7e10b831a8fb7310c48f47d591ea310a37ac2a10da518b631687db116118b626988ae87a3038c49485a1125d003e1e8800f1eae1754071862d219233c2316c3d1001e11540fc800908f23d5c07186f50b46237c66e87f5120e20fc31646f583f2239437a8817105638e43fc46f599ba248448584d30c59003e00483d1001e0f9c24986f51c9e38c2007c00f01c61f52007c7df0b46003c1e88825107620a479f881a90770b1c7978cdd03f221bc4ca89db1a0637da412c0e30ffa038c48d8f3d121d1fa62fe8c428fbf038c00487e911ca310c3ef8817099e20923f4c89712161fe40768f47122d1f7e79d89e487a30f442d288d911ee1f7c28383d10b4a038c496849313491f7e1e885a501c624b4621898514291dae0ee8fe487a30024472800907a2038c3b5893a87a3002400783d108f220ea1e8c85707a2213445488d50fd222da1e8c2c719ba0f440fe85650fbe3e34435485781c624a40718857123e1fe477488fc9067039c69247e99dd21fa21e8c9d11e5e20ca007c3d1001e1cbe158870287a3003c1e890bb10221cba1e8c9330b4a241400780e3130a0ac446383d1049d261626889fa926724140048a2109a2282a482c1f50b4a038c621824e9077002447a81f48faf33ac50847a78fae24123bdc9d1099e27da388c00901c623d40fa85a51f3d07d60048dd8801f003c3d384790e220f8c27081f5092a3a0a388cb9d01c63f4c33280090cda1dec4f7883b0b421c423d3c9330f4e24de1f390ba8f4f003c499893709b623bc4c283e907b6141c26d8493171e371489f852101aa362c23a88390f4e0aa4885498589b63a0c24a8e4e926f25c40048937130a16944fa8a0e930b27f42688a16926f16842d18a2e9267003c47b821121760f2c408893704de0a6c004893301c6256c2d18a0b0e46252249bc8f72176003c762876d0bae08442b9827106d20a6c499c009072a26142d1896b1e7e25d2388cc85142103ee0a380d30289003e499800f09c232340fa80fb092a24da24bc63b1fd61c6a007c00f12661c441ff84071c9e349424b893790722f443e74711801e25c426589330012103c1f483db0e2216648578051048a080c41c871b01f63f12388c93312e2132c20783e9001e141c024c22d0451003e004896519ee25c4265893301c6003c20083ff080e38b4245809d018e030c77780491ad2091431d820316cd003e46185991ac608b438d87110d0a003c88d4049845a08ec5b387cf00921c6a499d0b711ef00244b888f713ca16944ea491f81c6242c2d2890491ef038c2678caf12363cec41448f59392169445a48c987ce3f9a425c27d21d11cb60d58cde87370fa402184bc801311ec00442298e361c42004c009056a1cb42e980e310960e6c1388f7504061c6c11480ff10720f6c6d187aa8e2326ac27087110f9d22f615a85d305f122ce2e98270911f08b416f81f6909700242e98f88901316844ad477b911e168446384d311651cb64b884830bf91896269884a8bfb22f42698808873701fc1cd4573804a005c3d341e792a2133c4a441118cda189432a86511fb623ec72989268013120c0f3811107de11ec32485cf1b7200240718665090e0e14873801701ee022483684cb102a45cc3968397036e050406d818087df173c28790cb07ce)) (q (ReplayFast.packedGroup 6 0x3740058d59064a038c07441f5849204e418c896881d33e7415240dd86fa0374005858b01d2314c0fa8a3d0daa32b430541f59fa607d21bec54705ce03a44848313004e2dc401280dd00160cfc0ed82f71c6223bc62e84fd0cfe359447a437b947a28ec518892f1c8d0b067ba82a58bfa19a20edc6410c7a0ffc2b08d0a81d3151c173802701ba0cfc5b881db041a0a9418982c1112603a444a84f70cfe204a160c0dd09d2002c0ed820d054a151c17384cb186228f40138b71004a0cfc16086d506f60a6c307437b99da344c3a8858e85830834152854705ce009c5b880dd067e0ffc2ab82c105ee18f468588b31dea3f3c6ff90af061211bc33f84f8858304e441083a50cfe0ab411c8d8b077223520edc54705ce009c5b880dd00160cfc17e89a920ba076c189813910420e9433f8d8b084238b2152c547067e1f520edc8950dfa342c35d824680170cfc326800b03b637c41528c530016015c2ad8025004e151c47584270cc60b047188d4b01450bc63ae85a30b4a289a152c33f0016422c02b854702720a941d68ced0cfa19fc1bd837914c6009401382490b7a336405142a589d2002c19f908b18b2015c2ad80270a8e0ab415e8239054a19f4410837b0f1a0ff4178866311d50bc66208598854b156c169836111ee16fc2fb878c80170cfc326800b03b71a4415f83cd1ba9002e19f800b18da03e46aa82050a8e00a40058d55071e2e44813833f0b6619f415281db06fa02bc21182f08b67156c4a6896511ed0e3e2ad9027055a0af411c89131286245405782f188c61712005c547067e03740058b990fa9037619f86ed053d002e178833f05ee151c173802701ba002c33e82a5071e22c2005c0dd05e20cfc17b82fd0a8e0b9c4a583bf0ab616fc2d986eb001516ce31e855b071e25ca06ec2f1067e0bdc32182fd0a8e0b9c012877f0cfa1a1406e81cb0b1f428c49a42f18a8e0b9c2ad833f05e2163c1d38895129a204a2c7c1db0ab60ab44a6898f11ea072c05784230f3e1712178c5b305e2151c173855b067e193433e868d0efe252c43986630492163c2df477f8ab60ab415e82390efe170c1ff83b9078a246a3bfc025004e0ab43bf45b3867e26140ed85b3055a265447a81cb015e151c173833f084617142fb8910932b0cfc2a382e7130a156c4a6898f9042225440949858a8e0b9c2ad867d12eb109c2e148b38c8218f41ff85951dea22cc11c83a68b670cfc125438f912a190431e83ff0b663f3c2fc894d1c5e0e3a4b9c59b1d2208e41d2894d112125ae51d89b913ce3bac5184969840a193464b83bb1a01253620e8d4c8b8b156c2e2494b8ab6170a49acfd109ed1ad64da8a2d14661ad44f14933879e278a497c59f0b4a28da490c3ff0786198c322491b804a1f042cc88d50f4e118c20e848a922b108c24549138b9623da488c2f5048e0b5411b490b81a20dc2484c105174d0f3634883cc920f10741734905920a16042c18c22920b2ff42bf8c068b7b310411885bd084602ba481c5cd083a44d247bc00b0b7d1dfe2f9853b0016156c62b45f380b216fa1a0ccb906820afc1248295208a072c102869103b6010c07c8777015e17cc5b5877e81bb0d0406e83a8854f02ec1538cd719e523d618383a891d719341698b7891ab155c2cc8f530791231e3308cba91670a646ce40dd85ee037409f4001805e00b400048b184921aec1d348af8172070a44bc641079122560568ca8912706cc69d82209123031c245483f892620fc1dc84fa90d739fc334482b9056021c5c2469d8d3a19a242bc1f91cf1214e4ea84cf13f521467f1898e909b009c15a8839116520fe249907d184920ee32981f49057174c15d827090370c9440d4825851e08da40fc5cf1891206e7e986688fd302cc3f4405785a6015a24ac653181901ce05980728627140c5d140dd862603721efc49507bd0f5e01883d6850f02dc14347f981a2458a3f8c4592339071605c81c48fd300dc6a847df806235aa3edc0bd2311070605e81c08faf173489b428b85162f723eac105001d1e9e1e4863b0b35180602283f08ae307240c143258ae20c92195c2c304950c96300851d0cc20b44119832d064a1e9c195812b20891e9e3d3851c8eff2dc4210875f09e91bb61a186ec8c0300243bf83430faa1984168823306420c943eb832b1ab20df40978c270ef608cc00485430c011f5e3d387d58efe412c0fa47a785a21984196823306420c940d787a70483316466082408f4f0cb410282d10cc208cc67f8c990c9a1f045bc410182021ddc17e477f801214741968f49053618422b0c4631f9d150e2a18641204215a2173c3430efe0b9a28ec009043f3dd433541f5801219aa0ebc21102230ac4125400f8ede14442b0400981c600242d18111001e075c4838f3f1225075e0eb851d001e087c071857103a63d5c08890b70f4e039c07b8385090a39d40a4815703ea3d1c48a889310a6365c47541f5921222444288d9711d1075e00780090b46044407181d7107e37b20ebc0e3001e044428e81f5102a075a0fac58b0a39003e28e8fc112d207d400741d781c619b40eb8f1918e6240a28ec1110012038c2d2892c85231344488411182220a4438e800e852304440868d5909c214741a18e6d05220a740d18c708a3b044407184db0a0e1474007810703a61322088c111001216944ea8c430222) (ReplayFast.packedGroup 6 0x361c833905a8203009c17e81db00160a3c1e183b71fee0bf401a81c705ce17146d3851d0202102c15242fd87fe0a3e01a82fd051e0c1419f82a5051e0bf401a830509d20cfe01280270eda0a74005851d17320402182c035038e07fa147c28f006a37843218896851f071c1e3828f1e960c1218cc59f06dd0c1622e8e2d12ca298a147c03507720f1c00582fd0a3a071c1c3907f1fee07fc36a82f1186d040683f828f02010bf60e384270b890a96152867683ff342c6f041c7806a007c01a81c705ce0f040ff42e7877e007a0e3c035038e0b9c2e8861718890b9e01a81c705ce0bf42fd865d0bf6007c23185571f9d0bf600f82f58ab62532173c00b05ce00d40e385110c9a1a5469085fb1bc2190c31e864120b611bc7e742e7838e00d420d801e854b18f46f141ff8a0a416c27d846f1b51071e0e3803503fe3782143c0e7050d0a7e4aa897d06d624920e3c00b006a2e6414f8619038e025c375879e853f002c01a8de10c822e6414f82a51a6e14741fc864320ba07e426584e1060a0bf41e582f4854b00d46f086431732002c14f82a51dea08c4173870920b50b9e01a8de10c8204145cc83190016170c17386851bf23f7a17ec3c9003d0b9e152813f1dea08c42fb879085ab155c3d342af85260b0a152cbcf0c0611b4531429f806a37845cc801f003611a4005829f054a371c04b848711e209240e38308854b11a44b28602853f2e6477a82311b8e18ba143c94918de2542106c457050d07d68488522806b00d423c81f4806b08340fa803500ae002c14f8503093213d429180ad0fb10a7e05487d8841b07d401a841b00ad07d601a805705a619340fa8deb053e07d427280351ffa1af4169864d090608341b285db1bf23b0a106c319006a31640fa8deb041a198c02b802505a61934025420d806a1af400582a50b32025c12441f5806a1af400581f5006a015c169864d041a0a7e1e08920841b083401a8057004e0b4c005829f0dca092415787d8853f00d4106800b053e1664152c2310fb10a7e2fa87d8841b00d400589650fb1037604e8ffa806b03746ef8641224600d20ffc63d03cf13a41a2403581ba00d47da8ddf05aa076e10682fc806b07fc23c80dd041a0a7c06e820d04b2002c1c382e5006a147483f83a51bbe0c640ed403581ba08346ef82d5006a0bf2074c3bf0b8500d600580dd1bbe08348768e6301ce07fc272831905ce03a41c3857b04960ffc46d8903176e2ddc5f88c17183200d43cd40e9858a256407482a5067d03a683f83ff081e0f2c0f380e884eb44d413841ff81ba0b2c18c80dd068217641738ddf0c82190c106825900160e1c17286950d320f641c7851d04ea41fc68586d517e630ac5c1803b03fd0e3e32089070b8509d62ec85fb04e209d415484411a7e100c1e4434181ba083412c800b070e0c6417283410a3a20ac83f838f074b1b542fd8bf3170600c40ffc0610d461a6c0ff81e518250e3e06e820d0682377c18c882b03b7076c1734341863203742e682e71bbe19044ba40e9895a252206ec0e909060372182c51d20fe040216bc2d7181d0bd670b834085af147483840e981d211e406e40e98b1603746f5800b01d2256416b851d02010a3e28e8a3b13ce0bc480189b881d30a3c06e80e91bd60bd40fc82f106090df64dd89e2860b15b42b48de50c4618ac4d7866906fa0de217ac28f060a0bd21bec49f079e0df46f389af1c9a23ea1bec9b1135e196447f433fa0fe256c4a48fd30a8a1a74738428f867e0c6406e800b05ae314428e8485051e07e417383ff081e0f2c70b8a3a81d3137407442d781ba0c640058485051e081416b428f84960a3c12342d785ae0b9a1bcce4d121d03a608680e8867f139406ec00b03ea037218cc2131c450c1616a82fc83eb3ed42748d9303ea3bbc063872485fb092c412824681bb0bf41028213060a002c17e821501ba0c6428e907f067e04021a0ca0513bd0cfe5118a0d1372403c4f3410192ae24ac51482cd02010c6617e8213040a1e4c16bc55b004a109c5b882d6860b0c4c3c942fd860a0bd416a824704960abc11b82fd0212186c6858792860b002c1c38319060a41fc17a82d505fa042419f81db0f250cfe36a85fb066f41c4609430585ea190432182fd021203e4182431985ea190432182fd021203e428e830585ae109c17342d79a963172080c9571c6a21fa06ec10d21da0bdc102864305ae04041ef850101ba31742108f0685e30bc465642a592b2202483f429f856a092a147c28f058507d6054808514c503a628a82f681bb0094280842718b90216054809d0585002e0058c4b00161394182400b81ba37c46ac80dd1ffa1f4c0058fb90d7a151c19f805718b2422c62f808503f207d4074800912d507d619f8341053d03a60fa800b01ba0cfc7fe87d3054a31640fc80e8854b0cfc73381f501ba3ff400586bd067e151c7dc805718b2317c0428d5903f225aa0fac0dd1ffa002c2a380571ab2009c33283250cc623ac0fa8543116907d6005881a81d31b543058a391c8e28b2042c41b07b211f404283792255037619f80dd21b6355463682d1066e03e407482a5063207d4656431981ba39f42a38d55040a0cfc63680f906fa002c152833701d2356416890db03ea1b5418c437d862600a218cc60b0d6907d615f8daf03ea3e1a152c33f0cc208cc8138cbe81d3))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc06088d884d3030417b88368183002c060826913423d144ce426981820b4c283826901c60e043378357183e3ae21c0c0e31f4a228a169c00b018209a4071835705a60e0475c80ed0cd6194c4c6438191423cfc45142d38fca201c7db8eb88183002c1698269070203021c7c5550f710e0607183571d720f2c07383810cd619bc32984cb097a12e4283864313e63e744148c8710450e060718357079e414a169c26901c60b467a1866a8183030413480e31f0a19aa134c2d104d2002c28e82d30b4a0e041c783a5076e229417e8f4510e90ede2d283a50caa199466d8dbd102d0e962d28a20871f169438843818b4a232a134c2d104d224044d08f6f133909a616982d1068a09a42d0851d114a33742b283811716104421743818a3a370c442426985a209a21a2c00b19250b4e1688e4d04d10b46241800b05a20b4c2d288a90b4a23f440583811322141c825834487033cf44cc42d385a60b4600582d10b4a412c1b7850707020d142d2893a871b0bbc17480e70c56403469243818b4a23921b7c5a506de27941e788431e761c8c48b436f916e0f3c3bc42d180160d5c1e5836f1a4a039c75c82d086df0d5c1e78378868b0b1c4d2848d228e3372169ce4d12010b2e31f84f68217171c05482e68183042c17b80c119f90a9607182a48183030400485a10b4a0b4c08880e305ee0d141659022868b168446988a5110903061b7810b071a04441c087f700160d243f7824705360304119838f1c9a216c1a287fc871f1844472438d934213444ce438186de0e04268879d14010e2e00588c48703042c3ce8a1a85730d2415c436f8cde038c2d287f720990b4e00588e511be0b2e2e38c5483e71b04462411186920442085c37b21ae07743498e8905ee0ccc1b782cb0c961ba426e876b028a03ec08582d309de07cc123436f86f61cbc0ee86931d120ccc86b84e50ed6051407d812506de192c374810b05a6121427787bd03e60ab464f436f81c60dbc657866e86f707741a4869309ca23d21b7d1251d7221bc07687e2868b07f40388baa86871564447428986060a2216ac55905a9076e1a781da801f0d2400743418a1615c219bc0a10f950a2614486e685fb0a3c17e80a68623173485f915b188223da165c83711b2038c4ea885305950bde17b8311065f0ce45b6432d8f1e3602192c07f21250c86187824a8207040c6c143138a3e10945c7431184d63a9216dc50102ba20fa16ac2db0e290b4e26e8d2c85a33c6433542cb81da21aa147c7d700820faa143c1ad015d09ae7798008848713fc27b422b879e21c210ac0ab0851084e4a98947099a253a102c03f04d5079e4368877099a21e202bc057133d026e04d890c82bf3d844e9409b81362462084c1091232195c49841098cb2196c4ff40fd93da271a07cca13106a06ec4bf409b899a248a02bc4cd133501564168819099a209a00fcb8d0011002e326801f00160b4c147832d0cc208cc7aa8c6d1aaa034c10283bb00aa0cbc6ae82d48017007c0058343051e0b4433082331eaa231c64c8cff024a0e2c3e082990b2d007e00f81e7051d012e26f8c68803f03e400f82d31ff208ac00f828f18f60c446aa81f9065a31b407382d30016015c1b2814918c6026c02582868137007c14782d30136456c07e838108e503f6785801e80af007c1478d550426026c2e58057120e252a025c32504863c8c50f8f0f1431007e00f804b01f311ec04d404b8456012c07e8215051e0b4419683110136002c18980f90212057c014421580960a3c196822b1b6e03f60fc821506f5012e04d85cb00160a3c188832d009603e40848059067e25343bb80fc80970a3c196809b1b6e107c6a686390095090e40c88271bd220b200fc3431cfa007a04dc343003e026c0f3c65f03cd026e04d822b06820b2c0fc821512d5026e1a1801f20160cdc0738341013608ac16581f9040a084c19080f904850c861908a3085970d0c6aa801e81fb0b2c07e4341821a0cda19fc22f11ed0cde1a18c6d003d0c964fc89d31bd2284a190c321144a15142b48a251346167c49943218ad618a42a284ab13b10c16436899300e22062143c98912fe0a1c4c142fd8fae00f41f542f79de61472173c31d0b7d0b5e7b5909b09ed090e01484270c3d0906071866a84570a3c1a182d7064a08cc330864d0aaa2e1c16883211eaa06bc11590270eed08ae1688321001609020fbca07099e27820afc22b04860214660815f03ed0b5e14780e31d490b2e117908d048503f668482428097107c1028d4d19320b44326804b16e2048c85280fd1b610a9649485a3124d0a762958940851f0d0c00f4287930e11fc42f4225871a0d820ffc0c91abe0d820edc4e3193503960ac80e4838f0ee421b83f0820b423416140ef8e363f1201ad06b1ddd007e00f80350a1604140e98224803f00d4077801e820302b47b9401f806a007c08082cb0202076c0e384e91935076e1ee881e838f00d40058387038e04040ed828703fe14742438a31051e0f2c1dc83b707b21a7c14e8a370a8a159c2b5857f185a30445dd85b104be221a14ec387066d0a3e01a800b038e04040ed851d053a0a1c23d8387146225844f3828f079e0b5a147c96311fe219461d89b2850f00d40e3810103b6002c28e829d20fe326c63584cb0c7a0a1c17b41db803600942e385f28203040401a841b0932) (q (ReplayFast.packedGroup 6 0x2fec01981610fd22eb40bc817717d62f7c28b903c81470074022840d080e30045b78bfd02162f3426180a317fe0d647538bad0e26204462d81770719028e5b78bfd18022f3426183e3180a0c5c2f183b908ba0fc424580a307ee06940a2410b808a007418b80d305ba178c21b83b908ba016424583f10146042c6a942dd82562fac2038bfd16de10346008bff05ba06a4226816107861082226c1a910222eb41ac84bf0843163460142dd97fe00740958beb080e2ff45b7840d18022f7c16e8811175a0d640b284bf00aa300c805803485bb04ac5f5840717fa2ffc5b7840d1802058416e83c3897e0f0c6c7440382562f32200c6a5196d0f8e2238437175a0d645ff43c38db23a9a00ec01d09c2300200ec01d0996375a00ec01d062e12c4257840718022ff460283c30bc6117424583e307ee100483d8c2502b636b2200c18b16de13c45ef81a703622fac5e680b912150fde30385af17fa0c5c057831d04f2301c482845910910f8e26184bf05ba2f321e1cb6f003a101c5fe84b1180212cc257849d17fe0f0c6018d170b190f0e1da84bf0bca0d645f5851b17590b7616e8c02871b1dd45ef435999f2112200ec42b06b204e400e8bea86b30f8c6eb401d893a12c45b78bfb017200cc2058cf317fa1a8c36f801c840b0814123433f974a2f7a18fc4f117bd0c5e064824885cf064c0c88c03228a2fe2171ca910d0d08360ab820c85bb06c42c6429f9e6a238a14ec0830bae415a147c1910e6508366b68efa840f0e5c0db838c83e3192425c41efa0fe0f044ac41b58bf60a5c47b401188c21a3a003c40111ad001622c8585000e3a4c00880050f520fda0acce0f004e466a091c5c90a9e0ccc1c2833f05ba048c201831e824f11fc4274121818203960fc80e1987a19aa049c54f1a8a024c0dc828e81b312fc2638bd881af0d3c21040a5843208240144055905e0152051c4830b9e1b845c68ef303f2147c2a786070abe432c24380e10146029432f80d70f76039406980d901aa19fc86791511a8606d409b800b024214bc07183170539015e02b8992824310341e18b7b1772038c2d640e58c76153c2f484870b9e0b9c09380e481af173c8a686e0814b2e3477980470c92153c2f484870b9e19145bc81ed1dae049417340a38b9e1b842a78ef3171a0ee4023812101ae028c5c68ef3008e153c05240d789021132052c0d70ee6029206bc649040e2de2052c1ef05c5028e2e786e1171a103409086711de6147c243854f2196011c1dc83cb0c92029406b914d0f762dc40518b79100a07c422681591292254444e829f099a1c8c3068359131505665c684071dea199a06bc3b90a9e173c32480d70e861f7487c84f320c20b9a052c5cf0dc22e340908ef30a9e011c1dc8649014a035c4cb40a58b9e1b845c68ef30a3e121c05280e1808e1a7c7cb8209014502962e786e1171a147c090854f1de6011c32482070f762dc406581f101c22f245c6840d080e181c6278b890c360564052820d177a2efc5d78bbb16ca33445da420d97922da42a18b8116ea2dcc1068b7c8a87112405986a106e21b3c5e38e8f178105666048b7f185e30cc61a8cd1182904862e786e10a9e2e34779851f03e2081c2038edb0c7610343dd815909ee19fc8a88d43024206d48548663026e326a0acc1591a864544344866283e307b484a86c881c319140f880e10f75147e275851f0c2e1c7a297c213196211b228fc54f0b9e16fa287ceaf0aa2153c77f436f86de4254004436fa12a147433090950a3a08cc1b78597212a1474119850f0c9617ac28f82448a573ae4470451f8a3a14560fc851086df143c31f836f1f4e12d2288c0e31cf10c662ef831884db4464136852e89c7138c7b8863b0ced140e361870d098e115c8ae8ed489fb10e482740a597aa029227cc4630c050cfe199833e875b19fc1d644ef8046005c10e44df97fa115c601439d896a0f843e740bf873a02fa25ec63f1e6e1c6a05fc0bf05f112e62e48e84895b0f2c0fc8092867f0afc5c8881d1a850c7e19f831f11ed12ae51d9071207228da24fc653117d123624680e71f8911fe43680ed0fc111ce33e83ac8803238c2cf88dc87bf08cc7a48943057e0af415687b107be100467b8f5a88db233478a88b888d326e41e789e6888319fc1d443df8aaa0f7a211c84d005110862718c50880708cc7aa43bd877a21421fec04304390f7e33082331882165a1ecc50704510f263c287aa878f0ad467343c188f611e41e043c3881a309a1ddccc5089103f631280fc8147141477c80a2843f0e0410f84e518cd087e1c090e7043e16941c08d9907750f061c0821f0b4a40141ddc9c920750ede52d874114ed0e3665e870519690e0628e8269071a0e021d2c5a512bd0e362aa81b887030e04655821e870311ec134436f87960d5a1a2c1ad0b1909a600580c106de0e041b78345018207e413485a50906337447e436f915a0d161a2836f01820e060fc8c3f0996337417780e71b8a20521b7c0c1068a120c0fc8e79071a0dba1a2c34504d2169424188e484d3215c060c00b04d20e0417b80c11e8a2852169c6a300c109a617b80c104d2038c7d289fa84d3030417b826905a60e0479e8483074a0edc28e85250cca43c44ea82f10a0e392c4d280e70c8612f41f480ef045a32221dbce4d074b030417b892c87030bdc06089fa85a7) (ReplayFast.packedGroup 6 0x1b3c34b86af0146052c1268bf4814700745e181670332065c6018bf908ce1d8c05140b596de02f45fe83170172034c35086a70e1a1b7405a816109e2300c2818bcd035235bc6fc8dc90f7902d622e8317081a2fec085848b180a45bc603861b05ce02d45fb87bd009e0452085c5250a6206fc0c98c0281a700746518bc2817b2dbc00e833f178501d603a8b6e816b0a4c14c8bf7009e2fe203ac01d174a2f0a027c0bd037900de12184050c76165a00ec0b517f600745b780330349007635186df02162ff405a8bfb00ea00dc00e831708f2120c5b78489180a19e40198bad009e0ebc1df83ff17fe10b44d383d4809f013c5e680d315d2045c321863d0fba091a08bc10b17fa0c5c01b801d08f212245d686a70dba1a9422f804f179a14940958beb0f122f7c6b781171bf234a43308770822f013c5e6801d0e6a09e427f80371ade0c5c03a812b17d62dbc23c8489175a02cc032804d180615040c98693194e116c6e483610e5a301a027c0b517f601d46008037003a149418b804f01aa2f7c5b78033034a1a8435386c30dba330c60184790a6e12245f587891759013e08b804f00ea0512027c01d009e14dc601404f809e2f7c03a8c01003a14942608cc30d9a316c39386a709aa12745b78037003a0c5c2248bad0a7e0e24244828d22c9013e0278075180204bc60184c1033a063401b8d6516de00740ee83510342042c5fe8525062e2ba422f853f179609e40ca8d190a6a2eb4032844901661a84712901517fe116c1df84fd183a301a0cac279007a010c5d68bef08921a843778e0317e9063603a8117028904be08b8075028a14dc00e4119806640f2085c10b016a01d46eb410b821611e400e410b816a2fec01b831709122eb40858bff085a2dbc22486a10e322e7a085c317006e12245d683f300ea300400e852502322f34261810b09be14dc5f5831f0d8e1e2208cc075180202d45fd8b6f08921a843868b93180613c4097410b806e01d460080b517f6007429284c31a7a1c4c62d870b0eea135c5ef80c101aa042a08ac1ab17f102d603a8c01006e00742928317080e2ff40298811175a019405a8bff08a22dbc22480b306b21a8435384bf09861b746018bcd08c214dc0d88beb006a1e245ef8ddb015e34bc13c828f17f102d603a8b6f077210dc2f1803710222eb42038bfd008a300422486a10d4e1b0c36e870b016a12741f88ef3022a034c06a8bcd17be130c3ba41158e86045205ac07518020074292910309aa2f3425f812b180613c45ef878917d501d6272801c806f01d45fd8037175a05e45f5817717be063400e81610a4a2dbc05c825680eb00dc5d6817917d605dc5ef818d02c200742038b6f0a4a02e40df86db0dba1a9403a8cd317dd01d62238ae922ee09b45fb8bf509be2e8201bc07517d62dbc01b8bfb003a02d42068c00816b02cc0b0852508921a8c35386af0dba06fc6c7819118062fe43a480a397ea01cc5fb407582c200740b98bdf0806065429b853d1806300466186c50da233a201bc01d006e02d403a4037803a00dc6008119179a05842928b6f0a7a2fac0518614823300dc08c4257837e028e20086da806f00dc5e680a316de04be5ef801d0a4a112435386dd0f1204ac5f540a382c205cc5f5836d085a2ffc5b7859d00bf13c46014037899600dc2608c0300be007203ac1d317d5017e08b8537028900de01b816100be1acc03a842d17fe028c5ef819504ad028e0b084f102e6300c5f5859d16dd017e0b0801d0a4a316c36e87750c2a2f7c0b98bea803b028c5fd805f003a0584097842b087a2eb41b6c03702ff2dbc0bdc4490166353a097c05f003a04bc5f5817b08ba0c5c2458ae91d6504be602805f08ba0c5c245812f175a00740b080a317f605fc5fe83b116de11243a086a10e1a37ec603861b17ee09745fa417f836e05842058c0116de14142ce8c0309e2061209cc62d08d904be303805f08ba028c5fd8ae9007a05fc889844b04b21a1c30e861717ee301c1408cb316dd007602f8317003a10f4244401d96de2eb402f845d01460c5c00e8023002e009406a8bdf048e002c124812f0916143c2da412f88921a8c35780b301462fec01b842b0e6e01d412c8165043a2fac7ab81391d05007600e82470217002c776405f8216017c08cc12f1801017e0518bfb16de00cc0d2805f175a0c5c0858b6f01462fec5ff83b30d421a9c38c86dd023206c40d18c0317d6363c20981610856122208cc05f175a007408581190146132c207845f00be2eb45b78bfb02c205e45f5859d0a46300a08cc0d30016459202fc10b0146132c2078b6f17f62ffc3f48449085a1a8439b871902562fac5fa816504ba017c5ef8bf7180e06a4149873c82172f345ff80a317f6301408c8c01021600f40218bad16de2fbc2b28ba88233028c5fd840b16de2ff42288c9508162ff402784c70232300a16ec46100662ff402783170172063c8838cb71aee1a8448286cf0e66451413c8bf9015e0db40d68e0b17bd0466230840b17fa11440518bfb16de00cc60283b300d60c5c0d286a10e1a1c64880857b120a45145fc813917d61f6c5fb8d710c3616bc08c848a82172f34265810b0982300c23087070289042e2658bcd17fe028c5fd801d062e2dbc207803308be042c0d286a10d861dd45ef8f21028a35943ca8f1e834b01845b7410b8146))) (q (q (ReplayFast.packedGroup 6 0x3040fc800901c232ba090c47901c903f61fc8caf01ca00240e9866b01c2193c7ce81f9025d039609080fd116a002c33280e5027103f628e812101fa002c33281390012391c740883b0cd63ae40fc8651094a0cbc4de41a587da375a090c51d0016002409080e70a560484073800b0012069472381f90cd63ae41978fd8834b069409080e7001600243358eb9093d069609080e70016002417b81f9034a038446241a589a20bbc46740e580120392090c00b0012069409084d1191a03040fc81bd01c2238472388be837b002439086850cd603847398fd8824306940058009119e04842658282834b132c2498da081cb039417b41a3801623920ccc1f9065d065e00588ce832b0f442d282a4831b0df44e78fa882ff32c44aa417b866a0f7a0b8c27b03ca3842027c191009d000e0618002829b156411a41099fa60422011c0231099052e1018342825f3fa438b40e98ab603a208fc65519ba07e4135866a822f3c6c1e58fb105dd04560fe8f9282170adc34281d481271ed48904087810e024a069c0b31c12332a067cfad02e102f62a790ca803f0f9c00f40b585e63bb2051c4c71929023e343863706c102364c58a2303762112045cc410f45021e2a782010412086489c8427005101d6060851504d1017e31f856f0975009e013801b0439001e468800680a702ec6fe803119c900de284850b0181008604f82932265007602f8087003a2f0c5b7802f05a600745e18075180212945b7802117fe0ecc0178c0507ae2fbc01b8beb062e1b7c64083d3085610b45d68f9702c205d40298d3280eb102c02fcb6f003a2f0c017805f00422ffc8978bfc80bf00dc5f5805f03462ff40458c01097e300c2c68bfd0116300425f80751805022e01b8beb0266017a03ac0370a6e2faa02fcbcd17fa00845ff801d17862dbc017807500be3a9a03acbcd17fa131c2618c03180200dc5f58533034e163201cc0391a7a017e38986d718b61aac3a29086806f00845ff806b00ea2fec01b84530326017c5b7807504f200745fd8037036e0c5c0458bfd08be02bc085813e811700745e18039011e33cc350827900422ffc22983f31aee140c2bd8bcd01162fdc046861b09f102364828c0481170c5c13f828117f23474603407580ea2f7c04581a916de00845ff803708a600745e18317009a00bc05c8cf30d421c3438c811f04f202bc231845f180e2ff41da91010bc2105a045c037003a2f0c5e68b6f005e02e467986a10a06034a043c40717f5017e5b7804d017231dc08c4037806e06dc00e814680a7033c5ef403f999a1f6c37b4037980610340108bff08162ff4228805300d600745e1831717f611845b78c05017235dc65b89050d420b9c3998279015e06b40d88bdf179a058c16e40218042102c02f8bad007e2fac00e8bc302d200dc5fd8039004202d4215817e80bf10f401f8beb0042102c05a403f803a2f0c01b8bfb0072008418b8ae900be2eb422e843d0a7a102c2458bfd180a00fc054808b180e021c8b7408b887a117430b8613063a05f47c88428810f1ea45b7403f804211742058bfd006e2fec00e8bc3062e0bec3cb8d071806137c5ef8bcd098e033c01f8ed480bf00dc05e803717f6008400e8bc302662f3406684f11806017c5fe84df1daa131c01f405f8816008201fc6cd0dae34f201bc40d00430084601805f175a104408a80368043017c5d6843d003a2f0c0518bdf019e017c5d68c01062e00845fd803f011a022a01fc01d178600845fd803901462f7c02f8bad062e0964043801b007e3fb45b78bef0b5e2e945f582fb04f22fd40f282550de61a9408a8cf2810f00845fd801d1786028c5ef80cf00be2eb46008317010e02360b08d330d7e1b3c0a6808d01e62dba010c4670146017c5d6801d062e2ba434f84eb21ea2fa40c18021034e14e429140a380be2eb4208831715d2117421e84f1180613b40518161010e33d45b78037003602ec05c842917ee2fac2e683a30a6a3c7a051c4ed003a371418b805f175a13c4601843d08ba30042088bc30146021c67a88111f2e2dbc01b801b17f6030405d8429094a20645fb85cd0d16373c71640a380be2eb42788c03082205d45f58b6f017200da02fc12f18060c7c02f807517d5017e5b7844900be028c5ef405f8822045c02f412f8822045e5b780b3006d045621e8b6f017608145fb4037806e2ffa085c01d1786068c0d4833f17d500de2898c01003a2f0c5b7802f062e117401b810b091633cc350870d0d861cc47788bcd022a178c2038bfd09be301425f83f7031606bc35b828517f1045622e83170916300400e8bfb17262ff47be81470b5e181c18b8d0704f217c4603845b0bcd042e22e801d178600bc18b8ae9085610f421c843b175a33cc0bd86a102c205a40b387010d862fac5ef8ef117963c7c5e6827907220e846b78bf906a2067c1b9403788f2149422e8513180200745e18b6f005e0c5c67986a10d4e1c3436187290e163bc45e6810b17f612945c984d917fa3df41df90f7180a15540718df917be00dc5d28c41039a2faa085c52518022dbc289801d178600bc18b8c05080e2ff426f84bf0fe21464603819f1a3a2fe2069c40717f9028e00e8bc302ce033c35086a30d9e1abc051814c817b00745e18bdf02ce2dbc059802f009a033c0338bfb0b2630042058bfd07621d0422486a10d46) (ReplayFast.packedGroup 6 0x294458f8b210066299a092c01d04920a5c2c884f8820b2c742238a6e820700cc0188ad681ef22d40af40d18d0619ec3408a5f159a29e45938741027605a4171408582c62ad2028ca5f0e6e29e200ec01d08ba007423086830c6a13d2010c0e500122d4200ec1cb0c6618c431b8681003a1214241802100a202146af810519de32ec28e40518042007427284830d0618cc31886370cf61a041548bd7039a456423c81b1028a050411e823f06720304081851d01ee3224014902511ed008600e84e5090612140e5829b0d0618dc33d864700422f5c0e69159036242440a2833920fe0e544c540218c6618c431b86470d0202141618d5f055e041467780210daa32ec1b0907f166900760e5801d024a1f0c3238a3d0c92191c518864717ae1f0c0688339164e167c0288a3681a318dc14d81ff0c9a191c83f8395113e03444794125824a192c2fe4125848230c2068c8a510bd028e0fe81fa803b072c34186310c6e18d4054801d06720dd409282d7064500760e586830c6a007411e823f014606cc06440a38c92192c12680a30c9218dc32380fd03c606c40d39091035a41fc5298ac1153e2ab45758ad50172335406880310d4208645188ce30d86152418084910ee9078e31b8647166229745798adf20fe00c40f1836700c237e43508aa5191603c2051c64b05361a0c323864d0c6a144c27b907b02b6028c83f839512de095c4bd40a38a3a36c4060401d813a02a43418635003a1d9c5e584f6803b072c051801c806b192431b864716362c948488268803b2c9c5288abf163602e466a86a10d8609ac0d881ad006a04fc54e8aab0996102c20680e71d9e1dd458f8b1d003a13141d8823915a612a41eb426b9636192431b8647164a09ac0d4836704d109ae0a28a9d0816140c58f40a3813a02a46a981b3060e102c2068a51153a2c9458f8b1d08ae028a0e5c67b069209b43d881cb07520dfc1bd826a84db02ac15e82ad0d0618d43de874709e909ae1a486830cf618d43d881cb07520884064c1ab09ed014604286330c6203240289077058509a683f81bf12b1099606281de83e7191c32482f082a7141c0f9407b80f601fc6f782d91a5e0d94670815300b10826104827484bf0b241758d971962039c0a481f90a9628dc75a8faf0d0a17547fa40b7816e0984151424d837e406c126425792ee25b46f440ef804e03ba02bc3bd00ad09564ab81fd1135093645a866c813309040df404f832209fc02786dd0131090e19c832284830904329838b01c6090432986511402090c4fd81991cf1091e3378d7301c9040e01b810308f20302081c1030649090e03582f6846b11142b3421f942a01d443d406b83f201aa032c2c506cd00fe032803e84370194667421980ca3582009c0650025026603280988337066c591420b88de088206fc54d0c92198406f8233170e3a6c1ff8c6081bf153432486611f5e0c6c1ee87b91a92102406f82d50ed9037e06f8dd283ef058c3fc41f3897a0e7425b4101820208820f2c0e3078107760ee825f04c22be20eecacf04ba2b420cdc05d1509047e303857b0bda00242d540e188c20a1a034c4ad1e35019e45587eb00e2213a032c06500d2047c03380e11e521d4a08fc11f00ca1df432a866b0b4a1efa033c0671b82047e3be806503ba1f1c78987bf0336047c03241dd8f9a038403283270ea6066c452811f0f7d01a612086530f59019e032878703ca087c03387a11e8a0dec3d7406780ce002c3a791390709019e0f2800b00ce01a40ee87570eb20b341ae41e580161e1c03280e30ed219ac32887c7106207766e6878081c3019404ac00901ca19ba035c0e301c101960cd806b03e61e1c6c687b705ca01943a7809480d701ac3a6419b80161da204ac4ff0d1501960f9878300d61d2c033806502de363407387b31cd61e646cf81dc8107136c1e4406b8fa207cc2738fb9012a020c03580690676302a04ac7810f0e019c0cd877c8107020c04a84f10f0e1d4c0f2806500d219cc13287cc83cb1e043c383870efa0dac033834f17c9025604a806700d20d6c3c04095812a07dc0bb87870f020dac3be833103c907de0fb87870f020dac3be417d887a371a04acb8902fa02545ca85c70b7e141416540959712020c04a417d80ce01a45f18b8902fa1a245ca417d9712020c323806700d2082c2dc817d17b61edc29384e917c1082e04a8b8883ef0194034833d1761020e0fb829d0106082c035806500d2107c5d9420b80d601a43df85b70f91081602c82008107020c0fbc06b00ca10c43c541f38fa61f420f2cdcd0ed107760058764837f06fc38e8380837f0f0416081bf077a410a0dfc5a50b4206fc12983cf0a3a19940ee84a709a6282419389ea83bb01d481684a6837f147403a89cd1e8a26f44e0832710d1065e2d281a280eb01d41e080e3224a002c0f988ce80eb01d478981971b6a065c0df800b1e8a077489282d083bb0dbc2d28a0a832f3c4c0df8a1b06de28842d29125032d06fe00585fd101e324a0dec511070104be40689630376267a090c77306c90436542868681fb125450640efa2ce3a0a072c51d01fa0394004883b02420bdc0fc80e1118a043410d820b01dd048607e80e50996002450389fb1d02391c1e581f91a462f9c0738eb9118903f641d800b01fa00240fb8caf10a6271474084a51d7103f600580fd0242)) (q (ReplayFast.packedGroup 6 0x7458b8b331aea2c1201dc0bb0c92191c325864d03220e4c37c8d6b038625bc0b084d301f207f444f402b81761924323864b04fe06441c98d6b038625bc05b81610a4a134c01580f9025e158c72a402b965629c46b586f902c2096467a40278206295401d8a48804b101c002801d14be2c5c5708b33168a02ec01880210ebe14dc4b28cf30856111c3518a790d5e01da010ca5f0062007458b827f0d06192433d864b0d022b340c8802108a22d2c35c83b9086e29e430080b105c5008652f801d162e02ec10d40058c661a040028047020a170c0028407005608ec32386310c66166c0108a370bf62d1c8b540218056001411d86310c66011c203859b020a072c0048ea4800b00ac32486330c6218dc323864b0d02001401080e7004a0da40138349067201540048073032a247c2cd859708ca17e4205808506ce07bc4a8895904a62402039c00500aa002401583390692009c01283690042039c32486330c6218dc818840f08be01cc2cb85f9010a0d9c4ac81bf06820e02042cdf911820502039c0090d02103c0748e8280ab00ac19c8349004a0da4341867b0c8e1a04047907e804f08ec0154025805608ec01080050056009c09a807300aa27a419c80851d0600948cb4085965612945974055826204d400e86830c6618c42cb83391bf2401c02a8b0b16562cbc5608aad0176058c2c940559bf21924323864b0c9a06bc8cb82991a3a13bc23a80c304b202d4532805480e704c409a86830c9218cc31886470c9629545238a5314b60c340d784a5031a165c6fc8299200e291423a816300a9009e0108005004e039c00e8ae715da292c54b8aeb234a1a84386807313d21294578840b15de140c8b78af31a622bda039c6330c62032a013c02101ce0014319863100e62a7c065801d153609f4521802f153e191c4f4802708162a8c2c18d5b146e04940f48e3e80e70084002802b003a192431886370c8e193404283291616294c59591a50d42322c075800713d21294597840b027a01cc084866d146d03ae2bd8c9115f9021601080e70c6618c404280cb8b36165c2058860810b07cc00240738b0615f452b8b37158a128c664873e804f039c31986470d02103c0a0845f018e053c2df8009146e16045a984a51679008600280210c8e19243268f31000d0086002802b003a1a0c32486330c6219ec323864b038e102c11d8597004204b409b8027149e2c4c54d8abd15ce02e47678b0b00e615040658b14804f00ac00281c7081608ec0108137025a18cc31885970af61a0c324867b0c8e192c0138a5b1486291c04280730a822974065ca0901ee149c26085a513e102165238a4b1486007431886370cf6191c325832914a60eac8b48303023a25bc26788f280e70a640d984750415009e01581c7081608ec0108137025a18cc31885970af607e405d91a50d421a9c3548c8b0dba1bfc0138073010902d656483b714ee0594559408581760074340827316022b9454c8abb018603ac767818f001a2bf41b8875509822c0a039c259003a1a0c33d86470c961a04326827b192209cc1518af11572030c1c98aeb0eaa15041778138804f02ec09b812d00861924323864b0c9a13bc19c821d016a07840b080eb15e22a5c55c86150a4a04e407b81bf1c96026a010c57b003a29045418a8914fe35fc3508c8b19222a02002c02b003a1a0c33d8681000a102c3d28a5f162e2d44019802105c635f435086a30d5e0d243618c8b004e007458b812d154e08ec57a8137159a1ce417f80bb1d9e2ccc0c7827d009a192c042811b0eea032c55a80b502ee058453c80731609021626090f716aa2d2c7868d8916ad009e00e8b17025a2a9c11d8af5026e2b3439c82ff01763b3c599827d0c6618c42bd85970446003439d834909823c345aa4021800a297c00e8b1701761e94019840b16a200ac0fc86490c9a129467986a10d46322c6408021004e08ec7418af50af609f40928223001a337407a4021800a297c3d28033003a2c5c05d840b16a233cc353870b0d461b7c35784a508be00ac319868104b2021474190f7075e2d2c1e98d7b085629e4061848b0b86149401084d8810b00742058b5100ba1e9425280e714be2c5c05d803308be15ec1ff81cd01e60214553814109822d5429b8706810b007458b815f026237e40428acc839b032c41c400580561a0c33d868114be103c09d82e3000a04d45534005968a071c002823b15e9001600e8b17017641d4350850316aa1b0c06680051ace2d5c6988b32838f18cc3188fee82bf04c432582ff066a0c3c186812512de2bac1c98ab8820b192432581c6805700ac00e86490d0219345288b1d02be07b459390e5080e2c7c082857b0afe2ca423182970bfe072c35c8272839718cc34085c2820b2c742038b1f003a2c24324864b020a459c1dc8b2122021b5c35591a4820b007458480bb163a10dc0828e411641057e00e8248824b09f41138d7c81a718cc32386810b7e1b52015c02b003a19243268b0914a22ca4140803304922c9c0f6860921d209647848a6f04ba2bea015c01d0492049423186330d020a5c01580d30b86057c2ff40d387962e54272840e805707b409283cb003a1a0c324867b0c8e192c340864d039608741fe802b161229445938a6f15f6043412e80d3081e05842658971024d072e00e868104e5057e2bd801d1612) (ReplayFast.packedGroup 6 0x37ec2bd803b16a500060028021080e0094028801d0056000402080190022019c05c8abd0ebe02cc58a4011800a00b401084070006230c0b080c300820064000802b004a014401780311afa01cc35386dd0022013c5a191291b1e2b1400e81310495013e23080e10682122a008c161018605e456287df1b1e2cb40088b42805f02ec0b080c3009a101c0288ad908a201cc0178a7d02f22adc8d2804f0d4e2b5436e80111b1e2b7a016c0410032000401580050042101c012805100aa019c03b8ad914d200b403940778d02007413b86490c96343400c80510c8e19340188d7d0d461abc0398a7304c234440b090f90182049c5454073803a02dc5334067800a00840128051003a2c3c56880310b0e3614261857b15360c8411b4041800200ac0028021080e0094028801d0c92191c325842b08f211c4223847d00aa062c0208b0f15a200c46c28a090b3e03da020c05500822b645348451005a086c5338587050209fc2bd84bf15c62b546988ade808300c46be86a10d461c64357807714e6299c22883b50af615fc20a8fa114f500060158005003a00042158437088e2b6c588808f14e9000601580050042101c012805100060074324864b0002030c46186b90082058459f8adb16220fc40188d7d075e1a84353870d0dba37ec5a68463091602bc29281c903163c4456340018c92192c686802b000a0084203802500a2007432386810c9a09dc05890f90182032c2f1800115a229b4541830500ce028c09340018b5e00040028681003a09dc069807314d1034e00280c100060074323864b0c9a0c14033824b01a22a5453e813100ba049c14f80ed156e133415081c481a316bc323864b0c9a014c13081271501032e340801d04ee191c325864d15b62c4453a8a8d04c2049a058c055003a058402d8adb162229d46698cc51a21016e34186490c960ee4082860100b500ae0028021080e009402886830c92192c0158a5907721ae421b81050c0202c402dc1870f2e0622028c6330c620a5c2ca80508057016c00e8a4f0006101c01586830cf6032c06188c30dc6122c057816104b214940e48a470a8207040d98a528197016c00c840714ae0014524801d149e009451f80b102c234443588ca5220202de2bd909d046d02c6524801d149e28fc130868104ee19243258d0d0c8e193487c80c1024e290202dc40714ae0ed4228802b000a292400e8a4f004a00842158447147e01dc35886ad194a1c646fd9101082a29842bd85af052e17fa001c005003a1a041388002808f29242b28a5480070094023829708c6001434186811a7e02c402d80c300062e540be80af0a7a05442c440b18042192405888810b4a222a058c6471119016e00e81dd14da29a412d8a6a808f001400e868104e20014010840b0c6218cc2ca86810b7e00743248647008d01463238649003a18cc34082710b7e011e004888301a62c64571825b160d00ee14b84f8804b00140234021804a297c002840d004e007458b8ae11afa1a8438680bb08162d14010803b228a2d5c1458af5052a1d7c00880c301a2098453c403b88162d142068b3b07622d5422b83f5098e2a9c09a8b26804b18cc31886370c6a00945a88a5f000a00ec028801d162e2b842078b45017600c467986a10e1a44045a580cb0bc5014601d8a5f000a00742038b1715c2009c05d8cf30d421a8c64586af221a2bd458280530b5e2e6c0288b570b622d2a028c01d162e23bc8af842b00ee29e201dca5f000a0074341867b0d0215ec01d84070f4a2c5c01380bb19e61a8c36f90f7080a2d2c00d83af00a20b8c25283d3085610b453c82711b8d01465a586830c96193431a8c7d02c21fa453c817709f500ee002857b0042103c570801d162e1a0418582450d7609c458280190dc6096c2158050805718cc31886370c6a009622e84611a81008652f80250042001400e824b027a007458b8b330062132c341867b0c8e192c340864d07562b340c883930276016c17181610cde25b2012c00515c100860028ae114be00ac5a28031004a00ac2bd801d0c6618c40588b171666166c3f380bb04fe008414b8cf30076031c3508b550e1a0bec8808b4a816300ac207403b833e02da015c025000a007452f8b1715c22ccc5a880bb0062101c3d28cf30d4e1aa436e86ff00561fbc122803b04624364566875f016100ae5708031003a2c5c05d8cf30d521bfc353870b0dba1a8c3578b330d0619ec340852508f203a401582e3094a136406081611ad634442c98acd14f205d455a402b805614dc0958b5509822a9a015c031003a2c5c599867b005503a65708031003a2c5c59986830cf61a0402e82e301d2146c015c3ab00562b32074cae1003a2c5c324864b0d0209dc53c826100ee08ac4344025804a001452f8ae1003a2c5c05885fb019702d458240b788ae086a05ac5af00a502ce00e80bb00aa2c3c28d84bf00ba2a0a058c01d14be2c5c5708b3316aa2d5c05d803104fe067c22d821a811f0eec03b4073947e014c5354055803a02ec0598a6c808f0074122402588c2001400e8025004e2cec52f8b1715c202ec02380c70ebe14dc245842b19e61a8435187190d5e1b7c03b8a79172a2d2c1d983d300aa102c5cf8b4480ab0074341867b0d022d4425282e302f22f4c09b83a6808f007458b8a5f000a2b8405d8025004e2b3467986a90dfe)))) (q (q (ReplayFast.packedGroup 6 0x3600084870006118400e86310c6e19ec340822f0c42006c05781b10485001600e800d149e000c23580010c0e19ec3408621090e004400d8a4314a60064525824905121bec6668a47026e0014526400d800611ac0008607003a19ec3408011090e101c310801b001a2cac5868aa101763b3c0318aed0d520a5c37f875f199a2b0a006c011003a004c54d800308d6000424386810cf6188400d8b0b0066018435086c3191600645738d67001a03c2009c033000611ac0008487003a1a0433d8621003602ec0098cf280370a6434740138d52004420580130033000400e86810cf61884302800080271bfc0198001003a1a0433d86210906121c00186070c6218dc323832900262bd4575827f199a0a9c55c83910031004e01980010c0e212c05d8013154e3b3c599401380021cac00e86810cf6188408f80128033069c6a3831d1f72002483f401384b2000423d801d0c92192c32680ef0489004600181b1000f0004241858c800b355c5204003800e001402680010c0e007433d8681090e000c205840d0c42004458a8b3916862d5401983b11afe1a8435186a90d861bfc395811f00322a9409d813d151e2b2c066873f199a42e400982ff1662196c26281e1059e0a6411b81eb15e5006600e8b151a3a2cc466681331595004600e86810cf61884206840b0c0e04d409d813d0022469435386a90dfe00645518a8b158a333459682991a8606ac0fb8ab08033469435286a10176013422b85031526064c64e8a98802300745868b0f15362a0c22b84c70071000e00380010c6a18c4001840f067211ec00c86490c96343423b86830c6618dc33d84f71a820cb4477804522a20212001c00100060074340867b0c420a6431a86830192350a001c003080e000423d8483000e001432486470c96004400d8a9f16562cbc26080f700ae0f3c19c81bf1385006e0018001003a1a0433d8621080e001c002801b15422c3405d8ecf06720564576401b800200142038003002211ec24186490c8e192c00d8b51154e130407b8057079e271200dc001000a101c001801108f6120c00e86490c8e192c00d8a9b1626130407b8057079e270c07181be80370014000867b0c6a007434086210d0635fc354872b023e43dc27a40118c96120c23d8607003a19243238b15169e2ce4598827f01ee32cc03a84688007000400e86810cf618842038487000e00143038d1d00062c5459c8b311afe1aa437f8ccd02622b2a001c0010c0e0014003848709060074340867b0c42000c0088131158100460008607000a001c2438483003a1a0433d862100060044003801b02622b3200dc00500020074340867b0c42001c00d81311579006e019819f017609fc6bf821b0d52114c395811f026243dc5634011880e04c45614003880e007405c8003161a34740318b2b21fa1aa2001c01d00062c4c6bf8d1d0d5243f45974003803a192c3268527023216744e688cf0d4e03b436e8003025a2a0c1c98d1d150d001e00280010c0e007433d8681000e2c245928011157e121c241847b00362c8c2938021080e2c7431081190d52347437f8ccd1635008632688cf0c9627345918b250c92191c58f84bf01ee015c02e88668037121c00e8b09009a181c33d86810816188458f84571a3a00fc58d40118002001c0998b23018e2c9434186330cf6191c325868108ee04ac086819b097e341c58f8407163a2c9c8a884a50012279a003cb25153a001c26084c71646102c58f4007800a000431986310c6e19ec3268635000e132c23b81450286121c23d851b14de112435086c319862aac6b28bcb1a8245440374007800a2c8c205840d163e328458e400594ba0014521800714b6130402e8a4100021924323864b090603dc5288137148e149c4f88339037d001e52e800514860674205840d14ae295426384571a7a1c4c62d908722c22902002ca5114ba1a0c33d864b026a04c40968a5b148e1504520852700ba273425f84a514ae101c52a4003832622ba000c01d0c92191c32580050042000c0008007149e296c02382450022436453086090ef628b2008c005003a00840008007149e011c12286490c8e00b4516860900762982003c003004200042078005003a001c5898ad1161a15941228011003a2b442b2845f0c92191c325868121ee101407b8b11003611e42428ba914da09c404440118d06192433d86470c9608c407b84750a424562003c005003a091400880050002009c05d802119e61aa439580030c661a04003857b21b200943048ae3167a15942d485bf001100962bd864b0c6a16ac2d389c9046208cc1c083fb08e9001e00880050002009c01086490c8e193400389e9005a00943048281145a43a40fe802a805b18cc3408009036a16fa012c021000a191c32489e90c9a001c0088001004a00ae80b8ad6804b0084323864913d21934003801100060004207802500562cf457f80b5173500ae2528cbc804b00140008027017633cc35086ef02e200ec5834011800a000401380bb004233cc35486ff0006103c56e8025002218245a98b9b0b5e014c580401181222c02000c00300420014203802500a2000452d802b00222d22015c01d16262b74324864b0d020ee435c84370bc6016c300827714ee030406840118006000452d801d1626001456e80311afa1a8438684071682009401083b514ce) (q (ReplayFast.packedGroup 6 0xf22001c04b010a002c07b800701b20f2c046804d01e203ac1f483db009e01ac3f68e3b002201d40128002809f3db403b85451bee15ac00881f9009d03c602683cb07da03c403b8df7002103e668d84f4809703dc0ed804b1eda103406e896518a60d3c2718eef04ca298a07bc48307ce139c17840b580ce021e79d806a80f7002c003405d85920b1c02e4041816607f405a4025804a03cc2e98041070601ec67382bb05560c7421285c080f700947b6804100f636cc17e4041804a3db415c9047078e010400acf9705f900360068081087e00a400a80d5202100962e98f9508f60094043909501b203ac2a281f901a215aa012c483057207e4005847b06d20064365802502ae0d9416280f585d2001a070c2e11f95009607580e11dd60092029c36905b20d941ca814900a6030c0b74025939a25bc632802481c303841cb80b081e711ec27085010926375c5cb83db05b6108a01fc03f000d03c61f789d681df1a542eb84dd034a054c5cb8208819f06ec0674005800a272a075c0051461009e002802681d3001412a40e5800a097a071c00501f90386002812e811b001404640d9800a28da069c005095503460028468819b001479a40cb800a1b52064c00520fd030e002896c8183001483840bf800a253a05dc005127d02e6002897a816f001447f40b5800a2192059c005115502c60028962815f001441640a3800a210204dc005113d0266002890c812b00144444091800a21e2047c00510bd0216002898a8107001451e4077800a26e203ac00512c101ce0028a0c80df0014511406b800a24f2033c00513cd018e002885c80c300144ae405d800a23b202dc005128d015e002885880ab001449c4053800a200a028c0050ffd01360028844808f00144274039800a1faa018c0050ff500960028818803f00144f14019800a28ea007c2c705d6039c4df8dc4801300140058007056200440078a3103fa00244f38349003207647968844803313940044011800a2232007c005057e279c00786d50a9a002c08b80068013001415f89e70016001c36a80090a9a045c007c005057e1b542ee8fbd0016001c15882bd01ce03b442281d10022085c00740119d6a3ebc34285d5021d0026002800b05620afc00389e70daa002407380ed108a0d241ef80168013001451882b11e3a079c0fe834907be0bb4163809a800f239c002c031000a00e40604005800a120c008400583f200c4004801f000e090448e82910009004600f80251eda090401880c103f2011c00c8009000e00443f9892910aa1bd447c4047806200e406082110012011c0038241049d011e01880390182083c10183d9004900e67b6802480631c74012401f803e0092002c009187e001200cc24106f6009400c801f803e091a00cc031043e00947b6800900160d246e880c1049e07e47a28018806309040128f751eda0ac41a48129018219b4101820f01ca08a42e683ad017e344a012c02500720bdc0fc8c3f006100e6012803905ee07e4267803100d63fca01cc031004a090417b8f83121d00d61998034804b0904004892d0caa214c336401783a20d2409f800f0ede005c0124031848201340058f16805b00c4100401999ba22fa004c0390926090400480530032030401c851d037e173418983fb17ae09c200cc0090406083c01c80190482020c0df4001805a000201cc053001209040df83810072014402385a5136d0146120851d00120e04020824100a201541a68381001206fc01c85a5032e412c65e9149094219b202ac241070200240df803920a2414a028c241070200240df803900a223a47b2894480a30f3c1ab8241070200240df8039074900562868014809f0ad484e403785ea20e201ac3770eb500660fc81bc8013006404a8009006e013c2858035001621bc45d8e7b13c9013e03a886e806f341404c40098032013c004803701310026005809903a6014400480e30b4a00d447284e5107a039c264405384820f02028c49d008f002c2af8241008d013e02781e510ad013e00581f910ae002407185a5037e142c01a81d311ca446417780e71af101360058cae808f19bc33583790c46189c32a892d046a2262020c1570a0a08341b1810b066e1e3201fccb103f2110a000c001071d00ee0008e848073000418a40358002113a019c0010bd500c60008d1e805f00046dc402d80023802015c0010d0d009e47382c912c100968cb84408043308406c8c28803b392c2468ee080371fd485d401984820e02009c33301bd00461c08980801b15740dc400785fe0e0441b8007001623644fd8f3d13aa3e3c646400785fe0e0406081f90016337446c400580162362001c5730845000631b800700260d9c000848300061184006801d0c6219ec2c6870703620eac1948011000a294a009c0030002120c00e867b0d02082c3104007800606b4003400d8006000424183450002121c00e867b0d02006400683090c4100360068a45003a293c0008483000618c431b867b212206cc0d881a714a6291c1d58011064608ec0098a4880330004241800308c21a0c31a8d1a802716ec526400d801a00160008483000611840028513003a18dc33d858d03ea1c1c11081b1035a0eac0088b2d153e2b045568013174a2cbc543813b0069004e32586490c8e1934261805d01ee04e40df8cbd04250046324864704d1) (ReplayFast.packedGroup 6 0x1dc0288011005638541b480331bde01d2019c08500a2004400c82a106a2002c003804501ca03aa015c02f005601d40198cb11cfa001a019c03f004e00bc033807700a20044019807a80a3003403a800b000e32c40fc80510536016c693801880b7016c07585d704e1014600680750016001c65e80e7196207e40428505073206dc0c4818300da01fc028801902aa016c04980ea80b7157c801832f05e101467948d0f01d500fe005800700b600fc2a780510b963a2c658403f807e03ac03c8cb100a100fe005803f00a1016e0058051007e0064005805100960044128800700b602140598c3880b700642a580d880a3406403a404b804e020a017c02f1f7201ec282809903a6039c02d402f810a032403a807b0a0a081a013c483004e019c03989ad099a01ba013c00b004e00bc047800d013625bc23d8081016100be013800b01360f2c0258505005e02ec0288cb08097002c013896f018625e46f484830171009e033807b00961414017802708f601dc040c5d307960f3c0758579155e01d2013c00b0096009c282802f0102120c0bf4081879607e47f3807d81d601e60fe8010804f00442928fb90796009c028c1f903fa3f9c0754027804e0ba2025c04b00ce120c1e580110016014400380790099014600588cf015e024467d8f2d01d607e47f3404b80ce0034005800700fa012c0288de9017d012e0058007197a002c025407d801a002c003807d009632f203ec48312a900be017803b0cfa1c7a03cc0ed019d0166658805105dd014e05280248087006c65e403d8292104427d403781ce13846e2401b81ce006a019c1f903fa025a00dc01b01ce124c2808dc50976132c1e58435085e05a420880af0a5213d200dc01b0a5900b60d481a10289009627d8fed09ed00760398067009637a200dc4930a0221f200ac1110019003e178860a801b00040128def0016013c003800f001a03cc000400f80960262006c001004a013c1a390c106c20d8c170800d001e027401b88bc801f43042f7831d0556006c673400d9a4e13b40194001801e003416c8365002a0fac00e80d50086000200ec00f002a339c1f5823f001e0054673800d1b920fac16c801d027e031418882391c550076007801507d6003416c836501b6083c0004015801e00346f785cd009e01b400e802d18da00f40408079002a0be414d8052807b003c006802d003a0b641b28def0b9a000406d803d00fa34bc20c84630b8100f64b3813e80030b641b28dc90b9a016410288f709e60002016c2d906ca37242e680d5007a016447b86610059007619c800d809e003c006800b000e02d4026401b86c2022c1a3400d8b9a006c32085c3003a0d8c043800d011701e42138772810f190485f8ce119ce14ec159815b0115007600d85cd06be0d2c612400d801a005200dc5cd044a0d848ad809f20820a6417c8ce70b82003620e800c801f006c071800e80370b6405b400f810e0064035800b009e0214026801b01d6001c00e800f00dd02de043800b000e006c075804f010a01341b28361092605241b48395072e0a6c046850720563f140fc8c82810f02dc0058086816f020c00d801901d602dc06c8f4f0632176406840b7809e0134005800700ce0664796401b80f6006c24e86cb016d006e027804d0036019a043c08700cd02de033804f0a02124c07786f0810f013c003808700990266725806a80af392c172804a806300c404c805708f602da02bc0571a6a2d82059c1f903fa34ac075404b8096019a055c2c700d5029606a90ff042a376a02dc157030500ae01d85c90055014602880ed00b502860fe807a80773ee4005800701d600ec0fe9019108e0bbc1e5883301a1025e77980ea8113124c387403b809e0042015c1570a0a00ac77b84fa80573ee401d85050056013c77b84f70a7206142c4836501421dcc04f841b0111013e0ab8fb91dee1c3c7dc804f1f72074c7dc850b0306039c04b80eb0016001c0688f1b00cd02861b28363036637d204bc6cb0142055c28280970de21a5429c858901c20d943da864305be13ec3c790fa8143055c28280970de2028423384fb0c86126424d8367014a04841cf807f04dd0286282815703aa1e341b140978a0a055c33a8ef909ee18fc1e285d7024202940c38576809f074c62340478666075c2d78df101a50116003801103fa011201cce5f0072011c005804b800e03b402640398072019a023cc4b01ce142c3b740458032004413180748073039c73540238046035c001402387d20f9c02280eb080e000c01c8f6d0796002c02383d9029a08b42cc837b012e434401140479a0a00e2022c0030072101c00580070a0e0f640a68497029626ac020c05d1c8500e620383e90006125c01c80451eda38b41f383db081a03ac00183cb0a0212dc7b68e31008e309406a811308223db4005822d048a20e48668040808b000c22f84630b3208cc025800308be118c2cc804509660122025c461009637e4612404b8006117c231859901560284206814102860fa411683490792077a020c023085e0102023c50109e900e600183e9080e125c23b84830a0203e42f180491db5008e42380b3008e37dc01c40038096000c1f382f08007012c06c80030016001c15c801107960f9c3f680ea8007002c025800701b20f2c00183ef01d610341f4854500463eac00840238046))) (q (q (ReplayFast.packedGroup 5 0x44006800b00ea010c003400f800214042498ebf0002001400e804d00320234007803702d5003e00d801700ee0074026801900de00140078011001a01d4000850109260f2c00f808d072e059c1a982eb00f5007e0b6803d0865003e12c801d000a006404680170036003c1cb4019890600140008015002200340058075000e124c00c4015803a096400a401d8e3a000200ac015003700140424019991e000200ac00b009a03ac01f8082801f0134008807700e2003c002808506d2120c037826702da05241aa800b00ea019407a400f80220284075400580021d840008005001e002c00384e100823712002c0011eda002c00a8007001e01bc03b80ab1f72000400d8004802b005c7dc800f002a000403b8011009a0d2463c80dd09c2103c777845f1121003e0bd800e802b0afc007800109c20d243f78249079a0e6c024400f801e0ae40088015001e20040004015801e439c00580eb002a006400782b9000e01dc02688a7018236ac333401988f6003e00a80cb0032003c04140198f8a000200bcf6d000100560008d7301d6002c00a82b908ee121c003801103fa32c403a878d1971005600580011ae60054158808301b203ac8aa8f0e802b0bc400380eb091e0042009c02902ba0092004c5010926014a000c00100f5001617681f900290006004804d00e6019c00080ed1bd201ba000c0010e5e000400b803505ca000401c801705de07e4002801f0c0e018c0748ef3002600640658046802f0dec00040058592005c1758009000200e4002401780120b9400e40098012013c03a8aaf00120004158834903a211cc13840098002009c00b81f10e060a6c004860f003d005e013801703f23bcc00f80010692092c14d80090c1d005e0138fb9003e181c0008349002e037c09180cb01a5009e03e801f01d63c3c06c803b000205ec00bc05d1cca005a00fc02b003e009c03d81f900b100ae04180010572009c03d8dab00ae00c2013c00121ce020a00fc0830fee0006013802f0346007c0158027005e033465e800100c1007e013802b005e007c05181a3006603341728f8d1c963c740228f2d0796015426580eb03f20ce47d780cb0bf62f1463e8e82806700cc0758045804e00bc0158095014633ec00f4033805600bc01380a3003e3cb4015802f004e0334034801e805f02140158067005e01ec0268f5900e900be015804d005e01dc0058027000200cc075803f800e045400840338016019c22a81f91e5a001a017c067004e00ac026802f00ea3d6403d402f810a00040088071005e01ac79d8e152002001a017c2d91c2a0da478583671f16001a015c027005e012c01f808500ce) (ReplayFast.packedGroup 4 0x400a80050026006c00f89cd004a276c0108c2908c200740fa8019183500962938bed0047276c010c9e50b3e275200fc0090c76003c33f80170002006c7b689ab096a037471884071a72008c0104015801218ec007867f002a004c00d80c7003e11c438384f521ee10dc207401f92ca037471887bd09e90016009801b002e002400a863922460f944b28a63000a3ffa00ec005020100066f580008037326c0004019800a252200bcc690001005633c800080273144000401189d20002007cc4d0001003600282c2801319dc0004007869e0002002c7d3000300140038937000100160028085002e001c00484830002003c03b8011009a020c150800c8013005c0078015000214042498007219602f446485530aa2017c431801300110056007801100de01347d98082801f001c0078ef3002a054400b80010032007408380010a02029c0c48fc9003500760008005000e124c1f78019002a0544007817302ea029c5ac81cf003602b4195401b800e00047e18523171d00660448000802b005c00085010926309427d90f51b29003e0008493000e003c1f08d94801f00042808493002e00546e2800f02aa3be427d84671a2a060482a8fc519b1005600080ff001f3184003400d8da615d46fb4007802e00140008077003a0064037800f002a)) (q (ReplayFast.packedGroup 2 0x5c00080150036002c7778147005a03ec06e8005088e061487c40058036000406e809d0152000c24e8017002a004c0058147005a3a0c5318c7d188e0032001c0090c76003c33f80050026006c00c8c270006007c0114003938a000c25a4019802e000400a801b003227147b680dd1ddd0066004863d002e) (ReplayFast.packedGroup 0 0x70022000c24e800f0cfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25232 : (runProg 6 (evenMask 217) (s25232,get4 s25232 0) p25232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h85 h94 h100 h104 h107 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25232 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4978 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1797 100),(R Z7593 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2875 u127 127)⟩,⟨⟨Z292,(R (R Z5302 u63 63) u127 127),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z6122 u85 85),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u104 Z2072 104),(R u126 Z3204 126)⟩,⟨⟨Z476,(R (R Z5463 u63 63) u127 127),Z476,Z476⟩,⟨Z1355,(R Z6478 u85 85),Z1355,Z1355⟩,(R u126 (R u109 Z2380 109) 126),Z3606⟩,⟨⟨(R Z699 u94 94),(R (R Z5642 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1590,(R Z6853 u68 68),Z1590,Z1590⟩,Z2620,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5024 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R (R Z5851 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u109 Z1908 109),(R (R Z7752 u28 28) u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z322 71),Z5363,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z6202,Z1197,Z1197⟩,Z2140,Z3351⟩,⟨⟨(R u76 Z520 76),Z5491,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1389,(R Z6546 u28 28),Z1389,Z1389⟩,(R u109 Z2431 109),Z3670⟩,⟨⟨(R u71 Z733 71),(R (R Z5737 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,(R Z6899 u116 116),Z1642,Z1642⟩,Z2668,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5958 u68 68),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,Z1959,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),(R Z5387 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z6314,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2196,Z3413⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5542 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u76 Z1432 76),Z6638,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2503,Z3868⟩,⟨⟨Z782,(R Z5758 u107 107),Z782,Z782⟩,⟨(R u65 Z1700 65),Z7044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2769 u85 85) u125 125),Z4698⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z5246 u63 63) u127 127),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1088,(R Z6026 u68 68),Z1088,Z1088⟩,(R u104 (R u71 Z2012 71) 104),(R u121 Z3059 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5414 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z6394 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 (R u76 Z2283 76) 100),Z3491⟩,⟨⟨Z652,(R (R Z5586 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z6720 u68 68),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2564,Z4302⟩,⟨⟨Z811,(R (R Z5785 u63 63) u127 127),Z811,Z811⟩,⟨Z1746,(R Z7339 u85 85),Z1746,Z1746⟩,Z2838,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5008,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5814 u107 107),Z897,Z897⟩,⟨(R u100 Z1846 100),Z7601,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2885⟩,⟨⟨(R Z296 u69 69),Z5310,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1146 7),Z6138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u104 Z2076 104),(R u126 Z3301 126)⟩,⟨⟨(R u76 Z480 76),Z5469,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1369,(R Z6494 u28 28),Z1369,Z1369⟩,(R u126 Z2388 126),Z3613⟩,⟨⟨(R Z704 u94 94),Z5650,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1602 u127 127),Z6886,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2652,Z4539⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z943,Z5858,Z943,Z943⟩,⟨(R Z1920 u69 69),(R (R Z7766 u28 28) u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z330 71),Z5370,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z6234,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3357⟩,⟨⟨(R Z545 u107 107),Z5496,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,(R Z6566 u28 28),Z1393,Z1393⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z3750⟩,⟨⟨(R u71 Z742 71),Z5741,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u94 94),Z6938,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2690 u20 20) u36 36),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5202,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5974 u68 68),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,(R u104 Z1965 104),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5398,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1242 57),Z6334,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2213 u171 171),Z3427⟩,⟨⟨Z599,(R (R Z5550 u63 63) u127 127),Z599,Z599⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6658,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u57 Z2515 57),Z4114⟩,⟨⟨Z788,Z5771,Z788,Z788⟩,⟨Z1706,Z7185,Z1706,Z1706⟩,(R u126 Z2803 126),(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6046,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2019 71),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z446,Z5421,Z446,Z446⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6410 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u100 (R u76 Z2288 76) 100),Z3503⟩,⟨⟨Z663,Z5610,Z663,Z663⟩,⟨Z1553,(R Z6757 u68 68),Z1553,Z1553⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z5796 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1753 100),Z7367,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2850 u63 63),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5012 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5840,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R Z7653 u85 85),Z1871,Z1871⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z306 7),Z5317,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z6162 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2097 57),(R u126 Z3305 126)⟩,⟨⟨Z485,(R Z5475 u107 107),Z485,Z485⟩,⟨Z1376,Z6510,Z1376,Z1376⟩,(R u126 Z2394 126),Z3645⟩,⟨⟨(R u7 Z713 7),Z5714,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z6890,Z1606,Z1606⟩,Z2658,Z4566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5043,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R Z5862 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7779,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2949 121)⟩,⟨⟨Z334,Z5375,Z334,Z334⟩,⟨(R u84 Z1219 84),Z6266,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2177,Z3375⟩,⟨⟨(R u76 Z578 76),Z5501,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1424,Z6590,Z1424,Z1424⟩,(R u104 Z2485 104),Z3800⟩,⟨⟨(R u71 Z749 71),(R (R Z5746 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R (R Z6972 u28 28) u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5212,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5990 u28 28) u68 68),Z1032,Z1032⟩,(R u7 Z1990 7),(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),Z5403,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z6358,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2248,Z3443⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1447,(R Z6694 u116 116),Z1447,Z1447⟩,(R u121 Z2541 121),Z4239⟩,⟨⟨(R u76 Z796 76),Z5776,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1731,(R Z7253 u28 28),Z1731,Z1731⟩,(R u126 Z2812 126),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5279 u107 107),Z267,Z267⟩,⟨(R (R Z1124 u85 85) u94 94),Z6070,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R u104 (R u100 Z2057 100) 104),(R Z3118 u116 116)⟩,⟨⟨(R Z461 u12 12),Z5433,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,Z6434,Z1322,Z1322⟩,(R u109 Z2336 109),Z3519⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5618 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R (R Z6818 u68 68) u85 85),Z1574,Z1574⟩,(R Z2607 u116 116),(R Z4334 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5800 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z7522 u28 28),Z1763,Z1763⟩,Z2855,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5019,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z5845,Z909,Z909⟩,⟨Z1900,(R Z7735 u28 28),Z1900,Z1900⟩,Z2913⟩,⟨⟨(R u7 Z317 7),(R (R Z5326 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z6186 u85 85),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 (R u109 Z2126 109) 121),Z3318⟩,⟨⟨(R Z514 u12 12),(R Z5479 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1385,Z6530,Z1385,Z1385⟩,(R Z2423 u45 45),Z3661⟩,⟨⟨(R u7 Z720 7),(R Z5722 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6894,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2662 u116 116),Z4583⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5047,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5869,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 Z1952 104),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z339 7),Z5380,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z6298,Z1223,Z1223⟩,Z2186,Z3386⟩,⟨⟨(R u76 Z585 76),Z5506,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6618,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2490,Z3824⟩,⟨⟨Z773,(R (R Z5752 u63 63) u127 127),Z773,Z773⟩,⟨(R u65 Z1692 65),(R Z6997 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2748,Z4674⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5220,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z6006 u68 68),Z1076,Z1076⟩,(R u7 Z1996 7),(R u57 Z3033 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5407 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z6374,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2268 u12 12) u36 36),Z3469⟩,⟨⟨(R u109 Z638 109),(R (R Z5576 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6713 u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),Z4259⟩,⟨⟨Z800,Z5781,Z800,Z800⟩,⟨(R u100 Z1739 100),(R Z7288 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z2818 126),Z4927⟩⟩,⟨⟨⟨Z285,Z5296,Z285,Z285⟩,⟨Z1129,(R Z6094 u116 116),Z1129,Z1129⟩,(R u104 (R u100 Z2067 100) 104),(R Z3123 u116 116)⟩,⟨⟨(R u76 Z469 76),Z5458,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1338,(R Z6450 u85 85),Z1338,Z1338⟩,(R (R u109 Z2345 109) u125 125),Z3546⟩,⟨⟨Z689,(R (R (R Z5624 u63 63) u107 107) u127 127),Z689,Z689⟩,⟨Z1581,(R (R Z6841 u28 28) u68 68),Z1581,Z1581⟩,(R Z2612 u116 116),Z4362⟩,⟨⟨Z864,(R Z5805 u107 107),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z7588 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2864,Z4963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4989,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z5811 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1803,(R Z7594 u28 28),Z1803,Z1803⟩,(R Z2876 u127 127)⟩,⟨⟨Z293,Z5305,Z293,Z293⟩,⟨(R u7 Z1141 7),Z6126,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u104 (R u100 Z2073 100) 104),(R u126 Z3205 126)⟩,⟨⟨(R u76 Z477 76),(R Z5464 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R Z6482 u85 85),Z1358,Z1358⟩,(R u126 (R u109 Z2382 109) 126),Z3609⟩,⟨⟨(R Z701 u94 94),Z5645,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1591,(R Z6855 u68 68),Z1591,Z1591⟩,Z2623,Z4463⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5025 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R (R Z5852 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1909,(R Z7753 u28 28),Z1909,Z1909⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z327 71),(R Z5364 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),Z6206,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2145,Z3352⟩,⟨⟨(R u76 Z522 76),Z5492,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1390,(R Z6554 u28 28),Z1390,Z1390⟩,(R (R Z2452 u107 107) u127 127),Z3725⟩,⟨⟨(R u71 Z736 71),Z5738,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,Z6900,Z1652,Z1652⟩,Z2671,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5055 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5962 u68 68),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 Z1961 104),(R u121 Z2963 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5388 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1232,Z6318,Z1232,Z1232⟩,Z2198,Z3422⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5544,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6642,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2507,Z3967⟩,⟨⟨(R Z783 u12 12),(R Z5759 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),(R Z7097 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2770 u85 85) u125 125),Z4702⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5264,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6030,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u104 (R u71 Z2013 71) 104),(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u65 Z431 65),Z5415,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z6398,Z1282,Z1282⟩,(R u76 Z2284 76),Z3498⟩,⟨⟨Z653,Z5606,Z653,Z653⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R Z6721 u28 28) u68 68),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,Z2570,Z4306⟩,⟨⟨(R u1 Z814 1),Z5786,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),(R Z7340 u85 85),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2847 u63 63),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5009,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R (R (R Z5815 u63 63) u107 107) u127 127),Z899,Z899⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z7646 u28 28) u85 85),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R Z297 u69 69),(R (R Z5311 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1148 7),Z6142,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u104 Z2080 104),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z481 76),Z5470,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,Z6498,Z1372,Z1372⟩,(R u126 Z2390 126),Z3633⟩,⟨⟨Z705,(R (R Z5652 u63 63) u127 127),Z705,Z705⟩,⟨(R Z1603 u127 127),Z6887,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2655,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z5039,Z35,Z35⟩,⟨(R u84 Z945 84),(R (R Z5859 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,Z7775,Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z331 71),Z5371,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,(R Z6254 u28 28),Z1212,Z1212⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3359⟩,⟨⟨(R u76 Z573 76),Z5497,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1421,Z6570,Z1421,Z1421⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3754⟩,⟨⟨(R u71 Z745 71),(R (R Z5742 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u94 94),(R Z6957 u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2691 u20 20) u36 36),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z88,Z5204,Z88,Z88⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5978 u68 68),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,(R u104 Z1966 104),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,Z5400,Z387,Z387⟩,⟨(R u57 Z1245 57),Z6338,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2242,Z3428⟩,⟨⟨Z620,(R Z5553 u107 107),Z620,Z620⟩,⟨(R u84 Z1438 84),(R Z6666 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2518 57),Z4115⟩,⟨⟨(R u76 Z790 76),Z5772,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1712,Z7195,Z1712,Z1712⟩,(R u126 Z2806 126),Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5274,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z6054 u85 85),Z1114,Z1114⟩,(R u71 Z2021 71),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,(R Z5422 u107 107),Z450,Z450⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6414,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u109 Z2323 109),Z3505⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5614,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R (R Z6794 u68 68) u85 85),Z1554,Z1554⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4329⟩,⟨⟨(R u1 Z827 1),(R Z5797 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1754 100),(R Z7413 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2851 u63 63),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5014,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5841,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u45 45),(R Z7659 u85 85),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u104 Z2907 104)⟩,⟨⟨(R u7 Z314 7),(R Z5318 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z6174,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u109 Z2115 109) 121),(R u126 Z3306 126)⟩,⟨⟨Z486,(R Z5476 u107 107),Z486,Z486⟩,⟨Z1379,Z6518,Z1379,Z1379⟩,Z2401,Z3647⟩,⟨⟨(R u7 Z714 7),Z5715,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z6891 u28 28),Z1614,Z1614⟩,Z2659,Z4570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5044,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z5866,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7791,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z335 7),Z5376,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),Z6278,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2180,Z3376⟩,⟨⟨(R u76 Z579 76),(R (R Z5502 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1425 84),(R Z6594 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2487,Z3818⟩,⟨⟨(R u71 Z751 71),Z5748,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z6976 u85 85),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5213 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5994 u68 68),Z1044,Z1044⟩,(R u7 Z1992 7),(R u57 Z3021 57)⟩,⟨⟨(R u65 Z415 65),Z5404,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z6362 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2254,Z3445⟩,⟨⟨Z631,Z5570,Z631,Z631⟩,⟨Z1459,Z6698,Z1459,Z1459⟩,(R u121 Z2542 121),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),Z5777,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u36 36),(R Z7254 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z2813 126),Z4921⟩⟩,⟨⟨⟨Z268,(R Z5281 u107 107),Z268,Z268⟩,⟨(R (R Z1126 u85 85) u94 94),Z6074,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,(R u104 Z2058 104),(R Z3119 u116 116)⟩,⟨⟨(R Z462 u12 12),Z5441,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1328,Z6438,Z1328,Z1328⟩,(R u109 Z2339 109),Z3521⟩,⟨⟨Z679,(R Z5619 u107 107),Z679,Z679⟩,⟨(R Z1577 u63 63),(R (R Z6820 u68 68) u85 85),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R Z2608 u116 116),Z4346⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z7538,Z1765,Z1765⟩,Z2857,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5020 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,(R (R Z5846 u63 63) u127 127),Z910,Z910⟩,⟨(R u109 Z1902 109),(R (R Z7739 u28 28) u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u71 Z319 71),Z5338,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z6190,Z1182,Z1182⟩,(R u121 (R u109 Z2128 109) 121),Z3319⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,(R Z6534 u28 28),Z1386,Z1386⟩,(R (R Z2425 u45 45) u63 63),Z3663⟩,⟨⟨(R u7 Z722 7),(R Z5723 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6895,Z1637,Z1637⟩,(R Z2663 u116 116),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5048,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R (R Z5871 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u104 Z1953 104),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5381 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R Z6302 u85 85),Z1224,Z1224⟩,Z2187,Z3388⟩,⟨⟨(R u76 Z588 76),(R (R Z5507 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1429 84),(R Z6622 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u104 Z2495 104),Z3825⟩,⟨⟨Z774,(R Z5754 u107 107),Z774,Z774⟩,⟨(R u65 Z1694 65),Z7002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2757,Z4682⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5221 u63 63) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,(R Z6014 u68 68),Z1077,Z1077⟩,(R u7 Z1997 7),(R u57 Z3034 57)⟩,⟨⟨(R u65 Z424 65),Z5409,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z6378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u100 Z2279 100),Z3471⟩,⟨⟨(R u109 Z641 109),(R (R Z5580 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6717 u68 68),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2550 121),Z4274⟩,⟨⟨(R u76 Z801 76),(R (R Z5782 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1740 100),(R Z7295 u85 85),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2821,Z4931⟩⟩,⟨⟨⟨Z287,(R (R Z5297 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1132 7),Z6098,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 (R u100 Z2068 100) 104),(R u126 Z3200 126)⟩,⟨⟨(R u76 Z470 76),Z5459,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1339 u94 94),(R (R Z6454 u28 28) u85 85),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R u109 Z2346 109) u125 125),Z3547⟩,⟨⟨Z691,Z5636,Z691,Z691⟩,⟨Z1582,(R (R Z6844 u28 28) u68 68),Z1582,Z1582⟩,Z2613,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨Z873,(R (R (R Z5806 u63 63) u107 107) u127 127),Z873,Z873⟩,⟨Z1791,(R Z7589 u28 28),Z1791,Z1791⟩,(R Z2872 u127 127),Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4990 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z5812 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1817 u107 107),(R (R Z7595 u28 28) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z294 u69 69),(R (R Z5306 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1143 7),(R Z6130 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u104 (R u100 Z2074 100) 104),(R u126 Z3207 126)⟩,⟨⟨(R u76 Z478 76),Z5467,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z6486 u85 85) u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u126 (R u109 Z2384 109) 126),Z3610⟩,⟨⟨(R Z702 u94 94),(R (R Z5646 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1600,Z6884,Z1600,Z1600⟩,Z2632,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5026 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z5855,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u109 Z1911 109),(R Z7763 u28 28),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z328 71),Z5367,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z6222,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2151,Z3353⟩,⟨⟨(R u76 Z525 76),(R (R Z5493 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,(R Z6558 u28 28),Z1391,Z1391⟩,Z2454,Z3729⟩,⟨⟨(R u71 Z739 71),Z5739,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1653 u94 94),(R Z6920 u85 85),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2677,(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5056 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5966 u68 68),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R u104 Z1962 104),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z6322,Z1235,Z1235⟩,Z2204,Z3424⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5548,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u84 Z1435 84),(R Z6646 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2509 57),Z4062⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1703 65),(R Z7136 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2771 u85 85) u125 125),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5266,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6038,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2016 71),Z3071⟩,⟨⟨Z436,(R (R Z5416 u63 63) u127 127),Z436,Z436⟩,⟨Z1288,(R Z6402 u85 85),Z1288,Z1288⟩,(R u100 (R u76 Z2286 76) 100),Z3500⟩,⟨⟨Z654,(R (R Z5607 u63 63) u127 127),Z654,Z654⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R Z6722 u68 68),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,Z2576,Z4307⟩,⟨⟨(R u1 Z817 1),(R (R Z5787 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R Z7353 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2848,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5010,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z304 7),(R (R Z5312 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z6146,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2083,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z482 76),Z5471,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1373,Z6502,Z1373,Z1373⟩,(R u126 Z2391 126),Z3642⟩,⟨⟨(R u7 Z707 7),(R Z5708 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),Z6888,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2656,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5040,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z5860,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,Z7776,Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5372 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z6258,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3372⟩,⟨⟨(R u76 Z575 76),(R (R Z5498 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1422 84),Z6574,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z3756⟩,⟨⟨(R u71 Z746 71),Z5744,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u94 94),(R Z6961 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2692 u20 20) u36 36),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5205,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R (R Z5982 u68 68) u85 85),Z1028,Z1028⟩,Z1975,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5401,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z6342 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2243,Z3430⟩,⟨⟨(R Z621 u45 45),(R Z5556 u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u76 Z1439 76),Z6670,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2535 121),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u76 Z791 76),(R (R Z5773 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1718,(R Z7217 u28 28),Z1718,Z1718⟩,(R u126 Z2807 126),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5275,Z247,Z247⟩,⟨Z1121,Z6058,Z1121,Z1121⟩,(R u71 Z2022 71),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z459,Z5429,Z459,Z459⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6418,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u109 Z2330 109),Z3506⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5615,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1555,(R Z6795 u68 68),Z1555,Z1555⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4330⟩,⟨⟨(R u65 Z840 65),(R Z5798 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R (R Z7451 u28 28) u116 116),Z1755,Z1755⟩,Z2852,(R (R Z4951 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5015,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R (R Z5842 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,Z7701,Z1894,Z1894⟩,Z2908⟩,⟨⟨(R u7 Z315 7),Z5321,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z6178,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2117 121),(R Z3315 u127 127)⟩,⟨⟨Z491,(R Z5477 u107 107),Z491,Z491⟩,⟨Z1381,Z6522,Z1381,Z1381⟩,Z2406,Z3649⟩,⟨⟨(R u7 Z716 7),(R (R Z5716 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6892,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2660 u116 116),Z4578⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5045,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z5867 u63 63) u127 127),Z958,Z958⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7792 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z336 7),Z5377,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R Z6286 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2183,Z3382⟩,⟨⟨(R u76 Z582 76),Z5503,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),Z6598,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u104 Z2488 104),Z3821⟩,⟨⟨Z754,Z5750,Z754,Z754⟩,⟨(R u1 Z1672 1),Z6983,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5216,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5998 u68 68),Z1046,Z1046⟩,(R u7 Z1993 7),(R u57 Z3022 57)⟩,⟨⟨(R u65 Z418 65),Z5405,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z6366,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2264 u12 12) u36 36),Z3446⟩,⟨⟨(R u109 Z632 109),(R (R Z5571 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1461,(R Z6702 u116 116),Z1461,Z1461⟩,(R u121 Z2544 121),Z4254⟩,⟨⟨Z798,(R (R Z5778 u63 63) u127 127),Z798,Z798⟩,⟨(R Z1735 u36 36),Z7258,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u126 Z2815 126),Z4922⟩⟩,⟨⟨⟨Z269,(R Z5282 u107 107),Z269,Z269⟩,⟨(R (R Z1127 u85 85) u94 94),Z6078,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,(R u104 (R u100 Z2061 100) 104),Z3120⟩,⟨⟨(R Z464 u12 12),(R (R Z5442 u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1336 u94 94),(R Z6442 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R u109 Z2342 109) u125 125),Z3522⟩,⟨⟨Z680,(R Z5622 u107 107),Z680,Z680⟩,⟨(R Z1579 u63 63),(R Z6830 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2610 u116 116),Z4350⟩,⟨⟨(R u65 Z853 65),(R Z5802 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),(R (R Z7568 u28 28) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2858,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5022 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R (R Z5849 u63 63) u127 127),Z915,Z915⟩,⟨Z1903,(R Z7750 u28 28),Z1903,Z1903⟩,(R u104 Z2920 104)⟩,⟨⟨(R u71 Z320 71),(R (R Z5339 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,(R Z6194 u28 28),Z1184,Z1184⟩,Z2136,Z3322⟩,⟨⟨(R Z518 u12 12),Z5488,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,(R Z6538 u28 28),Z1387,Z1387⟩,(R (R Z2427 u45 45) u63 63),Z3665⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,Z6897,Z1640,Z1640⟩,(R Z2664 u116 116),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5052,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u104 Z1954 104),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z342 7),(R Z5383 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),Z6306,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2188,Z3390⟩,⟨⟨(R u76 Z591 76),(R (R Z5508 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1430 76),Z6626,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u104 Z2498 104),Z3854⟩,⟨⟨(R Z779 u12 12),(R Z5756 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z7006,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2766 u125 125),Z4686⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5233,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1079,(R Z6018 u68 68),Z1079,Z1079⟩,(R u104 (R u71 Z2007 71) 104),(R u121 Z3046 121)⟩,⟨⟨(R u65 Z427 65),Z5410,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z6386,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u76 Z2281 76),Z3472⟩,⟨⟨(R u109 Z644 109),Z5584,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6718 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2551 121),(R Z4278 u107 107)⟩,⟨⟨(R u76 Z803 76),Z5783,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1741 100),Z7299,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2825,Z4933⟩⟩,⟨⟨⟨Z289,Z5299,Z289,Z289⟩,⟨(R u7 Z1135 7),Z6114,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u104 (R u100 Z2069 100) 104),(R u126 Z3201 126)⟩,⟨⟨Z472,Z5461,Z472,Z472⟩,⟨(R Z1340 u94 94),(R Z6458 u85 85),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R u109 Z2347 109) u125 125),Z3548⟩,⟨⟨Z693,(R (R Z5637 u63 63) u127 127),Z693,Z693⟩,⟨Z1584,(R Z6849 u68 68),Z1584,Z1584⟩,Z2617,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z882,(R Z5808 u107 107),Z882,Z882⟩,⟨(R u100 Z1792 100),(R Z7590 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2873 u127 127),(R (R Z4965 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7596 u28 28),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2878⟩,⟨⟨(R Z295 u69 69),Z5308,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1145 7),Z6134,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u104 (R u100 Z2075 100) 104),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u76 Z479 76),Z5468,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6490 u85 85),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u126 Z2386 126),Z3611⟩,⟨⟨(R Z703 u94 94),Z5648,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1601 u127 127),Z6885,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2651,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5027 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R (R Z5856 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1914 109),(R (R Z7764 u28 28) u116 116),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z329 71),Z5369,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z6226 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3355⟩,⟨⟨Z531,Z5494,Z531,Z531⟩,⟨Z1392,(R (R Z6562 u28 28) u116 116),Z1392,Z1392⟩,Z2461,Z3732⟩,⟨⟨(R u71 Z740 71),Z5740,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u94 94),Z6924,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2689 u20 20) u36 36),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5197,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5970 u68 68),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,(R u104 Z1963 104),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5397,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1239 57),Z6326,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2207,Z3425⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5549,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u76 Z1436 76),Z6650,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u57 Z2512 57),(R Z4086 u107 107)⟩,⟨⟨(R u76 Z785 76),Z5770,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),Z7179,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2800 126),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5267 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6042,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2018 71),Z3079⟩,⟨⟨Z440,(R (R Z5417 u63 63) u127 127),Z440,Z440⟩,⟨Z1296,Z6406,Z1296,Z1296⟩,(R u76 Z2287 76),Z3501⟩,⟨⟨Z657,(R Z5608 u107 107),Z657,Z657⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z6754 u28 28) u68 68),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5788 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),(R (R Z7360 u28 28) u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2849 u63 63),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5011 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5838,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z7652 u85 85),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z305 7),Z5316,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z6158,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2086 57),(R u126 Z3304 126)⟩,⟨⟨Z483,(R (R Z5472 u63 63) u127 127),Z483,Z483⟩,⟨Z1375,Z6506,Z1375,Z1375⟩,(R u126 Z2393 126),Z3644⟩,⟨⟨(R u7 Z710 7),Z5710,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R Z6889 u85 85),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2657,Z4562⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5041 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R (R Z5861 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z7778,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5373 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1215 84),Z6262,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2171,Z3373⟩,⟨⟨(R u76 Z576 76),Z5500,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1423 76),Z6586,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u104 Z2482 104),Z3799⟩,⟨⟨(R u71 Z748 71),Z5745,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6962,Z1659,Z1659⟩,Z2719,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1030,(R Z5986 u68 68),Z1030,Z1030⟩,Z1977,Z3018⟩,⟨⟨(R u1 Z392 1),(R (R Z5402 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z6354 u85 85),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2245,Z3441⟩,⟨⟨(R Z625 u45 45),(R Z5557 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6690,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u121 Z2538 121),Z4211⟩,⟨⟨(R u76 Z795 76),Z5774,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1729,(R Z7250 u28 28),Z1729,Z1729⟩,(R u126 Z2809 126),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R (R Z5276 u63 63) u127 127),Z265,Z265⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z6062 u28 28),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,(R u71 Z2023 71),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z460,(R (R Z5430 u63 63) u127 127),Z460,Z460⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6422,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u109 Z2332 109),Z3517⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5616 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1558,(R (R Z6808 u28 28) u68 68),Z1558,Z1558⟩,Z2596,Z4331⟩,⟨⟨(R u65 Z845 65),(R Z5799 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z7491 u28 28),Z1758,Z1758⟩,Z2854,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z5844,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1897 u45 45),(R Z7734 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u104 Z2912 104)⟩,⟨⟨(R u7 Z316 7),Z5324,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z6182,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2119 121),Z3317⟩,⟨⟨Z493,(R Z5478 u107 107),Z493,Z493⟩,⟨Z1384,(R Z6526 u116 116),Z1384,Z1384⟩,Z2408,Z3651⟩,⟨⟨(R u7 Z719 7),(R Z5718 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6893,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2661 u116 116),Z4582⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5046 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5868 u63 63) u127 127),Z969,Z969⟩,⟨(R u104 Z1951 104),(R Z7796 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z337 7),Z5379,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z6294,Z1222,Z1222⟩,Z2185,Z3385⟩,⟨⟨(R u76 Z584 76),(R (R Z5505 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,Z6602,Z1427,Z1427⟩,(R u104 Z2489 104),Z3823⟩,⟨⟨Z758,(R (R Z5751 u63 63) u127 127),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6992 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5219,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z6002 u68 68),Z1049,Z1049⟩,(R u7 Z1995 7),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z421 65),Z5406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2267 u12 12) u36 36),Z3447⟩,⟨⟨(R u109 Z635 109),Z5575,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6710 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2547 121),Z4255⟩,⟨⟨Z799,Z5780,Z799,Z799⟩,⟨(R Z1736 u36 36),Z7262,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u126 Z2816 126),Z4926⟩⟩,⟨⟨⟨Z270,(R Z5283 u107 107),Z270,Z270⟩,⟨(R Z1128 u94 94),Z6086,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u104 (R u100 Z2062 100) 104),(R Z3121 u116 116)⟩,⟨⟨(R u76 Z467 76),Z5454,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1337 u94 94),Z6446,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R u109 Z2344 109) u125 125),Z3545⟩,⟨⟨Z683,(R Z5623 u107 107),Z683,Z683⟩,⟨Z1580,(R (R Z6839 u28 28) u68 68),Z1580,Z1580⟩,Z2611,Z4358⟩,⟨⟨(R Z859 u85 85),(R Z5804 u107 107),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1788 u36 36),(R Z7578 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2863,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5023 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5850,Z917,Z917⟩,⟨(R u109 Z1905 109),(R Z7751 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u104 Z2924 104)⟩,⟨⟨(R u71 Z321 71),Z5350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z6198,Z1196,Z1196⟩,Z2138,Z3326⟩,⟨⟨Z519,Z5489,Z519,Z519⟩,⟨Z1388,(R Z6542 u28 28),Z1388,Z1388⟩,(R u109 Z2429 109),Z3666⟩,⟨⟨(R u7 Z725 7),Z5736,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,Z6898,Z1641,Z1641⟩,Z2667,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5053 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R Z5954 u68 68),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1957,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),(R Z5384 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R Z6310 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2194,Z3412⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5519,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z1431 84),Z6630,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u104 Z2500 104),Z3866⟩,⟨⟨(R Z780 u12 12),(R Z5757 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R Z7007 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u85 85) u125 125),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5245,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1082,(R (R Z6022 u68 68) u116 116),Z1082,Z1082⟩,(R u104 (R u71 Z2010 71) 104),(R u121 Z3048 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5411 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z6390,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u100 Z2282 100),Z3489⟩,⟨⟨(R Z646 u69 69),(R (R Z5585 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1485,(R (R Z6719 u68 68) u85 85),Z1485,Z1485⟩,Z2560,Z4290⟩,⟨⟨Z808,Z5784,Z808,Z808⟩,⟨Z1743,(R Z7322 u28 28),Z1743,Z1743⟩,Z2826,Z4934⟩⟩,⟨⟨⟨Z290,Z5301,Z290,Z290⟩,⟨(R u7 Z1137 7),Z6118,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2071 104),(R u126 Z3202 126)⟩,⟨⟨Z473,Z5462,Z473,Z473⟩,⟨Z1341,(R Z6462 u85 85),Z1341,Z1341⟩,(R u126 (R u109 Z2377 109) 126),Z3550⟩,⟨⟨Z696,Z5641,Z696,Z696⟩,⟨Z1585,(R Z6852 u68 68),Z1585,Z1585⟩,Z2619,Z4414⟩,⟨⟨(R Z885 u20 20),(R Z5809 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1794 100),(R Z7591 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2874,Z4977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25232 ok25232)
