import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064886964278) (lf 972886377069412422) (lf 57349)) (node (lf 12148121765) (lf 864790089333997620) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021381) (lf 136347495776342) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076801067) (lf 891813890416492552) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155211) (lf 15033171979) (lf 1155211) (lf 1155211)) (node (lf 26391299260428) (lf 8412670160794827784246) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099788) (lf 1130514566271811592) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007221) (lf 855760900383555596) (lf 2007221) (lf 2007221))) (node (node (lf 12147957907) (lf 119856968712216) (lf 12147957907) (lf 12147957907)) (node (lf 3557187603) (lf 918839884214009920) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 137999715794980) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293455) (lf 882806693040783396) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 8486322023603420708908) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 1026932871938097228) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332622901328) (lf 1130522266879852612) (lf 53332622901328) (lf 53332622901328)) (node (lf 3252619) (lf 7231979457584931782704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 112159514787912) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 116560312827956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 1026943867457142880) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 8781532959386884407304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552966797) (lf 1138794) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 9150611981338590085174) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1130500272888872972) (lf 5302214727) (lf 5302214727)) (node (lf 991320) (lf 828753600967917590) (lf 991320) (lf 991320))) (node (node (lf 954848893111255172) (lf 8412490002516081475612) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 3557179428) (lf 136352327729216) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332377) (lf 1130522264866586662) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309861) (lf 972867685371740196) (lf 3309861) (lf 3309861))) (node (node (lf 1286285) (lf 1035922479140896812) (lf 1286285) (lf 1286285)) (node (lf 35738356244511) (lf 126457528238156) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 1130525566756962392) (lf 15504007363) (lf 15504007363)) (node (lf 1008889888743620632) (lf 1071961177267748926) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 4630814725) (lf 116554004594699) (lf 4630814725) (lf 4630814725)) (node (lf 1368201) (lf 125356405981236) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 131956697071716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583957040) (lf 7231799293808627335180) (lf 7583957040) (lf 7583957040))) (node (node (lf 1695883) (lf 9150422813661565763608) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1116994970222919738) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1130511268676403222) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018097) (lf 8191210135125922136086) (lf 17249018097) (lf 17249018097))) (node (node (lf 100065759912070) (lf 1026906483658915868) (lf 100065759912070) (lf 100065759912070)) (node (lf 100617327796375) (lf 123151745466440) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006204568) (lf 1130507971886301232) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244351) (lf 882796791798988838) (lf 3244351) (lf 3244351))) (node (node (lf 15101075601) (lf 981879282807259180) (lf 15101075601) (lf 15101075601)) (node (lf 532528) (lf 8412724220483030745172) (lf 532528) (lf 532528)) (node (lf 61029808365607) (lf 7305604282303086018568) (lf 61029808365607) (lf 61029808365607)) (node (lf 918828891312324652) (lf 122058139484240) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 1122439) (lf 704523) (lf 1122439) (lf 1122439)) (node (lf 96218878664867) (lf 105565330604086) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 7305676342096147333132) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 8412634115505134338072) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 137999044706330) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 891813891624452122) (lf 3178761) (lf 3178761))) (node (node (lf 14563877001) (lf 9150611967044938924060) (lf 14563877001) (lf 14563877001)) (node (lf 12416639129) (lf 1080990361923141704) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331803290) (lf 16845832272) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3342667) (lf 7231979454286396899370) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 1035922479409578028) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 131955623329876) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631)) (node (lf 918833285130780683) (lf 8191327250706466537534) (lf 918833285130780683) (lf 918833285130780683))))) (node (node (node (node (lf 286727) (lf 1116992772475125814) (lf 8781623065464292442182) (lf 286727)) (node (lf 15369412773) (lf 1026919677798449204) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 1008926170412744794) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 999900281473581064) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1155085) (lf 1117018060974129252) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1130522262853320712) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 882782498147827724) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670931) (lf 8486529178191163850776) (lf 14295670931) (lf 14295670931)) (node (lf 12550840499) (lf 8412670166292385923136) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1103478676869480486) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))) (node (node (lf 981870491076804746) (lf 100067101294636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 32438948806682) (lf 119860458373196) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321433) (lf 134703462613062) (lf 15101321433) (lf 15101321433)) (node (lf 136348502523915) (lf 7969876242132420296752) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1335435) (lf 123154362794056) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 8265123228703135580212) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 126458870415456) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503521126143398363182) (lf 8191246156226359771144) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7527046286980976582794) (lf 16644137080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1116992771199942710) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 17249018073) (lf 7453250300183650320406) (lf 17249018073) (lf 17249018073))) (node (node (lf 954862087519273092) (lf 94568469331996) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622757) (lf 112157300195400) (lf 12416622757) (lf 12416622757)) (node (lf 66526963769417) (lf 1130500274902138922) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 7822338316140471222316) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 131955086458956) (lf 106115691405487) (lf 106115691405487)) (node (lf 55531981545509) (lf 7305541231908302716936) (lf 55531981545509) (lf 55531981545509)) (node (lf 774704900767711243) (lf 972885284000301124) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 13221568645) (lf 1008922874092453972) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 12080463924) (lf 1351817) (lf 1351817)) (node (lf 48933703852101) (lf 15435907174) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177905) (lf 6493947545257412608012) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837190414745734) (lf 918817891968155672) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1450033) (lf 9150503897146556252218) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1130522263792844822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952513) (lf 7969876227838769135638) (lf 17248952513) (lf 17248952513))) (node (node (lf 5905784854) (lf 112160655638556) (lf 5905784854) (lf 5905784854)) (node (lf 7010591510958326464662) (lf 136347495612488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 1130514568956166192) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227973) (lf 972868784883367974) (lf 3227973) (lf 3227973))) (node (node (lf 123158188490896) (lf 1116987273641639980) (lf 123158188490896) (lf 123158188490896)) (node (lf 12953575601) (lf 123159530176596) (lf 12953575601) (lf 12953575601)) (node (lf 61029808136231) (lf 7231862342004387381256) (lf 61029808136231) (lf 61029808136231)) (node (lf 981879286095626284) (lf 1071978769453793374) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1008906378532159542) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 1130496974085505032) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 3422740499) (lf 954846689658306584) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 1035930175990972474) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1103473179177041956) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))) (node (node (lf 14564139161) (lf 1116978477548781596) (lf 14564139161) (lf 14564139161)) (node (lf 106115288703129) (lf 136347495776328) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034775) (lf 138004682702958) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293521) (lf 8781505956480817807402) (lf 3293521) (lf 3293521))) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 14630469718) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7969759126551875895304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 98963160465419) (lf 891820483728162884) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 548899) (lf 1035930177937129530) (lf 1071975465952673872) (lf 548899)) (node (lf 125906229436549) (lf 8265060178308352278580) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 1035947768177016922) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177933) (lf 855758701360300040) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 126450951569415) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1026920777310191670) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049612) (lf 1130534357481406472) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712130791) (lf 972854491232206860) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957893) (lf 126454038577176) (lf 12147957893) (lf 12147957893)) (node (lf 12282388643) (lf 1008911876761583680) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 1130507971215212582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 7969849213937586257956) (lf 3195163) (lf 3195163))) (node (node (lf 1946370060) (lf 102266124582956) (lf 1946370060) (lf 1946370060)) (node (lf 102816351084699) (lf 123158993305676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1130534361642156102) (lf 1859683) (lf 1859683)) (node (lf 774702708119928856) (lf 8191327243009885143088) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1597603) (lf 1105992) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 119858847760436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 131956428636256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 972852292208951304) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253959) (lf 8264916047727113371672) (lf 253959) (lf 253959)) (node (lf 7449600047) (lf 864793387868880954) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1130534357749841932) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 891813891356016662) (lf 2056411) (lf 2056411))) (node (node (lf 84022336846697872777953286) (lf 9150395794262824747036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 116554004594760) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 1130512369530224682) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 12953297049) (lf 954857684774584364) (lf 12953297049) (lf 12953297049)) (node (lf 105565935583414) (lf 1035944469373567060) (lf 105565935583414) (lf 105565935583414)) (node (lf 6778552356) (lf 828744803935240200) (lf 6778552356) (lf 6778552356)) (node (lf 85770967253020) (lf 108863999836230) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1351813) (lf 119852807929867) (lf 1351813) (lf 1351813)) (node (lf 1515657) (lf 7527109351664846848054) (lf 1515657) (lf 1515657)) (node (lf 396360752573235268) (lf 16107044970) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 974931) (lf 828752500785184780) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1026904284635660312) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 8486457139288823463994) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 972859988790345750) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 1008892084881113116) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 123152416637000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154083914) (lf 1103512762401538096) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227975) (lf 7305703380186586021930) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 9150566939844758159404) (lf 2885984291) (lf 2885984291)) (node (lf 17248559281) (lf 9150611997831264501844) (lf 17248559281) (lf 17248559281)) (node (lf 16040911075) (lf 6272640657369000624136) (lf 16040911075) (lf 16040911075)) (node (lf 1080958477897957420) (lf 7969876249829001691198) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 79791760533807327459983364) (lf 14630469643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 12214403126) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981896882577490058) (lf 138001058430984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 855785093665898508) (lf 2056371) (lf 2056371))) (node (node (lf 1466515) (lf 954846691000483864) (lf 1466515) (lf 1466515)) (node (lf 132503030833297) (lf 1116994970223198266) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 1130500274499485732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301))) (node (node (lf 50029859659795) (lf 7527082324569524437036) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526425) (lf 16643981384) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195727) (lf 138001460625470) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342681) (lf 972870983906623530) (lf 3342681) (lf 3342681))) (node (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1117015860944044118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974503) (lf 7231916385199915925512) (lf 1974503) (lf 1974503)) (node (lf 1116991672963498036) (lf 7969903274725300846660) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 112162266251316) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1117012562409242714) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 7453367386077380771848) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 131948912394251) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 123157516910646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1103473177566429196) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 14295474309) (lf 136349643374616) (lf 14295474309) (lf 14295474309)) (node (lf 6863008549520194945170) (lf 125357211287616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106505241) (lf 1130512369261789222) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326235) (lf 7969876235535350530084) (lf 3326235) (lf 3326235))) (node (node (lf 237580) (lf 954857684640268332) (lf 237580) (lf 237580)) (node (lf 1126002723126591642) (lf 9150611993433217990732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181492323) (lf 134704670638160) (lf 7181492323) (lf 7181492323)) (node (lf 954846693215076376) (lf 909831590682116158) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 2483101701) (lf 981896878281670732) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 123157382692916) (lf 11879637129) (lf 11879637129)) (node (lf 126457663250566) (lf 9150621013826612281444) (lf 126457663250566) (lf 126457663250566)) (node (lf 1974385) (lf 8781623031379431981064) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 8264952076524132401176) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 102260353335354) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998051014) (lf 1130496975025029142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105589) (lf 999900282413105174) (lf 2105589) (lf 2105589))) (node (node (lf 100615582834835) (lf 7527136358968959959068) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 1080980466318344264) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 1130525563669954602) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569))) (node (node (lf 15101075613) (lf 954857686116761644) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 14227783764) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 675614716265152520) (lf 15369543845) (lf 15369543845)) (node (lf 10469212171) (lf 111063023091786) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 73735) (lf 125351037157387) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8855274924974350483510) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1130480481410842632) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 828753600296828940) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 1116976278525247512) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191824) (lf 12482953274) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 828755800259641370) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007063) (lf 8412724189696705167388) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297269) (lf 125351439925320) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 134703463465030) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 101166478917674) (lf 3162443) (lf 3162443))) (node (node (lf 6644129827) (lf 123156845821996) (lf 6644129827) (lf 6644129827)) (node (lf 5033730115) (lf 126458065109076) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 7453232278088559411208) (lf 16040911015) (lf 16040911015)) (node (lf 11543863340) (lf 8781541996272953114686) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 106507) (lf 123154631311456) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 9150503894947532996662) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1130511267736879112) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 101164465651724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 83569997955096) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 1103490771363348516) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162383) (lf 7969759141945038684196) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 98967589650476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405433594008) (lf 8855392030659290234956) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15034212558) (lf 1103490773510832196) (lf 15034212558) (lf 15034212558)) (node (lf 3244399) (lf 101166881570864) (lf 3244399) (lf 3244399))) (node (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 1080989262411497558) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040037) (lf 7969786148149640167432) (lf 2040037) (lf 2040037)) (node (lf 837769595577647158) (lf 909835981749305414) (lf 837769595577647158) (lf 837769595577647158)))))) (node (node (node (node (node (lf 155653) (lf 981884783653765174) (lf 999907975236288582) (lf 155653)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 868438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 909828288926007304) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 15033524320) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8486457137089800208438) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336164282380) (lf 134699301863432) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023543) (lf 7969849200743446724620) (lf 2023543) (lf 2023543))) (node (node (lf 14295441555) (lf 8855446045267516456984) (lf 14295441555) (lf 14295441555)) (node (lf 3959873587) (lf 9150503900445091135552) (lf 3959873587) (lf 3959873587)) (node (lf 4353854988144777773126) (lf 1130525563267301412) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3326223) (lf 891813892295540772) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 819749697295401004) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 1117004865827684428) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510329944) (lf 1130525565414785092) (lf 6510329944) (lf 6510329944)) (node (lf 3187075) (lf 7969849220534656024624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 116557292929096) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 98963160743988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 9150612004428334268512) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076833871) (lf 7453376393276635529224) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 16107044875) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 138001058463756) (lf 6375989323) (lf 6375989323)) (node (lf 17249018103) (lf 747680006884605974) (lf 17249018103) (lf 17249018103))) (node (node (lf 954862087519273106) (lf 8486276978811053899804) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 434212) (lf 954875276826345544) (lf 434212) (lf 434212)) (node (lf 66526426865737) (lf 1130525563401519142) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 6494019617145101828134) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 94565114118188) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 1117004865827848268) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (node (lf 1116976279532273688) (lf 891820490707484740) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9463472261) (lf 116557561380948) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 9150620987438333214772) (lf 1450149) (lf 1450149)) (node (lf 48933703852103) (lf 136354743648356) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194349) (lf 7453160222693544607756) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 12482838586) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 1130512368188047382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018081) (lf 7305793441184017317910) (lf 17249018081) (lf 17249018081))) (node (node (lf 100065692762246) (lf 1116978477548503068) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642742935) (lf 125351037157448) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007576) (lf 1103489672657010736) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277119) (lf 7969876236634862157862) (lf 3277119) (lf 3277119))) (node (node (lf 105563586494608) (lf 1026915279752052780) (lf 105563586494608) (lf 105563586494608)) (node (lf 106115691389105) (lf 1008922871877861460) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 693629114774667272) (lf 56631493189671) (lf 56631493189671)) (node (lf 954857688331354156) (lf 130854232637520) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1237127) (lf 1138774) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 954863182198407222) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 1130493675550572552) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 765688907835981836) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 8855355973274968883224) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 123157785346106) (lf 12953460911) (lf 12953460911)) (node (lf 5906276434) (lf 1130522264061280282) (lf 5906276434) (lf 5906276434)) (node (lf 3211529) (lf 101165405175834) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 125354795368476) (lf 14564139161) (lf 14564139161)) (node (lf 16711622839) (lf 1117019159478976584) (lf 16711622839) (lf 16711622839)) (node (lf 1126020317460381850) (lf 134704671424600) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178833) (lf 7453340383171314171946) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 136353669906516) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7231889363602151653384) (lf 135805726941383) (lf 135805726941383)) (node (lf 981883680853491723) (lf 8781623061066245931070) (lf 981883680853491723) (lf 981883680853491723))))) (node (node (node (node (lf 286731) (lf 918836587893719098) (lf 999910174259544138) (lf 286731)) (node (lf 15369281669) (lf 98963160629300) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 123159932829786) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320782378) (lf 1071957875511640072) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 42333143932933) (lf 15301927012) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 116560447045686) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1103503963624030216) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798679) (lf 7969876222341210996748) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537345157) (lf 8855464059666025971736) (lf 10537345157) (lf 10537345157)) (node (lf 12148170915) (lf 116561118134336) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 1130500274633703462) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 1071957877390688292) (lf 3293463) (lf 3293463))) (node (node (lf 981886983818403978) (lf 7527109346167288709164) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911276715) (lf 8486511192379956658252) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248821471) (lf 138001997496390) (lf 17248821471) (lf 17248821471)) (node (lf 702645106632753163) (lf 891809488611885104) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 1597579) (lf 123154631229512) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 8412697181293080428596) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1117015860944126048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 8781541966586139164680) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 702645111867277336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 12214681654) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 134699570298892) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 8191120063133374562326) (lf 17249018041) (lf 17249018041))) (node (node (lf 30238650343447) (lf 8412526031313100505116) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098979476296319140) (lf 1080976068271767624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287234073) (lf 138001058709546) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 918828889097732140) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 136353133035596) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778798148) (lf 7453115184498247565320) (lf 6778798148) (lf 6778798148)) (node (lf 774704907143184412) (lf 999906881764573252) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1155205) (lf 116557561544788) (lf 1155205) (lf 1155205)) (node (lf 12416589961) (lf 9150666023434607001652) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 131956831289446) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952497) (lf 828747003226963980) (lf 17248952497) (lf 17248952497))) (node (node (lf 1187857) (lf 954846689523990552) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 112162668904506) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 891795194960723990) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253527) (lf 8412670146501176623132) (lf 1253527) (lf 1253527)) (node (lf 9076653869361651925158) (lf 704584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 134701986218032) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342661) (lf 8191327237512327004198) (lf 3342661) (lf 3342661))) (node (node (lf 123158188458128) (lf 11543429164) (lf 123158188458128) (lf 123158188458128)) (node (lf 17248559295) (lf 8486529211176512684116) (lf 17248559295) (lf 17248559295)) (node (lf 65427854647335) (lf 7305649318299359805448) (lf 65427854647335) (lf 65427854647335)) (node (lf 1008900883859898412) (lf 7305793463174249873470) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 40133852209157) (lf 119853881704455) (lf 40133852209157) (lf 40133852209157)) (node (lf 783720904639398026) (lf 1026920777310076982) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 1103478674856214536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 7305703363693911605260) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 8265096191712208519192) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 8855473085556978401338) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 1130494776941264932) (lf 14564368595) (lf 14564368595)) (node (lf 3326217) (lf 891797393983979546) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 10469851164) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 868424) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909938719) (lf 1130511271360757822) (lf 52232909938719) (lf 52232909938719)) (node (lf 3342673) (lf 7305793452179133595690) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 11543593004) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1026943867054456918) (lf 15235342531) (lf 15235342531)) (node (lf 16711999717) (lf 8781415865796572561416) (lf 16711999717) (lf 16711999717)) (node (lf 98965375500340) (lf 7969885260326791331908) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910383674) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8412634130898297126964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 8855473103149164445786) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 7969849198544423469064) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 12214517814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 1130485979237498892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 8781623033578455236620) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441541) (lf 1116976278525526040) (lf 14295441541) (lf 14295441541)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1103489671985922086) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 8781505953182282924068) (lf 3244315) (lf 3244315))) (node (node (lf 237594) (lf 9150449846254446313516) (lf 237594) (lf 237594)) (node (lf 1126004372998078634) (lf 8486529206778466173004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 138002265931850) (lf 6913040483) (lf 6913040483)) (node (lf 810731505138958360) (lf 8781623053369664536624) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 7158066364012550996100) (lf 1138760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8412724202890844700724) (lf 12416508069) (lf 12416508069)) (node (lf 113263053914246) (lf 136354475212896) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957436039342) (lf 999873890375827464) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385055) (lf 9150359763266782461976) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8043645209526441345082) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1130488178931875862) (lf 14966972615) (lf 14966972615)) (node (lf 2056379) (lf 909828289865531414) (lf 2056379) (lf 2056379))) (node (node (lf 84023517438318590189256710) (lf 98966515908636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 1008922871206674504) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1130514568553513002) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244331) (lf 101166210482214) (lf 3244331) (lf 3244331))) (node (node (lf 15100780697) (lf 8043735273822407524396) (lf 15100780697) (lf 15100780697)) (node (lf 105565935583406) (lf 116555346788436) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789637) (lf 7010438362724686807048) (lf 15369789637) (lf 15369789637)) (node (lf 918820090991050763) (lf 972886383511928902) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1613957) (lf 119856096297046) (lf 1613957) (lf 1613957)) (node (lf 828759099600830600) (lf 837769592020877366) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 16643981418) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7305649320498383061004) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 1035911484024619032) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 9150539925943575281722) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 1130496975293464602) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 1071939182068891670) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 1026906483659030556) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 1117015860944044104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083866) (lf 1130534360165761072) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260743) (lf 7969786166841337839658) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 119858310889516) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119024) (lf 125358553464916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007367) (lf 828753600028393480) (lf 15504007367) (lf 15504007367)) (node (lf 1116987274648551468) (lf 8781532989073698357310) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 9740205138888510980100) (lf 14630871130) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 7822338321638029361206) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 1103486371437723656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 882806691430170636) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 9150539907251877609496) (lf 1728659) (lf 1728659)) (node (lf 16174817457) (lf 12483117114) (lf 16174817457) (lf 16174817457)) (node (lf 52232775721031) (lf 138001058660388) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 828755800930730020) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 8412526040109193527340) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 8265096220299510841420) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 1130522266477199422) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277151) (lf 8191327239711350259754) (lf 3277151) (lf 3277151))) (node (node (lf 10773132750418740527108) (lf 819754093060210740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 15033172054) (lf 1613893) (lf 1613893)) (node (lf 2040039) (lf 7305703361494888349704) (lf 2040039) (lf 2040039)) (node (lf 12080021511) (lf 972885277557784644) (lf 12080021511) (lf 12080021511))))) (node (node (node (node (lf 1335429) (lf 105562176667712) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 8265096207105371308084) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 14630600794) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080994217999302828) (lf 882780299124572168) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95118293049477) (lf 136348770959466) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 8486529194683838267446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1130494775330652172) (lf 5436465223) (lf 5436465223)) (node (lf 8121139288) (lf 8191048005539336503318) (lf 8121139288) (lf 8121139288))) (node (node (lf 14295670941) (lf 6641602571436743295004) (lf 14295670941) (lf 14295670941)) (node (lf 1482805) (lf 126456722931776) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1130514568285077542) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178789) (lf 891802891542118436) (lf 3178789) (lf 3178789))) (node (node (lf 1286299) (lf 94563771940908) (lf 1286299) (lf 1286299)) (node (lf 9224227823600260169882) (lf 125358016593996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504023779) (lf 138003205521488) (lf 15504023779) (lf 15504023779)) (node (lf 83571944112152) (lf 104465953325118) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 4630585349) (lf 1008918476045942860) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 8486529193584326639668) (lf 1450151) (lf 1450151)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 5682272791614206427148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 981886979388538938) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1130500273559961622) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 1071957876451164182) (lf 2105581) (lf 2105581))) (node (node (lf 819738705199775878) (lf 8265006121918684200988) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 1117009263874179144) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 1130534359763107882) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244337) (lf 7231979452087373643814) (lf 3244337) (lf 3244337))) (node (node (lf 12953264273) (lf 8855392013067104190508) (lf 12953264273) (lf 12953264273)) (node (lf 4362584112) (lf 981901274113589332) (lf 4362584112) (lf 4362584112)) (node (lf 9003074083391570215076) (lf 7969669054559328321544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 10470121500) (lf 972888582535184458) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 188423) (lf 131950455947350) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 9150422830154240180278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103464381204840456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 64877763379250) (lf 7969741114352389636108) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1187981) (lf 10201137176) (lf 1187981) (lf 1187981)) (node (lf 11216124835161333678096) (lf 8486484160886587736122) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391))) (node (node (lf 1253513) (lf 9150593952646429409308) (lf 1253513) (lf 1253513)) (node (lf 12953526455) (lf 1080989262411497544) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 138001998348358) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 972878685991010346) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 1026915280154820652) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1117009263874359380) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 747672310303211528) (lf 16577781959) (lf 16577781959)) (node (lf 819754097556504628) (lf 7969903271426765963326) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 221195) (lf 1080987064931844192) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 972878683977744396) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 1116976278525362200) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1116998268757803072) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1130512369127571492) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211535) (lf 828759099465662500) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 819749695013699628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 9150539935839179931724) (lf 1531963) (lf 1531963)) (node (lf 14967062734) (lf 1130512371275055172) (lf 14967062734) (lf 14967062734)) (node (lf 3285391) (lf 972878686393663536) (lf 3285391) (lf 3285391))) (node (node (lf 15369281699) (lf 8412553066105004310580) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 1117018059967332438) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040049) (lf 8781442887394336833544) (lf 2040049) (lf 2040049)) (node (lf 100064618414134) (lf 7969903275824812474438) (lf 100064618414134) (lf 100064618414134)))))) (node (node (node (node (node (lf 286725) (lf 1008906381418037302) (lf 1071965570347958342) (lf 286725)) (node (lf 15369347237) (lf 98961818452020) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 16107044950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 58830516477995) (lf 101164197216264) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 125351439925259) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 954863183674900534) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 137997836746760) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 8781505939988143390732) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147990675) (lf 9150593950447406153752) (lf 12147990675) (lf 12147990675)) (node (lf 3691405331) (lf 112163071557696) (lf 3691405331) (lf 3691405331)) (node (lf 4353854988144777773078) (lf 1130534359360454692) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3162391) (lf 101166076264484) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 8855256905078282829868) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293674) (lf 13690912844) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510329936) (lf 1130534361507938372) (lf 6510329936) (lf 6510329936)) (node (lf 3219847) (lf 7305793455477668479024) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 116557561364552) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 1116991671688151092) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 125359358771296) (lf 56630151028807) (lf 56630151028807)) (node (lf 110620845065368920025317422) (lf 891787498379329544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7526974222789667537028) (lf 16643981319) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8855473083357955145782) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 16712130777) (lf 6494019608349008805910) (lf 16712130777) (lf 16712130777))) (node (node (lf 954862087250788484) (lf 774704904928591900) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622771) (lf 1008918473160097864) (lf 12416622771) (lf 12416622771)) (node (lf 48933972287513) (lf 1103512761730449446) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1116987273641525292) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 13691076684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1035953273856082082) (lf 828739306377019400) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 10201653272) (lf 909834889216999492) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1122437) (lf 981901273039798283) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 126455917625396) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 1080990361923174502) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952559) (lf 675616915288408076) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695879) (lf 7527136356769936703512) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 7822338323837052616762) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 1130514567211335702) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018049) (lf 7453367393773962166294) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 918820093004709916) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 7114244168) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554264) (lf 1103490772168654896) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3350935) (lf 891803991053746214) (lf 3350935) (lf 3350935))) (node (node (lf 123155772539024) (lf 1035922479141011500) (lf 123155772539024) (lf 123155772539024)) (node (lf 12953575609) (lf 8855446078252865290324) (lf 12953575609) (lf 12953575609)) (node (lf 65428391780423) (lf 7969687068957837836296) (lf 65428391780423) (lf 65428391780423)) (node (lf 94567060389932) (lf 999917876880851032) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 100061330079798) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 1103473177297993736) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 7969759128750899150860) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 9150503878454858579992) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 9150611983537613340730) (lf 16174686383) (lf 16174686383)) (node (lf 5704925252) (lf 1130525562596212762) (lf 5704925252) (lf 5704925252)) (node (lf 3227913) (lf 972878684917268506) (lf 3227913) (lf 3227913))) (node (node (lf 12416393353) (lf 1035913683316555804) (lf 12416393353) (lf 12416393353)) (node (lf 136901614297241) (lf 15435874376) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956382669815962) (lf 138003206307928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211601) (lf 855777393057972266) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 9150620983040286703660) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 119853881704534) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7305676339897124077576) (lf 131407143297191) (lf 131407143297191)) (node (lf 1008905281906409524) (lf 8781650082664010203198) (lf 1008905281906409524) (lf 1008905281906409524))))) (node (node (node (node (lf 286739) (lf 981886979388424203) (lf 1071967769371213898) (lf 286739)) (node (lf 125906229502117) (lf 1116991671688036404) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830449360938) (lf 7231979435594699227144) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42334217805837) (lf 15301640203) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 981884780365398070) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131049668) (lf 1130525561388253192) (lf 129756131049668) (lf 129756131049668)) (node (lf 7986798647) (lf 891789697402585100) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147990681) (lf 9150611964845915668504) (lf 12147990681) (lf 12147990681)) (node (lf 12148170899) (lf 12885606464) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 7231979450987862016036) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 8043618180232095678508) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 1008918473831350348) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248821465) (lf 1103500669249847366) (lf 17248821465) (lf 17248821465)) (node (lf 702645114081869848) (lf 7969885249331675054128) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1335443) (lf 7114129419) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 981883681927544884) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 15033253984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436235982) (lf 909801896888844296) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 253969) (lf 774702703623634968) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 137998105182220) (lf 13893198023) (lf 13893198023)) (node (lf 16711884985) (lf 855785094336987158) (lf 16711884985) (lf 16711884985))) (node (node (lf 47830836387863) (lf 8486313007608072929308) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 1117004865827602504) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1130507971483648042) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326247) (lf 882806693175001126) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 1008922871206690900) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778798116) (lf 630578719991365640) (lf 6778798116) (lf 6778798116)) (node (lf 810733698323546123) (lf 1071964475802632260) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11074117765) (lf 14228217940) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 131953475846196) (lf 1515697) (lf 1515697)) (node (lf 48933166948361) (lf 136354877866086) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011731837104) (lf 7305604284502109274124) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1140957193) (lf 83568655663128) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 954865381355978810) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1130534358420930582) (lf 5839167571) (lf 5839167571)) (node (lf 1157561459784024256) (lf 7969885235038023893014) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10268893321) (lf 954848890023739420) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 1008926169741606984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 138000521101360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 828759099868315690) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 1026937270387376212) (lf 12953526449) (lf 12953526449)) (node (lf 531485236082262086) (lf 738665111048454152) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 94565113888779) (lf 7453367415764194721854) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 40133852274697) (lf 14630469639) (lf 40133852274697) (lf 40133852274697)) (node (lf 837765199746654346) (lf 100062672257078) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 792710505600253964) (lf 2056419) (lf 2056419))) (node (node (lf 1237139) (lf 8412670144302153367576) (lf 1237139) (lf 1237139)) (node (lf 106114751766673) (lf 126456320278586) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 1130496975964553252) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 972862187813601306) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 131951865233436) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 1117024657037197384) (lf 12416622745) (lf 12416622745)) (node (lf 12913153249393756454942) (lf 1130512370872401982) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178841) (lf 891806190077001770) (lf 3178841) (lf 3178841))) (node (node (lf 8338730055520019054755) (lf 9150666019036560490540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 123152416637014) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 828759097586614280) (lf 1892581) (lf 1892581)) (node (lf 1080962874132037643) (lf 8191246189211708604484) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 1106053) (lf 1116994971498381370) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 918833287144243252) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 126458467762266) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 8781505937789120135176) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098442) (lf 15435874315) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907620) (lf 119858981978166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129756131000460) (lf 1130488178260787212) (lf 129756131000460) (lf 129756131000460)) (node (lf 16577781943) (lf 6272586621870053474326) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295670937) (lf 10201415704) (lf 14295670937) (lf 14295670937)) (node (lf 12550824099) (lf 1026926275271098432) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 1130511269750145062) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 1946370060) (lf 105564659515436) (lf 1946370060) (lf 1946370060)) (node (lf 1126004372998078618) (lf 1026932872340865100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 1130525565817438282) (lf 7181475939) (lf 7181475939)) (node (lf 819738704393715736) (lf 882809992917844030) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1089541) (lf 954875280517398604) (lf 1089541) (lf 1089541)) (node (lf 1368229) (lf 1008905279691817012) (lf 1368229) (lf 1368229)) (node (lf 1035941177349128326) (lf 1035953265735155812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 1071931485487497224) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 94568200896536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 864793390150582330) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130493676490096662) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 101165136740374) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546408279848181766) (lf 9150404801462079504412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170161703) (lf 1035944469373550664) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 138000118448170) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 972878685722574886) (lf 3309867) (lf 3309867))) (node (node (lf 12953297041) (lf 8265096202707324796972) (lf 12953297041) (lf 12953297041)) (node (lf 105565935550638) (lf 1080980466318360660) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676933) (lf 7231799291609604079624) (lf 15906676933) (lf 15906676933)) (node (lf 954848888546885643) (lf 999907981276201030) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 13221798021) (lf 123154362794070) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8043618185729653817398) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 136355548954736) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 7969732107153134878732) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 83569997840408) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678124) (lf 116560715481146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916739) (lf 1130500273828397082) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 7969732114849716273178) (lf 3219847) (lf 3219847))) (node (node (lf 14563877015) (lf 85769021210652) (lf 14563877015) (lf 14563877015)) (node (lf 106115288719541) (lf 15033172040) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033282596890) (lf 138001461477438) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 882806693443436586) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 1008900881645305900) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 1035944469642133588) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 7231871349203642138632) (lf 16577847527) (lf 16577847527)) (node (lf 1116987274916986924) (lf 891817185193279550) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 9740205143287027277830) (lf 1035951068658057312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 918834385313693750) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1130507969201946632) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 891813890684928012) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 9150666026733141884986) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 7010528450110397169700) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 810742498040643628) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184537) (lf 8486457149184428113996) (lf 136902151184537) (lf 136902151184537)) (node (lf 15034212570) (lf 1130525565012131902) (lf 15034212570) (lf 15034212570)) (node (lf 3318163) (lf 882806693846089776) (lf 3318163) (lf 3318163))) (node (node (lf 10773348923200854310916) (lf 8264961099116549947444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150531) (lf 1035953265466703958) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081637) (lf 7453277314084833198088) (lf 16712081637) (lf 16712081637)) (node (lf 12080701492) (lf 999906875724660804) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1597573) (lf 105562445267008) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8412670159695316156468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 131956025983066) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1106026) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1026920777712959542) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1130496974353940492) (lf 6376005711) (lf 6376005711)) (node (lf 991350) (lf 6272631657866327261206) (lf 991350) (lf 991350))) (node (node (lf 14295670917) (lf 7527046286976412385308) (lf 14295670917) (lf 14295670917)) (node (lf 3557179428) (lf 12885770304) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332425) (lf 134701315129382) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 7969885242734605287460) (lf 3195173) (lf 3195173))) (node (node (lf 10537361549) (lf 1008900880974020652) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 1035940071595622476) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 138003608223824) (lf 15369789635) (lf 15369789635)) (node (lf 981868287690473483) (lf 972881985465417790) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 2483134469) (lf 112157300195339) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 1026919678201331764) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 1117018059967381604) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584202832) (lf 6272568601973985820684) (lf 7584202832) (lf 7584202832))) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1026922976333332538) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 138001058545686) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007277) (lf 7231979443291280621590) (lf 2007277) (lf 2007277))) (node (node (lf 83573018345606) (lf 8412580074508629049372) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015642841255) (lf 14227767368) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007636) (lf 134702523875376) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 7969849215037097885734) (lf 3309873) (lf 3309873))) (node (node (lf 15100747921) (lf 9150539918246993887276) (lf 15100747921) (lf 15100747921)) (node (lf 532542) (lf 8855419056655101018196) (lf 532542) (lf 532542)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455)) (node (lf 810742500255236140) (lf 999910180299456586) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 102266795671606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1130485978969063432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 828755799320117260) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 7822338305145354944536) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 981886980462428218) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 981901281160872082) (lf 1130512368456482842) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 855785094605422618) (lf 3318163) (lf 3318163))) (node (node (lf 1515673) (lf 8486529180390187106332) (lf 1515673) (lf 1515673)) (node (lf 106115288719513) (lf 1117018059967332424) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331868874) (lf 138002266783818) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244363) (lf 999900283755282474) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 14227947604) (lf 6644359235) (lf 6644359235)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959)) (node (lf 837768496066019380) (lf 972881979022901310) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 352267) (lf 1117015861950873696) (lf 352267) (lf 352267)) (node (lf 26391299309580) (lf 954863182332723254) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 1130512367248523272) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 1071957875780075532) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 10201251864) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 12885491776) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1130514568150859812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7305703376888051138596) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 8043600165833586163756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 116561923440716) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 138001863278660) (lf 1843297) (lf 1843297)) (node (lf 3309935) (lf 999900284157935664) (lf 3309935) (lf 3309935))) (node (node (lf 125905692565667) (lf 837768493851426868) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 15301640278) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355549855972) (lf 855785093397463048) (lf 136355549855972) (lf 136355549855972)) (node (lf 918834388870463542) (lf 8191264204709729747014) (lf 918834388870463542) (lf 918834388870463542)))))) (node (node (node (node (node (lf 548869) (lf 100064887128118) (lf 8191327255104513048646) (lf 548869)) (node (lf 12148056197) (lf 1008905279020531764) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 16643981398) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 972878683709308936) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1663115) (lf 1080989262411497483) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 8855392018564662329398) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 1103500665089097736) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 7305793435686459179020) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474323) (lf 123155503644696) (lf 14295474323) (lf 14295474323)) (node (lf 12282405043) (lf 8043735284817523802176) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 972878685588357156) (lf 3227927) (lf 3227927))) (node (node (lf 837755303000948874) (lf 9150404810258172526636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34088820293658) (lf 9150566957436944203852) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510280784) (lf 1130514570432561222) (lf 6510280784) (lf 6510280784)) (node (lf 9060401163) (lf 882802289357127728) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1204363) (lf 9060401224) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 12080300084) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1035951066711900256) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503521126143666798638) (lf 7969885227341442498568) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7527046280383705464964) (lf 16643981323) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 828755799991205910) (lf 16712130745) (lf 16712130745))) (node (node (lf 954862087519223940) (lf 9150359765465805717532) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12148170917) (lf 1035940071326974024) (lf 12148170917) (lf 12148170917)) (node (lf 66526426865689) (lf 1130534359494672422) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 11543314476) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 9150666036628746534988) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 7231754255613330292744) (lf 1876069) (lf 1876069)) (node (lf 10201686040) (lf 107764488208452) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 11074084997) (lf 1008922873824018516) (lf 11074084997) (lf 11074084997)) (node (lf 1515685) (lf 1116991671688314932) (lf 1515685) (lf 1515685)) (node (lf 48933166964745) (lf 1117019159479009382) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194289) (lf 6272586616372495335436) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 8043699252721969889338) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 137998776270870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248952545) (lf 882787995705966614) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945346057) (lf 9150503880653881835548) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 131948912230472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1130512369932877872) (lf 1794139) (lf 1794139)) (node (lf 3195205) (lf 7969885243834116915238) (lf 3195205) (lf 3195205))) (node (node (lf 123158188490904) (lf 94565114232876) (lf 123158188490904) (lf 123158188490904)) (node (lf 141300197744825) (lf 9150593983432754987092) (lf 141300197744825) (lf 141300197744825)) (node (lf 65428391780391) (lf 828752500516749320) (lf 65428391780391) (lf 65428391780391)) (node (lf 94567328825388) (lf 1071975470918910040) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 981884780365283382) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 1130494775062216712) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 828759097855049740) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 112160387203096) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (node (lf 5906276420) (lf 1130534358689366042) (lf 5906276420) (lf 5906276420)) (node (lf 3260681) (lf 999900282681540634) (lf 3260681) (lf 3260681))) (node (node (lf 14563877001) (lf 126454307012636) (lf 14563877001) (lf 14563877001)) (node (lf 12953526453) (lf 131948912394312) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 138003608961118) (lf 1826911) (lf 1826911)) (node (lf 3244369) (lf 7969849217236121141290) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 126455380754476) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1117012562409111638) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 765686708812726280) (lf 135805189808295) (lf 135805189808295)) (node (lf 1026919677798285323) (lf 7453376426261984362564) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 548883) (lf 981886982677020730) (lf 999917870841004112) (lf 548883)) (node (lf 125905692565637) (lf 12080185396) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 125358956118106) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177957) (lf 7305766411889671651336) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 15301959780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1008906378532274230) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713499443340) (lf 1103512759717183496) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986667575) (lf 7969885229540465754124) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474329) (lf 125354526933016) (lf 14295474329) (lf 14295474329)) (node (lf 12550856883) (lf 119859653066816) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 138001058676774) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 855774094523088932) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 9150593979034708475980) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589668568) (lf 1130525565549002822) (lf 140752589668568) (lf 140752589668568)) (node (lf 774702707851493400) (lf 972874282441506864) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1597587) (lf 136348502523976) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 9150566944242804670516) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 9150666047623862812768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235950) (lf 7969903241739952013320) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647185) (lf 7822194189957278826520) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1130525561656688652) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812229816) (lf 882806692101259286) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447000599) (lf 810733701947621404) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 13690830920) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 1130511270018580522) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411))) (node (node (lf 10537345169) (lf 112161729380396) (lf 10537345169) (lf 10537345169)) (node (lf 864796144299327662) (lf 1026937269984608340) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 55531914428452) (lf 7969624018563054534664) (lf 55531914428452) (lf 55531914428452)) (node (lf 819740903416971292) (lf 909835988728627270) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 13221601413) (lf 119855827861590) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 136351522422836) (lf 1450121) (lf 1450121)) (node (lf 48933703852041) (lf 1117024657037197418) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 8191048000041778364428) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1008889885857742872) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 8412670162993851039802) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 909809593470238742) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 116558702215196) (lf 14563877015) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 14630469704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 1130525564072607792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 7010555475006696325162) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 981879283881033772) (lf 2617548835) (lf 2617548835)) (node (lf 17248559289) (lf 8855464092651374805076) (lf 17248559289) (lf 17248559289)) (node (lf 531485236082262054) (lf 7969732104954111623176) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 94567328989228) (lf 882809985938522174) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 9739988966106397196292) (lf 14630838362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837764100167843978) (lf 1116992771199664182) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982156300426) (lf 134702523547656) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 7969786150348663422988) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 8486457120597125791768) (lf 1269907) (lf 1269907)) (node (lf 132504104607917) (lf 1080966172667363386) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368581) (lf 1103478676735262756) (lf 14564368581) (lf 14564368581)) (node (lf 3195149) (lf 6272640672762163413028) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 16107044936) (lf 16711622837) (lf 16711622837)) (node (lf 12913148743045081579550) (lf 1130514569895690302) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277145) (lf 8781541985277836836906) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1080987063388209238) (lf 15235375299) (lf 15235375299)) (node (lf 16712081639) (lf 7010555456314998652936) (lf 16712081639) (lf 16712081639)) (node (lf 1116991672695062580) (lf 8781541999571487998020) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 56628540137507) (lf 9150503893848021368884) (lf 56628540137507) (lf 56628540137507)) (node (lf 954875284410613892) (lf 1080983764853407834) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676909) (lf 7305793433487435923464) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 131948912394247) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 9150593966940080570422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1130493675819008012) (lf 1695823) (lf 1695823)) (node (lf 136356019617974) (lf 828747003898052630) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12147990661) (lf 131951596797976) (lf 12147990661) (lf 12147990661)) (node (lf 12550824083) (lf 9150611986836148224064) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 1103490771497566246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 882795692287361060) (lf 3293467) (lf 3293467))) (node (node (lf 1946370060) (lf 918828887084433452) (lf 1946370060) (lf 1946370060)) (node (lf 1126004372998013082) (lf 8855464088253328293964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778806339) (lf 1130534361910591562) (lf 6778806339) (lf 6778806339)) (node (lf 83571943997464) (lf 891817192172601406) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 872488965) (lf 112155958018059) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 9150593965840568942644) (lf 12416589991) (lf 12416589991)) (node (lf 126457193447558) (lf 8855473108646722584676) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407076245678) (lf 8191327221019652587528) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 810731501582188568) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 918836583665827898) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1130494776001740822) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 972878684648833046) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 100066027552796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 116555346772040) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493337) (lf 1130522265135022122) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801))) (node (node (lf 15100780689) (lf 8412670155297269645356) (lf 15100780689) (lf 15100780689)) (node (lf 105015844192430) (lf 1117009263874195540) (lf 105015844192430) (lf 105015844192430)) (node (lf 15906676901) (lf 7305586267904576503816) (lf 15906676901) (lf 15906676901)) (node (lf 954848892238331932) (lf 1071965575314260038) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1105927) (lf 123151745466379) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 837769593363054646) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 1103458883646619656) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 6272640659568023879692) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1080947480969412632) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1026922976333447226) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 10469687324) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 1035953265466703944) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 134703329247300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342663) (lf 891813892698193962) (lf 3342663) (lf 3342663))) (node (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 7305658325498614562824) (lf 16040911047) (lf 16040911047)) (node (lf 11543085067) (lf 7969885257028256448574) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 684626317392527492) (lf 1035951068926492768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 8855355989767643299894) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1103489669972656136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 909828289194442764) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1008889885857857560) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 1103489671851704356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 7305676355290286866468) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 9150395803058917769260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 954875278302806092) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373646) (lf 1130534361105285182) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211631) (lf 891813893100847152) (lf 3211631) (lf 3211631))) (node (node (lf 11611185315) (lf 819754095341912116) (lf 11611185315) (lf 11611185315)) (node (lf 55531042021443) (lf 125351439925334) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974501) (lf 792708306576998408) (lf 1974501) (lf 1974501)) (node (lf 12080021515) (lf 8781623064364780814404) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 1138823) (lf 12885426187) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 954862084163272756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276964839556) (lf 136354072559706) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929895) (lf 8191237149027105013768) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 868363) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8855464076158700388406) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1103478675124649996) (lf 7449747535) (lf 7449747535)) (node (lf 8121139288) (lf 7969732112650693017622) (lf 8121139288) (lf 8121139288))) (node (node (lf 810733705035399300) (lf 7822194192156302082076) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 434226) (lf 131954281152576) (lf 434226) (lf 434226)) (node (lf 66526963769429) (lf 137999850012710) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 7969903257133114802212) (lf 3227941) (lf 3227941))) (node (node (lf 10537361549) (lf 1026915279751938092) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244535) (lf 9150621000632472748108) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 138004682096720) (lf 15369789603) (lf 15369789603)) (node (lf 1008889888475185176) (lf 999903583229689918) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 1515687) (lf 9150611980239078457396) (lf 1515687) (lf 1515687)) (node (lf 48933166964805) (lf 15301689444) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584202800) (lf 828744804203675660) (lf 7584202800) (lf 7584202800))) (node (node (lf 1433739) (lf 7822257240352062128152) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1035930175722291258) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1130507970141470742) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754267570412) (lf 7305766419586253045782) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 819738705199775878) (lf 1008892084880998428) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 119852807929928) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866671256) (lf 138001058758704) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326257) (lf 7305793449980110340134) (lf 3326257) (lf 3326257))) (node (node (lf 15101075609) (lf 116559775957036) (lf 15101075609) (lf 15101075609)) (node (lf 4362584112) (lf 119860995244116) (lf 4362584112) (lf 4362584112)) (node (lf 61029808365639) (lf 828747002958528520) (lf 61029808365639) (lf 61029808365639)) (node (lf 819749699509993516) (lf 118759604551760) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 581639) (lf 136348770959446) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 864791188845625398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 1130488177992351752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 7010528436916257636364) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 8265060162915189489688) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 8855419042361449857082) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 882806692369694746) (lf 3350935) (lf 3350935))) (node (node (lf 1777817) (lf 1026906484061798428) (lf 1777817) (lf 1777817)) (node (lf 136902151184567) (lf 15301640264) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967331868826) (lf 16443179088) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293515) (lf 1071957877793341482) (lf 3293515) (lf 3293515))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9150666041026793046100) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 8781397851398063046664) (lf 131407143526599) (lf 131407143526599)) (node (lf 98960878764043) (lf 1071961172301447230) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 614411) (lf 1117015862219309152) (lf 614411) (lf 614411)) (node (lf 24741830492172) (lf 8265096208204882935862) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 1103492968507588616) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007253) (lf 7231979437793722482700) (lf 2007253) (lf 2007253))) (node (node (lf 10537345171) (lf 9150566928849641881624) (lf 10537345171) (lf 10537345171)) (node (lf 3557187619) (lf 7822338327135587500096) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907479) (lf 134701180911652) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260687) (lf 7969786163542802956324) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 8264961094718503436332) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 981896874993303628) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 1103500669115629636) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342703) (lf 1071957878195994672) (lf 3342703) (lf 3342703))) (node (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 15435874390) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076801099) (lf 882806691161735176) (lf 61030076801099) (lf 61030076801099)) (node (lf 954863185889493046) (lf 8781560015069509140550) (lf 954863185889493046) (lf 954863185889493046)))))))
set_option maxRecDepth 524288 in
private def p36399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xabc02e80b50dfa1b64393914500ba1acc10d90cd039a34a415e8270a28b1acc1969144a237444488d5147837215da880d1010d6645161d883c51a7d450e0248076a203445c14691011a99450635884a5095244f66a4906b1a8d4406685910321ca34a40e982af00ba0cb410d87270db21bf4650807901a2127c05a9101219633540d3913d1a9d432e04190caa27b01e424f87250daa1d6c89a84af096635246a3860308f20f6c22e51358d6215ea880ccbb223606ac87791011a9d445e14686b30582445c881913d22820ecc1db835b068634fc1dc82ab00fa328c13b86b70d6a19344f7863b198e068c11a8ce11a0243bc0c79134a2830a3489e91172206439416080650d6643b41d983b7068634fc65183b90d6209dc0048497093e12ac3ec80c9038215dc6ce400980fa09dc0678008a27f41ac6c7513da22e440c872910ca277039407390ad19a544e666e906b19bd44de037800302610b6616c80b4a26b033c01e9133811e0b4c898c6ef225f1e1439c512d8f021c1a895c70722531e0437e5117846a445a16cc70105b2449e36e873ca24b448c67281ab1965448e0d181a719954486003842c80130a9435882d321921cdc004805b00be1b4465c8cc30e5e41ac12d86031989447e03d807d19a5447606b80d31909445e1608081220e019414686b307660edc1dc83390686036c0649111222e34ac65e8d3f19ae0aac0d1807b092e016c86480d71ac1446e66a81a31975446666981a31971445e69f911719e542fe04081a1217d445e13a8d2a8e0b1e0c38250c380de02d486186e0a21f13f409b510d847e34aa38ac77b0e29441e35981e304e1438635983c306720ec2851c32d0772442a146c28d21e6354a146c28d21461adc1648295057a43b46b450d78542017435980b521921bf41dc86d907621c9c196821aa16343341dc832d07610bb68708722851b0bb40a291072222339c887832d221a324402c90a3051a354c1448d3b053e435c36887050e4643346938343199a42c488ac1a30261435e176910f220e428c1468d53221a324406982891a760a7c13986b30ce2199439b814b05a60ee41d9815d05820d3a176d10705da435c889c1a1038544460ce90eea21f1acc86b83b0a21b09146b4510b85a6419410d51098f061c8a883d0a321e6440e35b86b3052e0a6c04282bd22050bb685186b70d6602dc05d83b305da036c14b91058536440e0ee8270a2031acc358857b0aea031c0dc83b2a1ff11d4358906b090e36446c28d9f07ae10f487c8da321fb12bc2bd50fb8f061d3287cc49b00be069c05a86f90dfa1b4436c87630ea2130c2b4842aa1ef1c4487ac7850df543ce35990f1856e0f241d950a3a14635a2877c6b30d62062e041818aa17319c4332806300ca0d3c85c50a3a14643b635990eb878a0eca851c0bb017e439469d90a3056e354c13a8d0504ee32c402681a1014543a6098806f21cf1c14870c7830dc1428e85190d7878a35a2851c6b30762428c35990e51a760ecc16083b121ae19c43328ccd069e43841b1836113e2408c45a50e58d66436604290d8a1c7031c2bd50e1a1c242c607280e721614136043904ca1c3016c35983b107660cb414e82c1026e349c38581d30436437e36e872aa1bb165430350db8e5602d436e8700a1971acc35890caa1b30af413650d7a1a6339c0d18ccd1ad24356359833b078a0ec2869c6b30d62434604190cf8336062a058c0b3016243360e9821aa19703d40c650c985a6431e05a90c58e6e430e3c186f8a1831ac406b82d30e6e1b4437c80b50932126c85d50bf8096028a85ec6b1094e128c85dcd9120d6365a85cc6b301860eda85bc6b3216b02ec1db50b389de0492858d0ad19cd42be1049068a15b1acc35890ab81060632854c4b30af5429e4f390a58d0a1a72851c33b1ad14286359909f858a0eca84ec5290d35079e0f281e70cf1025e04b8494a1371a1434d509982de064a84bc2c907751a7e289869ea12b133427145038d16109c28150938a2a160a848c3b3211f031c2bc508d8d2619ec362835f0d5d422e0f08032a1131acc1ca8397062a09aa843d0830cf1421632186bea10700b401785a4a1031a3c28a812f0a0941fe15d826aa0fb1854206848ca0f7142c83cc4cd09c141de00c802f082d41d6745827b1f1141ce0ef81dd073141c61ca839920df02140ee82bd04d541b619380f1023d40d61f39034a0d7021c25683e708e541a634083670655419e076811ea0cb1c8c831c7830e6d0e663598398a0c312cc2b9505f817a071282ec0670865416e03080df02b601da82cc77b0e11415e21a90558ba6176c33c505386120caa828c0c1018a00ca0f0c1df03c219e2827c067095a10ca826c4af08e5412e35681690a89412606f81510385411e25b80c8a08b1264263504381be0184820c16700ed40fe0768120a07b02e40e4503b8d662bca81cc0e305ed40de3a687830ec540d604384ad08d540ce640854d191940c60e181c5205f1b2c35f502d80ce0f7c21a4211842207fc019502b8d1214b434f455188ae1542814c1e304d1409e30c86bea04b115c2aa50238d0e146c34f40fd81fa06225f7d023178a14345f750238a26147c5da50218d121a7a80fc4d509ae00ca80ec69f0ca60c7280dc2cf0c814066181839f0709405e0f182bb046140562b484d10aa1404e25e84c1171d) (ReplayFast.packedGroup 6 0xb5c39b86d122e6193460b517b84ea33ac1238d0e982318ec68f4623851a445c865862b22a245d4575911f0db61ac4311906b182245e613a8cfd048e3572311c28d0b92074c02e86db054a1acc8bc862304b61cbc39886d10daa1cdc39290cd065a0ec41dc82d50c76362a311c28d0b92188c30f86db0d6e1ad435986b10c9a362c60e8af701ae05cc86b5179851a172436d82a50d6e1ad4359827519f609243268d8b223a127c31d916f04ae2bda8b7c1d300ba1acc3588c1715de45bc0b986d1016a1cdc37e82db0db20ee439383b122ef0cb486651758d62334466f85c920d633728a8caeb21961b6c14686b70d6a180c8a89171a2c6193462851638c7633828a8c28d15d618ac88b91710c0645446918c451a3217142df860322c545ce37c872f04b609740e8817319d602d412480d318cd45c61468aeb0c0618ac2e385c122c7458c2a7865b070640ea8b7c6f90e5e02d40b9825ea2c71ac460d51559b1631146ce51518d624552575d0cb223e18ac14686db054a445c35986b11a0e334c02e85c91a6241ac62291511a6634e425281a70a9a02d437c86fb0dfa1b4436a86d90e6e1d6c3938aeb04360cb41d883b905b6453e30f8c1a95d71ac42e48d3120d634cc25286b70d6a0044230861f0c9a3072315d0cb051a1b6c15291170d622bac8358c450c5621ac6838d3919a634cc255807f22a201746228d390d66069c8a780b521921bf41dc86d907621c9c1968220a29f311469c854d034e01fc02e914f016a454606580d3182631a28a7c27300fe017435986fb0dfa1b5436c87110eb61c9c110821d065a003400890b7076e05e422d80bf031e11d404680a9193921ae3598085057a09b48a8910300c6010c8a7462b95d63114865828d0db60a9488b862b1822180c8a28cd110d6348a8a2c07d00ba074c394912984b61c944e7c7850e6121ae14691170db62bac3158c110c06129412a807d054a1adc35881a70a9a21ac4e78295048e092489480b50dfa1b6468787270e5144a60698c70982301f462286b120d6432c0318cdf1a3636540d381d30956435c06580d3019e32048a28ca89123010c03b462b80fa3114358906b21960a94448863b05a218ac66f8d1b1b2a069c02e87290956436a3bcd1290e4d18ae35886031b3a18ac02e916f10d518ae25286030c561b6439387291a3d18ae3bc862a9123311486582a522c6129430186250ef21b6439388911a46225e02e872891231ac444b85f1112245c460848978d62225c60b91718e5245be2a68cd0a2c701f462286b120d6432c1528cdf1a36365402e87290956069c39386d90dfa02d406b8d92988b12cc89a4aeba22e19b433285e915d631148a1825718913116575911722a6199433685e921960a3436d82a50d6e1ad48b18cd10e521c8c36887370c9a338406b863b1889458e35b8aeb04aa458c14a807d222e199433685e9051a1b6c35a86b10c9a312c31d91431a3e362c0e984a90492447486b81731829458e88b86650cda17a44f34aeba22e454c14686db054a2bac8a88d071a6231a425480d322c632748b0874ca2db1be43c186eca2c72bac88b915118d2458c698516b809e029a8b1d16322c3111469a51518d66021415e826d22c2440a575c0630d662bac04282bd04da09c4881801b229f03648a7495d819e09ec16b492d8102010c0514923924624b40f8895ca2871acc5764c1380c601148a74aeb851a34c425490cb223e445c8a986650cda17a403186db054a1adc35a86b30d62193469a80d70c76304c5758b6122a2110c21e80bb1a6e34bc0ab91428e9b00dc8908073043a1b8400886d10e9a10b28b4c4a50952361a36fc757016a1b7c38151218e461cac36886dd0dc21d548905163a22e45848a986650cda17a4865828d22c61b6a8b3c6d922cb1bf405a51638d6e1ad4326915ea2c3020435982bd04da0edc144833b04a5457e88e82a50d661ac488f8cd31a6234d463484a90c76304c575817322bb02d437c86fd0da21b64370875122434484039515b8f021d428a8d0cb0d660ecc1db83b9065a0b6c39b86d10df21c8c05a822122a14566144826ca2af1cac3ba8754988b1acc6228aeb04ae0b5a8a9c05d00be34628a6c07d054a1acc358914d093e18ec6228c1315d6095c16b87370da21be439180b50e5245460b98cd0a29b1ac468f8d8b0e5212a439586dd0eaa10b41ed90fd1b25446e10e9101839a09c286ad0d51acd1ca60e9821c8db7440488d80cb0db6018c39491458086453a394cc6d0e1303546a646dba236032c0569101051a445c68582af00ba32ec8a88d2903a644448a28cd50436039c39486db0e1204c40a28d3f078a444a8a4c25715d545061ed84fd0861446e8808081222e342c146914d22a234a48a980c72282446c8a4514183a60abc02e86b1219633548a0821d0b92351c8358d490c0644d46a791558a9a306a8a0d0cb19aa4504157805d0e4e1b6437e80b5034e44d46a75153a22e342c146910122a234a40e98081229a4504157805d0d661ac4338866d0cca0ecc1db835b065a42e406d834f04360324865872719aa1b6437e80b5034e353c25984af0bd2351c6a485c90c062ba40b98c10a2a3020435986710cca0af4136828907660edc138835b0036008c06d834f04a6453e0a88076a29b1acc03d807d19aa34a485682bd229700b41385149a282)) (q (ReplayFast.packedGroup 6 0xd3481d8d55073e2aaa1bec37d2075446631c862e99e7020c3598cf2a21f1acc85083b699e709bc01690ac86fb443c1ce837d07120c0c67990cb223133ce13986b50d6e1acc669808504da0acc15f8cd522e2339a678c63b18a1328e11d834a86fb0df4651824719ad328e667827519aa2bae1268cd686fb0df41ce9151073e2c745758ca304aa0f3488886d1194209e46784ca3a222328c13c8cf295d71ad489d81ef15d54546865839d223144ee12183d2a23319c43328aab069a08fc1a9510f870e0c0c17e90d30d66336485083b319ae0d6c1b389f6a1430b14820c2b7001140ce86586710cca1acc1648009058a43b41db834f222208d43684ced81b642fa661ccd30c06337a3b4c4cf0cb51d7e8198c5e815f0b243598009058a0edc872904105aa0b2400482c50ce21994359832d069e0ecc1dc80af096a1b962eb8636815f432c88f873d22a61b9406580af019e035c69a90b7018212c425b911d1a3e32b46708d9d1b26362c8668043014e0f6c2a6872b08ea1dd43af845a8e7b0a7c1508d068dcb454c86582d30e761e0439386e50e7a4334687473da2a6341c10d81cf049233b2372c2d30e761e0439386e522a6447c39e90cd043631a4698800522c201ca39ec2d30e7a1dd43b4915319a234646338cc30c7218cc24b84b72192069c6914cc39a3e1ac424d8445218e13240d3857d1a460b7625b857685ab0b2400482c50d6642841dc83b7065a08b41a1862f0c6e18e425a84b7046a090488e82d505ba1cec3c086d70e0e43d414f8cc2a1eb016c69c8d31227606ac8874cc380b60b1431b84b7096a12c403e82d9224a06ac8568d8f191a340c6ca80e503a200e465ac3db00250b5688e8cb9053e0b546638cc30e7632d462e844500be1e0401c86e500e50cee359833b076d43ae06c892ca083410486bc2c521d942de31b85f10c650b6631786370c72125c16c504185920022664c2fd0639330612d80b521ea1cc2368c6d122fe3272608c6b11a6641ac6984891810a0af4359826d04e209cc0e690d68dbb02d436dc77921991b663c087268dab034c0678c588da309ec13b8cec8c471e0437241378d6232048358c7c8257016c05a912b026d002688b828d0d661ac436d82a50c4600240958d1b196e45ec043906b00b6346425486d10daa341c03e86dd07620cb487680c708e600bc8568cd10346039c05a86fd0db21c1c09b84fd0af6348a36ec12b222e002468d828d0db6188c1e286d18d6241ac68c84a9196e016c8bd82a50d6619c4332834f076221ac1dc80c7057a45cc683807d016a1be468f86d10c761cdc16d412b8c460a3436d82a5222e1ac4338866500ba04ac85c834f216e21ac05f80c7057a22448358473003a00bc1ea83e1215a30446618cc1197212a42e487290e561b743aa842d088210fc62e90411991304688f86b120d601741528d2b1ab6335c0e984a90b92068c10e87270db21bf46b08b6181ae02d2448c12b00123572095c24702551b5635982bd21d504ae0048623051a1b6c35882510daa41ac6628cfd1902073c01c889101a6017415286b70d6a19346c9849f0c760b5c39b873b0da21b6437c87230dca086c037812b114602d2448c27304ea439469946d584a20a3436d91170d6e1ad433686650bd21b5467d8c630b921934680863b088a2d8236ac28d0db6002402e82a5222e073c36a8c810c5645a46c380d3043a44842228d928dab021c88c86b70d6243b41e280bb018e070c239846f03420cc61f08494859b0af41d9400980120f1419891511122074c146860300ba01fc36d82a50d660ec419690cd0e4a1b54398825b059a2c72198c28d1122180c608800922a2129403f86db054a0cc40d190b104ea09dc1238ccf2222325a858c1d300ba1acc12d872f0e621b4436a87370e4a42c416951198d660dc41b083b08663074c02e82a50d66435c05a82750dfa1b6439390cd065a0cc41d88aeb86ce0c745244891851a1b6c311807f094a45440048c1115d622448c190e52276017415286b321da0f1405d80c707620d840e1818f2232444464e827b22dd446603f86b12232334c05a86fb0daa1c440bc854d0af634e2448d0e50196034c0678c69193a01840b28890a30743948c190d32231460e86b81cf22df091c6764aeb80121adc5759147848e0a52575c623222e2baa608c009051a188c36d911718222bac65c4c118d6e09543018247196a0a54608512f8e6244bc16b40098c4632f488b862310d6031c35986650ce20d3c1d88009034606ac3588cd7228e359a004d1170c4621ac15e86b30cca19c41a783b107720a3425286db1a560024651911122de335a8c0c18f02f145be14691170c4621ac15e8d2b0c064544252807f0db60a9435b86b50c9a358406b863b22dd45fe13a8c96a0b7011482d5151a22e454468751738d62068c0d58cd11a46451e8a390eea2a30a3488b86db0c462bac68386030d6e091c14a8ceb182309d44f54aeb857a21ae35986710cca43b41a783b68c47445c43586228c57346c2e48d868c4718ac865828d0db60a9488b86b70d6a1ac488f8aeb22a245d43118d1b20d6454c68c84a922f6304430f864d22e545f63c286eea2e71acc3588c1d15ee095c0b990c7a18e0b5a608d1170db645ec1468c1122e545ee06b8d1ea2e70a3488b86b120d6346425491530db60a9435b86b522f6) (q (ReplayFast.packedGroup 6 0x2f425a8d87088a472412c80a902ee0394001920380e247fe0a2813ca39301648e440a9831e1adc13991ff014602a4027848ca3ff1adc35984911952023456550f98a9a069c03d8cb5241243b68ff8c10996b1acc6c98d33093a0214883827123fa0734903417582e605d487c90ed058a32d46ba50ed996a35d48768d66a3af461404750f9a3ae01ec3589203010e12c4237847308ea0f5490a829d058a35c487c91eca42b480c909c4b1216d484613a80aea407475c2a68d6f058a43b46ae51d78a9a1ac435983812406008c00f80250186031413891d6a41f0cec6b346dd9b3a01ec24c920f1a720a9c36e520f9b3a126403d86b3010a09b444882e71a9d32d603d86b3070234e40429107057e48241388d231b2a07340ee82ad1a0600e46ce805901aa126486d80b50b7a1bec31b8785096a1b4c65a8d8ea41735bc162920aa41b036c064520b86763572901c54d02e601ec3598381240647ac0429107057e09c40e6920724131acc04282bf04e200c435884b108e5481e02c8d871b26346c25a80d5093a0ab431b92058b7a436a901c38102e647fe253854d00f61ac435b91fd010e12c4237847308ea00c41ea83e1092a47fc06d920101920afc69a51fd80b21acc6998d93010a441c15f80d523f9480603d90f981aa111487c51ff8d660a7415180c904e2037469451fd84e2111468d81dd055a33f48f2c0b5007247928fdc38115c147e66d184fd199947de27e8be8a3eb438469547038e0602d28f9c3810d66180c57951f19996153466251ef8f021b5a8f4d13723d142ee35890baa3db1ac46b68d7520d615346b751eb9822153469c51e99a5a0aac6bb456f8d621acc5708381197234e427e856ea3cf02d48f2c6f90f061b8403951e388ea130a27dc4fb0cb5478602c803500e5477e35886b315c22b642a684fd1989477616a8cc319cd11863018460a26f0aa489b51db816a1be43c186e100b2476601d844100e5475e2398d32a3ab468c26451d3a1c2359a8e8c6230ecd11661548381001e00440be845904bd457602c915c89f3039c2a685ff02fa15bc1bf84ff09f2196a8e7d06b1b29473627e812aa2d345a46c884a11b2d472e37c80b4a393001403951c7a3360a8c69651c5a23e334c8e1c1d321b544e635884a3094e44e2862d0c505b547062eb8d46a37f111426451bd8d62128c2538d6f20d635b28ddc2eb04d946e68dc82af056234428dccd27055a35da89fd13f1b2946de2e48728a1d3172487451b58d621acc1c08ae1074a2bcc2a6854b0c02346c8d9c335065e196a8d8c60315b9436e86d821ca35f180c60d51ad8442419416d51ab849a359a8d4c1d3070209cc12c51998d621acc8cc839f15c1469e3588b0ea34301648d051a58c461cea219c3df086501d602c8074a34715f42ba51a1807201ba8cfcd3b22e234128cec0592185466e154829f1a8117962f28636a26f0ac469d50e9888210b22ecc5d90c6d1c2e02c870b0eea1cac10d800d000a43a2385c0590dd21c2c89b50bd895642f23bcc779044146663588a94a32f1acc15b83b6a32b44b4389519381da46428c7d18f19cd45c60ee9170a323018c09e518f870234ea3a4c7810e9146360ee8296a3171d143ab518981021acc142826ca30f0ae43238632a30b45b405a51838df602d28bfc38121ef02d487b8176a2f734a41c08d40a2e7021488351718d660214141826ea2df188c378455389a215a42a951618d66454615b83b2a28f01f412c513b856609c2883c6b3220d44a63a286f6a21f43cc66a510783c60aec138510182ba0f4a85cc4cf20c7149c27143a18e0202d21bed0cb19ad0d3617e831e85ab0df41a683a105a920762f886368f9f35541288c7487431f3c35886b3219d0b5616a8cd90742207455ac3b9227640ea40ec37d05aa33641d089eb069a335415186b50d6e20741e990b919a6447c55a829519a209140e98c5f04b6034c397c72f20c60b4a85cc6b5069a0b5466c83a1103a0f4c1b39100903b1acc40e43a187420d3466a82d519b20a8c1be86710cca0cb41148cd106960d5c85c910184aa440481d4aef8c762bba880ca4921af0bf41c450b980ba334c88f81d3225243321d0c34d06fa42e41d08cd0a1731f3c8838ab4a1630d6c1e94ab58d6e27ac14a823319ad207689d8ab487430df41a687cf05aa1ad410a83a107a60d6c1b8881c8f9f1adc0428081052e1f3a40ecaab069a0b5466c837d0d6e1acc19989eb113a32cc09d802d04e2451a1d0d03b05aa42c4668834d19aa33641be83a10196034c6098c5e874344ec196805d054620741d088a121721cac39187750f061c0439b82d70c72435c44f80b4a1af125c3198ce7093e338285cc05d0d6642e240ec05d0d662074169873b0f021c9c85cd0cd0436440466950b199a2336433886650d6632cc1a983332276295a16ac6b321420ecc1a6837d221e335416a8cd10542017405791030102002485086b30772435c85c80db076e032419684b119be338403f80d721620b4c669873b04e21e040e6872704350b5605791030102428488382d4a21f428433886650d66020c865910f215a43b4016834f04e20b5469f434d86fa0d32651c3c319ad0d361a690a10d6627ac17383b2869b40ec3388665069a33644f582e722760934651513b95560e7c58e434d849a432c1a682e713d50d3658e86710cca) (ReplayFast.packedGroup 6 0xabc2e281d522ce0cea2e2c0a91a76341c15791eb02e2021c35880c708de11cc23a83d50b890cee38386b3076e0cb487a8cb9067634aa04ac171010e02a485e81a700f601643588095018e0a7423983e10e1245cc15a91eb1a5e34a401d844101a6479a384c171010e1ac404a80c708e600c414e86b31b060acc137913701a61c2289bc0a90cca1ac40b8906b0cda17a4043847307c211bc85e81a700f6016405a86f90f061b844b390f8a1ff15a456c49678d6a1adc35984950c9a02844b3816f15e62bb430f8af6a1f301646c891d91b09360e0b880870d620254063847307aa11bc23a829d23d617169008d34812b02a40ea809522e647ac2a591731a6a34ec35a86b70d66171411d864d21f234a22e2d1731a6a42f403d81a700b244dc05a86fd0f021d4469d837f07ba16fe2df84fb8b8a196a0eac0d3019a035469a8d4d231232b204ac0a9073a46e433286b102e241ac33685e9010e42f40d3807b00b21ad435b86b3016a1be43c186ed03aa13ec136827104e600c42388475012a05bc5798aed0c3e2bdc32691890c0225b601b8092812b11d41398059016a1be43c186ed0cca19b42f486b50d6e02543009189014219344b3c96d12d6187c4b34601995a326c65384450b8f17248ae44fb815242f403d81a7073a46e402c80b50dfa1e043a886650d6205c4835866d0bd2152c35991eb1a0e1724576837f1a6a0f7602c844521da10bc1ee84fa83ab021c03d86b10d6634ec136827104e600c40ee84711a0a11d487f8039012632c20bac0b50dfa1e0439390db0442075419a865a82e302a42a6854b217a069c03d80591b2603540b8829d016a1bfc3bd87430b8e34cc0ba90a11add05d62a68d931b2e1ad435b86b3070205d415a91b282eb15340ba8d968b8f42f403d81a71b26035402c829d016a1c043ba877d017e365c35a86b70d660af488382b31ade346c3268d490c762bdc314837f0b83171c2e0865a82e315346c980d50152365c2a590bd034e01ec02c81711b0634cc15580b50df61bf437f87850f021dec39887270e86180403291b51ade476e8799116a36b364c6cb86b50d6e1acc1c088190192038c8d9c64d1a9243e631d8af68c030aac3598d1b0c0235bc1db832d21f1180668d81d30556069c03d838104be0e9430091b29b0701643598085220e09c468d80230062073415790db0b7a10d431541718a9a364c06a80a91b2e42f40d3807b00b21acc25c842102e234cc15580b50dfa1bfc3c0877b0e4e1d0c6c191ed076e0cb487c8d1b0672357287cc0592199360e2a68d971b261ad435b838102ea360c11d864c9b071acc57b863b047635220bac1a7055646d20b8c0c5018202a42a68d97217a069c03d80590d66441c1388d1b005a07340ee82af19fa02d401c86f90dfa1e0c3c086e10e4e01bc10d8145065a04ec1db91f1066635ba054c6b1015205c4043906b096211bc2398d8f08ea0f541f08d83007611040ba8d9ca06f188c399417580f6016406a849b02ea0a741628d75034a479a0bac49b01aa18cc31b86390b7a131481b90ec82e302a46ca854f02ea01ec02c8d9d01aa12640b8829d05860b1415f8d231aea34e40e981a5016a1bec37e87850f021cc4393825f219a18148d9417182e242da832c2db20ca433236ec49900b20f6c36e50ed80b21b76222842c82e302a46ca8d9d018202f425a8d8f07b6111487c8d7502e234e436e920f22451b7635983b3088a02a46ca83db093203540ba807b00b21b7421685bd0c5e18e4876829f1a9e45ae1e18d66a1db126405a86f90df61e0c3c287630e6243b236ecd950932035403d80590ea21e0437e80b5053e1b3e8798d4e82e31acc1db832d0766367406a807b00b2441c1388d23039a0774681803900e61b843c186cf002605c436e50f9815212d46c7844507b602f4060849901aa05d403d8059034a35f469c82a9016a1be437d86fd0f061e143c087630e621d4421685bd0c5e18e4876c4c508ea115c23b847904ba360c657827322d535f602c86b3220e09c469181dd055a47946814cb581a6033465040a981520b1414e80c7017e15343588cb523da35bc6b8846f08e611d41ea9200996b02a416182b9053a031c05f854b0a9a069c0ba807b00b21ac465a90ed20d611bc239847507aa0f8487c85bd0c5a18e49038d4d1b1635f406984a723b5481e0d3807b00b2035424e9201016a35ec37c844b0f06477e3b184c4a1f3069c03d90f91a9a362c6be80d3094e4726220915ca1f3069c03d805901aa127490091c31a3143b602c8d931a36035424e81d3016a436c37d86fd0f0a1e04398872704be086c2cc91b2996b02a415f80c30a9a069c87640a9a16e05d4054854d096a12c46c3920b23bd02a69098cb50552481c2a681a702ea01ec02c91f11b26039c06a849d016a1be437d86fd0f061e143c086e10ec61c4439887510e4e05dc05486330c6e18e42de92151b0e179468d833303a6088a054cd9301aa030405e84b51b0e11148e480a904b132d62a681a700f61ac465a90f9010e12c40128472a40f018c0ba90f90552484c2a681a700f601646c980d5093a02d437c86fd0f061e043b187510e4e481c31986370c7216f490a8d870bca1ca468d5215893a035402c8445099215a4217520780f615346c980d5034e016424e80b50df61e1439887110df21e0c37080630182)))) (q (q (ReplayFast.packedGroup 6 0x42a46c345c1812a069403d88110a9e1702408c6b1215234622e0c2b100b202d435890e3010a1ac4359826d04e209cc0e681dd21521bf43c087270df21e0c38d82b100b233ec01c81f3043a086c17d85c08e870ac40d2817180f6016405a86b102e2438c04286f90f061c6c37080590d6609b41388273003600b40e681dd19d600e403781f300e6051418d8447088234848598d1482e3021402c86b10d6617242bd80c704e2073486d416d810a01ec02c80b5012a1acc159917106fe09b41388273039a05b46228d870df61e1436986f90f061bb403d805919f6329c01c817082db01ec02c80b50df61e1436986f90f061bb43a180390c02346c64d83db02d9180602c86008e871bec3c286d30df21e0c376807b00b233f464b83db006e05b60b6808e8dcb0ac403d81a500b202d437e87810ea21ac46998d070dca1c2e8548d308dcb172436e8d348c4f025405486270d9f31148b446279a760214883839d2372069403d80590d6202d437c87830dc2189c8548d908c4f189c2228d9e8c4f021402c86b10d6601cc01b80390af632c468280c722b104ee37e87810e4e1be43c186e11a7602148838d27073a46e402c86b3233e0acc0e791a104e2086c0a28023005a0cb4199813b19991716199870a87070e0c6c384991b150e0e250849b1b250cd615182ad1a15075615f86e482eb01643598d191a62021415f911a81531ac425b857a812b1ac4054809502ea41ac6c781d50b8a0cd46ba838321aa448a1c1cda307060aac254807b00b2074c300c5c921b50cd62e2807b034a0e046d183351a9e36742ffc6b50d6e1acc31d864d15ed0cd6358906b0bfe368c6c784a90556016405a86f90f061b8437e87810ea21c9c11d8da30556363c25480590cda19943598d230bd2074c2e48223102210b41968333000e332c03881450281075605480951b461ac40ba906b1b1e12a4043807b1a72441c69182af0b92075419a8d75034a18020eac0951a72034c0ea82b31a9d18062ff86b120d645746c745ff8d6241ac6c784451b3905d604a81750b8b034c8d58d4e8b7f17a422ac5c915d10dfe159918882eb02546ca817506fe35d21c1cd2323a6445a1bfc0a9012a002435982b722d60eca19ac0590d66021488382bd21ca348c13883b7076609cc15781cd065a0ee410d87230f061cdc16986ce82eb02a404a8da302ea45cc8f98d3882eb025469180a91b46129403d81a500b20ac405a86ff0ef61d0c2a78175074a40ec19a832f0bfe196a0bac07b034a0ac41bf85c102e90cee347865a82e325b4047845502db05b40094095815205c404a833b0b8a0e0c06a91db1ae10e0e04a80a902e20cec2e2828d055642f40d3807b00b202d437c86fd0e021e0c3c087750ec61d443be8383222e35048f68d710a9718ec2a58626870702a485e807b034e02540b8833b0b8a0a341558059016a1bf43c087510df21e0c3b183830b7e1ac483586b315e618042a5c08700b21ac422283dd0c3e43a21eec445010e01643589040870701ec0d382ab0a960e0c1ee85bf9ae243846b043dd8d6241ac30085bf07b943a626484c50ad211d421583d508e117160d3807b0702171406980d5047635322e2c2a9217a016405a86f90dfa1e0c3c087630ea208ec2e290e9047e3582874c6b315e61ac48358087217a016435a86b70c9a2bdc30f863b1a8e1114820d0ed085e0f542b48d6ba3c611c22e2c23f1ad10f76222915c867702540b880a907ba0cec2e280d301aa35c415b8d4c8b8b02a40b8809507ba0cec04386b1018e11cc1f083d5053a42f40d3807b00b202d437e87810ea24104054828d00b247b468890e91ad50cee358906b04aa0e741c082c70cca19b42f486b306762bb4579861f05ca2bda1eec5c507ba1c2606980d51ae243cc6a643dd812a02a42e286b102e241ac1ee8709217a01ec0d3828d0556016405a86fd0f021c9c8db80091a211c260048d6c87bb02a485e807b034e02542e2828d0556016405a86fd0f021c9c33286b102e241ac33685e90d661c241ee8aed0c0217248798d1087bb01ec0d382ab00b202d42a5838307ba360a87acd6d07660f0c6ad47098e12362a1eec3dd0c01360e35987079a221c1c1d943dd8dfa1e043a885c907b935de19683b68e130aac02c86b31a3e35c40e985c9076e0cb41114601a1e635b22e2c0a90cca1ac40b8906b0cda17a404a81a700f61acc1c082a90c022bb438480d50b891c263598af30cca1ac4835866d0bd22bb430f8af70d6a1adc32690bd00b202d437c87830ec61c224b3c3e101ba1252384c6b30cca1ac4835866d0bd22bb485e89670b921c2468f4967849a356a384c6b315e6187c22290ff0991180630080d51b3d180669381d305521ac48358087217a016405a86f90df61e0c3c286e10e62096419d8d5321f209dc1f08cb1090e11c219dc24d1ad102560548095067645cc8ed8d2c867702a404a828d02e2021c85e81a700f61ac419d8601018e0a7415e82b308e647b46888d4107c2172406991c91ad5180619d80a9012a0a340b886b303aa18048dc82a5055e0ecc68587078786343a300c6b1010e1acc138803108e211d413682730cca41ac33685e9217a069c03d8059016a1be43c186ed12da1804243918912cd171668f85c91b150a361468d7686770254358817120d602a485e81a700f6016469d8d071a5a) (ReplayFast.packedGroup 6 0x15be0d28497018e030403d86b3096212d46c38d19055a02d437c86fb0f061e1437687110e621d6c214845b000e1164217cd3106fe09b46538273012510a615680bd018201ec23a847708f235ec653837f009e34c48d480a683af0254358866d0cca10840eb91870bd210a46888647051910a60eb91872372111424d809500f6016435886710cca069405a86fd0dfe1e043bd87510ee610bc0718429010e11cc012802f01920acc2b78143027a054c1a544298dfa1e043a886fb0f0a1d6c33284210cda17a424d809500f610a487686010c56172422d870788c211e4683837f1935180604a84450d621acc09d8381157510a63588429182910be210842b085e0f541ed81730c56365a0ebc421012a1ac4336866503ae35d468881a70c020a34377c5e90c8f172460a4601818e126c04a807b00b212c46b783db0c0216fc36e46018e9e1d443c287810eb61bf422d80b508f20a9c2f2cca506fe34b20ebc4450936108403d8059034a075c8dc84b9016a1be43c187630bca18040a580c501821ac409e85ff005e15f46b5460180f6069402c80b50dfe1dec3b980c701820254359856f23f235f413884fd039a180465b45e58dfa1e043a886fb0f0a1c4437c87830ec61b840d280bd0182111424d809500f60164358842b07aa001c007847100e205e423a8145031e130c2be81c483af069406380c50182126c03d80590d66075c2f280b505520ab46918d0709fa13cc1388cb71a4200b40aa813c8bff02f406286710cca05040e583cd0695075e25881a5018e0304222849b00f6016435981d7016a0aa415691fd1a0e0f6c1bf826d0856326c139875708f244a44b641d780b21bec37e87850f021c443a881d70855179625880c709361bec37e87850f021c443a881d721da16fe2de86470c5d075e0d2809500f6003c1ed817d070247f204ac1d70e120252111c0b5225604ca0b6c0590d660b141d983b70c6618dc1dc832d0c7216f42eb91c1235a346204ac0950d6205b42bd41d986860eda0b9c6b102e3021c239416d83ae025425984b702da35b400480c70d66075c04a84b321ea05b60eb8095096e05b46b88009018e1acc0eb816d1ae20ecc1e18d6082db075c04a84b7051a12bc35a86b702da05c43268173222e35bc6a0860319e105ce04a84b70d6a1adc0b8864d03ae0a340b682ab088a12bc259849700f605ac02c866d0cca1acc2f482230c06076405a817315e5088e02c8d490c5645320ecc6fd0f021d4437c87830ec6111435886dd0b92342c2ba863b03b105c611d81d7012a05b425780c70d6605c41118d6f07660f0c6ae4223812a12dc33284b30cda17a40eb828d018e1acc3018ae90b921c1a0b8c1d7012a12dc146816d055612bc24b80c700f601643598173016a1bf43c087510e4e360c0e985c90dba088c6bb8d6e82db025425b81d702da05c48b991171a5905c604a84b70d6a1adc0b6864d088a075c14684b3092e05ac33686650bd216fc0b88173228617242ff8d0a82e305c415282af1a1516fe02c80691a52341c2e4915e82db075c0b6917323ea34b20b6c1d7012a12dc14684af096619b433285e902da17942df86ef06fe43cc69646ef83ae43cc65245bf8d6e022423c84910b7d179631591428b7f1acc565416d83ae025424b80c700f61acc0b9816f0bca16fc0b6837f1a5a0ecc1e18d2a82db075c04a84b7051a12bc24b8c9d02da326a2f2c1d7012a12dc14684af092e34cc68d816d855e05b22dfc03708f2024437787850eca189a0ebc09503ae03542df85e4957f0ccc3018a568bcb159c8aa45c18966362a2dfc09503ae033406a8cad0102034c6a6870b0702032c358866d0cca1acc21085e50aee20448c385bf1b3e17a42378d1f090e16242e485c1157d204603282b50191179604a84af0bc916fe8c38d931b3e180c2df470b995a0dfc69a45e583ae035406680d3012a12dc3728d931a9a32b41bf8d350702180c11d85bf884219b433286b30b7e347a2e0c447088236020ebc6b1012a43f40eb454f8896130a0ebc0950d62075c24b857a85870b0c2f241d78b82025435881d70a9e47cc408454f83ae0254358825d0af513ee02c920484bb12cc25b8d9083af170412e91f303ae18741c08d93047617fc6a4425f80b2001c03941d98afa13220ebc25d08421704154807b034a016405a86fb0f0a1cc40eb8d1b0c56470a0ebc61d0cca108433685e907020aa403d86b30a9e180c12f8ae903b2075c27d425d812a1c2c12e8d970e8712dc2ecc2c30bb11c2e38585c1055201ec0d28059016a1bec3c2873107021d0c68d8d4903a645e412c470b8b820aa403d81a500b202d437c87830ec602543588c97056a09746cb84b70c6615dc31c8d930afa46fa12ec5c1055201ec0d28059016a1bec3c287310df21e0c3b186e10702025435886b30e161114313847508ae11e48f0881304ba15ec13980bd096e029c6584c97812a1d0c6cb8af7896e461a3a1c5c1055201ec0d28059016a1bec3c287310df21e0c3b18381012a1c2c358862708ae097c2bd81d3096e349a385c6b10af61b9625b8d9e8c4f1ac422291a30985170604a86270b811b3e24d8d348c4f1ac487e45c1812a02a436786270562069404a807b00b21ac405a86f90f061d8c2e091730e1645cc358823b1a6a34a431d844523a9170631380950d621b943a185c11023)) (q (ReplayFast.packedGroup 6 0x9b40e68273058635ec69342c380f6016405a86fd0f021c9c04a90c904360cb48cc425f80f6016405a86fb0f0a1d6c39887110df21e0c370813b0d6a1adc0b6864d0e1202540b586b10d6635ec0bed0bb1a76463c22c870715be12f422d417b9af636420bac13b0d6a1adc0b6864d0e1202543588d411a8e354c6b5906b1a9205ec89a8d4f02ea069403d8059056202d438087750efa1bfc3bd87730df61e143ad86f90f061b8404a856d0c52130425f825e82f704ec04291071a160ac40d2809500f6016435886b3018e09c40e690db02eb306c30f8c1c82db1c243598175058a0edc0b685d906721de20b6c13b02f605f40b6873d0542075468c417d8d660b141db832d00f6016425b84b51a32363c15081a7112202d436d8d3082f7351c25a81d5058605b467d8d2882eb1c2404a86b10d6605d48b985d9096a1bba0bac7091a6e1ac43948adb0e1234dc394809500f6016435881751ada344483581d5054235bc69680b503a61bec27d87850c6e18b4388875b017e02ec31c90c704e609dc13a8ca519ea013405380a308ea063c22f825702f505d604a86b10d6647ec03d80590e1234dc15180b50dfa1e04393872902ea34c40be80670bae112c21a83df1a5d05d615f81d50c6e16f40ba4729812a01ec02c86b30182031c25b84b508c234646b682ad016a1be437e87830f021cdc39387290b7a18bc31c90c705b609cc8cc826d065a433469847299a32016439481749a6f04ec04a86b10d66351c25a81d51a6d35ee31d8d1482fb01ec02c80b50dfa1e0439386fb0f0a1c4437c87830e6e1b8404a8d071a5a2ba403985bd00060014316817d043618e41cf82da9aef35bc3018c168e0f025403d80590e0d35ae35886b31a6f45ec5704d218c763072384c4450e1134563588c1c99fb031c06086b304e209b40e68273221533ee1538d0a99e316f488c4ceb9a6a17046b84cb7896a362a64bc4b71b392b6e2bd846090df1ac43598d8f1a72368c83583812362365241cc479107104ee879813a8ef312d46ad47578d621acc57044f9a2e6019403d86b10d662b8460d856d070215f42bf8c1109f234dc65c8155027a071407291808e0f05f400180728ddf35b48fd8d3088c306940d38d748277118409d91731a563554313c0950b831ac435991fa88c308dc09dd0f3027510a63bc80b483af0a9c866413b83ae35c404a86b10276125c2bd84970d6210a485e8da3095212948e7886e8853125c8c3413b8276075c89a80950d6219b433284b3096e1b942e086ef1a3d04ee0eb8d1f034a01ec02c81d70852461c8dc80b5012a1ac4359813b23f6019c04a86b110e6038c06482b31a6904ee04a86b10cda19942f4886f0c8e04ea214c1a503ae025403d80590d621acc06080c7085246e405a86f90f061bb4370871b15c20e0469a870b22e209c413680371a02006c01681cd04e646840f9808f028a0c6c0c7811e8277025435886b323f604ea214c0c7018a06940eb807b00b219c433284b1096a364c6ce8d1f1b160f6c15680b50dfa1e043a885bf228210b466384471b360554126834b0281075e0eb8429092e44d2214c4291a22075c358857b012a01ec25984b7095e35b41468d6f0b920f6c36e84610e9e171e3c2875a885310a424b849b093e12648c390ba8853075c35884290af515be04282b3019110be043846e885306940eb809500f6016425984b7095e46e405a86f90df61e0c3c287630eb610a468c8d1b1a4e0f6c3838626885301ec0d28059016a1bec3c2875b0e621be43c186ed095e12cc06380c1012a1acc2b7844504ba361c214845f08b6180c003842e8adf01ec0d28059016a1bec3c2875b0e621be43c186e10cca12dc33684b30bd212bc06280950ade361c214825f84be116a2b7c07b034a016405a86fb0f0a1c4437c87830dc2025435886b30ade0e040be8adb01ca000c07385c900e247fc666456f80f6069402c80b50b8e04ea0ebc09500f6016435881d70ade32b43ab8d751a2235b40d3806720d635bc8c391b9051a02d437d87850eb6325c2304cad8d62127424c913e8eaf15bc0eb80950d621acc8c391b910de019c3ab8ae110e60e0468382b3194f038c06447578d6241ac03d81a500b202d404a86b30e12329c8fd86ff0ef61dcc37d87850eb6069404a807b0ead329e033807b034a016464bc3d50022481421a486f8d6219b433286b31b2217a460a8ae1183621bc30f8381183a34c41598aca95d3016405a86f90f061b84039800521b52b2e359808504da180617880c88bff038c0e2456f83ae025403d80590d62030406384970ade35d46b681a720d612d46b791b9051a02d437c86fb0f061e14376875b08c2001c2ff91af1a5917fe359837f04da3294139847901251186230845b1a5a11e41bf8ca48adf125c0eb809500f6016435886b3034a15bc8dc80b50df61bfc3c2877b0eb61dcc300906b0e1217fc8fd87578d621adc3ab856d0976116c5c48c1106fe12423abcd951a72116c1bf8479195d17fe0eb8059012a15bc24b807b034a46e405a86010df61e1438886ff0ef61dcc358906b0bfe1bf43c08727018a0f5400884370b7a08722ffc1a5092e01ec3588d231a36349c60d856d0afa15fc27c8d21196e05542ff47098d6202545a74601818e030404a86b10cda19943598d910bd22b8460d8c150702187c69891bb1839) (q (ReplayFast.packedGroup 6 0x1ac42bd86650b7e19b421085e92372097404a80590d621b7c3158453010e11cc01783d507c242b466d8ce722ea1104254842d112a1d443c086fd027602d2315c6650b7e19b421085e92372097404a82d50ce245a452a875b21961c2c1a982b30e0e01f43a686030c5636543848cc48e9b1ac43598083031a039486580950dbe33348fc8d27066604ac066874c94ab16fc04a86df23721ac435990d101aa10848b4809519ce334466f85c902d91c2e35886b30e1521be04a91dc8eb70254670425d812a097406086b10d661d6a391c0c70182025416a86b10d661b942578ce11b260634301802d04e234d2384c4fd17fd1c1e332866d084217a439e872284bb08ec04a870904ba1b7c2df91b910dd097606380c1012a0b5412e8c45095e1c1c3018d8690df030435886b3219e035424b80c70182025416a80590d621acc66e8ce720d6330c66f917106fe09b403f8ccf192a09cc05a803908f245b404947098b7e1c243bcc6b301821ac4867474da22232c239ecd3b0b92341a391cd0719720ccc55347098476025467382b1088a108406a849705aa1ac433686650bd233442e48709198612bc1ee8c148e13025402c837f0e9a32521eec09519ce33442e484210cca19b42f482b101aa125c02c86df0972339444a80b50df21bf43c187810ec61d441ee45bf8ef216fc8c346ef8d621adc0418081010e3254248883919bd16fe37780950d621c242df8ce1192e432c8fb8cc68e1312d4060873c8b7f025425b84b10dde1ac42df8cdf1b2a432c8fb8cc48b7f030435886b3219e16fc8b98095096e1b7c24b80bd018204ec15c8cd305521b6c0b6847508ee11e42de8cdb192a18bc02782eb014d16fe04a84b70dbe12c424b80c102760ae435886b30b7e346c3848cdf1b2a0ab403e87228b7f025425b86df092e030415c86b10d6621bc0c6802d04e216fc15482ad1a0d16fe09d82b90b7d21be04a84b70dbe125c09d82b919a20ab42dfc5bf02d91bbe3778779812a434c66c470b810606340108ca68ddf04ec8c38095096e1b7c25a84b1092e030438582a905721ac4359873d0dde1d6e8678ce08e7b025435886b30e53433c66e46ef812a1ac435986ef219e337a391d0cb031a3314072833323991c2e3859173012a434c6694711a1f61b82385d1870e160ae404a80c1096212dc25a87110e0e1c2436f82ad0e451c2e06680d50e151c8e03f84970572025402c80b50dfa1e043a886ef19c2325c2df90cb2282331a383c0950d621acc66e87071a611c4604a86b10d6633443838d068e13025435886b319be34cc383d14b03191bbe04a82d508ae1b6a36fc1a9035a332c8658ce48db701fc222805902da02d42de86f90c5e1e0c31c91de82db016403f86df0db9025604a813b81aa034c6a6824d1ac1025609d816d012a0022367c05920c9025604a816d092e0b1485b416d812a125c358816d237a15ec6ba4627831e070a0b6c62702d90b0e8cc91a682db0b0c0b644f98d6244fa22cc361069505b604a816d0d62367c25484a51b1641ac6c942c3812a05f43678c11094602a469c417d892e48240ea8382812b04ec04a817d0011097e02c8cfc82fb02540be816d0d660b141db825f053e0b0c196807b1a3e0d0c2ec8cc7196e325c07381a323990b0e0be825f053e025435982c5076e0cb41d983b902da01ec02c90cd0e561c8c3ba87830e021cdc05a82db034e18e464b863284bf0254162817d02da1acc1db832d07660ee402c8d35010a441c87282711a3e09cc0e682a1221502560b6825f22e60254675425f82da097c3138d7084bf05b46b8816d1a3e05b4161807b00b2097c8dc817d0276025435886b50d6e34d43268d9f086a453c68a4435810a02d437c87830e6e1acc21490db065a07348cc826f04e60b4a219c26f04e6431a161c1a51ae1097e12f813b233605f40b680950d6219c433286b50d66347c6b881d3034a0e0416182751a02091c1a583d323322aca12fc17d02da1acc68f8d351ae20ab404282bf04e209b40d281cd04e60b0a0bec16d027635320b6c16d0936127c24c8cad015242ea0bdc381066629520bac6b1227905b609d816d001204ec35a86b702da193404a81751af605b40bd917323d201ec02c80950e1204ec35a86b70c9a05d427c81a5016a1bec3c2875b0e621c4437c87830dc205ac35886b302f905ee21a86b115b605b40ba813b0d6a1adc326809502f635ec146417b82da05d409d86b50d6e193404a86b11a42097c042816d237201ec02c80b50df21e0c37080950e1204ec35a86b70c9a05d40bd8067086a42ec693845900e6112c2198d8488b301ec02c80b50df61e143ad8711012a00d40038003000a00dc22d8179058632c423a818f04e602aa12fc16d2372097c0ba443582ea04ec35a86b702da19343848095086a45cc8f484f9034a116227cc6b1051a35b4696863b20d635da22cc07b00b202d437f877b0ee61bec3c2875b0e621c4437c87830dc245cc05e813b0d6a1adc0b6864d0e1202540b586b10d661164259886f09f205f222cc6b10d663644698863b07022b7a21ac17502761ad435b816d0c9a1c2404a817b0966118435880950e1205b409d86b50d6e19340ba817b20d646e406380c100f601643598435051a35bc31d8c17218e180c139826d1a5910d604a816d02761ad435b864d018e0304359825f04e2) (ReplayFast.packedGroup 6 0x124416c8d6f23da35c441c8ca485b31ac435983810ff2203c409880b23e2115c1998d1a856b19c4332835315ee05ec15a824b1aa90ad657b86b307021d5c8f882b51a36361c6ca833309fa294a15ac6b70d6647c42a68d231b1e0ccc52b8a5308ae13dc5288da10922010c821417b8ce219941a9800b0d621acc6338c5d18ea1d7c0bd4175857219c4332835300161ac435b8c691a5a34cc6838cb900c203841998175096a032404088071006097624884570ff905d665c86b115ee34c469c84fd0a9a2a3209dc13b02ea09748ee425f85ca032212ec24f031b002c358866d0cca1acc6338c75190232441c0860315ba1d7c62285e908aa31f20bad187001605d40c68c5e82eb12dc005825d02ea0634646425d801606346404175827605d40c6c15100c619c4332814104960d2a0bac54d00161ac435991fb18e905b62a687568277002c634824b1a5502c61278c74812b15346b3400b801643cc058809505b2002a058c00b012a45cc05882b52222440c197809500160ad488b80b101060b0403290ef0d660ecc1db81b5019212dc1a1816d197606ac6a740b18016025435982c1076e0d0c8b9816d224a1d0c437409580161ac435980b1010e0254865818d005e11cc063886a812b02c4043813b02da02b4059800b012a1ac43598cd119aa05d466982bd07660edc13883b9065a00c412f847282eb04ec04a8cd519a202c4005800902da02b4059800b0d660b1425883b3076e18cc1dc832d0c721b3a058c0b10276002c12e8008816304ec0b680ad0166002c04a80590d66334466a80b1010a439415e827104e60ecc1db81cd214502c604a8cdf02da02b4059800b0d6621bc66982c507660edc1dc832d0d9e02c431c872b0c6618bc3ba84b50b7a1d5467086dd19b905b6005816d02ea0ad416cc3dd222d05d60b680870d621acc16c818d005e11cc063817485b305b409d800b012a334466a82a105b20022197d033015d05b6869816c856b43cc005416d801605b435982c1076e0ce404a8cd682db002c338866502da0ad4865846f22c2465c1e1834e856b034c0058095221d05b6005816d053a0ad4865886a856b1acc005829d0766025466882a11946335212ec00b21960b14435416d801605b48508175a19621ac005416d8276025466a8cdf19a205b424c8ce082db025466f807f0016016435980b511221bf44378cd30f020b143939177076d04ee00580950ce2199435982b707660edc1e1837d069d002e04a86b10d660ad412e80950d6204ec005806522e605b41ee832f0d6241ac0438453012a016435a86b70d6610a485d817519ba3044069818d00fa00bc2398471092e12bc23a80b51b16193427c86f90c7635ec3c18c050ec615a426344298d62021c3598433219e10a2264c63b098910a604a80590d623354659911f19ce034c25480b50df21bf438087830f021dd43b187510efa10a40b983d507c2336c220842b09fa15ec6724433812a01648658cd5223e339c06984a9016a1be437e87010f061e043ba86e10ec61d443be842902e600bc1f08cdb007611049014429812a339c2548cd501a61ad435b84af19c21934672854b1af50f7625885d880171ac409d809500160cbe87e86de80171ac409d906b010e0254359872904ba04ec35880870d66002c0c6802f0ef211ca0eac4fd1525002e19a82d908a6025402c8ce719aa33448ba84a901a647140ea817307c2336c2208ae92242002c10e41d5812a339c254845322ea3344358906b0cca19b42f484af03aa33841ee886885b31ac4835809500b212c49048173005e0f848568cdb19aa337488f803b0882034c03986e10f061be405a849b19c104ee09d832f04ba04ec16c91b921a60254673886f19aa337c66e8cd100fe12942148c450dbd10a60698085012a0b5402c86b3016a1be437e87830f021b8439b8727099232cc19984290436187c0e684328993034c04280950d661324016826f04e6458c16b44c980ce021404a8059099246840378ccf006a00ec0ee803307be336a264c06723fd0b6609d82d9065f45cc869886e85b3097409d90d30842199433685e9012a1ad435b8ce719aa33442e4864d19c218ec62541d5810a025402c86b3018e09c40e690db043a1b7c89084450e4504ee09d85d904ba04ec16c90d3066a02543588cdf19a215ec04a8cdd03aa334c0e982d50c0a01fc66a80d300b21ac435986df19ca44e486d80b509f61bf431687810c721c9c86390cd04ae1a341978ae10a92196a16cd0d305b111be8888cb485b304ec04a8cdf0bb2097404a8cd50d6215ec04a8cd1216e0afc66981d3094201fc15180d305aa016435886b30dbe02d486d86f90b7a1e0c31687370ec618e416b8ce104ae1114262845715c104ee12e86b10d660304867813a82db466c8e38d288277025425b86df027612d424b80bd018e030402c8cd519be33846728cdd054601fc36d816d088a0f6c05a847508ee11e42de86f90dfa336c64a862f0f061e0402780a70c721d8c3a88273099210ac16c857d0afe13f41dc8ce31966072c0ac8cd684bb025435886b304ba0ad68688cd884bb16fc35886b704ba18ac8b982b50e1621bc043846f08e6259c408462b84ba025435886b30c561c1c043906b08e63374017818c8e0f18ac2df825d21a602543598cdd10de019c04282b304da0ba4064462b84ba))))) (q (q (q (ReplayFast.packedGroup 6 0xcd612d87310e6a1e143ba87390dea0b4c04783b90c4d0cbe30c848c85cb42fc05282d98c3240c2161c58d0d7d092e033843a848b09ec0f9423d8d5a150a11bc5890af1087682f857883ab072c0c6c0bd0af105b63a2876082cb43cc04a41538f061c3a04ad0d3012904f603c80cf04f600f4047413b849e02d2072c6b3227502d60058c70815303bc0194095801602540548c5f047a335a054c095001602a404a824101ca0e0405a809522e6002c09d813d02a608cc6384153801631b435886b70d66318c14a8338827b002c3a1875e8277002c6368c810d6a1adc648864d0279039604a9173221902d604a8239001608dc63840a998ea08f46aa4095812a335c005825118bd025604a800b0f9d02560058095015102c606f807780c201da04ac09501621ad435b86b101ca19342b38335034a01ec3388665027605b4252818d016a0d2c16c8153156a343c6b0845700ba035c31d82e50df21e0c3b19045098a15f42c18577088612cc6ad4153963e18ec6b040b5801602d4633806101be059403bc04500ed02d603d81a501620cd404a80e50d6a1adc326813b02da0634128805d094a002c3388665223a321405a863b0dfa1e043a881d501b6054c1a98c5d06662ab20a9c00b190a01742528c4502a631f40e583db0b9210b42c48443191107560058c850d6e31642488479175106361be8d3e82db0e0c6b4413b8d6a0cd40d2807b07720f4c09d84a506fa09440058c67223a321402e80b50c76431209ec00b0d6631a464283810c062bba09dc3b90d62002c6488d531a4e367c06f82450932035c682837f065e32c41398275125a34ec0dc821d0aed039600580a902760254058800b01ca05b409e818d191a09446b3418d894a0cd40d286710cca153416c82c306a6054c128807b031a036c889418d8d6221b40ba86d5017602d40e586ff0afa1dec3b9856c827b02c409e818d03aa348a0c6c54d0b820634683413d801631a43af85c081cb0cd40d2807b001619c43328c911a4e368c030805d0a9a0b641618165048a0cb41a98d052092073c0c7821b0e561dd438b817901ca04f209dc6b501620f4c04a825104960d6c09d815300ce05021c1c00b04a232421bfcd05019e09ec197437d80160944636418d812a02c41be81d503190df600581d518d10ce613a898c865f349c02e90c8843b017404286b3018e1b941368273218105f602e821c82eb021435b86b3220a09b204ac00b012a02a664082511ab9025635b80b10152021415f86b304da09c40ee829b01b6008c19a81a500f605f406484b7096a454c0b6817504a2025416c41758d660afc042826d04e6002c633875f223a10d467890c682db002c0b68c6c815302c40548d33070205d40058c8100860ad40b28d5c856b037c12cc06100ed05d66998d490d6e1acc14b8ca904ee26420b6c2b51a9d02a605886b10d6e05d40548d07070205b425b8577065e096414a82451a1d0cbe6858d071a3e1adc35982970922326c23c8277131505b6683838102da348a054c0b102ea02a40ea42e589322d8212cc04301be018449681b300ed075602e8335034a0754172838103a605b46ce849900f6353c06b80b50df61e14398825904e633b2172cd39056b153412882d883ab1ac435b86b3052e12440ea838105ca0ad46a68d9d04ee15344c642e58d6e0a5c35886b3194232bc2a6898d0da2091416cc6710cca1ad41a583d305850ad635886b308f2262c56382770a9a353a0eac6b1193a34e469a854d056905d619a81a500f6002c6338c8518d231b402e80d709320e040e980b50df61e14398825904e609dc6768c588277002c3588c6718ba1d7c1998a9481632bac00580b100f605d4359813b010a0acc136827306fe45c40d2824f001632040058c91094a319c02e81d485ab13442a8425d899a196a125c6650cda17a400586b118ce324463e875f0c8d05d6359813b010a0acc138837f001619c433286b70922097425b84b502ea339466e8cd919be317c6688ce1192a092c23c835319660ccc27e8a7482eb04ec12e84b5096e1adc1bf84910d660214159827104aa002c358817518ea35bc6b885e51aea35b412584790a9a32fc27e8b7e84bb1acc04282b304e2008c565863282eb01ec0ba813b010a0acc359826d04e609c41bf917122a62bdc1c1825d04960b5468d8cc51b0e364c6548d95055a0ccc07384fd01a204aa16acaf70cca19c41a9915300f60dfc3598085056609c40e6826d04e645c416a80e705b2153417382c285b336746c78d03195e0f6c01e847901a2024c00991ef0de10b5635b84910d6247c46638c93056b11e45c4425d80160754640424b805a008c338866504960d2c0a141d58016319c6428c6318b20ab401e847901a205ee8c2809282eb05d466c8af70dbd05d657b84608277002c09d817523ba05ec05886710cca0d4c359838103aa346c662833314b90756338866506a60e04127800b0d66319c62e8abf192105ee0ba91dd0ce2199409d83530d6234b46838cb9066605ec21090a90d6247ac54a417b8cda199469885e90e7a2a9a0bac6710cca04ec1a9800b0d6e0ae40ba82d519b2337c62f8cd11966338403080e1066605ec25a80c901020974377417b99a232cc1998af719ba07546724175827605d415a8067084212d462282b90ce219941a986b10d6e05ec07080c90102) (ReplayFast.packedGroup 6 0x143c2824d3f84ae115c69f8f628fe3202418187f09a7f3aa41998f268fe30d9c18f87f09a77165412b8d3988ae183269bc4cf0a42138a69ac4d30ac517462e886789a67184c14b438786060e1a698c5950b5934be34086be870f05bc1c34d2d806e01c48b787069a571ffc28f88049a530e7c1de4d27804e050a691c51f2041348628f8d1f899e138a1c2c2570709346e0f481eb0cf1346633c81eb0731345603e829f0741344607382229a17073c0f94d07890a1afa682cfa908963efa681c4b5087134060ee826899fb011c12c4cfb8b2a16ba67ac0550f0133c666c80c901060e62675c2cf0775096e301825a99cb00dc23c809099c7113c2258ec899c3014409241778346039c0bb4cc5807a33123a1c7430de1336e8b7808e99b3021415e80c899af03ec855422380b6088a66ac1d104f2451a667c5a1199b1a5433c4ccb817a02ec3194cc781320a5a662c47904f6024c89882d6998703d40a14c95895a325265fc38f057a0eba65dc69306b2176265cc28f01ba029a65bc3a7061e0e4a65ac4cd0a12138a659c5930cb532c62c985ac995f08041954cad8d8a1afa094c0ef030d048e09480190245329615e83b4994715c42364ca189a613c264dc6c5192f0dd42ec4c9587ce092a649c4cd09c9324635886be991b1b0435f4c8980f201f420fc1f104fd105620a801d083d321633a85ba99030c241cc4c7d8142125263cc6cb0b1d31d636386be98e310342dd4c6d8a1a138a634c1830abd319e17c831e98c701ec03f8ab498bf19641c44c5d8da21d9262cc6c90d7d311627186510d35305e1f985aa9823167c2ce803296ff134c2ae460185c218025b0c1b701912c7e167827c95ef143434d4aef84120caa575c6870d352ba633f86be95c307741354acb80fe01e45654adf80fe01f455f4adb85ce0f4a565c4bf09012b1e03d807903292afe2ca860c956b133c2aa4ab380fe129437c4a8d8102483253ac04f01490cc6217833102e1297653a81a314b929d653a8e9903563ba253ac1a9034a06b474d4a5d834e06947604a57a2fa1d3a52ac0d5019a034c736442d885a1c440394a5394a637bc1588dfa94a70a941518e1494a3010c052498d8c32124a2abc55701f904c60d4833302611cd606982a703a61cd24c5c0ef0336061a4b6c0d1007e11f4049425b84ea074412d4967807201ca496c5470ae5178e2f1849d094e3fe22f1d00b09363ff22efc02f01e203cc12585df0bc619e2448c5470af521be2d2867887d70fac1f4867890db01f4154917e90d70f4435f42ed839e4684176821a90d30c1c1954839806e112c23e807122de0242409c5930b5d2046066803700dd203e30886be90170ecc3fec3b50f9f0c3c1cc4785824204a4078832a8f070f5c21547818e66106a3bfc2c5208d1df625984388ef70f7c3bcc4b320b91dd623e80908ee71854248477185fa0e123b7c0bb07651dae14886be8ec70f7c82e4761806210623afc6ad0a811d6e01682128eb304140fc80328eaf0b1431a4755826646540bc473584ee00dc39a433581a60a7c03e8277006e0cd23a8c1e104251d3631180728e970f5c216425b853e44bc12d4747873a0ef23a2c62300e91d0e311806e8e7b0f7c20d473584b640dc03743cf80fa09d40e883ce8e670f941f186788e6301bc873862a8e5f0b141da472b85f60c72394c1f30df61cca393c2a10e3f033c01e827b0e3d1c8e1fd84bd08fd0d461fc84e085cb012c0d082e486930d2433583508e4308848ab842c879f0a7c1e7471f80f244ca0bdc07902f51c7602e90da8e2f019c82b46cf85421b3a387c05f2241153e06a854e8e171acc8384709893643b2383c07912d91c0615391448dff002c3af407380b201ca037c05900dd01c602c807082ef01ec0bb421b80ba086a049c0790125096e03e825a82f301ec0bc442d80be10b2047c079011d117603f845c8857017c215443180be10c210fc05d043d088602e82208267016c099413580b604d2098c05b0261116e03f845a88bf01fc22f409180f2024237ec4bf08fd004e3c080128df71e0438f46f98f06472a377c7830eb11b963a2877e8dbf1d143b846db8e8a1daa36bc7450e951b563ba87208da71dec3b746478f0a191a368c7850e8d1abe3c2871c80271b5c00946478da6004a0ebc05d03ad18ae073805b2229189e042907e8c0b0144836446b810e11aa055c0810155029e04080a688db021c2364471810e11c2118c065046109c6042827084d30214134426b810a09aa136c08504d91796042902884df021413743958d660e522afc6b10abd158635885608ac71ac42b1455d8d6215720a1c0630285029604080a48147020405145bb8cfa16ea278c67f09e10cae340832a8bb319ec357439b8d660e6a1cbc6b3072d0e4e359839281fb020c07e4189810606220c3c083030d15963588564886f019c21b443980ce10e20b2c45302c9039604280e4826f002c09b45c18d02414a2dfc3e7209d15b602490428a97019480b45498016322227dc00b190913e60058c80898b002c63e4473801631e2237c00b18d911560058c688877002c63344358016318a219c00b18b910a60058c588843002c62f43dd801631d21e7c72f04b50f0e30a86be827f018c09f43838d9a1afa1bfc14b02810df61e786bf0c2a0d9c109414180c60502172c0db01020b9219cc6190529)) (q (ReplayFast.packedGroup 6 0x219e43387971af616026a9c0b91aa5360e29486a09b033ec46a4c4411f4d219e3cb806700c235244338e01089e220c7d98d7d89de14f23a1c7430121228635087a290cf0314450844f1afa058c4334d7d9142113c3cb80c50a86219e2bc88669af714a4288885c914335240308067114238a26bbc5590aed35d630c8c7c9ae3134c2b94d6f878a072a6b6c5fd049a091c2de8df11b9235ae0e7871c9acf1e5c29e4d5582c613bc2a24d49888a110c3cb80c500c215e46a44d5382d2072a6a4ce371c1234ae0b18542990b03140128c849a230f6c22d4889834634423f7c4cf09c11f4e3e987ef03e22222659c1f10b613216308846c885b220c700400580220014216486385f61ef2202c03b00e2101436886e290530ff427347978f2e1ab441480c50af220c44318061088a3822441c44508963e8a43bc025002a16d420d48278c2e1afa3cbc82710521e5c450886780ce018471b8445200d1e5e44180b90f2e219c43b4883904e0ddc441482790521e7c1bb88a1104e32142278830904f209c221886295ef019c03280610886113c6eb482995ee0ddc65980b903951e7e3cf882910aa14ac41348298a2a1464414479f8f3e1e5c288879a9a4f1b442014cb386e62bda642c06700c6018471b8dbd09ee38a257bcfc1114303142bc4877818a018c43b8883028e15e475c4883818a15e47e24877818a01842bc8e0890cf0dcc0e5486380ce3ed2429c617041a2136642832a90971a2c659471d85421c72387c70f02f92126339867703d9210e1eb843f085520ee4a9851312b120d60e7882b855e05f23a6c4c30e9a1d9a412c04301b2096240cd0510495202625a824a83b30b040ec4637817a02ec31b480787c211aa402c27304ee09ac6f3480380b606ac1d0480187de19e2372c14b232118962e4807f0c06074c38e817d0e021cb416886e50c491ffe04681988fe31acc35f47e58d260d8c2ec47dd8cae0c823edc3fd0fb316542d547d187f616aa3e5c64f0d391f262c985aa8f871aec24a47c18c3e166430347bf8c32028414b47bb9f5a382c2208fb68f4f3c9479886031e711e363c682328f2302040428617041a0a623c6c081010a0b9c282c20105250df636285390bb108ce119881886a315a43c842338f1a0d441be87d903721eec119850502de1e9c12b88a08f4f02140418ed88a0b08cc36587bf10e6021c04185610ac6218c4268567099619a428285d90a761e9a3dfcd4710e50df61be88a886a30df41a888a88f7b1a342cc865a8f6f09ec72e435190c60d442b387ab0f5f021c041856087030e0472284771c810e0623c847b1d8d0d461a8878d0466349c06080bf076e15e40d8808501063b9c7cf83810f4e04bc75543518466030404183510ae61eac773887302de1eea3d5c8730ad2220a3c8c12f1d710d463628233010e020c6a387910bb2141c2b085630ace132c3b983510f961f043d584bf0b010d4636285d90ee6020404283510f6e212441a8825011a12ec731825710950d4665a83508ee7021c040802b002e1ebc281c08701021dca1a8c50710560d443de850310ed1ef604380810056005c2f587af8836123a1a8c82b06a220ea3d5c5fb0fa11e460608087010619a42bc85648f1b021c041878d100a1e444018d470ffe20043ca85670ac11e5628485828f2320143c887af100206c42b490930f291e460b787c310091e361be880904661e340dc87af02de1eac3df478d8d8a08cc06080870106200c2b085630cd208dc2ec437d84661e441be878d0fd61ebc3de87ff10021f1e3438af68f7b351c401816f0f5702140418ed904ae201a3d0c3ff0b551e363c681b1037221243d08527204220123ccc60f0d7d1e360dc811b069a1f921bec7ab06fa1e643c681b10f561eea3c9c45720291e363c9902b0f191e4e08d902b069a1e4a3ccc37d0f7a15f40d88d230f311ef61be8d230f6d0df62be87af06fa34ac3ff87bd03621e523dec5830ace021c04185611a6e200a1bec11b06f91eae3d587bd0ffe351c401816f0f87154c40047bd8f561ef4810851310851ef66a386890f7a05bc3e147bd9a8e1a243de87c38d3e214a3dec55310c51eae28f90210a3e1a6c34388008f231efc3c888670f851e463df82331a4e1ef46a387c901061e443e387ab02de352474b47c7837240ac3e547bd8d121a6c3de81bf0f951ef628987c684670dcc3f882330fba1f6c3df83670f7a0c0c18f4d49825e1f1a433c6890d3614343e347f98c2234fa3edc2e70102021414981ef06ce1a743448cc90fb51fae344869c846708cc3eec7f906ce1f741e6c2fb063d08ce1b987f110f2349c1b38d6704660df61a687da84670d9c1e683c50fd60204042823306fa08fc433827b1c7a0ccc72b48679d4a0ccc791437d810202147a7827b1cbd08ce1b88367079a0f143f58085046608fc6a44233846633248158792846709cc00b8029042619f411981b9078a009c1be883b024a351c43347eb8102095c6a983811aaa1faa6a9c2571aa61fae66487ea9acf0d9c1b88027002e047a6aec1f11991355613c82751cd1354e040808304f209d47244d3f810e02042484879817e021c1db809490cf021c042880510ce34fc43c4d4f8a3e31123ccc7990ffe40ac4244d4d88ae181a6a4cef51d3a0ccc7774d47810e020c69a4d41899a143c27147f18fe22052282c68f025e) (q (ReplayFast.packedGroup 6 0x18c76181ab00ca3cfc075812f049a3e1415083350436108e0e782471e290cd603380651e7e0a8402b86d921be459468a80791ed63a1c1458cec8447019c0328f3f018602e400a80230c9218443098643190a3e1413580a71fde3f9c7b58e8703a6085e301833481d703a4035806700c63b0c09684ff09e63e8c35681630a0e1a6c3d1406d8d5a34aa035c0e900ce11146c080eb00da1114220812d094e03a403280631d8e3d040d584fd0f0e091c126806a8257019c6c040eb888a03a40338d8109e6058c09684f301d2110407584fd0f3503ae28380631d5e1ab40b188a080d73c5c7c381cf00d6108c38e40e981d613cc27781630ebd01ae15080d300ae088c8b2806b22b603a4218800d042e04aa3c7c1cf0435171612b901881d713cc2778061016a13cc0af80eb0b1a1aa42a2450188823ea2279c12d0ace019403180610b8a14043cf881b094e13cc6fc8e311b76377406b82a109fa1e1c12388031b9e437c0e7821b065a0ccc709878f0f8a163a3c7c0b902ba35ba279c81b0ace13cc402878e9037019c030856700c638947138db70afe13d442a88058b1e1aac0ae885d0a5e1e6a3cfc50100ce018c3cf8805089e3b2c0a384f502ba1e6a402c06715ee159c03190011f1a3b3406a849d054206ac1238d910072364c05c806700ae163c365815d0386063c0d08e8f00f209ec8eb479f8a02019403184a7088e11147a48ed11f1e091c0d584fd01a61e7c790878700d6073c38e842301d11f1606186cb07691e7e2538057035613f43c3822381a60a8437c82230dc2000c037478f82ba1e7a2e2c24d0a03019c6a985c5088e13e62228fbe884b36242258d78825b13e4212878f088a111c096824d1f7d04b6212878f0a0213e409642ed83e20c8a096c2ed088e1104222800b00ca018c02b8025002a3d246cc8ff31f7e3b447c786bf048e034c0ae85b51e42106401c84750c32122c748827b025a216a3c7c50109f21094176800b00ce018c01280150f8a11342278fe91f623b2c6c48247028e3c6c0ae86bf049a16d47c584190c32122c3c7827b1d191f1657b80670016018c02b8025002a3ecc76690011b1a112c06a8feb048e3c740ae80390d7e16d412684191f1a11d4683861909160a847fd8e8f09321f123d2c2a7112d0bb603382ed0f4a1714033824d1f16113c7c647a5888a111c6c28fbe85db0bb422284470b16403a176c0670b8a0bb457b45c59f66170e2278fb085db0bb4150880501a6019c2e182471e39170e0a3844f0b8606a42e245c38d96030c0338fd5076a0d843d242ed8542201406986cb0186019c2e18147089e0bb41968333076a3f52402c06700c63b342278eca8b87162c803442589f2140403380610b86206c6a984251c4e2bdc71284491c2e162c0308067048e372c0318db718f6389402b8025002a057435f85b5049a10646f984751a0e122c30c80d70542388c6d48499007a1f1613d812d02f510966a980610b86206c032806300ae009400a8805190e36ec6ee8e31087a38741238dcf039e162c0ae86bf0b6a093420c8df908ea122c30c80d7054236bc01e827b084a04b63c7812d0f8920166a980610b86206c0318443087e36e470d84f70b16018464180c3004a005401186bf0b6a093420c8df7091618643e288051b59354e03380611c02381c2218e0490f71abc39c48778c261afa42dc2a1039e09ec212c17b0126109437886d902f9206e06291348b97216c40d82cf0f89170e03380611c6e38a42218e3281d713bc07544f98b8601842e584f91c66382421e81630d5a387c277854089f3162428040eb89f203aa43ad21108a9189615380610c49219e24d806100ae211c6f1807d054e1be437688671ada18963218c850c92388470c86251be1219e06280b900c2009400a86150c2e16dc053846d1b92369c70c827908f2024a423c0c300c2008c13586170c260a2c6b680791b4d13e6277887682cb059427c47979c5a11ec6d645cb80c2170c03385010b1238a22e1c5010b86110422580670b12400a2e1c5010b12002c01280150b9611142c68ff502be13bc20d85c3082d172e0338025002a3fb47da84ef0836105c0b1858d0b87185407545018b86211c280887b10e9140628087971afa211c28085cb00c2219c43ecdff087a3812433c5010f2e34aa2e5c025002a219c27785ca90cf110422280671b02354c1238f168a03211c2e1879710fa14042238d868a03211c2e1879710fa018c03088671b76140442a487b884e2152423c5c30f2e21f4033806110f6355442385231ace35c67138feb089640026aacd550a0e170c3cb8d8a9aab21ec062806710ce401c6b884f090f7170c03380611aaa21ec2778af710ce389c7d982471b2209347c68d938172019c0ae81c50396063c0d083b90e4e3a3a43dc79710fa03140618067004a0054423841b0a4614f47d985f70bda093443d8f8d0c7618d48044d558b861e5c6aa4d8f8ca60c7a433c5c30f2e219c43e4d5590fa019c7d88d551b1d2bde03380651e8e2bdc7a24d919e3a113c78d4d8f90ce40026c5c87d1b0f2bac42a48678a2e21522e5c5ed08351406280869a8b8715f443340eb80420054697812481d30a8402b91830e3a191c2e585c301d203ac32d4d538f2e35540b180b900ca3d041268d53038a06847c383b9031e1c9c7444d85849a3e3a6bdc6c90fe1) (ReplayFast.packedGroup 6 0x18342cc88929bcb362c6f1ccb51b272afc5fe489d913a00cc04f8d93019133c628e8509168927fe232808708ce27fc4188cf09a47310c6128d231545375e28f84e29b93314c6168d23155520c602b88308feb157c13284db0ce60954233808708a61fd40198d7d1b4729246cecabf148135f62088ce7841e16ea1c4c25508a605ac67383891b3e09546be438988a609541c44ce79b3a09940c2846508ce021c2298da319cd36f628384e69b4709546d0c89d1b3f183432b831e9b3b09940c2846508ce021c3fa8ce799ba00cc04c8ce69b2b35f455f90d715cd27fe05c80991b2a00ca445c88b11390e26524860d0cae0e244ff4d9b85de1d7a6cbc41109293656178849500aa0a6a6c9c2e91b2307bc1914d8b957e30926c3c5091801361652687c1148935b66b684e29b0305ac0c94d7da1ae2bca6bccabf17a535de55f8b1891172afc4454d6f87fa33ea325c64b0b720a6a6b6c6550c19359e102829a9aab1a0c505909d148d208e01980571045354e2608586857714445d941e383c60aec1384d2b8032061a68ac51d0a3e14245a44d0b8a3a14244664ce7892a0154174c2e90535337e5198abf1469337613180c899b70afc40e4a1d943a2afc50f4cd389c6334632c831e99130afc3194c5d94922f5e30686570b2a0e244fd4a3f8c1a165451f4af7a04227e23a6c0d50e991d66103875890db06944364adf8d6e0b92528c3fb0f91177e25a85de8d9f034c3674093807a024a48fc0391a151dd6068877490730adc653474f81a220e21bec4990e9d0dd61ba837c8e0f0334383485580f61ac403f8cdf20d6337403e8cd322e633449048ce70cda199442a491d86120e4a2f2c2bb0bc921e635988789143012c0524899809a084a44bc5f104952256217846d00620fb4634826e910f006c00e888584d6031c23640058b92001243ec1830ac121760c187e18abe19dc1cc47df80f601f486b47cd817602f4135803108d909f613e87df00f201f43f088990f9a183c20f88848fc31f7c13e885d0fc1219e25b82bf0191217603f807d0be2225442dc5990c1921562e485e911291f863f0885508ea186c03f807d0c1a166442d48558c2e184c56f88868f9b226430987cc905b06fc091427d8fbe09f43f08855105920f61ff84828903060c3cd427d8fc209f456f87d70c2e223213ec07f00fa182c03f807900fa09f431d84808fc31f8430a883e8fc32234644883d0c321f82427c30f069520f656f87cc8fdb1aec3f347e195be20f23efc7df0fc11fa629a85d88fbf01fc03c87df0fd2213c3f6485b8bda225242ac07f00f2213e25e84808fcf13c433485d88fc31f8430a87e68fd3183c3f3c7e915be1f9a423c677069d1c3e1848394800b0014387482b87fe33ea40dccb10b5a16545ce480996ca187c5b5480596ca0fec5d0480397ae0ffc5cf46ff806e1bfa3e2c1cf055a086a3d1c0d914a11e7e48e892107fe247a3cdc4d30abd1e2633c87330f0f168c019475f8d9219323a7c3d908ee116a38ec399076d1c0e2eb88088c4f078c31346ff819a336c03746fb895e35da317c6c710ed18b631680c70c5d189635787248bc7013c05145cb889211f401f80d109360f5c2e588430e9e456c36887670806148426145cb889211f401f80d10a1e14542018c5d098513fe28785150a362f1a024c04904b113ce17d865a8867172441544258d861afa211c19d01490cd6392821a858715640c4423d8cf614f2111c537038504b67e48fbd0c063d72095c1ab09fa04ca075c27b039e0a8438f80eb07721bc437d86d91a16086c18d832d06f103ae13d808e81d3141c350406d859e0f02035c3fd0a163faa030c61118e9015e03580e900ce018419a84f302c608f403580e909e604b4061806700c6018402b802300da108c075812b098a385c6db816903563894172849d1b5200fc068847d049a37cc150817b04e609dc1358de4825703ac0318061094e04ac1118db502c606ac1618e1b05ca1ab46d3807901a2219c423803d1bc6372431285b71ad9088e1eb843d0256129c07580c50186018402b822302c606ac27e82c305ca36b41268df7084a462c21885bd0b9238d43218634884b01e415080cf0e05108e03580e900ce018419ac87d1c01088e03180611b6a085e21e8db88257159c062806300c2009401086b1086605cc85684fd0dfe213a075c021002a1a0433f8163024901b603580e900ce01940308dd71baa10f46ed406b80ce0194035806d08963d14075806d089601ac07484f300ce3ec421281630d5a150c00582c281d701b4225806b00ce04ac07581cf048e3c6a095c06d089603a409540eb89e61ab40b18247049a01b4225806b00ce3c6c7c5806d0896018c035806709e63b2c01d8507025a159c062802501a60a8407582170b7a05f439290df22fa088c40184a30bc611b423a84891d1a024e13d809284471a843c440eb818602e40338015004618443098643190a03aa10bc0c5018602e40338025002a008c2fe86150c2e11b431880eb84d6029c7fc90051eda085c746406d80d6002c07484f3025a019c03280631f4635e47618f3f02c606ac7f480d5093a1ab4036858d0d7e03ac211824d04463e141508335043605f419985bd1f9617f41e286170b95108e033806508463cfa075c12d09e603a403580671f4601b47f4800b1af2163435f849d01aa)))) (q (q (ReplayFast.packedGroup 6 0xf840198103195a1fec62e8c2c995b0c5c13186b30c96342c2f99082981309940438015018a2f1480f867f0d661afc3638c0898bb36842c34c09802a2f1465682651812057c0e34c09818a021c27883e1038e040c0194bc5881e027c24a47fb978a1fec5a8852d11a92f165b48c2b0a2230025ddc9ff15d6364a054c08709e20f840544af38392062405e802f02e124ae2298abf112730945fe9015181d212e01983ef1c3d208e00a826181de062200ac08709a6119c232855f002a1fd442580a10302046441181dd04c2329c14d484b89a6157c00a8467010e34ac425840d01de208c44981eb0b75212e42584d30abe005449549fb86b60d22495c16b04aa114c6ca484b89a6157c00a8d2b02d6119c358825508a6212c4958c5d081a13c429b888a925734ac0438453125603bc411492b8cfe09540f581dd1a3631c466f8d9d1aa9212e269855f1a5624ac243884a925713c429c888b81de047a425c25508a612542068da2905f19fc64847fb8a52145c5f641638a26408200ac46508ce09540438453030606141c7884b09a60054495806500c6222c20684f10a0e047c0b18349105e015c81087fa905f015c417492b802a222c20684f10a72047a425c18504ca337401980990f97103c24a43898712095422987cb01422eec4fd889d15e606cc425892b177e35e45e285ed1af92f165da9015178924ae2298e98909724ac604884a95e73384092829b00360acc138489d805a00bc13880c702e1212e4258d8503662f9460d484b913a41ac60d8e87109617e4629484b98a6133c0f184250cca19b42f48af3187e312460182fd10953a1e60d84531d1124ae12a84531dd224aa63ec02f003a0492495c92b0bf2293a51fca3f148d27ee12a845313f617dc5e049fb87121f2c0508bbb1d0e31f479185f704aa27ea791c5f708a609540508e8718fa2afc76cc5fb18853a1e19880c7036609c46cfc01b005a049263ecd850bf6314a5ddc7cb07122eea4fdc4531db227ea5ddcbbb01fe302612a84531b3d2eee5dd8bdc8cb319642aa4be5a17224525ddcbbb08a6306c7438c2d0d42149c0d98914818b00940624bbb8d662eec35984531d0e30b462984258cf610925ddcbbb183219ec35f86c318122f9427383f318f90f0616483c097cb14245f24f1784aa2afa777c6c70b1d3b6655f8ed9184a06cc85c890e9db3147c34d868717f93aae2848bfa9b1705ac55a4d859a9e30b25ebcc8d18a52b76175829a945b0fcc3ec4a2b835e049207fc2650d660954229892b0cfa1afc07f8a4914561b0c5278ed9144128ae5108d850bd6293c7558a3881ff1acc33e86bf18b21b1c63e840901fe0316062817093fb0fbc0b840ff810e10242088171006602f407f81ca925709542298da28f970954229892b1b3e1f2a4fdcabf181d1f2e3e5892b13f625ac12a89fd15e527ee1c487cb13f624aa4fec16f21ad27ee1a68adc913b12c415f889c92570e243e5892b0bee114c52485ed1b0924ae12a8453143a27f455f8bd713f628ac0b7892a93fb27f4516892f02de2ad244ec271006205c23e5cd8b04aa114c44e8be317ba1f2c306489d9dde0e246c5825508a6367c44e4f158a1a148c5a24ef58a1a2fb2777ca2108a609546c58a4f1dd3292476cc60d0c9e283c291869a9d9303d40c44ec18c1a164432a8657064213940f783f30b753aae28f8ea98c1a193c34d4ea58ad2160a4fbd02113ed3a7625886329d3714344aa4e9997862eec80a8bb29cdb363c34e4d8b871239b42fc8d8a9bc740546024d8b8d8609542298e99092a022474d8d8b1bc635e274dc19912d53a6622983f31d3635e455f8e99181d3a6e5ee83f318363a6626784e49d1330b4743d0151805359e1738d669cdb19ec3f84e6997ba32d46014d0b8cf61acc33c83950d260ed2290c5211a15398e175864c9cbf144c2948b309caf307c6268b71180e109c2b490069c9328c480a8a26913b306c267889c9c43015420d4e1f8b760a2424a4d059a0a381a646c67b191932b613182ef191205c401283e1195a12526ebc6c905de091c1e94cad85de3224043809901913226258875e9127077410788228feb008c06182708c9719ec65643898712157c33086690ce6136c3fa864b11262f742328c8903c6119c12a845320ba17a45f08d7d8c1631b630f8bd8978335e45ee489388ce0954043845317ba324436386c1112635f4710882291272afc4498bd117821a7e343869e91272afc5d745cd884e1732325c3890fea078c2af84db0ce619a433084cb08ca119c04384531126192c6448c6d1afa208c0ee85bb07e61392636c2551c3e2afc6208c3b0c3e182a325c4670d62021c6368d7d104607742dd84870c961afa636c25508a6324455f86c10d8e375c6368c429baf2fec6eb8bea9c8b07742dd4e418d3638f63438a269c4307742dd84870c9537961fe907a91270e242af84cb1bca224c361889c9c3f41742f44def85ce0a6a6f2c6611921368662884c116d5224e6018cb51859208e13880c300651fd62af84db0cee19cc33486610996119c3588255010e114c13283950d7e1fd444986c31046119c0438453113a36840198d7d1b261f1c4ffcabf188522766018c6d18a5224e132826308ca09544ff8c8908ce021c229889310472f746bc8d7d1045224e2328467010e114c44e8de51afa00cc03280670bd2) (q (ReplayFast.packedGroup 6 0x39b44d5c9ab14910bd615f839284bf0bd412f49c79472147c57b49ab948225d63ed8a0e92cb08b422c494983e20c72346c68d0d39204e0f88812924317ec61e460b8c162f742fb860b021620f2442c04d015520f6510879f937e2f4c394c1f11a61182e305885d02161ca4499879f128a249441585f712bd20ae0f883ff105625a42d785930bde2592415c5af0caa3a6c270479f8bee042c305885d0e521e7c22989490906258a3cfc9210f3e1f623e3c1f10e55120e1ff8abf090609e441547298bee042c394888508a61f1c229894b12ea023441e848307f22d624bac5fb1745253e236880187da20024a5c9ab13b60ffc27284cd138d1f1e34c894b129e023424183ff0f8d253e1768b94929726ac4ed83ff09ce14344e3488588a628544ba808d09060fe450547298bee1ca408588850ffe22561768b9a910b277c74489ae8e5317dc08587290b2a1e8450c472988a6284c4b9808d09060fe4504408b957e0ffc86e82ab090620ac046808b03a21ca466a41e9910a221c3138087112a060c063846920a2157c84481e90cd20494372815d03620d3c1da460b821617dc305894f17ba09542298a1d0d92284455f894a943b09542298abf010e252c58488950306031c1de839d2111253e305810b0bee095450e894f04aa114c51d4a1d88a609542fb860b1439253e4dc8b77129e2f3251dcabf179528460c187f10cc2157a4adc30f074e0e5249dc695109d182e08585f70c4e095466e84530bf6256c49d860b12d22e8c61e818307fe157c26584e48c172afc306860b12c216442cc861d030630e42f486690abd256e085893b0bf617dc12a845312b628444f48ba3129e30f2508c2550d66114c6468abf13ba1ffc5cc495b947e207455f85ef1475253e0f8808d04fd24ee2fb8c450a46143412a84531e2a2afc5a14885805a00bc442481d92ea28f450a83ff011a120a1dfc04d0149042e2fd8bbb02160efc4a78bbb02160efc5e0881d1276288249ec22d0bd124ee58583c1832a0be418e81ef07820a5249cc2c905290efe5e08bbb077e24e449d8bbb02162f0440e8b0116221b1c6d0867d162a0ffc6de858e9277114c49d8da10cc619f41c9839d142230f46c28ba2927730ac77a8c4492730efc5dd810b17822074575895b127224ec6d0867d1d1224f24adc95b1b42198c579c7470725256e579895a95d72f043f0816b032e022405c4a118d8e2bac62243bf9776042c5e0881d0afa0efc508481d8d920bbc6ce8295052e013405280bb10390efe17587fc832b0e641c9816b073a06541df808905920a5a508cbc11776042c2298d87142230845c68a3507fe3342508ca11184639245c74a1194222bce57986a094232844191831f03de0be414c8399011228ce0b58196942328cc7248a109b0f2eec74c8d4f187a2e8c1ff8d8709cd3a665e08bbb0216114c6a78e9912c239244a34e999d322c5c7248b029d33064c0cc816b01120e5c14b839d212d39261ff84831c9233ea744c5950f4136161ff90971b0939260f780890531387e4158dc985d607bc14a4da387de16925e0c5f71781368636387f09b3b12c43264d9589b606142af4bcb8c1a216c3278bcb0bde1a745e84d858906022414d8d7983de16c251dca3d10b628ea668ccd109c92f0612a845317821acc64682551776114c6bc8abf1b0a3c545d18c011b270ffc6494d85957e31146becba307fe139a6bcc453198e1b1c6bc8aeb8a0e163a4a9caeb12a535e6622909517f5331e12a8d79198e3aac61147c7987a1f1c5fb4d79988a308c65a8bfa9aab12ec23f4d2b899a342e1ff84e099bf1acc1878cce99bb0f9c256846c998f147c2868bed157e2faa085c6b30306157c3f0866109b60fb41328c590fe211b436380bd20a2042c0e54bbb87122174031c5f700c51ff6102829480cb06243fe40638712018c062808700ca1b1c3f886630726212c5dd4c5d85f6134432d4af38a1a2542032c6b3191a0e24031806515e60e5c1cc830f076a0b8414a81ef18ba2f746988bd298bb37246988d2295e70e24031806515e530267248a3880cb1acc36482ef052a0a5c644876b02e2198c01781890731018e043838908ca3024031903d00c902e6175829680cb021c1c484650fc206142338c5c80c71b1c2c787f10cc619741c98bbb00c6019405c80c303860ed40b4834e977718045dd8cad858a193262ec601052a0a5c04f81f70065302623286b318b2198c1c983a9103b20746cd4bbb8c02331c064484b8962398a411c9130a322da21c1c5e90bf9005600a8383018a2f1413287fb09de35d23fdc087203e13c41f087c3820e00ca1c1c265010e00540628bc5203e19fc35986bf04aa114c3fd840d09e2208c1c187c30a6e0a2463885910c1a314c601902312290e0e00a87fb1046212c5dd83829047099404380c5178a407c206882309e12eee359864b002a1fec1328087018a2f1480f840d18ba13c2495c6891525212e1328087018a2f1480f840d09e21acc64685430206212a3fdc6b304ca005412a84530ff624ac2128c090a0e2eea495c7fb002a095449543838cfe1acc1c147fb84ca005435987fb084a302428386a118a5302604380c5178a407c33f84f107c205c401980bd020640c23fdcc090ff631760af854298131fec411c67f0d661aa435f47fb9812208c1328087002a03145e2901f09e2) (ReplayFast.packedGroup 6 0x88c2c7484b811a065a3d8ca13011a25ca02bc0570f610f060f78d30832b018c269855f02d612040ca819312dd06560ca806310960f04229861314c235dc17d82551b920c721e0c61300c619fc6d0848108a6284455f90a504aa0f042f88c2887830f0449b90210a26255a425c4531096184c58c8abf04aa3724698484b8c26134c2af816b09020c3c229884b157e09541c9839d07760b246c882949097064c4b1419580c612043098453149e280c4998a41157e09540ca830f0be227e43468a4480c717ec031482b8cf61acc18786930cf11dde4a6826a84ff184c6cd406380c609fc5f14629876a0e4a13fc06304fd17be2688bb684ff17c48528bd881d340840f889828117133c2668be680c7022c031861108e200bc00e80e904fe25c4092427f80c6184c30788950116018c30986110d7603a4307858f0a0e114c13f858f0a0e17bc42584cf0c5207c480e892e8c53342c4d745ef9a3e303a13fca19148228c407fc3ff0fdd03a603186110c1e09fc2f780e90116018c13f86110c26183c2298629085e17bc06384530eee212c267882b143a03fc2418a7b10c62e823bbc925184909fe04580630c22183c13f808b00c6184c30786110eed273e2ca84f312fd1dde229842f018e11c4018826b0eee32dc691884b139e348449749cf93b2120c5c8484b93a6120c5c440638bf6018a1c4c3ff07fa2ca2074cc3f174a31245288b6a80c7022c07480630712306c629896b03662f921c4c063071217dc425494d8b3e3912425cc3f149227ac629894d185909fe60d827f187d0e262fb808b00c630fc1c48c1b04ff314c6168ba5099e147c68540638bf6018a07fc9a713ce29444d740638bee022c07f806310961b1c2c7850704fd271e1fe84e092eb249c394896084ff17c413f881d188525464a88962909703fc363808b0b1e141c5208a31099e13841fe8a0e80c703fc363808b1096398c25883310142018a425c6c7109610ba415c82b04aa2ad40b5880b072d257e0b58255073109fe229895f0d36193c34286890c1a09fc553495fa136305207fc5f701fd252e1fc851d0fdd24ee116893a81ff03fc04584531296257c7368c4313e227fc0f882550e562ad4557816b0f9d257e6058c1f181e274c4a6c51f03e240724a5ca411462293c55f89c704ff0954187827e8eef10bc0638471006209ac04384530eee2ad40b5894590164222497cc4313e2120c5d547779712303c24189d28c5328244bc40ff811603fc314838980c60e2448d462988a610bc24b862918862eac55f82551c3d18a631c837b0c5230945c88c0b099e182c6854629924a09cc28f8abf21ba0aac84d86290eee273c8a381d1203924966078b9b099e15442b48bfc81ff03a40458933148228c45278a39099e147c6858a1901fe246e17587be81d317dc074485b818e00c413540e981d2216c44aca49187e0bb44f5485b8bee022c0c7806301d2306c61f8ba5099e1d7e1ff84e48507307c6198b71099e147427140e98bee1d7c0c7828300c603a476c8d310fb607c44d3481d8e5227c23f0c0db01451d7e73680e88507022c2178471018e12c4018802f050609ac3af80c7031e0192141c08b08e20f841f7802f085e12c406380e9031e114c6cd806504aa2afc3f0881d1b3a0a0c2dd89ff0bde216c6b68bf50a162d5a415cabf10b630ea40ec4530d823b044ff47e188a6063c21784b11b3611c401780c700ca09541f083ef0fc21b1c6ce82830b762afc622852316bd1f8612a84531d821a6412a8abf198d09fe6c5839881d325d4074406583120192074c5f71481019603283968117022c07486110c1e184c51d881d10562ddc4a689b9011a2f340f8827f04aa28cc3f0482b903a022c074860f17a61ca430989be903b2884045c0e90c22183c30984531476022c40e895f125e24944158944903b18443078613112a2074176894a912b2e543ff89da8117114c48d808b090622524b8c6bb0a76163a44ac0e90c1e184c3088a3b12c6022c3ff891a8117022c48d80e90c22183c44a491b81d2246c7448970943b0c3c65b83a70d260d7c313834a92e3184430989ae9237183c30989de910f1a54359808712b632dc2ad88871a36337c019408b943a03a43098611147603a4309845306f6183c308891b12e6022c4b84a3b83d22172515c69306be0d2a50ec45301d218443078a099432120c52040e98bee03a2085c2f307a503a608580e914421e7e3cf8bdc93273654232818310ba157c33986770e160e542dd82bd0822264c13540e98bee03a24d5c695069d248628e85091695182e2868523168103a607486b317ae03a4490810b08a6182c50e893312a31ca4494460b8d66323462140e99242182c232810b01d236544d5896a81d32484305810b12a21b1c074858e92a311942298a0912a2287678b885c92a31a84286851f12a128266ca89631357060c42e855f0cee0e5415e826b0036264e0118a2b19b1248608589ab1326282449082ed0bf627a250ac627109d28266a78c450a0e14347778bec8ebf0bcc3af4993821626ac5048993142a0bb41e68988942b264c508c3cd1545264e2298a11157e095465b8a1505da17ec4c94a15861e28542fd89f09423284450e8d8112b528762fd8b1694230c3c2298a11142b0c8c18f86570c1a095413c8275032e0eec0b5839d073528462fd89dc9413))) (q (ReplayFast.packedGroup 6 0x2a45278971147214b428988b692e31a84527496b83621b324b2c395072e0214494495f810602141cb49598a5a144c29488cc92af250437e4955816e072a4a9c929006625360bf89369283250428d852f16812506467851711ed24a618a831700651bf637e869a8fbb0acc13546fd8d0e1a2454740a9815217ae2698481030615462b1847f895e15e2054c9290dfa02a4206847f17122d3c25d8be90a22161a23fc5eb129a10341f986b30fba250423f856909a214442a88b2e929b2dac2888c028bd710341f986b30bd63a943ee894108ff11fc2068b848fbb2eac5b884571aa917ae20686b318a62e944a0894d0fb902a637e86b3015217ac5c48c1f12822fa460e84bf021e24044a8c5150b0d17ae2f5810f12a2141c27884cb12a623f42958b4a92a715a428a855111cd25466018515122917ae4a889531d4a2e1422b8c07180a1f042f58bfe92a731445d284bf0fb9254635989411756314c22b9015180d02a6054907c8dfb2544350447f88ae1bf423f84bb16dd2546289852916951f763ee8580929b12fc25d8b66925330b460580a90d66216c6198941186241f45c884570f8224a24a2c61f0c7925063078c8c924b1a544b2485b84462fca054c0a90aef12bc2bb40a9863602a20b1c67d0c2a1fc2054c9250902064c00a845310b600540c98925015212042298941202a307c0b18a9492830f34549493184ea18fa054c48108a602a442dc5eb10b61f0460a901517fd216e6f18c1c8153216c33e86b308a61b3435f861508e20fb41f08cdf015231543e08c4c924b00542408193124a216c22989310bd630c43e08c28926330cc497c7eb1531216e65b892f085e216c238492f881a1854062895b196e05fc3bb82671281249624085f9124924a62f58c28924b19f435986cd0d7e185423883ed07c202a461940578d260c3c1c983950c4e05fc02b4193985a064c73448ab859e18fa320c4bf0c8107a642e81e90c2a264a443c1f119611e263598033062a1e22425c4bf0b0d064e74384d30abe05ac0c9884a909f32dc1d38a1490973a1c240896a8fbb15a4601453787c211c2111c6870d39019602580a2802b021c031867f002a019436389250f62163c21784710a6e031c018802f003a047c13589310336251200ac06300ca1b1c00a85350b1d0056031867f00ca1b1c3d884d30abe05ac2408015044624bc6bd860f112a14dc3ee896912aa408c45547dd925e1f72111c0630cfe019436384d30abe365424086b3101e088a032c5fb00c91f765d2884b13d51ec630987f080cb00540328c2c83331f1c55441958a2614a45a2406598a6360c5b540158bf6005202bc353109e0d948c8401580c619fc359808700ae0054363858f0a6e24942178471018e00c4017801d126224a408f4015910e293c02b8887002a10bc25884530332019413f85f7032a09544ff41958c260bac0638297032a067c4054195852e067c1cb406580ae005421784b1033209fc238802f018e221c229806504aa27fc02b8015085e12c40cc827f08e200bc063861307c20fbc22985bb03de1f740ca4015910e005451b8057145e114c80a8a24802b00540cc861100c6015c5e280c50f6235d2499c10f0a85066644380570331224e4af8abe833306642fb8c430cb31964190881d83e227c232cc2fb155d0666229830f0bee310c55f825513e20e640f8816b0642196460f40b98d2a168c33c401580c618444438893103a005405c84950112066248dc0dd014506660cc896e910f24cc48d85f7110e29023e5c09d0f952506043811900660f840cf8494926f0e641ca8935857a09aa499c91b00ae114c0318925181124c60dc81bf023d24be33f86111af524a60cd86bf0c2609ac4a2491b80ae246c031847107c20fb4054491b9252018c02b859508a62afc12a891b182e02a248dc453099619dc1cc816b0aaa24bc34e47b18f62099448d492f8d0e2fa2494c06311262496308867f1b41224e02b84530bee224a491c6850d0e2ffa3d8c4ef0ff5065603282550c1902a62788507015102e630884870171015e031867f09a612042af816b00ae35ec3098611032a1ec44988a17109625da3d8c19500c6015c33f8d7b0c1e184c24084530f62249c4b081f1157e0c8412a82fb196e24d23d8c19500c6015c3d8867f1af6184c4f847b180c6015c0ca872909a6157c33f8d7b0c22183c309816b13ba212c5cc419580c612040ca8933032a015c03184d30abe19fc6bd86110c1e184c0b587b10c22221e50c85950fa2283a3d8c7b1032d065602b8063032a19fc6bd860f0c2612044a8419580ae018c269855f0cfe35ec308860f190a184c0b58d95124624944438595032a1ca43e889a6924b19fc6bd86130e52429a491cb9b1096277a44ac4d309e2218e1f0883b80a610620cac7eb14f502a66c7869a80af17dc0318481032a134c2af8057015224944ba40a982d6064c4984057832a018c497883b10c6018c24084d30abe114c02b889512522afc852850704aa13c41f9840f19f602a40f78923062a089c2d181ec912b25044a985070a523bbc4ac483b80c612040ca892f09a6157c6ca8223124a20ec4948507112924a680e81f1125120ee41d8952912b134c44a492f80c61204499892590c6018a44aca2d09e1218e2698d810abd088e111846d0062009400e811f0a6e02a2111c6c7017a) (q (ReplayFast.packedGroup 6 0x1f1c51c41cd947230c40f88b108153046c18480a906b20f0419540a98026058c18481cd015205ac49740a981522f220e6c01313b2004c3598b1513fe2c4a0b1c183147e0a0c0b141af83d230c2009c1af143a00840098351039a2ff46078c3f14822a8c268856905f61ef461d90810d22243c3ca837517a5073600983510399004e00981af143a0c141fb810f0802306c6018aab13062452200c595080213cc268865b0e522622279c9cb0f8e2a4a200c9d30f8e2a521fbca1d07ee306c6018bdd0ad21e521fbc59508020fdc0d884f3099e34dc47e88bd0cb70bec19d44f397722a2c4b888f4880316541fb85690e52272a1fbcbe9152a2efc12ec2fb0d1e0972182c013063607360d7816383062bac33b84d3126e06c46cf4013835e28742798a2713f2004c51884d10362058a009ca270d1e29242ca87f70fe6151c0c18aeb099619dc2698399126e288412a81cd0a12138455f865b07fe0fdc200830514da004c252875d08b513ce0d782830306046c2798be9196a2efa1a8c1af143a0084086836b050628640c18575181e2ff45518351121d2866661813f005a239e18b89368f2701443ad44f3835e0434141816b0236154c5dc8d3711f9120e2848d2a835f28fc01081af0906303c5cd8c3f0f262ff2241c1af147e13cc24188e7160926be1fe8b7c91cf239c58b89af0bf631424d7c457202a1ca451348e78cf628644738b85135e07c42a9872b02d629ec1878693021e0f1a241c1af160a04344738483122a1e4c47e44839682300c4e584570906046c5dc48e7970a239c5a0c56921252c162798a3f1095285611a834e909717ec60e44f3835e28fc58284f300da2d02279ca3f109613cc4e9484b835e28fc582810d035e28fc4258a15168326bc58bc9eb0f26272a50ac639142a05ac58b870e90972fa44808b890a2a212a582cb05161a2c3c3c98b1c962f0e746754b1188a60b3c140808919f60fcc24744f394621ca460d41af835e05ac3598b15147e2c4450a84f29623272c2a989d2942b01b460e8553180913ce5878553161906be0d780210d662c5458c8c4100da277a0d7cb11021a28fc58b81af073a015c1ca82f9129226244e589d309a21a3c279859513d506be3598b15142a0c3c349836500ae0e6438583ad0c4e06bc17b834f14c305441294a15877a29845878b0d142a2c72598c5950cb52c5e513810f196a2882588cb1106120be451f831f1176289c28a852d0b052c4649b839903d62c44415892e962b18446464b11926e00b433483990c4e24bc8c88363069d28fe0c18aeb0cd219dc26984db073228fc313892f06ca1b941a74b018d66346449b4aeb830615446344a3f83061c2c51f85c106b224ba54bc183125d2a3e232857894ff0c7432b85ac94db16543044a3f9b3e24da51ec1831a69282e2fd861a934729b44d187c7141528ee1fe87ee946f186c35f4a158b2a282617d84d106750f1e3598937073200b41e348f787d6092a1e3c03109ba346a141c30906d628520eac04b0249058e51388bb13f214b484040c394122cc428a88ca80430084141818306121c2c2e081d502c61aac38783c701851f3647b8b410a1e233a0eac2830612060c385810d0b820e6438783c503aa15843e681ca946712bc21742838bf20a0a50ac70b065523de285852511ed2826288852b11d1276e25f84bb1671260e2688569210124be1cc8ca50729161630f88aa83d3187c61440a99722276c60540218bf2008405485f703d230cc5f18c55175612fc519858683d302a4141898303d2159c01085f7125e060c4ad80a90b0a147c2c1458596fa282425f858494132fbc504492f8506060c4c1895b125d260e4c18a15004202a414185f703d202a45f1856718aa2eac25f8581146714246034a15930630ca509c4af08d928461fc907a9413408454349ff80da30c24c1c0211306353c4ff41e9830607a42b049ff8bee2e445aa8b1313b230c425e901a930702a44c185f716fa2cf44df8b0b17c212ec80d498381522f224a5cc1f1756252c5b84283930602a41418be293b7133c8124993803600c420b49838152254c350496b8cfa166c66644118c2a02746cb4193952e1474537402594fe148c53440218c2a00840548025030615e40c984650ac6132c1f989530d4213845f1419388ca1232012c615132621f2010c0a9004a104420481630042064a00fc083003e2592010c1b10796066c092802112c9182e494839289ff182c68a895911e613fc5db49538c16345472f8be28c17254c3058c3292a72eb45e385171665064e0b180c38bee1b32031c083005224da012c5750152018c4b58953004a34544ac8bb70a222cea012c57500c6030c0b186cd0c2a17b405489530a7a06d41e5848d20d6395c30a859d0b7617b43168243046a0094015857508a6064c23180c9058e095475449578d3603163448685154d030e2ba806302c61b3430a84950102027406180c512520f2c1c949538aea018c4b581630d9a18544a9802f0b3a16ec123823512ee255c6194977874e25d68c8834892a7185424a8081013a03143bb8952818b031424647778b3e07ec2dd40c38eee030c133895292d725ac0b1406381521854031848c92e725cc2948511144925ce5068513140925c626890809267166430f8608916f24cc27840a98bf202a2296ca310ad2289a054c11b021e) (ReplayFast.packedGroup 6 0x1fdc292850b11f920765dc88f50a322cf23fbcb4b0a1e236a3f9c8231801196e28c89128bdf196c2f747d389220cc4231904c8a4f1f4c29387ef8a4614bc47445278fa62cf429388cc8fa7143428b8b3c8447088c3f58a7c8f7b41442bd858e8f2b19dc278465b8cb623e428588d4878f0c2437e4315878e133c18a465b8a4a143c5a245ef976623c428c8b36899f14942878b4a878f2edc479851916750c5646c850b11f5015e00981b900ad0c167638db5088a3b0a02bc6a1078e015c33f80130bde196c36381cd060a19dc18a830f09e2043c08c83f30bf6084c1bc8f070fa6133c3fd8fbb0d3e1e544f481f1148d1e5622b8a2f10b6274234fc1830ac50c1602b867f0026196c36381cd0d3e0c142f783c7036646443ca8a4f103a004c31c857d031e0dec0d0819b0e1624dc76a8e551d3e00c40bb84710e323c8478f86db01a211e482247958bf6196a3b2c27b0dfd196e1e387650cb51da633484f08d3f004c2698183126e00c434f47658bde015c33f80130d661094361861b0eca19dc18a831709e204642038d0720a2163c0cd85630af51d9600986c30bde1f9437e472b8d861f9237ec19b125d1a7e2408ca30ac5196e527881d0645196605d83b48bdf015c0098535078e314c00985350f2a27c2267c9ad03e2285a244c3df086d0f1e08d80568783115c5c1433b825e3ada12ec2b70769015e35080568333224c195419587fe066202bc057032a0c3c1848658832b0f1c12e830f061225dc633830f0612288c266819484bb004c187830905f217bc1e0825d0676213c267425d8b2a28c424489c104ba25f2244c1f11ade07c43958a668783198c36186b3084a0c2418b866b05f219dc0c18c690ac6341c24481b30b1233842ec824d07821f6c4d343c187820ff44a48a0e899f133c2ca87ef07fa266c32d897a8677133c2ca8a3b140a0cec4f945cd8c3e17322f7c309122a26fa1fbc9ed03e2292a1e0d0751e31065627083fd1345015e02b83c707822f8c1fb819501fe2eaa1fbc183125e1fdc0098183126e06cc6cf43c780261acc0f4ca0b0849015e02b81e8878306e400941e9980e2f8c26689c716e1018e2e3876480af004c0dc805700c62f743f783fd16d5018e02b8d1f0d662c545f080630d2226fc0108bd880c7151c33d83c702d626fc5858bb909a2155458881ef03e228841b7832a80af004c0dc86b3162a07a402b839d075a018c58789d319d630720f4ca9703d2138c2668be883d31acc58a81e900ae0e741d68063177a26cc6758b0680c7018c0098183126e06dc01180c908ca15c443e41e9952e2efa0ccc3fd165906560f48be681d3133c2f740218c3e0d42009c0e90042309400980e900421a7c5fe4013804203a40098c4281d3066417c830901d2065451a894913a9065607481990cee06541fb83c10a0e13c408783f30dfa216c458852f13391bf60ca81990782043c1fb80e9061222e42978a0687830fdc0748199061e1bf20cac195078203a40cc830f0f7a0bb44da897f139a1a2426789ce832b0f042ca80e903320c3c18482f913ea286c34487bd0ed228a2074c0130fe625cc074810f032a244c2958b6881d306643f9894d13060c3c17c80e90639260e4a687f300260bb44f4494d8fe606641848013129a291a4b9c7f303320c3c18483c112e6147c4bbca1f150a1f1c4dc497383320c3c1e087f312e34084555494d861e27da42dc1f119f51fce1fb8199061e0be442d89490fe6144c294899a90b70fdc0cc830f0612004c4b98af68f7b1ef40cc43f780260fdc2ca8199061e216c4c389c90d1e1ef462e89d090b70fdc0cc884f85f225221fbc199061225320ccc3f70332216a3c3c5a10f0d0fde0098199186502e605c80328333066442785290a260fdc176899a909f1a840cc43f7909e0fdc0098972909f06641fb8e408ebb0d6c42745eb86b6042e364810a833317ac009875d0332256c0b589708cb31964527475d802617ac3ae816b002625c62a98c068ebb1d741ca419980260fdc2f5894d0332165469881f1130e28244e44199833227a24a6c013149d17ae1e080130bd6307a1fbc11b07ed224e0fc8207006520f60cd870a8fe740844c443f787ee353c1e043f78fe60f040108bdd107a04341fb894c8fe70f044498d4f137e1fcc51081f11cbe40723f9cbbf0fe605ac2a98bb88fe71c2c3f9810d129b2a2c81588f491270f046a788928fef060c3fb489383061c2c4df8bdd11262a2c3f989158e522882449c183065a24ba1e0c0130042310c00983c113e11ef633b8aea8783004c629801307821e563948a4e8783004c1e08c328803184424a43f78612043418284008783004c1e087bd0f2a0c241fb47bd8782004c3de87948fef1c2c3f9c3570b811ef600981830eba1c3a3cacc1f021a34dc48c475d873a0ef459044f386122a5a200ccb706aa189c4bb43f783061c2c83443c180262f8a1bac25514d90d46698863f04ea29b2141c0d70c760a9486341e99a562e1a0e6c6110fe1058e1ff83fd165502a61ff83fd1649004e054801300423092054c013185a004c0548a1d03d2004c086811b17e6241c6a08bc88153058c00981cd01520c3c6058bf31722134422b82828153004c05481e8839b004c054816303990c16016894c839b07a418786b3162a2c4c60589d917e607342688283912615520f4c9d91532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18640094eab8d7612324a6c61912993aa624e81ad0df11c6624e80d108f215340bc87190e2a05b4379845b000e024204ec081013a28a2731c03b0896398a752c5d71a053a7e32290849c3b09cc16b474b853e387236ac4451cc507d60e780391cc607d436a86e88683126c21e874a83cb07941a082308c63175c3184e9b87be1c0a2f3c39504e117862f085e70cf13a6600e82589d131b6c2614783887a1e0a3e2c3330f893a1e68d82709cd3035459240f981ee03e2732c63b05ad086e0aa9190801b003410d4e6381aa01ca70ec27505ad175606b82af088a00122e8c5d50ba13686087812896372c6c70e84451fe52c6e21e84411c612bb619580510241265630982eb1b41264658d8aed073e2a9a4c4caa316320e7c57348c7932a26241cf89908a4322f429088c69b2f365c6cc4e5f8342395a696c0cd1a59395e02581269af7013c33e867f1af5395602981269af70f846bd4e419c820a6269bc04f1a6d392607d8186961b2a2c56a839f16152b6656c8a93073e2c32722c01b0062106a6a6c5991a99124e30a840d0925359e30b8d669c83005c01482eb0425281e06080870106281a70fc25714d9377e04080850d760a623c6cc810f1934ce04080851a651f3e04280830f9d37466e886031bbd378e277841a991b03042bc4c81810a020c6404319806200bc18c47f58c2632322b7c29905361fd42b74dc9805e13640c3856299cf00cc0c289648827185c2098ce69b7b0a646dac0dd01493686100829486030c0418f4cfd81be33f267cc44519f1367e33d867f0a82366e0df853c9b2f11146c64d9181aa034c6a54d8fa34a0b6a10fc1cf043d1c46388842a9b1708ec1e94d51855e0a846a84d87839e3616150817c9b07091c6374d7b890e10726bbd17d012135b61188252949703545254d5588f21d326a7c67b0cfe254a69bc67d0cfe1cf24a4c949120d34d61b3810a92730dcc56d43bb873e40641dd825512710d4e07a83529a570b2456f49c1869e27048c84d238252158a43ec87d1fe5348613283988ec3006c3b04d1981a6468268ac04b015533ee2a184f099d7037c0e24cdf88963e2266ac40d09e1273625b89cc999b016466642ff85fe0c7a666c05b00be36da43dc0d3053e074401c827505a621ec0f94023806200a4011801b0c15036660491a08087010c06c4cc782e60f8404a459780a613c21fac4b70c65004613d8011000e1c948be86af012607d42cb83f50b55216e077885a95770d5c43440058952001255bc257156e115c55d4ca5819a01ca319c2c50c65328e016811e990b00ac20c4c71806e023a099c0e70265317646a811e988b039c0bc4c399a3609a2611c5470311308613b829f05a5305e2dc8b8c981346941694071806e01c2532c6890d0e29925f7c019005e10625f3c031005e0c643994be580fa0a7c13a90c897af0a7c16d4bcb8b7a073c0be40f581ea46425e3c04520cd2f1602281249783037c0e54bbd87c2284a5ddc6bb05292ea641282529743184c14a4b8f86e2042a48ec5710b1d208e411891d0ade0f4a5c6c05504252e2608080328c9f1a6c32785ac970b12bc23544298d0210a25b3d01f09e12d06104835586aa21a256fc59515be16b259fc6b11a5d000e02a89f6800301ec000800321ed128e251849d09564032595c54d1dad132606b84c8964b01648f3473f8db61cfa421c49b09ee210a215c4a107b610aa58bc3cb0d7d2c4679a83331f392c3e1b08348960f05bc2a94b058cea199c1a74af79ba617247004adf94da07bc12a8294953319fc275867894f71af456f4a6981422632533c61518e1024e06780928dcb03b43724a3f8d261b0c1b28a3e81d703340754a4b889600ec0384a478cfe15046b14a3f8a76176251dc053082d273615c8ca68e4f3dec7838e7b0e4e3cd2249c081010e124a09cc139069d007e0418085017e202c00f40d981b2029a286c50d1695064e4e68192946b02ec0e54a2f80a604924eac9d5164128a6019817f12c9288e31b864c85c30a6414d82e104e110a61838cce815f11bc0578428943f1dbc0e547b79e9a1edc7794a1d9eb63dec13b8e7a93ef021c4fb4a1b899a2cfa43ac8751ea639bc13c8efe90eb21d413a827b1cc921d672a82771df110d6237809510ea10d250cc10d0395282e0c0885a94130acc1364a078af2158222acf071cf609ec7bd40afa1ca02bc13b84548eeb00fc3ba4a0583ba09ba4ffc0f5027d0f065f383c1180127de1f0803292972f8c4a58c3293eb0bbc14d49f3857a09c243ad0d910e905ce0b9809493db46441a749cd804a14a44e649b3936627c2444c4fd1111275657c839f155d274e71b8f731f221b3c7a549cf9426158a4e6ca6314d2147c5374211820a08424e5c69512fa19e24acc3df130d25064ac8940938f3e0c78882751ecd27061a780f981f219e24dccf7b1e0e09d47ad49b398a6095c57c49a3933a147c4cc498786160c34019497d862225f24c1c9a513ae14744de497f93b2274c2b489ca92fb0c4c019497789a625ce0cf8562929b028424848c39c0e1bfc73d419383262a22290c39f1185030e29080c2929324042b488fc922b2dbc25d8ba891d31a4c45848d581e203cc33c48b9817a072a458c313069521f63568fa6907b12ec41e485b89b6157a427c9230d3920f61fc851d1fe5208e1d480c8903b20f419547f7903a) (ReplayFast.packedGroup 6 0x20c4433500b9062402a5c9c8311725136e41884da8dbb20c436e41f7906207da7f4c8311fd123ae41888ea84bf20c412f4f1f90623c7a3c3c8310f0d3e164188f84817320c405c409d90620272001c8310005272e41889ca99cf20c46734c11906230425b3c83116cd182e418860a904720c44114b8990622e224e6c831139928a64188a2893ef20c44fb4211906208423e1c8310f85261e418898692fb20c44be48939062224a494c8311251259641889648f1320c43c447fb90621fea653c831194d33664188cd8907320c441c460190621802546c83115192d864188b608eb320c43ac477f90621dfa064c831019100ce4188032a03f20c480f50c18c2234ba02bc62f00ad42fe1ff88c8a17b0c241b68caea16f2db45969065216e2d4a85dc10d0a7d42e630c864aa16f12fc7f950b38d020182854c681204d34ae30c80a1053118fe695863e93b7276c59950a792a61a6a852c67b0bf9428e1b685c0a14312dc2bc5065967606545ae505382020666418819898d34194829498d84ca028463483e307da2632634c83101e600ca42ec83110ba31a413284daa13b066c0e14e579062020472b8033203e386620384f08f0713f43c140f981f246426d3ce191b4d17362cc85cc800b0abc002509b87ae100a84bc3c90691424e106829a9247248c34d508b8c2e2ba279fc0a11e7d422630b842496232c4475b50858b260ff42d550818d22176283fc6131a5d03f626980fca0fb19e41c88c38a0f70af46a35075818e0eda838c4790e0d402e04180c88a5b14b451c4fff9ffe39e406b8e669fff033c0688f78894b127c25584a520152e4e0418b9304c13b3e64083b29d8b400431d8f8c92571a1c49544a780f6129a721c1e3052d2e4e358867909b7136c26c803287030e047628e4308fa3b3a52bc49b093e12647ff496d8a8622523c1c78314ae25b2433c08510cd2dd627a8130871b0e347244b27964e2dd41fe8b92800b0334002506d8ad22d2a303c4770c0d419e00a8b7e933b148c28f899c8fc30924702404d809a1f82832c94116a6145446c40079f8e3c1c7df8fb3000e3cd282bc9591369414e4a088fb169214ac5f845e38922178c24650499fce17a2823ccd50ce6299a822c4c112892576049913112b9321600b8c84a087166c763417b81a205ea656c3b3056e32b2093c02f003a049a820c0550b721cf20fbc1f7040600ca0bdc479093205ea81ec4bb0a3a161a81dce49210e061a81bc23b03c60a4a154c2ad05523c926a3c66b0cc619c433b8e868f57351c3d5480f8cfe203a347c68f155d3fa60818113006537262338dc89843033c61044c9893e132202bc5a700ad34462508d108ccf197c3334c978d8a325a3c1c49b0f052cfe30c8b3e9ec7058403b40afa20602ba5e3c14d178d3876308848c80e303340384e1b85de2e82652c0371949385e0a88bc0803f00ac00f49f58c2627d2662c1a11ec522260cd8260894f129c44442e18c260b82141c49f050520760678cc48a4f0c2440e44358d6610d200fc017003d0c562938314991318446444d718b7e1242638c0db14e9108e06d84228dbb01448454133823e048c0298ca08263068c099400da25a1b640068130874309dc638434180b606a41d040078682001c73d4341839e10cc88486e1007a1b547038011049e3dea003c1cf08661cb48c585c906823ea436c873b055e07bc10a86dd1f76121c0038f7b04a6035c31d8e1d00851b760e784330e5a462c2e486dd20b6381a384c04f07c2121c20c40078b9220d488486e10e12001c36a8d708e13172441a872d23161c246b8c24f1c0d0afe15f8ae089530abc25448478cd2211a58dcd711636111c221843f1c3535c66b88e17089a11247124e179fd2113c70b442d885a3ec27f6c5350cdb1b0c2c746678cce19d43368f528c431b147f642cb8596188431f50338c262ba2815d01b002540a60978ed08f3319f43cc422f845e07b2811c5bf065d407611689fa992f1a4464b501b8c321fc2413c67d104d3bce30c8ae88677146c19d4c758c2640ba5d6c67f18e91ff630b82e70ff91c863648ef284333d7c73e82771efd04ae6268c550c3e314a007c0cd006e01bc370870521f601e402c81ab094e04ac27e90c3001e04d410c84308023073c02e827b007a01e439280110d5e191c18081f2895312a42e4872091d704445c44281811a0a023f7c6cb1a5d1f3628b87ee8187030c3e68b3311d614645d6501789de3faa660c07d1981378e0298de2a01b038c0e54ffd825e05227fac3b11f393fbe12982c104610d661ac88689fdb0dac5bcc32b0cd617624acc9a70a3a14444d8416382c62ce41fd8b7880cf019c4ac4e199c3611e470c4ec587023b127f5c05318fa106a044c08904ee1eda7f3c3eb20b93ef600d802d02413e4605d81c29f0b045c08287868f03014c3c04f73865233827b6c39f15f93dae12b893288530dbc65740b9860e10a405c4f6381b622827a9c3eb086d3d3e018826e9e9b37b47bc844b1ee92b76309820315b93d2e02883549e8b080455d4f3f8c320a6a793c63d21ba11dc3ec4f23805e007408f4f1f810e12bc0644f158d760f4a77fc56918093be612b84271ead3bd6152871e9de70bbc1e94ee9821617f2515c6c51b1628aa76cc079053e09dc8634ed58d6642841d94ec78c2e16ea761c6c91a5d1d5607387549d83)) (q (ReplayFast.packedGroup 6 0x2da46278c2b09823efa5fbc4291b3524d66f28c008853057c21447359c0e11047d9442986d2326c33581110c421b140a281bb0852090c11a824903f2028c7bd91011e6a381c73d8735126a3d6a3f9cb1d17ee1fcc283836b0d8a17642f78c118cca28a25fbcb1d0a02314a5e6c0531bc600bc0904bb38b6e16d43cac79506551406628850116d52e56349830706aa0dac11a90d4950b1df41f84a679b462a12280c50114cd2a1610e8b7e94cf354c616420d90a6083456248f185ce432c1008f890f09138627086550b551406362836b11e218846b285d90d2228a42808b6a94530dac36285d90cd2188484684f11a5e16e43c6850503f20d84203861a8a030144090802f086e3ecc2fc824908361402478c36b0a6a273c0a085f914ce10545148a85166e23c45e68b7707f63aba533c5f306d614d44e781410d8a28a45428b37176623c45ea8cbd084e42a475885bf086e12240e0907a945317e484a8b4510522fda508cb9517ee28445ac49cf86d60d54411c3070d26208c0768a1493973bbc87e8e1c8fa71f4c777498789a6273c1f0856285e3333c3c389ca8303060401942e19e7e1efc6ba894d03ba021402a83e1000628a4505889c82270bc405282e08207124c5338103022630423c8c791041a214c1958111130d00963f580250d4143b629e8f34a1a316ac32a84e49c83184c04280811c820a5a862c36d218a19c465750a38412428a12fc25f0c9943163408613217a08041758caf00c2044414d82f1014941ee886848ea09b09841cc4ed980620bac0fb861321a1261e2048986939f134c4e7879a9a8f413400a4ce78232041c6084ba99aea27dc4a642f18c2602ec1788d4705292bb65ea8b7714a22cda54ec62d1f8d2a462a28d628bcf0bac3098a7c8737179c1cd4a7d852a0a6c2a58ba88b3f299c249859e94572a7c54d8a9d0b9a2a424dac43707d213c24d1c30914f9267635990c490bb1ebc42e49838d8e1932347c6870d1d0e8606683a0927313b4876438b8d8a24e214cc38b20f5039635b829b01ca0a621afc35f145503ae01b80ea92bf033c76c4631896a18c2411c30715d90b26640882281130b240444719834e1c62345c95f19cd036606980d88a5314a44c1460b92be182a2e6c68b0b99084610891128a03140470347b18d8e1ec2294c9a3133a14a44da4ac580a61e12282c367023a432c1738ac50a09435e334904891f314bc28b88f8a13f184c5d650638b7e1232115c22b05be094a829c24d1e7d0ba630c809905d13fde04f805309293e7e1fd8b769f13012c022903704a5141617383670402046c08e8505206e036c0524ecf85362b5c14c4b939a563cfc56bc2df04e12b16100833903c61416657820104a6209412c85050176351a530cff31f1218ec7fb48dd9a4611b409490d6883b014c20e46258c4a05f23c0c3fd07f62372286c50d1e8a144a286c5ed0a19064e3f581928d130ff41fd8ac48c9f1a043c0450d8d121a54183822d06ae0d2c1ce8f9f14c20d5449d811503de14343274a61860e1a541ab822d06960d3c56b85c122a2298256bc3570d2a08b4183834b15ae02fe05f8ece95af0d5c0fc83070d2a08b41a58ed50272044408686810172224c3c38b9307d224dc84f85e88a1b2b5c2864f9f8d120c1c34a8357138708b486a468994ca270c3444ad78a2e148c5dc49c392561a6c28b8523022a2ee2344ca650d42145c29788fc8c9f193c34d86530d0e2b5c4e1838517ed194634d86510d1222f48318a8a91e32ecc09788f098b30db44c38c5889af0d9c33b84d71ce313540cc451392561a72113c2270a252b565ee8ad5161617144df4c59971200b40cc4a7d86da414a28fc5570cf1144e13281ec804b009428f851285030b3c14045138a2629f2584cead028e37f23c1cf9b1f2e3ab47ca8e710f063e7a56ecf9b1f323e7c76e87191ce12a0604d8adc91cf2b3c5408bcd136e17145844185830a239a307c60f0cfa31623acc75922270cac08b8986a21f0ed418485c115c20e4a886c01d01450efe1df8294a217036c14b5107881644161858360a2070fe45cd50ff91aa048287dc4d7041543e626d855ca1ef082455d50f58c2e40ba879c1b90245082e10581fb006543b60798a2ea127185c849459f8b3a167c1b050e9815e02520b2c1650129439e5098014877f0efc14b50e58ad230a2871c0bd0391438684188d4a1671acc85950db831a178a2f5c3a70bd5435e3cd84af1a47134c69150d5a3260d3a046c96313be02345cd50d38cfe1ac4269867882cb059405750d184ca0a521d6c3ad01910d8608e83609fd3434427884071fd1434626a8fe886c3042401940b98d2a08b41b081390d02044405c4139862604e249dc3a706b624ea754c2a31d51433e076834ea19b0c2483482070e162c8e077812093b7276c59150cb86120d9c65750b5a16a0712561c2e7175237ba558ca6516e114362868b3c94bf2b0c5588a5e9edb0ec45388f9d15632b0c7b68ab095872b0c1cf8a70a18f346c13750c5a066004a28ac5151ff92996532869c90b7216c0994e7781760722739c0bd038536ae8628da79b4e11e423b8e729b4f3e9423e8e768f2f369c3cb847708fa36aa862ce791f7211ec7d34a3d912a28f228dcb5d11a2146c5a150c392fa0d3a560cac1069a2832433c8671419412633986772091219e0f889a49063) (q (ReplayFast.packedGroup 6 0x3d72067c0210bde29545a38dc51c4e36bc6fc8dbb1c6e033c15084a6968f11147d94a559f1e38c476890011dda403c1508a55094d2d065a08ddb089a3d025a0c44f0892375259cd013174e2f7c41e8c2e89f33ecc27c8e0681ff3cbc2228f32804329647e2400fa0b6003c07f8fbd06aa00843648367163b0bcc2f889b68e17373c79084451e390da6029841a81ff003c67e83670e16003c01082010bf60da4364863907a641bc2fb85f1040e08d48668129163a184420a831507720484013802f01e610dc58d8ab1065a0eac4e981c118f203242b880fe93a7417c2bc855f14b2274a58ec021001e0c542a48ec28e3b234446688cb1b262322385c00f004217ec2a0436985e6008216eccdf1f1d003e0ad836900421b2417985f1001e0d5419581bb861626da007c0210bf606fc4a985f1001e248c5b8400f80420c9c0808111171e07e42fd81bf0a7a254c2a485f10bee1a040078129074e1a5c3278a671635003e01086e5064e04440dd820101462e3c83782350bf606fc29e89530be217dc1798369028a18e41dc870b163a340c16285ef1636106c20a8dc90e3a0b7419689d31c0e3adc7d9800f1cf52c76179863907722fda578cddd1e86112c7a4497192a63412157c2a7055e37aa328d075087117be6ee8f47088a3d22280cf771eea11046f642bb97b60fe45d1402180422bc41aa82bb0bde194415d80210bde140215dc1bf15e20d5401082bb02be18844b84a838c2e2a0a578c3b9063600841048b388ca31944629497192e22c74600496992d22bc41c38c1896732ae45a84957892a10ba012c02f003a0482010c0210d32009418a8ab90a1a2d044ab4acf81760712566c61508122132012c021159a06fc1b4886900492b36104802115731a6428685fc80430ee401044598d2a1162552c30715131a5486a4a85937a1f6c4ee4a8382221704340879121260a5405280bb1d0d29ae2ed8a6787d641447f34a59969e41b45aa40ff967a2d7c59780ff169d28a66fd86031bc1278e6f48e390c0638ba4e7cdd11bb1270e22584411d9526de7f783d292372a142b24905a16a0f4a477ce351c5a180c6f341af804204ec1b381ae898b186c48d848e88e713ec239843d0989220e08e8258835f416c47786cb016a34bc4418bb31c0e3efc2fe8445035e3eca441c8ef0d9602d469781150a0a1a04277842d0b7e33b4247861b041242bc2f684eb0b8219ac68190c7025626c4705844b1f5910b621688831a923812477c11511de23ee482852b0a2223ea482c9050a322fc24d8cfc31f72180c7ac490b89ae13c42038109033344140cc45c38b8638142218e008b87111c2e148ef86ce04542a18b370b7a04540d78fb309f2381c41282490482093c73d8f071e6a3dec456c1cf002236120d7c1150a0a35942df85d70bb63eec7e386031eb6021434088ad09ae19e418490c6827704541b586c50276141c60885d8827706bc09d88ee91e320245b748ef835e17cc3168115172a2dbc4048b4b06d6050475d905f043a3f2421c84fd1f6d06be1b581150a6a3594514413b8d8a0dac09d86210bb21a4431682491f8e08d41218e071a0a3efc79a8f7b0baa12247d9413b827604542f9862d172a1e3447781ae91a7187c5ff41af822a0dac5ca85f30d8a234c1e9905f087217cc1b581ae91df135c08a85050bf20dac35983090b821c2c10381f909de09841b0864b0c36119c2ae848f031a028a469c115216906be12784ef0f76354c0d745cd97da30c209dcc05022a1b141b5813b0bfe0f4a09dc5f30c5a0dac35285cd027600222e6c1150a0a17e42f9836b0d022e543c684d70b9a0c242e0870b0cf207e453382608b9b436408a814120ea10e42e68916915f19d41f848ad8b42168c1b045cd915a04bc7538eb1084e1732456ca59154a3be44c245cda292278a010cbb50fee008464d83670042150459b85ed0b9a1cd61838695138517360a08eb70e6a17345db812f15111cd645788f28b9b17340978bfa8b9b1f6c55043518e6a3ea2010c5f30b9a242c1b589cf028218b44048ebb10120dac2fc88f1219a00841a8812f16862ae470f899a86a325ec1a88a6a8043234c456802111a117362e6890a915f1f6c48745cd8bf2173484a87db17f917361b588f1219a17cc4e78141115e26c4477812f0b9926c63168c6d1d7522be1b588f1219a22ba477cacd06d617cc4788bb11ed626c245fcacf04ae26da2e6c5cd150522be45f836b0be623c44778f6b115d242e48588d7168e350459c490b97c2242c2fc87db17f1242e5f08d410bf21f6c4854c9b9692425459d4bb5837e2ed25fdc7db17f5313e12b89bc976b2ed46278b710bda2f8c64bc7db1885314625d8ba6989f0da429e8953166d2ed61b4815f192e18b40ad8bb5035e3f1c7058b55089a111c7d684891f6d2ed61b486c502be188464b862d176a313c4048fc702220da40dd82010486028c4ac910120de0862627c4c11f7e14742888bb8976b18840ad811116de0da40a28bb503760804121823501462fda5dac51d0a222ed25fbcfc71c0e3dec79a8e7b055e034c6c7881097db3bfc60e4883910610f46ff4b69a0ea15e25a8c42914912d161958051207d2cde0958a9c963b42545ed4429963a1fcc08a8429022a06fc15dc2bb168a2cdc2848b5085770aec678850b17d90aee15d8bc288530da45fb8429037e) (ReplayFast.packedGroup 6 0x2c5c100861a84673b446718dba83eb07d4007836704660d542dc84090a06444a1aac021001e07d41b381b1037223ec11985fd0e6a014c3c6890b0e7a13e4558433b950a27a2119c00f03620d9c0dc88fb03ea014c0108681094a046c2da85b9082e0f7c2f682330676232c84a88cc867715240c7870b027638c4662886b1d221d94164423383ea014c007811b082e0f7c0d8835520ee04fc4c981b9004223ec2a4818f07721a0418d8cc510d6359c12982310a960a7443a8233098e266c19d897a84671c2c16482330e3e076c6d742c99bf23e3c2228f8c846738c443d8f7083eb11a487b8469001e0d9c4298233042216740fa86bb041216ea0fac00f023606e44a9854908d2135c234800f06ce214c1198211003a00c408d81b912a6169c28282090bda21344db82c9197208ec7038fbf1e0e3d6c73d8f3504f207d2282c00f06ce046c0dc897089af185469744c7969229bc0dd902883db1a040828117064a3f9c53380c704da07b2262ca65216d11a6007811b03620c5401085fd06ce1cd46828ab083772db459684bf16a5008600781b1004217ec0dd40218042003c23486c906d617642fa8665162a129608d841488d3003c08d800f0bee008436481b1062a10542a490c08043008400781b1023606e429f41bb801e06e42a14021804216fc3648367001e046c0d881b901861524697861114f634145c740218d920d9c007811b036206e406185491a5e19241e986110c8641fc30781bb0bf6003c08d81b9163606d40098a0501862ac48c983ab020a29ec5b588330e3a224c11a80c9000a008423489e283771b2400781b102360d5431083150a9234bc324836720d217c40dd400f86ce003a214c80f083105f641a817d05423e4a1dbc8d7119212fc467430589aa0d82057ce0f087a3842007c00f022a02bc06f888285c7256c1d382af81ea0d220edc44f088a3a3a0d7c5c309f104ee4718903097a237a057c00f0a0a04ec36580af06aa0cac119867106161fbc1b081af080e441c58e861a835f04ec057832b0ce21fbc0ed82530c920b8c0d78e9d02761414057800f0656076c12981af0b7e19c43f7864919da19dc27885350cea19ac2f485fd0b3e10b44788b2f1f5a39f423e8fc2835f076c057825305c604ec007832b0ce21fbc3248505023a33b433b84f10a0e0d54119830b06c217041378675022a0ee41f884c50c6217b40d786a10fe506be24789b11b4e2cbc49181ae83ff123c4e941db827602bc2e083550d9608ec1e982c1076d02be007813b0a0a1a040ed81ff0466081c0fc8d3505e607041b080a3015e0abc2fd85f1064e1a5c39940ff81fe374a157c13b001e14140ff823309ae13c429a8ab103b607fc00785050466135c09d84f10be214d434b82ae85b70e044a38ac9135a2e1c12b816f1d290abe007813b064e14140ed81ff04660bcc34081f91a6a081c0e080a3015e0d841f5842c842f0c144e1821683ff076c31c81ef001e04ec3658505022a1a047a58307021233b40ff83f309da13bc65d82db0b721d8420c8c850592000c69a82f303820f941ef8cb7030e1b941d580af0cf203245d68683068a125c3218429055e16c428d42af999a0abc002869b11b110a621484a511f2196c60044a5999a2d1c157cdc51bd236bc6fc82af1b7510a62e18b4713c50b6e308882f0fa507fe0078307022a1a040ff84f10cd219bc3398235138107fe09d800f03b634d428286cb19da0bcc0578bad0b12042410d81f90592045439a85350a0e0c1c19683b90c8608d41a7868303fe1a6c5b842af8346257a0ffc4010c7215f452a81ff092e129421c87ba83ff07fc6d58ba483ff07fc7a689b10f4e112c3678f5483ff23bc3cb89cf055e07fc06b82db0e7e131a0ffca291be9076e282800f03b610a411981ff0a0a10a4119800f0276076c02a84ef03f207044858361014a186c1f087ef012a0f24057442983b616e400781db027613bc3658cbb022a10a20edc00f027614143ca84f103b6135c119cc810465076e36584f10cd21354339866f19420c9c084811d022a1a044e081db0f790b26135826f0176031c1644795801e04ec2828ced0412045429a8795064e042408e86810bfa07e41218ba7085a2ac23cac209085317f411a8aa48277003c08a813b06aa0cac2e0867108523b0c3648649120910a6007813b06560c2c08e850506aa1704119836104de19c408a8681085213bc1f09107080e1884691861b015623ec55c879510d621d23cac9d1131e275c4e48b07124d10a609d84290f2a003a4e9cdab14f1085e10b8db68277003c08a8bb1172a150c47d813b156204540e280b703f20d841ef84f8827708d409d800f03f2045469a81c5016e0d845d883df005e135c5ca854311f6141483782f30c720ee41968cb7030e13e44e94b47968e3efa5d8c00f022a071405b84d7172a33ea010c575163600825cac5fb02772ec409d8b94976314342148ba316e2003c08a8429174623ec28681ae91f723ec6344ba78b7e43a453541ff83fe102c1b04505801e04542824429801e04542a1813b8d32003c1dc813b0851238e25d84c111c52e8e362908091f7250447d41af877206bc2144b95841217f25c7cdab165d00165a88b8f028e3ac471f80051d752e3e73d8fb3000a3f1a5a8cf35028e3a82592ce69164a033473c4a558b7e10b2253cf0904f2)))) (q (q (ReplayFast.packedGroup 6 0x18f61fe90d0811b03142fc808d16be03142fc808d188217cc6128607898218f4103c5b7187d02360338795018a001404685f30c5a0ec430381ef03f2081c3e985750cb6297c3d3ca5911e23f9232dccb117b21f6c6244607800a019c3ca808d0a0e0cac08081110616196c234882909c6347c50d446995aa2a2a046c0c50bf21e5400283b1082a11a40f7808d0bf617cc31682dd0c0e310461288e7173620f425f88f11fbd181e30386499a622daa303c5ad196216546138aed207a2e72046c0c50bf603142838469110a07bc2fc8795000a0ec43d387bb0c5a181c62088e71876284430f808d1d09181e31687a7082a0ec432488f116d63f7c7e985950c0e2cba3d3ca5f131219262d685950b6220a47cf4469818a17e43ca8415000a0ec403386810656044433b867105f219ac05590c70bf6200c2f982dd100a11a46208c2509823c3c7ee8e811eca09e44ac44698f4e11a4324905715da2f841c2904515a1201631688f1134e3c4c7b482791d0919263d3851d08d330c423486491cfe1f247e787d908f22e723d3cf111d063d9c3d38fd09007031419585fb0ce217e434086a9146d1fce33a86770b7e246c21b42dd85ba297a3ddc5f301891c8e2d88cb11009192639184690f922e2a1b3cd7d17b50c0e5728aa1187a0c0c3dd4193988616c46588802818b064c103820903f207bc002879500ce2ac406289d50c920d9c3e9c65b1b92009c5c4436786ce310c6b78be28c93064c0fc826f018a00144ea879504122ac41d884150fa6254c15dcfd105763d9a062c6490be203143ca90a68c9300140c9820915621e5410381f903de0ec4033851313aa315413787f30202196c32483668fe710548098fcf1eca0aee15d869b0ffe22fa294c12b0c5a26cc7b441938fde0cac18582f900ce044408080050f2a0ec43f985f71562064c4ea826f041a14a432d83670f76254c4144529882a02ac3ff8f0d1cfe3f442948f608fff0fe41fe8b988d370fec1fe8b7a832717c406281930d351fce3f7832b06160be4033811102021e5400283b10a2627543ff8c5504de2dc43f9865b0bda2b341b3812b0c5a2e247b487d504ae20523ffc00513aa0ec45588c5504de08343f9865b192e0d9a3f9c0ab20263c3c7ee8e811eca14a613c85288fdf057c03347d38f2a14f23ddcae5070a2772106c20d13791e5e80981ba8f2b045403341e98c5a07a23c2cb091f39019e82d80668cdf23c47d046318bde0b247e38e071f7e17547d945ab9b5610b4597406780ce0c2465780051f22443a033c00500ce02dc0e141998d861762033c19900ce00141d885ab0bf217dc2f685130c5a275409583151fc516ae0338025000a06641b485ab0be610dc31887f71fe918c652f87f706a116ae002806703320ec4297c3150a2627547ce43c19fb63d9c3018fe2841b2f6c1c28ad28333019c00287950a0e06646578201041a19dc3388785158a00740258e730b1216344c590a90abe05c428986310be610dc5c783b105ba00821cfc51313a9066603381990bf22f347de80051f221e542f982310bf239cc1d88ced06d61a041cf8061091e40e46d18253040e1a9487f439f800a1e542c68e730d020ec4676836b0d7e17ec2fc861a861b123c835802085bb26244c885930b5629441fe868914e60e7c57f42db93aa07a60958fa083331504033c00507621e540cc8caf040219dc08e81e909e2019c0ff8ab105b614843e942db87621f4c4ea892b0a5e1a6a0ffc6c316f107a60cc8caf061a19c433b80050f2a14d42778e73030e16242c6855f21523314289842f1b561e5c4a3419983fe1e5400283b10212047416d84f103320b7420c87bb07c202540f4851307622ac433789d51f3a14641e08f988fa7170c3decfdd1c2611147eb42dda20e2bba16dc6771ce10666203819883ff1e5429a80050762042427584ef028239cc7c881870b1233b42c6836b0abe144c13689d503fe1e6410485ed20720cac16e825283ff144c55880210b7e07fc24782db0cdd1eee44a8d228f4f09e42634797959242645c34795800a071a057c0af1c251e363408077104a038405d84f88ecb092458d468d96e22d943468a7083130624497473f9c2611047eb471d85ee35b2341cd311962311a337c91311fe230448688e51a7622ca32dcdc9140e00ca328cd310b62206c65883ff17a919266988c428c6336ac5bd8d1f170d086610c89f08c4306ac77342db98a60b6c6d5812f1705167e2ba859e8c1f18b412180088beb262c2a8459d8aea16722dbc61f187515462a8855e8b3f14147e2459d8b9a3f1228dc9f112de1ffc5d5421982560862282cc33183e15a460344f99d0e0a4a26bc087010236ac41040a981522cca263c3fb07fa26a2234c3fb07fa2dca1b5c6b10d6e0254663895686cf25a455443558bba094a16ec30b046107d65a08af083b7076c74840cf819e07d4226844f1f0d07d66fb84491be1033e16e8df8815f3f742258fd080430084057844108963f52010cfcf1c1a11147e5400f805e106a002d05b001e06e400781b1000a046c29f400583ea0dac36286210bb2199400285b70c95001600781f506d606e40d886c50bb2046c0618669197605043108ba300421a0411a824307a6066c0d08355205618b43288b690abe033c27c8a59000a38da1aac1f50d8a0dac2ec86650c420084121868107a6) (ReplayFast.packedGroup 6 0x2ce47ee41bb961a2b64290850f0519010e0558067070e13342fc84a500ce02ac1c384cd0bf2010c08d838906560bdc0f78249163606ea1c4c677115d028e1d888f101463f7c7e98f69167a2d7c1c48477156e265a266c0050a260ec44ea812b023604342a284ff1fc50e1e2f985a10bda1332051ca5f070d010e05580a30be6019c1f0811b07da00141d88043195e080408686710cd61e34061853f1636297c4788fe2808702ac05185f30bf2019c1f0811b08a600c4002826f05ee010c0458387876223c459e8b5f21ba3f4c1ff8b288087019c08d8005118e297c58d824f0492010c1b3887483770e1c5af40a387c20fbc03380ab000a144c4ea83b1014604ac7ec8fdf1fa610f40dd44cd894a028a262cb0d15b235042904367821a030a17bc067023642ec03340a3823617b455880a30bd2043412085451635028e335832b0a7a028a055c067000a02ac174c759021a255215cc201021a179a055c0ab057212d42f984388573019c055811b07d20a0400283b10a26275415c82068503021c1f3875881570a042fd8067021a019c00280ab0a26046c4ea82810c220ec42a284ff1ae61914697428180ce00146658a18815702ac2fd8280857342842ae428d961a41e456c4281815617cc3164239817602f431a40a3894a028a055c067021a019c2a180ab023617dc20a808b156107ce15c82f6832b2c443c288bc815700140338543023613fc7b680ab199601da055c00507620e7c3de40a38eca2ac2045d05b1635019e03381950471019e0f980ab08ea022c6408067134600bc1848111000a08e4859818909b215743f781bd051a42f400281bd014615f42e08115050217cc124823504860ba447886310616142c60288d318050c2e5f08c6d17b90ba6174830b16d62d9457e89a70b0a2dba185c30b0886113c715430b9c6a111c80242e9a022402471c8e9314ae111401b874c8503144c2e081ef21460454140428d8e5e20c41c9428198860a345b8423983e6022c6408067134642f4002802f0612062426c855d0af2031c88741f38156022c6408067134600bc184800508ce0622055c2390156065604583090d661a04640806713460fac01780050bb6065434b86c3087224740c441958a761a5a055c067015617ec04590a3022a17042f88249082a0c2a055c0670116428c08a8415047217040f78249015614ec2f983028157022c2e0824900ce428c08a8415217a044405581ef1902268c01780310612001434085fd032a07cc53289a512862cb457d828116d90656283841505d210b45328194847308e42fd808b1902019c4d18309047217c485181150b821acc340824906ce1a5c1f543678d1a105429e8b1a861710b4346419596ba065427342e9882a10b459d902114c508e6033808b047200142e090a304920ba4871843885d3045420a85c103de0ba4181cb1b167a0c0c32a84e516be32c41ff8b26860716b45af42e9822a17040f78507082a0ba421684e30caa13342d68b4285d3105421689db0b0e2cca11cc5f30116320403389a3214642f408880ab005e00c42e0811506121a0420a853d12a602340f9c24904862e9c58d408d882a1312045c067011a022c08882010f22185c1818caf061619ac338867715ae2a0a045c067011a080404581f304720ba400281c886ab0ff44c487c9132108e6033808d0402022c657830b02221fbc5bc86bb060609c405d80c7114215ba115ce151fa6112c7ef41f38a7607fa0e8c6a91a5d044e4c48b0d14be42144c8408b80ce02341008115195e19c408990a90222377c62c8dc90a26310c5588be307fa022a089c113011a019c862808d00ce045400283b1082a2ac40628513041a17f4657830b0cd619c433b820102220514340831b0b7a07cc0e88f0c83e707cc1aa84f883e7056c11541d184e60b7c6da82711cfe3d8401e81d103e61c6c35791090dc61e944088f3b047238321aac7a306aa0082181cdbd0529044e0468067022a32bc18580050762044408987d315620c0c00280c48607144c103c53d12a615d42828fe0818b262458680c51051044e033808d04020454657830b000a0ec408885130226275420a8ab1040e083634d87ff17a1081e7e7815f1671023604685fb0bee0832046c067000a04441038513011a17e41048acd13aa0cac62c82f9113620541c287d4811b019c0468115000a0c0c1b3853b03fe07bc1c3852316ae2d6455e899f1ed62d6a291ca2b163230fc57385c513bd0e1e69885b10b5a2dac1fe859317a90d9e0028513025627c462a88ab16410c0e2f9820d800a019c28989d50606045428989d5156208340f7828d9a6224d45ed420d86560be431e820c840f00141d882070bf20824195830b0a2609bc4ea85ed0a51081e0468207051a0d9c36186810c3632421b3c00513122a8c4b18ae7070e303a146c2070447310c3f58aa2840f088c103808d051a07fc0f78722851b17f4111c067022a00142f9851313aa2ac434d8d7906560be4868820c840f019c04681150a0e14ec55885130d361f641b3408b81161392062c9d50a46088a046c0c50bf603142fc828d16be1e5406285f9051a31040028989011a17cc31683b1184a239c28e82071fc50a3606280050be618b41d8865b14be23c414681ef0c910a3614686810656269c78986770cd6431c5b789311ed1196e3ca800508d2)) (q (ReplayFast.packedGroup 6 0x1a0418d80cf0062089c05784ed0f1217442ed8b7101d633b401e40eb9232146460340cf860a38641b040c5819e2ac40dd83150189033e7de83250d021acc0be8ab101d608340dd81f5019e2c6c15085d30bae176c66e90ff0cf2012c26581ff03122434479875f11c907fe7f98f191d16298440e8ff081d72ac40dd80ea831314945f140eb8d662c6c2e985db01d643fc46a86bb0c32012c2c789370586123a0beca650f9a1a82075d06316350236010836f0bfa0084128808c815f0c24084800503fd0236010836f000a1b341b68681049a091c11f808d045602bc80d86cd0d0216f411580af20563ef418486cd205606ec01284ff0a8a15242898937164603bc02580eb02fa32fc43a833b134905f61c98e831e7a3e0c788826b0022073c103817c81d724dc366902b073a2ac41c9826b018e062458d848f0ab61c5a057c4ff0a8a152436683b11562071c0c78d2f0a26275479e8f831e22384c0758e83091602ba115c11b038d07fe6508188811b00841b7836d03fe13fc2a28415011a1a8459c820d1fe503161d880c5015d07fe08d81db804200141b681c6807b1c2c16485ef039e05f439286af03b600f412241db83b636ba0f4cb7f1291074646590bf11a106ee01283688227144c4f8851318a62be459085c5155d028e08e8b6680cf028c033873e81473f2c70684471fa1019e226843f1c1d010e572825713b9008634080670086008405187b10a4d028e033800500861a0401081b30d8e0ec4051861100c21fe464880950eb217ec1f0811b0a82272a060c3eb20a223da051c04300ce00840608209040206cc50280050bf60ec428989d50236028a060c0050762019c02186810042144c0d986c70656046c33b86710cd618bc03087990bf6431c4ea80a3882a2ac42a0831505750086010830900ce001437e402180ce010c08987590052005c43c81b30236030405b80050a260ec4051824b00ee07a42fc8425083606ec0ff81d10042135a0ffc7730c3507a64ea83b103d1044e00280a3051a17e4021811300ce043408d81bb005e050c01883b1045609cc657820103a207fc20a81a1033616243f9878284570a342fc80430d021b0c0898c9100ce136430d84670455044e0218067036600141d8804300ce0a34361905b014617e4089811b03760f7434082810efa0fac352858e8503019c021828d022600141d8905b014617e4657811b065606ec1ee84250c36090c018826f0c5a08d4163802f027e0a0445e82b90fee2c4215cc5f920b60f7408d86a50c9e18b4010866e850300ac3c2858916c2118c25c41138086019c146905b023600bc09f85f90062028c00283b1064e0a040e88f4f215606dc38e80c70af6044c0c781a1100a0c341f082b88503010c14686c30cd617640338671084a046c017813f0bf20014262861b0342066c2c48273082a00141d8818f0f060a0415cca5d1d5a3b740738adc851b028c31680050a260ec416d41bb961a262452f83fd03750a160d0829a8457066c2b140a380ce00141e380a2840f031c31982f48147019c02181b30145065628988a88157144c55740a380ce17cc002811b07621504297404380ce010c1848caf0025022e06383b48087019c00282e9008617ec2f885f70a26022c1f982071885022e02182850c22019c01880a3000a02ac1378513011617dc2fd8ab10be20ec408d8c4304562f8c1fe848d07ce3f2c01081950b92090479d422b9fa63da41fe822a850b019c02185f70bf62ac42f885130236310c34d82078f9206563ec8c46814717c415c408b800a17ec1cf40438086028c0458409032a02ac03380a30236081c00283b11f4223c41858367105108ae5ed8c4f15a5022e03380ab014613342fc808b032b3104612860716bd022e103800507623e5404583e900ce0a0405580a30086046c103803103a200141d8877d0aba11a41fe87a6811700141d880670236081c017808b07120cac0868249046a04fc29f80c30329022e0518043040e119c05580050762019c2ba87a70236043429f808a840f0014033851313aa297c2fc89890146046c1aa8b0c83a308045c940a3808617b403380050156144c1d885f315622754051828107be29a408d89530a7a3d3c62183c11fa20ff45ed40a3800a019c05580430a2617cc4ea8ab10d9a0ec434080a302360f8404a90271e9e31544a9853d07823f742608c2a814717cc2d0801d005600c408d80a307e2136c10340a38be6119c103404380ce02ac02183df02360a3400283b107d213342fc80a305ba07441408095021a0804657866b0f1a17e408d853f16be02bc5e98525121d0746002806700860fa41ef811b01560a0414684cd0bf2028c08682dd076202541008caf0cd61e34139803103a22de435d8a7d1d9e08ec142866f07be0ec411581f506160ff43ed8f610f921c020e8c2dd0762141c33783b1045620a418540a380ce010c14083df02360a341f4803104de074400283b100ce02ac26685f902360b7405181ef049219445af8c2511ce147405740a38762046c195810d05f2028c17b8c41184a13047ee851d11cd028e1d880a312e6201217bc2f71fa63f3c7e88fcd1ec204ec29586030a4a2f0a0e8c0670156010c140811b051a001426685f90c360ec404a81d085ef0ff434483fb098e0e145bb428d87be00141d885f312a614f4558851313aa) (q (ReplayFast.packedGroup 6 0xd52135c5a7164e0ffc135435d8c22032464485e286b3212427843578f2e30bc6288b6c845708ac0194355949207c44f5434b8fb216c43e48a4903e2278219dc34b06760d2c6588355135a0fec4d2434b86961f244f2435583e216a450b87d114190d4e2698550869732cc3e48a4286772d8c1fd8b9e866708b44d5432b80a2084a193c829141d0bc618782f0864b19fc10181ef0b5a164462e430d84ca008a0f1c9f303c60d2a183c24f04923cfa182c22d0d2a40744589190860708d40f18e1a85ef34c452442018342066c4ad820085eb00b4188822513d90ba614a81e304a50b7e8e8807485bb05fc1cc42db961a3e5a164d16f19490b1e0ee8252812f025c12c42c5858a188474b42c58346069c75c42bb81ae034c70242b9945e1252157c0510eb6047a146c76117190a060108e6d1c7a1a72135c3fb1669095e47088ed07f223420e8c78103a1092e791843708e212e2122c59709e22fbc08f422f886e10b2115c0291db10036199800c82a3168c0a8422789aa3862111d0ef2075085e0108750841b012c72b420999e641f2103c0851319080611a9036801b0ab400641ff8fb21f2462441f98d9226720fac3ff07f62cf20f6c42d09ad07ae4fb90f883c30c3c1a9839483b7031c1d941bb89a617d20cac4890a6e12e20c9c5ed109d06262cb888a82370d7408d40bf89a602fc86940eb861e0e9c65b862701d50546188822e829f0e9c4f9411b84a604560a889fa822315d47e28fb31f7e381c2228a5880130b9c004410999ce3b1a070c0e10535040679188dc818b2d5425e8b90817f39242a840b995b2297c2138990815f073c0088432804b1ccc01240a582fa3ea201ecb99181a115c61e402583c221ba010c021007a0c240128357045a1b944d5403d80420014340803d004a0c1c34a822d08b202fc76a83b30172031c1629048807b00f4010873500490086052836f004200941838693021a0d6408280c48043009408080af0236029434985fb060e0dbc2fc8021000a1a04434834f069607e40a780bf0c1e23ac3278cbb10023aaa057c025020202bc0524101814a1a4c183836f021204544f6823506b102be349836f02360402052c0af014a07bc10486831885030605b825880430444060803d015e008418390f7021a2aec08281ef03261a4c062411b846a2aea088c11b018104060108307168a0d3a060c195007a00840c485f90d260c1c34084150376044408080a503de07e40ed87e50d6a0924060830283b7029401e8021031206540dd83070d26053c50a41bb90460d620cac03d004206243498307021204544f6823501490626057803d00423d1428d417d841a4192021c043187904ee09d83b682273a4c7378daf1d223a3c2ea8e5a81fb00e436a40eb855e0e52067c51717d1031611a89ec815f143442740a595760092051c3e50b4900f61ab802580420dbc0128513007a03ac0518255132a26ca051caf920322aba02bc9410d410096010836f004a0014289805709e6080401e82eb1e7e1a04359862f0236252a02bc025040200f430982eb0536012c05781db2166029431b8982804b00f42fb8025023600f401286810d66004c010836f0446015c1b68314811b440c5af4025815e0014010836d0612028c359803d06de1a042fb851303b642cc68a8025019e13ac277869716022a6406280fd0ab2023207ecb7f1ce6253a062d04d03d60312067cf91125e03f431484f10ec209aa012c6c706121acc34080251f7a24dc2d286970a82147c2c740c584c224da046c08d07022eaa057c5f1007b00841b7851318aa0014010836f0a26031401e82090226185c05740c581d6144c010836f019e04ac6268c53115627c406282551265047612a860881d70014289802106de2c82067c5ed007903161008309000a18a41cc80bb05be0ce4149819f114102be57c8b2107762aba051c9ff125d00f6010836f007a17f2033c0c7046100f6010825101460804033803d0042046c82984148147019c01e802106da0dbc002824d048e1a04192811b06d20f8c1f084350ba2150418a85130dfa0ec47a789d50782271c4f44067807a001401080670a260804139811b0b7a0dbc18d824d047e3cfc05183b1156227541068e0d1e1a3cec7c0891f039e0a8431240a3804200f400283250df9019e01e8021064a0014289836f02360db411f8b710dfa0ec40ca89d51f0a15041ee832900ce176c0f6403d807a0084002836f06da0c942a084ef0282028c1d88ab10a2627541ee80af0ba6176c54c40a380420db401e836f0a8205042778109023a0c943598c810f0e2a642ed851301462ac2057c08d1d7a36cc2208ebe8147085c046cc070312246201ec021047e091c126808d06da0dbc0028325018a028c1d88ab1019e144c4ea803d00621d84057403d800a028c1d8802106de0db40468247047e0c9412680c5019e144c4ea83dd02122ac408e85bd0d020c6c535806709da174401e40cf95620ec408e81090d02144c4ea81950f0e033c01883dd015e13b433c85db01d61ef2057c0671ce64172051c00500420dbc1b6808d049a091c11f80c5064a05f40518761015d028e289811d0212320435985bd0d020c6c18280a314d6174401e8ab0831304bc557403d98e203ac01e417d800a00841b7836d011a0934123823f064a0314289811d021232043c386b30b7a) (ReplayFast.packedGroup 6 0x407c11682291172331421c84f9061e1ccc096c42d030102a6080823b046a3cfc0e3409d813a04041168241025a14fc06180a9082a3efc2348d05027635044ed409d845a17f434982250202090411d8235025a14fc06185d91e0e381c7bd86bb01a600e40e3818f086a31f47f58351134e01cc4dc84550dc2179404e819f02a60dec1a18ee502ee3ada096c225025a407c08c814e825b04b4009814e825b08b42fe818b0c3604b40b78193194105be4c58986825b08b433f85fd0d26053c0b7862d0452089413482410aea060408c8033032a10b464a83eb18ce04b20cac489202e170c08841938d5220ba0c5c229044a09a411685fd0d2608d4120867f0202053c08c816f0066101c1aa84070aea18b445c81a108720e1a0b7c313210d053e08081c6825b2924296812c820300f40c9803d029e43cc01e814f0202070403b414f8bf20d6c2a188fb0bda17dc59b410186b600f40b781010bf2116417185ed0bee06e42048d15031607ec121826f029d062e1ad85ed0bee06e468a85f905c6094c504818a82df08b401e85f902de150418a85f7109e0d6c11685f9166d05be0b7822d109d05be01e8101037205bc01e418b8c5a04ac7af8f0b032a39f20b7c35b0202116407585e50bf208b42fb823b081234540a7c62d043104062fc835b0a8623ec1f885f706ae3efa044c2e7040a3cfa030c0110f1d0136334836c8087213c095403da0b60d6c0a783c9007a1a5417a822d0112094c195820303721b944d58313023d00f682d8089029e0eac0e080c9008600f42fe83a700c2013413f84b71ddd01361e4835b04a60eac0e085fd03720e9c0268d0118f20d743be828d085a040418a8a1d0715040612280bfa326211a030c5fd03721b2c2a08589175a203c3218101049500f6120814f074e010c2fe8303029e0e9c1d580890792070402181b900c217f42f280c918f20d7478f85710502062c19d803c80c3053c1d38345067a0f2404481c10372010c1ad85410b12367c7a985fd0c72018463a8d15020243647ff818b017d053e1ad83050086053c17985fc829f022436590b0817f0d6c1dc8229046a03241408497029e05bc05f8efb1cce065613c89f082df0d1c1a940bf999a0b1405f414f8f6e27c205fcbe512be3942044c04306b6150c47d80bf031e02240a785fd0b7a1a5411682f506b63cd41d383ab07720cb41e48f7b0542088436c873b02de209467e872682df3cd47bd82a11c0e094c06982d304e6340444c8a1c829f0eac0c7835b07720bcc0da8f7b0192053c703882519fa39ec78389f50e3e05bc14f8f5a829f125c7bd86c90c720e9c6b183b9029e3d6c43b816f874e43620a7c0d300b2063c196807d0d9e0a7c5eb8f350e721cdc0ec917d0df23adc1d081a31cf60674772408986b6022477440bf99d6010c47d854306b602fc2a188fb20be087421c885b022102fe1ad869512760bd404483ab017e09c47ad40bf86b608b479a83b9065a075c36c873b0bfe071406d8f7b184239ea044c35b0609010e02181b906b610cc091404386b61a4c17a85fb0be603d4362908d0cf614fc0b783ab0086022457481b5019201dc316814f06a60d3c05f827305ce0e2412981ef052206ec7ff82f90c5a125c2ba8cd7032a0b140c0842d192a074c190852c83a73cdc7ae812d00ba074a0c0c5750c5a23c452c8fc8817f0d6c846853f036a01dc1e083808113010c0b783ab211a14fc1ad869305ea03d405f814f01120b9c82f8a8d076e0c94149408982de0f240218ceb06b60f1c129404382de0eac846853f06b61a4c17a85fb0be603d4362867b067a076412082350476088c0da80c90402078c31684971ea633341dc81810aea13ac33c85a51b46420c39990ab19da0b140218a590b9a14044bf82d101121edc5f28e50808738247be80d30085088e82f86930cf617cc0b7833d047608d407a83ab211a14fc1ad82f503c6088c546829306bd088e269822286bf17ec0b7867b211a1b141af8a36870f10b44d388f114b2129c73e4043825a010a0b7c35b070d010e7be8f5d079e3c2201ec96115ca303401e804302de3b6a0a8c26502a112e629e86cd21150a9e85081ea83a7074c1538cc0894b2a3414d44138ce6104c80f43bfa2160efa241c1f7052511a620a8beb175e2d0c41e8b808213103408444598c2e081433e87fd158645cc81741958aea06521f4c77d192a10dc1f4855c886b3254244848c88671a4c1cf44098bf217b430a840d01d63c8c3bb8437025618b41378b71180e31344d984271edd0fc6113904721f633521f3c2791ea1082e1ef820a878f1a4c17a832a87831a4c17a811904250eee4fb8490876f258c5739099181d0e7e36187e88717266c84a8998830332440c0861a87130e2c00490b886a703e484191908447088c1a9435f80423c8c1d5905f151a05c480b848e81eb0c3c1d3835e817f03d405f43878d8a362c1c2c8e912e903d63398b0501ea15420c0c4d302320d542a8840703010e0684b825286df1a4c33d836d8ce619dc4e0436781ea0d4a1aac4d30232041c01984670ac6067c247433383a21f22135c22702321f0a076c31301da0cca0f8c0190b2e19dc4f640a980420d540b1826b0b260d8405485ad06ce07c44cd89990906265a0f8c1f1059e28021aac02106a90d9e3208b2e86c307d44d741f3847207ca1aac6510fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x273479b40f78042048a065c6eb1949023e04780f91e6e222476b81a7050a02ec05e8a8d1cb201e406f8dd3006e038c7948f3301f23cdc24e8233164a0a8c14f8f2b05323c92047c0f9050a19dc2a3855f04de0a14047818f01f6061c1c88f2500fa0e3479582a901f23cdc0d6824b1e6603e479b849d046600dc734408f9e6603e479b82850466032c06d8e5900f2037c0718dd31e52016401b816f0afe3cd40ef80f71d42096c6228ed70412086c0478f2b1d521bb212dc2790e25086e142819b071903de07b821a83bf03e479b8285034e06ac0d68ed71d423cac19f8cc282df037c06d8e5901f2096c79b40f9850a19d43358d0d1a1e037c6e9816f1e5a077c0a280f916a21624277853e83bf05bc79680b7017a02ec6538f29151a396406f8dd31e66077c23a8479177a3cc20efc23300e21b8c8be8037050a19ac33b80cb017602dc6868d0f1a5a024c048827304ee3bc40c78f2503be015410b82691252102c184812682df02dc05e80bb194e3ca45468e5901be374c142866b0cee08cc79980cb1a1a343c23e816f1a5a09cc13d8ef101e2014436e821707aa169c202416f817602f45468e5901be374c05b8ca71e520a1433a866b1a1a343c0a280f916a21624148827304f609dc7788f2502de1812148cf3308fa0ae2104c2850cea19ac33b80bb1a1a09cc13b82091e490a1613780df1ba60a441538285016e02f405d8ca71e52037c6e98233052634b215fc4991e610a161428f3308ea11e423e8f31177a3cb2153c14523262d42148c285017a08da142c0bd1a1a343c14882851e5e3a9421c90d720a90a1605d80bd1e6e2a3472c82a71e620a1405d80bd151a39640718f29052602ec05e8a8d1cb2037c6e982b984660b2438342a79e66038c79480bb017a2a3472c80df1ba6127411983db08f20a9c83886f10dda456c377842b0ad2116a153c0bb052709cc13d82771de22b8479242919e6e036c72c80df04b70a4412d8f308523037c6e980371e661274119874d050b3ccc05e847508fa3cb41f0846c84ff151c40340fd9ba603f477842798c463292137c0db1cb1096e6e980371e6612746aa8233846602f412d87631e59096e799844b0497037c6e9423381be03fa111cd2d012609cc13b8ef104430afc79241099e3e2532072c6ad1f190226227874c8013002476a402f8bf20224183802e81130814829402f805e06cc2fb8503028a0224050818f04e6039408480b50972254c46140e58b7235d2017c0e5006200bc00e8ba881cb00841028233005a028430b84910442104469f8223095a12c46ba840d0cfa3cfc07283c32112163418a824d0476001a119c0a10c2e35d420682b8844706dc30b867d066232442c58a0b10ba06642b742218bee022445c80a10cfa17e4366902b204e287c1b5421f8cfe341a10eca8d13e908662dc8414841f15645c2420389de28ba09fc09d091210dc017813f04650806274841a83f7006c65141f18a8e15d20f1c119203d078634e8687169507661b1843283af24940f040c1802e03020e9c33706f106ee34e868516c9066610781fd0065065602f807f094245920c9c6b30f9e0bc20c5c01304d906067018e090a9a36fa0b7c0131409053e33183988267187c31f412d87620252031c11100c60df2088c49908ee153a076c2390395034e54b857a815313dc6dc40a58d660ec404a845307ba02e409b400f8032003a04ec439086e02f474c40978d260662039cf23086d015e02b804c80c30a84030404d80e60404196809d012e16f434a85f305ea23ec79a859f1ac601340768a8902660c3c0c780a51fd6049467081d51f5200d47838e7b02fa11d40548bc51c0d02a610f80cd1aee1c92052c597025a22da04bc09d00e6040405288fb0bfa071c2cf8d63009a0fa457580a91fd63ea40be861115820d440228096814b0274039810106de416c05285fb0d260bd406980c31f663fac7d483d71e6a0cb41a884a91539034e34981f109e2034c08389ed061e04b482d8110825b0d9c0f59091069104460ca818081a73c8c08f897d219d02762a185f300e6150c349853f0202034c0888045020e09644f680bb061e0272088c0d30a861a4c0398bc7008a3c8c86140d3820201cc2a1836f014a1a4c2fd853f029e405c08389ed061e04b4054c367143e0d22052c667087220ac063809d87660e12039c09d0d3208ec11a822d0bfa04040398613050a071a039c09d0d32150c4a082411c0e08d4783803904763dec069822d0bfa18e41148225029e063c0528feb18fa10dc1a880730dc61ba48be9127027a1d2c73d8f5b03aa17940798aeb0221029670380d30232041c1358b670ff612247dd8111147a0a9c1348fc704b63d6a04ec09d0202029412085fb0a8623ec1758f7b0c2609cc2cf8639045a08a41128e0701a6071c54083e909b62bac1d98f9d05460b5c39d862301523fac7d48351007601ca054c22509b62bac3fd89771c850296120809d0bf6040447d85430b3e08b411280a9038e05bc20a80a482df150c269896d147a262c2b140a991f6150c1f481c704d60cac7f58f0706a2219c5ae409d813a08b42fe8693020208ec11a81c7015214fc2ec86bb050902a60808229045a17f411d8235038e1a4c33d82250232407c0548aeb034213e2054c101045a17f40548241047608d40e386930cf6089408381190066) (ReplayFast.packedGroup 6 0x32c72c83df01e211e48278f3081e3011c0538f35089e01c437586db0dc645f4066804b0afa130c24f84991e723cc4043822301f23ca2065c0a71e6a011c799905b1ba6035422782df012300fc799808f1142029c79a804b0afa03542278090814f03fc05380cb1e5a014c27783df0e7a28ec30a8d7081973ccc07f808f1ec6374c07384990195029e047803f1142019407f80a709de408a053c08f007e228403280ff204600fc07f80f1014d03fe047804b1ec6374c2be8f2f1e6603fc24d80d501ce3cb4277813108ea130c092c1250ecd04c60738f2d01aa00fc025857d008e023c53a8a3b1cb20f840388f310dd611e474440e7807e012c2be80470112292c8e8854e807f00fc0a5409188ea121c15f84c2807f00fc0c7804b033606e476b80b31ba6033402c80791e66039c048849b0932032c79740e79e66374c06680470dda1b8467280711e6216fc07f40918346011c38281530df218ac0bb829d07460cb41bd83af1e5500fe01f8f2d0096023c0d98048807f012c01f80cd1ba601140d982b4807f023c01f8f351ec6063c0238dd30e9e3cca01fc0b3026213dc27a8f2f1e6e066c259803f031e3b5c0d180e702be11d404886ed02a622440bc415f9dae012c0dc803f031e011c0af80910de21bb489681530c5605dc0d98d291189057e23d80ca826300fc0c7804702621d4c379815f01223cbc23a847b1e6240d42a3819b1dae068c3aa4131808e4164098819b1dad057e4218f328297068472c41259ba6011c3a24089811e11d423e88a11cb1012e0258125009602244a98f3481133cd40448f2d02963ccc2248b4b02be03f479785f30ef9057e2ba8547008e374c52586e10dde0df423f8f3082973cdc79a80891e5a416c3728dd31d42113427a8b4a8113057c0258f35018602247978f3308862d2c27b814b1d41057e025812582be14fa07dc5b311a90226029804b1a1a343c39e8089014e12242cd88d50d22254c87640f181e603c41ef8d0d1a1e03ea053c0211ca90226025805307be105c39e85030112012c029873d0b660f7c6868d0f11aa176c21b40898096014c39e83df0422105c092815f20b6082c74d8ef11e6a0f7c23a8dd3007217b43bc8c951e6e3ccc251857f0111012e02384df1e66012c79a818b1e5e06b475081a720b6374c05383df03be233c087893f022214c43b686d30e0a1b9c09880710321044627a811083bf062c79780a707be3ccc0258f350afe04463bc8f36814f416c6e98f3300963cd40c58f2f1e5a3284053804714961bac36d81110195069e22781a6835b012c79a8f33011e06b42278c131ba506b60258f351e66062c79781df1e6e15fc02388cf021e16fc0d641df8ef6328483041ad9e623cdc5bf8b4d1d922caa0c5c04b02df3cd4799844302762d2a07ec4f701fa053475040ad815a04ee27b80b38dca3a82056c04700e21b9c36986e10e0a02b42988f310afe3cdc372820f01663a8207ec4f723263a82053c57f20c23cda025c0a708ea012a053cf3309de3cb405384df008e04ec0b080fc82773ccc2778f2d014e137c023808f00ee03f66e9803b14961b8c368909b08063cbc1ec80cb8b7e3cc2053c08f08963d8c6e9404b89de3cb479984df008e023c0258f2f1ec616fc6e98f31089600ec525847707b2029a025c4ef1e5a3ccc21e815f0095029e69386e28097011c0478d0f1192150c09d847d1cb2012c3fa80a6815b111c05640b382623b5a056c71100e1017e091811f01e613c2023cf33008e33b40a2808f031606b40e1805f015a02cc36583b91a1e343402381df01963cbc13990310ed60a3c7948c0901f9017e0238ced1a1e34340478145008e062c0d681df1ba6035436583b901963cbc24d805f0ed640c4778828b051e05ba0efc7a305b243aa0d6c18b028a023c0e2418b8342011a0b7cf2917ca3c92065c047019616fc676832f1989032e023808f1a1a343c0a28cc50342122c81840478dca011c7968145011e06b40238f2d01961b940b78ea100b639640688145011e3434687805303be3cac0c581c3201a42740c785890b1a3b5c35f8f3701ce127438c886d1e623c941f082b3050e2594136418b828a011c79684ef031606e407b418b81960f443728ea11a1a023c0a280471e5a05bc0248dd303be3cac0d4805b1cb2034468781c5031e066c35f8ed701ce082479b849d10da3c941598287031508260688079011e1dec797849b10da3c9415988311e3e3ce479882b1230a33920efc2b707920ed20d6cb510092374a0b7c34902de2d440d3d05b1ba505be0a2808f079240346868021056e343c2c686bf213a080c405802d050e1f72065c0471e5a051404780491ba60a9c0238f2d04a616e40108145202d011e72c80d1028a023c23e8047087a112c7978dd3049209641278ef1003a3ca413d80930e061bd479c9127054a3992023ce5908fa00fc023816f0196069c0438f3107b2100c01084df004e005c0a28124834f374c23e803f028a03e4731874d0dc615f48be8775031e17fa065c0471ba6396436b80ca82df011c6e98f291cb209e423e86f10ece1c1c04984c904e609dc77882211e7103ee82a8436808f396407d801d008e3bc423e803f01a205141278f2901261bc437b87490db6132479c87031e5e126c2e5909b09863cd426f857d0a7d03ee0a2808f04b103e624f849d1e72)) (q (ReplayFast.packedGroup 6 0x1b240fc902b082a13fc7d4851302f9028e0a2801d0d6617ac0e081b90bee0bcc36485f10146184c0fd8077065626da051cbad024500760a285fb20b602d42f885f70146042c09881b9003a046e33f811a803b17dc558810b016a17c417986c9162e1844309801d136e00c43b0822e803b0074146822e82630bcc36481fb024626dc4f9880f02620caa051c0b505e61b2409f80a31e2a1afa09fc67f024606e408dc9531521028e05a85f701462c5c309832b00520402051c0b505ca0bcc129833d068a02d42f885f707722c5c74f86110146048c0c781b912a6151473d8f071ef63bd47e340a3844a02d408d80a309da04047a981ec814719e405184f08237089405a84ef09d619e46d1811b0b5503fe29a80fe825b1acc096413b8a262cb2098c61305de0efa095ca6d18a504a68c6829a824b00cc4948d2082431b24819411b87d6079c2f085a481c32094070825880270c3400941118d1e301a077c557031102261b98088812316e467a40898bf60084044908d13f2022408888bb0122022450780ef037e28e48228a48822302240488ba3211a289c5078145025e109c28c80ff827e050476640ef80422934044c0890bf62dbc07f81110122046c0df80ef1791046e04880890bf62dbc2fc90850bf6022462040ff81fe1b143f3411181fe1b142ec866909e21fdc18d90f3011217ec36280ff063617643348ba30b3a04445b7818d0efa01dc58d41118246066c2af40ff8bf603fc04485f9188103fe044908d079a17ec07f82ed130903fe04885930b4e0fcc07f81ef0b5d03fe36285d90cca42e417386c5174642343b0905b136d02261e6808881cf039c5f740fda00240442e48f48811317e4846808907e602443e48aa281130f34362908d152618e404885d90cd22e8c53884270112142c2788a8a81133ecc68180891f8d019e21b84390062019a048c091174617ec5ff8c2918962d9407dc5111aa5024607d831b0d8a17643328669037203f40df80ff1de6024412240ff8d8a176433480fd09e203ec5d1908d0bf2122482d811117ea2a6c48480ff16bd044617689c5130222d44d080ff825e170c0a440fd97462ffc5ec8d41037e244207dc02117462912077cbe1208a2f72056c0ef1316066c05640f99d46172476540f180aa085a073c02d004e3fa4007404d8d261a641b185f9009a1ad42ec405f881a411c028805e81bb014c791811f01f620ea042c08521cd03661f18200819b124c1f840cb80724672061cb5f014f17e405340b383c22dc2053cb710bda06ea04fc35b15b5026617383b901ea256c49d85eb074e0d6c78a83d31bde1b2c0ce80db038a046c42781450c5a09cc0958f0b1efe3e8415180d90482382a042c0191a8d01c66a084e707f22d2a00cc02100321844042848c8033006403886c70132004c308802120ce021486d40998c22027c053809f00e21b1c5038019013217dc00986110bc6106c05e80310af207aa053c04f0921027e0108084813300b40c2408580e21b1c547801480e317c403880190c22124404285e30fe2198434f408581ba288a038c61100e21ac469780150ab2053c0e6407180e21194042861119b6097a038c6110d621afc30884910cc21a7c00c861101b6178a00cc611014e01c4175801905360a5404c88310c99006600c86110d6201c435f8799167e029c04f82890921027e17586631c82184414b839301321dfc326407180321b1c06180a10d9202640e44019814e1844358855908ca006404f80710d7d027e33182eb072a0e6466c8099016501c6175801908ce021c30881f705362eec04f826500650066053846708ca15640438611005a006418b868b0732336430080990536100403886c70af101c600c86b10f3201c2053c0a71b2a1ebc2ae84d90186027c11540c38c221242059c611052e0a6c20082650005029e0108014812319f487a408f84c60ea41cb401d806200741094089955a2a9c30f8aaa80e310a4710406595ee382a031c1450185012e53f82f6808f151c0b84045819a1d0a01fc0b31e6601146e9803f01223cbc0388f2d1a1a343c073849f0bbe3ce2022c03f014e01c407984f1022100fe0388f2d014e3cd401f84491e6500fe0388f2d014e00fc025808f1a1a343c0238f370b163ccc04480451ba603c40738e59093e01944508f3921521dac4188e5f06b20832022c04502b6008408f404780c63b5c0538f35007e012c2be804709ea2dd438690590dbe1b9c29884df01fe01c4796804714963cca031c0711e5a029c01f80631e6e22244c58ca1015a056c6e98f33093a039a031c071014e00fc16185570252098479884f10a8e02b40388f2d009615f40ad8f3300c6374a056c123024201442e04091814e05ba038cf3301963cbc0538f35007e011c0478443015a02443b3862301fa3cc407c8e5900e203fe07f8dd281f3121c450409181963cbc0538f350886012c2be804701f2374c0488e5900e21b9c3698281027614ca07cc0cb01f1044601f80ff82b603da07ec0a71e6a110c8ad813b085502b6053803f011e02b41f082271e6229d472c847901e203e46e940ad89be3cbc0538f35088603e46e980d5024a03540538f350886126c025857d0122130c72c8475015903e679780a71e6a110c07e8b4a8197014c0538f35011e0f7c0658dd304b2053475081111e66069c5a540cb9e66) (q (ReplayFast.packedGroup 6 0x1d446a418980ea346a0c2c07507d505fe03a8d0682fb01d43b5417980ea1afa0b8c0750cf105be1b080a682d310b405341598d6e10d46ad41538a56029a0a8c22d0d2a0c3c0eb413f87f6029a08fc3fd014d01f680d8075823e357c0538075088611246ac807d1aad01d603a825102a601d412881671ac5047e128807481af112405340cb8886029a061c19f024d01d606580c3014e01d4223844f1b1101d606180a700ea054435c86bd0c9a320c221844918f63a6c63b40c3823e030c065c07502a21ae435e8ea50c99030e0658d8d0cfe19ec29e85890185032e05380c3088a36642c4867f014e111411e8d988187032c03a81510d721af4326867b0cfe029c752813f0186035c6cb413f8196047e33d867f190e31bc06bc1690a81032e35c85070b1e353a03ac0a700ea05bc0a8867d0cba19ec33f81791906319406b82a1023e31dc20a847502e2094c63085fd039e16f46c288ad0e4a1cb436c90df18ae171c8c58d371af631ec0658c7f0936110c1ed81951a2210c4643856b191615041fa815918e604fc62d417182f2360a08fc1791b0605e4641843d18f619f433d85fd0bae323c24f85bd0892321c03a80d702de31940a8867f04a631840b8811f18b606ac6458589209505e603a816f02a219f433d867f0d0236440be8d1d0bfa16f46af824719fe361c456910919561b848d0814502f105f603a816f0cfa19fc225844502fa344c68b84151a6e410474d8475193233a469282a50c7625720bec445089605f41238d570cfe41046ac417d80ea112c33e867b0cfe17f40be817f19ee0f7c1b4417d8b7a1114227844b02a2364433d867f1b0e442437091a1028a05f42a08d7e82fb051433d867f00fa15046c6407d8cfe19f420a86bd02f901d60b781510cfa19ec33f8d4b18d634246c880750dc24424053844b088a350c6a290411d3617f46778d51179501d60a8867d0cfe1a047318d43030a259c652807519de327c0a28d3d00fa31f409180a1083906160a88e631a8619f433f86bd088a10546a2817d9a6e35c20bcc1a1024505be0b781790bba08fc0be417f99f233fa0bec0c3014d05e611f8c6e82e319ec33f81590a8105be33e90a482bf1104053415182a2057c35e85bf02de35c469b848c82df19f433f8415049a355c053824d0896357a0afc24d1ab2093405384451abd054e33d8a4682a309341278c6e826730fc30f8c40820330d42db8c368187357c2228d588167008408040a782a22d940618b6b014e057c05985fb02662dba053c0a716be054c0108a0e82bf008450780c302be0bb44d3415f8c3202cc35b87f502be2dbc5978b55097e2d2c0b7895111b505be5b780b306ee17cc31688091f85057e059861902de2cbc0ec815e82df0f34538415f967a07d46684153910e269a0a8c5f3016503e607c8ed2810b0064042801508c615ca0a7c3650271053633b892e8297104c0fe815082931dbc1b5411b82360cd2065c65f0cfa0e0a03cc079019504fe03c8340827701e48ce413180f20a0a08fc0791ad5046e03c8646821701e48b240ff80f24322067c5350111028e5a7810b01fe307c0518a95147e302c08d8c1d019e354a08dc0ff0bf6307a051c0a3183e03fe06786a0814703fc5df80a30bf2303a07fc84b01fe14d460585f3182a411460d40ff80422fa4480887301fe302c0268515152903fe2f9872b17d230542138901019e2a5409780fe819f033c480851917d1033e067810b1529033e0678c1f147e302c2888be8821700841e68a308147028c0108a3081472d3c1fe8cd080ff09dc13d8ef680fb3dcc1948792807b008401e407980f21a74343886080f7081404c4079958e1ee445380a3023601ec40f87d700f201f42fd8b1f114501ee03d807f026101ee03f810b023e04fc2bb810b00fe047c09f8ec100f601e403e813b1c8e393c8358ff71c9a081c0a4837f1c7613f4430414980f601e44158e4b13fa057445c413b823e042c0a4838f0f7e097409d900c82930c340bf811f1aea014c5d4413f9d82124209dc07900fa0d9472e411f8d66047a03fc13b005e01fc03e888d157e227a09dc6b1023f1fd408f413190e201ec03f807d0aaa317c40b410b82161b04050811f910220fc56588a2821719ec08f810b0d7d046e08d811f80fe01e403e86b30d62215408f8c9d026232a208fd11110a9046e010811e8147028c0dc811a82632274856411b8146229c098814902360224002853b0a0e1b2c0a590b9027e04ea0a5c07b00f2065c3d44149a1de215209fc67b04fa32440388c630f3904ee03d8079032e1eca098c0a3114e022429a807b00f204c208dc0890a6a01ec03c811b037204c60cb87b482370014563811b03721eb208dc0890a762b1c08d81b90f15046e03c807d083e046a08fc27d0849046e044850718c619ec36580711a82214442c88370c2a3242051c11b0146229c010811f00fe4054430411f90a21f8c098811f0f3a350442286c50d6609f4574411f823e21c2098c7df1019047e044853900f601fc55a90151081046e051886510ae134403d807f0aa9028e05188a68217008413e40a3804209f4358864a803b051405185fb0a8617c40a2801d014617dc2f586b305e61b2408581c520be33ac09180db101e046c3b08bef136e015408f411b8bf63c8c650889708d606bc6d5813a821717ec08d85f70bd6) (ReplayFast.packedGroup 6 0x7d418e902503de34ac106408f810a00bc12f808f01360e5c387839504aa099418b81f50b2a028407940c989a20822050c619014206cc24a8ba90f9628ba04dc085013603242c5807c8193021401781b90136023c12f81050116224204dc0850372007c017825f0136046406481f501d604fc10640eb8d6602140cf80eb0136043c0dc801f023200bc064810700420974047905b02120c3c0e9808b041a0a1c22b82b3040606ea084c25f073224bc12a8193008629b2064c1cf20e6041c5d4409b810a00bc12f809b0c32028401081b3092a12445178453019205ca04dc39d010a06e404d8121010a00bc0dc825f07fe0432082c30f020a0e6204dc02f0136097a082c1f504aa1654079cd39041903ae33b839904aa19cc33486b3010a067c0dc802f125e03ac0c280f3020a187449e410584be0dd40fa40f384be010c09540eb811e19dc04281b9003e0e6413281e301e60a22047c02f04be023c08280a308a619dc1cc80c99e2e07d2047c0850372007c06481b704ee023c1d6814d050103261cb839504c619dc5b082770145023e04281b9003e00bc04786b3033e097c13b8a1307ea07d466e83ad07de032449782c10cd6083c10685e900863c9a047c085004203aa042c08f0212021410682070412045c140847f0145045e017825f0996076410285091a1504260c1808f810a08340fa82a905aa0822042c22b010a065c366808f02d6045c10385530411023e0cb808f036a0f441e5810905c1045e0c1808f036a04240648279020900be08b85f703ea00bc2f682b704b5045e2fb811d0d66045c413858b0d99047613085f70b7a010c0fa8599023a1ff2092c2b51f71045e0c181050266028c043867307da185c092819900a616ea082c1830505021603e86c1003a004c0428105022e2ea20dfc619092103ae03e81830366162c05189391ae9027e0df82cd057e027c16880eb04350b4616682bf05850b3615f826e813f0afc36582cd013e0e9c13942cd857e0b2601082c58436079a139c02104e50b0e1a6820a83fb07f418f42579f5a057c7db41d183a2095a15fc1b9019e03da15ec11f20f10ae617681e6856f010c6a6820c856b3f042a68ee285673eec70181470dca3aca154c2070ad20822153c1d902e9029e22880a6853f10f4053429d888a029a14dc447014d0a6622580a6852f113405342958982029a149c43f014d0a4622780a6851f1464053428d884e029a145c511014d0a262a384dc850f151c21742858a8e11c2051c55f01450a0e2b080a28503158c051427d8aca028a13cc465014509de2b880a28307060c05142758d62028a0e0c3e30381053e349814e83a3169c0e8421b879a02aa03fc21b00fe398413a8e6a80ff01fc1f3426f8042079a035c0a715b202e4586806b131108f652880a6843b29b412f41fd85fa0bec0fe421b9dee394c13b8efc842f12ec0534173862e0b72090c3bd161504361de821681371f640fa401d85d6007400c86131a66026c73b90e30241026e04d82bd021a2e8204dcd33003a0064309809b1172048607f810d83de07d42fb8d3104bd026e00e810d04dd0216042894c803b00640d186c70c2632b200cc01903720024002882c80331b243098019013605e200cc0050032002409140198c261b24004837112a614f46b281788013048400282ef0d92184c004909f037e097400e83c5012a36747918172801300643648613001217dc12f82ef0c26187456f81f4801300240bc401982421c841b88acf0e420dc46eb905f0439005610385f703ea097c00a821b0b2a029c00c85110b05086e2b39067047900663e8821a802b17dc0fa825f003215d400a8a2d065d09be309826f014209cc00c8575002a1242139c20b069a079a137c5f703ea09b612f820d027e1f62134c481014509862f6825a84bf0a04621425d85022462088c281022104ae140812a84b70a04626425985020fda125c28106ad08f6140850481d30a040744233850221fa117c28110bd08ae14088a884470a0445242218502289210dc2811705085e1408b0284270a044eb421185022c82107c28118a908361408baa84170a0457c42098502301a103c281186508161408be284030a0457a41fd8502296a0fcc28112dd07de14089c883eb0a0462940fb81f6029a0f6cd53014d07ae14089f083cf0a0452741e185020d5c7e141df871e0b32099ca0b01450406099810083b3134c05141d78d660c3c0b840eb86b603aa0a4c0bd0d660522090c09b0241073e69581c584ca35d420381c482eb157405140eb837e03aa094c79b014503fe41c84a481c30fe4053409b836204a435b82e70536026c07081290d6e0b9c14a91730536026c79f827308de02d421d805d05421ac41dc83c508460254210842f1466447423080fe8253092405a86b1040a0f1404a906b014e04a4384847282530b9c04a86b10d6e1acc094829702ea227406380031aea10ba07fc49701fd073628580a6838b103c3e1414b8f9e0c3c359814b12d50706276836883773eac7d2854d1dbd06be7468f8b04f63c6a078cb1b014d015620a8055001e18641dd4061879a018203ac07501e106b603a90e0812301d4048402580ea009206ec07501b9064e03a8192834f01d47a941a380ea1ec20cfc0750c5d067603a8e86832f01d4815419580ea2f9a0c8c0751871063603a90268317)))) (q (q (ReplayFast.packedGroup 6 0x3de401f8f05015e3f0a07ac04301ea027470240f5808601847df829709123e9a022c0090ada38140c78d6100f61aa42fc841508ea03140228e78818b122c0bc4061801200846b080ad1f4e1a94030807b0bf217cc3be8c951f82031429a81e8818b074424781ad03a90186010807b117635840568169104a09241278e7904823c147bc8061007d01ee01081451ac20314372810500f616fc05080ad8406405c00486a50b66062a03dc0090dca04140a2807b0a6a16240568125050501ee00286e5020a051429f81c7117213ac03d819b125a0a02062c0df028a01da04cc295122901b600485fb004201b41f9801902063092036c00518622c4c04c806d13b102660048c310032309404c8107021e03d46ba80c5172204fc43e410780322f24612811f020700242f987c91851026651c8099019a334c0e68bf28133026407fc005038d03ee24489b4813300246188bf30a72006461285f306ee03ec6148099051a0fcc09f8fb30fda10d45c840fb801217cc61485f9186230943e480d7128a30b207ac0f511fa0a2c48340f5851e054c5f940eb800a280a06ec0051ce62242067c39f001103365dc809f179202ce00480fb0bf62f8204fc09f177200240108a21151602cc2fc837717a617cc5ec828d0f8e26fc066823d16f9033600480050d8601f430c843507620b6a059c8f5051e3ff204fc0090042027c51f8122813f00245e485fb177203ec5f0408986c60022002c009000a027c0598bc90112141c0f68005003a2f84059c0090112027c2838019019a41e408f80b31849033604f8bf3021a2ff204cc7c901320a5461240b3803232d45fe40ab9e02371c14c8f0480e7047c3e44005801202242778004803317e400440058012022429c80050032033c6754005801217cc04486ad0032001429c807302d102560758dc2803300240448539036a01dc00c40759f5a3f0c14f8fb68033002404480950d5a17cc053801902d216fc0cd807500f5029e3be8168803300240678018812b0024277808880cb10dc0b4405f83060e52025cdfd1f3a0a6c14b8f9709123e52021c5f3001100f6801900f053638ca00ec5fb00110056004853501e2002429a80cf0d86008400a861700be209c2058275050a02542dc8f911ce603fa00ac0090a6a033c3618021002a176400e85f306c6029200ec0090d863bcc06e401580121b0c29a86690cca3bcc12240098042002401e801d0bee0194010800983ce002400a82c2807b0024108401d81ea083a004c09f001100660ec819b036a04a4140908f1e3d00260048019004207f40f34019804200640f380090156007200cc021019a097c0f381eb0e5207d2004c0090d2a00f400c875c807b00f402181f50c3200242f6826c8087002402185ed04be00840258a4d04b23324100404b807a008400485ed04be0d6c35b804b0166040c11080a71471040e08180a705da07da081cae31aba084a053c0a7052a040c2b382a91b4204a2081c28b0b01012e053822f0f5608cc64682951f8100f6021803d04960d6c0048695014e012c13a81d902060a9c8478579096e07d40ce89b08207029c004835b00961a540438103045a04e4083847f0251041e0d881868207012c13a80b280970d6c02540cd8bda0022025c2a903e23f0201ec0090bda34fc1ad804b007a150c47d8d6480970024116835b00ca008417381e704be012c0f7833905d2095408a839d0ee2082a032c25f03d6008415c40438be200260538043001207ac03285f700850196010825f04b6221c0f34043813e0194066862d0086092c2a188fb202103362a180cc80cb0dc408385fd014e1034081861520c609240324107813e010c316837103c1033605380cd0bf9007619081ef0039029e083809f014e081c14a82051242161a086c9210213047c2704107814e084407a801504e503d603681ea814f083c10280a7004203d4649822081eb3344053c2050bee047c12f4099851a029a03dc4eb033604940ba407583760a640c04041824a00960c0829d1f6a3b842a68fae800717cc2dc8365016a1a4c00186730cea0092001c0410b7208d40a7831100061a4c1b280b50cee06fc03a40418b720d9405a8693038205c2017d0e517fd006649d80f5003232dc02181f504aa01ec10e401d8042079c00a80990435005602081a3003a00bc0fc8107002a3604387404185920c3c020825f042207d4084825514da010c3a3815082132bcc10841078042010412f81e7040a047c668404184de010426f85f7020d01062fb81f504360814107832d063e0c8c668830105fe195c32981ef00820fcc82182110446096c02187c10b9e0b2c1ec811a820f081401081e7041e07d4108831b058a0c3c0a5825b1266095457940ab85f602aa032c25b0c5a010c11a825700c9041675a8fbf028e03ce82d8e0481d738b42a68e3281d303a46d482911d1903a6065829b1b59026e04d8eeb0522370204dc0cb013503264c481011fb23f7c0658fe281433e9c702815f1f61026e14d8dc2811f09dc2c7408584ce2d82017c085037208443a3808f0306032404d802f04be02841c982f9061e044459881f4814302140dc808f0306007c017825f04aa07d42ca81c501e5026e04d839304aa00bc12f808f030603a40fa816b204a16543068453129a083204dc08f030603a418481e7011e0e4417c818302d6) (q (ReplayFast.packedGroup 6 0x85c5e4400987e61234760800902063f8a006c013000e003401e806d12422ee200fc4891c0100367d4800301163e7406380430032001c7228231007e0ab400780130232051424481431f663adc58880b9035200341bd87410749004e00380190042007c00980311fd63ea2018c0070fed008e7d180491c01004e00f80070fee000c003801f01ea019c335808b00323e740098008803f008400c8007003e416c02181b3014603c200fc00f1fd606cc72a40078006001c04b801e802b032c14e8e06800f001c00180430116416c02580b9003e033c00a8768803f0464087814e802b000c0458019019e19ac00980e7021e011c08b4013817a05341ca4007800e00cc148804301f6416c7004007808603ec7d940038006010c019815b000e381c14c829d1f5240b47d9400781ae0a440658dff205a3802002c34f06920c3c0484003808610e40018005003200840908feb01e1001600180430872006401080f5012e019c33580050b1e224401c805f1fd600c2002c0430872000c04b8007027e08c400c802100fa2a3407180df04a603c402a8c168007010c21c80190042001407f813f012e01f405b800301c6037c00a8231055e094a002c019000a03d40a580cf036e2244334866509e20534140817f10c500160108005024a0132002c01302e215e40be80430872006400f800301c6037c118825301e2001402884ed02ea02dc1358bef13ed007e0b8857902fa402c0948077000b023c00d800502a5004e0218439003200843598081003e008c02b85790026046c01d401384d2007c009826b03360e5433b84f104fe416c02040238296025c06788910cd6060c08b4013802602140114081804203fc09f814b012e033c03e80ef010219ac001839a814700840938436805b026c14d854d1ff1001e0168006811f028c04782910196383a051ce111faa0a6c7ee408f9c260a747eb400781e2092400c80f104a200cc120801d0c5a01ac00380cb1f4501ae316829f01ae040c804404781ea308c047403d839a0a2c5e4403180d600c47eb8fdd053e3f42018c0311faa0a4c7e7403181ae032c7e5402d80323912014c09900d9006e01e801b1c52032c71b401b85220a7480340058ad201b2001c0df006202f40b9905d01e2006c02180190832038c06d80050d7603d408280d3092215e4014822505ea000c129402981be038c05e811b0052152c16340298062006c305804703b2262c0514005806202f40b9905d0086008407180db005a00a408881490906062400281bd03f5001601080df00320074088811b047203c41f980bb01fe0114033866b02a200120c4c0db01c600b4014803102e602f482e80df008603c400d80190832007408881490906046c11c83f3036e065c0c3c021003a010c00c800582220d2c00241498086037c07880db0292038c2a581dd04a603cc276818882e7037c05e80310032391482e80f08273008449c804302e608e425b8891029a0a02095cf2105363c6a064cf8f05363e2a004c12b023e04e2001c0030011001600280c880d700140354149800a052205cc0050171061600281da830300140ef40e581ca00220bec005146904b6002812c809b013400441738cda00220b8c005143d03b600280ec82d710cc00440a5800a029204bc0970011057e00281f2811700140454153800a2b620a8c0050c51053e00290e2829b001484e414b9fda002209fc0051f2104e6002898882670014463412b800a2c32092c00512a9048e0028e16824300145e0401f800a007a08ec0050edd046e00286588233001445c4117800a24ba08ac82b001104463f28008821b001484841078a760022082c6ab001103d6361800881e71a9c00440d38d460022050c6930011024600283b2810300141da407d800a070a03dc6ad0011019e2ec800880c3001458c405d8d52002202cc5390011013e29a8008808b0ddc004403b800a072a008cf8f1e423d2476887c5002206847484039800a0ec404580d2806700246b0802100c203cc29c803300b200e407a80a10d5217e410c8e45171a05f4001403980661f84004805d1ef2011401c803f054200cc03080f30a7201ec2f9904108721df47d384971f8200ec09d80f300c206ac027405980660924004805d00b200cc03080f30a72358401086a90d4a17cc2fc843902d208640488e451c422e3403e831880bb090c0194059800a125c7bc805901163e6a02cc045007200fc150805d01e6018403d805902160034027405981e601840d4804f82aa3ad2022c0f300c2059c15d4039846a00ce00485fb0012018407985390be617e40198ea50912013c7e1403380120014019821501ea03cc7828e050072094c030853b0a7205a407180450391013e0818fa6806700fc12080091e0a0184079853900f6381402c86a5047617cc2fc8f790576346437086e30dde45f40338fb102d2003c20a8e4508ea024c73c8081009e1c2401980d91f720f541f284a108ba0414316854b1361041611481d704e218b44d840679ac2340c2df8067034e3f0c7dc822903ca0cf41528ab31d6a06a47cd40f3801217cc00480f301f617ec08281071f8612247d385f90205041e25a8634820b031c21c41038202047c18540f39f623efc14d80f281eb056c030c00900c23efc02180f51f620a6c1498e051f4e2094024824f1cf217ec12082490472) (ReplayFast.packedGroup 6 0x133c0398019001a243a00ac00d122d0016000801917a6221c000801917a6003c004800d0026018c82b80051e7e0cca009c001013e26fc79f816f0f910046000800d003222ec5208a21099e0c9a002c0cd0003001c02180fb20b600040024003820a000a007c2470005001e03d80028003014c010905b000e0004206840b198a003c13a828502c9003e0298021000e000400181050b6a05e2003c00302ba066c44540018006041400084ed000e09d410f8280800f000c82d81050002001c229848515d2152427d80cb026d001e001800102ba001c308800f03421242003c0030086416c0828111025a091c1268001044e13b4029815d07e6003c0c680c50c5a001c0a5819702e2061a003c003008603cc0038891011e259406380b90266064403f400f81fe03740a54009849a000a000c003001209340004009847e000a000c01d0006416c08284ed02ba00841228863198a059412380f303360a040c7883b0dca04440ca837b001e00240a580071122023c24b8011002a000414e829101ca402478e8ffb05463b1440e400181a2023c6668a530026005c04d80cb034a00040bd8e22802f36ec6fc8e39035204c200ac0e90225004e00980cb1b9609ec6f940139bf209ec6e74011802206bc0098df71bb6373471a80af1b59004e0d780c902560a6c13d8e908023010c0c7801317fe005400880e9051e1bfa00ace3101523892009c0fd01f203a404d81770e2a1bcc0098df7027a3732009c1470dfd002614080290086002400d8095005e00b407e400f8006218c0ae8043027203b2006c0450005002e0448002801304644964005800601ec0784003803a005400280430006041c00782410026002c0068349160a04540158008801b000c083919280130054002816b0086000c083809d00320024120800b007e01a41a48b05022a04742c4803300ea0a7c2e4800d17fd003e0078017023e0064021862d0202382c14c8032802f005c00c80430042007c6258c4113de204c526401f802e010c00f815f1d4a010c01280190046279c3e489de8047006402182ed17fa30ec0118060804b00840758a4512f2289c011c2cf051a3dda00fc0050032000c0838021003e405c7d6401f8032010c0134017800a03d40128017060e007a00bc005008618b400780190046005c013c1ff0201009600a800502d6000c08380f68047047c046401f816a063200bc01502d603d46b48fad031a1052007c015000a05ac0108a21001e005400280f50032010c0b58bb917a62f64146862d061635a47db818d091205bc7d6400f802a00140b580190f3d002e05f8014800b010c00b801d000a008c019829d00161224007862d1f6d003e0018017000a006402c80230016003c722848900660a74010801f03e2009401a8037083603644fb8e7501860a02012c017000a005400180190046002c244801f03e200cc24f8059082a11d414e8eb101aa0a6400e8145065a01bc39886e11dc21bbc37d8faf08be1f64080401f8066127c00a8003053a3ac406a8059028a0cb47da81ab004a007c398813b1dc20aac0c08f56803f003c7228033053a01a40018021006a00dc20d80d913ee39d4061801e804b00cc24f80d5053a051400a8b0f1f2e08d415880791e05002e01980d505320054034800b028a02840b48eaf08723a940d3877d092e3eb41878fab030a06ac5878f95046a0ac403c80aa8047000c0aa8016800b000c00b8059004a07c4847877d04ea00c425780231c02029c7018019082a11d4688816d0dee055400180150032016420a847500ba028400280c5046a08ec6d28dc7012637b2011c025002e000c00a80a102ae008c013810c8047000c00b815700460052018c23700050096012801d0c5900ae0c28756804b000c00b80250476055400a80a1160a211c1a481d721e100960018017004a058470540258032000c00b80251c1237b40aa801d0006005c02c81451b6200ac0818dfe805706ac02d82a50956005419684891c0213f409a912d0576042a013c30f04820d3a012c01702ce000a011c241161d005e01d80330072169c00a80a100420bd401180570062020c00b80270056021c0608819004900ee05880b48073006461d801500422ff4447828d003a015c0ac803c8063000c29f8015004209d4094808300ad008e00a802103e2323413a8056802b000c00a81550282005200fc04104f9005600c801f0086005401c803b004600740368031155900ee00a801d007500f60368099006500ee03680030a0e07b46024039800600e45fe850711fa01640848bb88073005403680030072016400e8031122d00e600a806d0166005465a806c80630a540194023828a0a340978eb1023210e200fc01f0086000c2838c3b122201645ec82bd17fd007e0218015154e2ffc28a806c802b0084001810720b6010c00a80a50159005682d80430006013c083802118fa0192009c56d0005003600181071d5e3eac27e802280133edc0818fa2800f022c44840038086000c06380090222025c35d800d000e004c0198015003e0a4421a8fb2800f000c0638009012e00340038019082a004e019801301ae0a446ff40139f520a64703400d8142090409180048013010c00e862d001a000c009814f0116001c00c8043003a00cc06b8031001232540354031800e004c0068031003205bc5cd403181c2))) (q (ReplayFast.packedGroup 2 0x4c002800f0012007400c8011002a31043e381090002033479f89ba802b000400a8013000a007400c8017179e01c45cb4017800200740098163000a139c5f040158026007400a4013800a003c004801100260004008801919a62f4a009c001001601cc00981ed1791004e00080130f8e2a2a002c011000a) (q (ReplayFast.packedGroup 1 0x30ec0028910800300045ec4005899e0422001c0010032002c00880070006007482d80050a92004c0048a9f150e164c08f87a1102629dc0c689848013) (ReplayFast.packedGroup 0 0x420064021800500060002002c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36399 : (runProg 6 (evenMask 217) (s36399,get4 s36399 0) p36399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h94 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4336 u107 107),(R Z7823 u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),(R Z5340 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1732,(R (R Z5812 u107 107) u117 117),Z1732,Z1732⟩,⟨Z2732,(R Z6841 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4671 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5467,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6008,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7004 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4882 u63 63) u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u57 Z1245 57),(R Z5604 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,(R Z6384 u104 104),Z2209,Z2209⟩,⟨Z3388,(R Z7523 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z632,Z5217,Z632,Z632⟩,⟨Z1461,(R Z5719 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6616,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3854,Z7697,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4472 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z5381 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R Z5839 u117 117),Z1765,Z1765⟩,⟨Z2832,Z6862,Z2832,Z2832⟩⟩,⟨⟨Z293,(R (R (R Z4720 u63 63) u117 117) u127 127),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5497,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6060,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7217 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z488 74),Z4931,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z5652 u63 63) u127 127),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2255,Z6436,Z2255,Z2255⟩,⟨Z3495,(R Z7557 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z5253 u100 100),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨Z1556,(R (R Z5746 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2547 121),Z6692,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4024,(R Z7740 u28 28),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4555 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5407 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,(R (R Z5861 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6909,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),Z4824,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5530 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6204,Z2047,Z2047⟩,⟨(R u126 Z3301 126),Z7262,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4996 u100 100),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1381,(R (R Z5673 u100 100) u107 107),Z1381,Z1381⟩,⟨(R (R Z2292 u100 100) u107 107),Z6500,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3609,(R Z7607 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u80 Z804 80),(R Z5277 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5768,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,Z6772,Z2626,Z2626⟩,⟨Z4212,(R (R Z7760 u28 28) u104 104),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1050,(R (R Z5442 u63 63) u127 127),Z1050,Z1050⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6975,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4853,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R (R Z5565 u63 63) u127 127),Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6276 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R Z7355 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z587 74),Z5045,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u84 Z1428 84),(R Z5699 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2345 u110 110),(R (R Z6552 u28 28) u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3670,Z7652,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R Z5303 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6818,Z2655,Z2655⟩,⟨Z4271,Z7791,Z4271,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4364,Z7829,(R u1 Z10 1)⟩,⟨(R u84 Z905 84),(R Z5357 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,(R Z5819 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6845 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4686,Z247,Z247⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨Z1960,Z6016,Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z7011 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z476 74),Z4889,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1268 121),Z5611,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5221 u63 63) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5731 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u80 Z2487 80),(R Z6634 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3967,Z7708,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4486 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z5390,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,(R (R Z5846 u63 63) u127 127),Z1779,Z1779⟩,⟨(R Z2850 u63 63),Z6866,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z297,(R (R Z4732 u63 63) u127 127),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5504 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3114 116),Z7232,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4936 u63 63) u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1328 74),(R (R Z5659 u100 100) u117 117),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2259,Z6452,Z2259,Z2259⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),Z5258,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R (R Z5751 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2570,Z6724,Z2570,Z2570⟩,⟨Z4055,(R Z7744 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1829,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1829,Z1829⟩,⟨(R u116 Z2917 116),Z6921,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4838 u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,Z5540,Z1182,Z1182⟩,⟨Z2055,Z6220,Z2055,Z2055⟩,⟨(R u126 Z3305 126),Z7268,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140),(R (R Z5011 u63 63) u127 127),(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140),(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140)⟩,⟨Z1388,(R (R Z5678 u100 100) u107 107),Z1388,Z1388⟩,⟨Z2306,Z6512,Z2306,Z2306⟩,⟨Z3635,(R Z7623 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5283 u107 107),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5773 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2632,Z6798,Z2632,Z2632⟩,⟨Z4224,(R Z7767 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨Z1070,(R Z5447 u100 100),Z1070,Z1070⟩,⟨Z1908,Z5984,Z1908,Z1908⟩,⟨(R u121 Z2956 121),Z6983,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4859 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),(R Z5577 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2164,Z6350,Z2164,Z2164⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z591 80),(R Z5052 u117 117),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1432,(R (R Z5703 u100 100) u117 117),Z1432,Z1432⟩,⟨Z2402,(R Z6568 u28 28),Z2402,Z2402⟩,⟨Z3694,Z7659,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6825,Z2665,Z2665⟩,⟨(R Z4299 u117 117),(R Z7798 u104 104),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4402,(R Z7845 u104 104),(R u1 Z17 1)⟩,⟨Z910,Z5366,Z910,Z910⟩,⟨Z1757,(R Z5828 u117 117),Z1757,Z1757⟩,⟨(R u126 Z2812 126),(R Z6851 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,(R Z4693 u117 117),Z269,Z269⟩,⟨Z1121,(R Z5475 u107 107),Z1121,Z1121⟩,⟨(R (R Z1974 u104 104) u110 110),Z6028,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z7027 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z4897 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1276 121),(R Z5634 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3443,Z7535,Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142),(R (R Z5234 u63 63) u127 127),(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142),(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142)⟩,⟨Z1490,(R (R Z5737 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2507,Z6652,Z2507,Z2507⟩,⟨Z3984,Z7727,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5396 u63 63) u127 127),Z969,Z969⟩,⟨Z1791,(R (R Z5851 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2874 u117 117),(R Z6874 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z311 7),Z4777,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1149 7),(R Z5509 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6100,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z514,Z4950,Z514,Z514⟩,⟨Z1355,(R (R Z5663 u100 100) u107 107),Z1355,Z1355⟩,⟨Z2264,Z6468,Z2264,Z2264⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z796 80),(R Z5268 u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5756 u107 107),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6754 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4074 u100 100),(R (R Z7749 u28 28) u104 104),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4591 u107 107),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5420,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1839 u52 52) u164 164),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u57 Z2940 57),(R Z6949 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4843 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,Z5546,Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R Z7283 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z577 80),(R Z5022 u107 107),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1392,(R (R Z5689 u100 100) u117 117),Z1392,Z1392⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6530,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3645,Z7636,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z5290,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1652 80),Z5777,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2640 116),Z6806,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4244,Z7772,Z4244,Z4244⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4647 u63 63) u127 127),Z163,Z163⟩,⟨(R Z1075 u117 117),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1922 u117 117),(R Z5992 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6992 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4864 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1224,(R Z5582 u117 117),Z1224,Z1224⟩,⟨(R Z2183 u110 110),Z6360,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3375,(R Z7491 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z612,Z5197,Z612,Z612⟩,⟨(R u84 Z1437 84),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2429,(R Z6584 u104 104),Z2429,Z2429⟩,⟨Z3732,(R Z7678 u104 104),Z3732,Z3732⟩⟩,⟨⟨Z882,(R (R Z5312 u63 63) u127 127),Z882,Z882⟩,⟨Z1706,(R Z5800 u107 107),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6831,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4308,Z7804,Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4420 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5372 u63 63) u127 127),Z935,Z935⟩,⟨(R Z1761 u100 100),(R Z5833 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),Z6857,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,(R Z4711 u117 117),Z289,Z289⟩,⟨(R Z1127 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z6050,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7179,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4903 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1282,(R (R Z5642 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2251,Z6424,Z2251,Z2251⟩,⟨Z3449,Z7542,Z3449,Z3449⟩⟩,⟨⟨(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142),(R Z5248 u100 100),(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),Z5741,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6674 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4012,(R Z7735 u28 28),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5855,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2878,Z6880,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),Z4792,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5523 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u104 104),Z6188,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3200 126),(R Z7254 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z522,Z4980,Z522,Z522⟩,⟨Z1372,(R Z5669 u100 100),Z1372,Z1372⟩,⟨Z2284,Z6484,Z2284,Z2284⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z800 80),(R Z5273 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1606,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R u116 Z2602 116),(R Z6759 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5428,Z1044,Z1044⟩,⟨Z1888,Z5956,Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z6961 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4847 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1206,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1206,Z1206⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R Z7333 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z582,Z5036,Z582,Z582⟩,⟨Z1424,(R (R Z5694 u100 100) u117 117),Z1424,Z1424⟩,⟨Z2336,(R Z6542 u28 28),Z2336,Z2336⟩,⟨Z3661,(R (R Z7647 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5297 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1666 1),(R (R Z5782 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z6812,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R (R Z4252 u63 63) u127 127),Z7781,(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5462,Z1082,Z1082⟩,⟨Z1928,Z6000,Z1928,Z1928⟩,⟨(R u121 Z2964 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4872 u107 107) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5586 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2202,Z6374,Z2202,Z2202⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩,⟨⟨Z621,(R (R Z5207 u63 63) u127 127),Z621,Z621⟩,⟨Z1443,Z5714,Z1443,Z1443⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6602,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3821,(R (R Z7692 u28 28) u104 104),Z3821,Z3821⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5326 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,(R Z5804 u107 107),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6835,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4316,(R Z7818 u104 104),Z4316,Z4316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4340,(R Z7824 u104 104),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R (R Z5351 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1734,Z1734⟩,⟨Z2735,(R Z6842 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4672 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5468,Z1103,Z1103⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6010 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3018,Z7005,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z470 74),Z4886,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u57 Z1248 57),Z5606,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u171 171),Z6392,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3390,(R Z7524 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z635,(R Z5218 u117 117),Z635,Z635⟩,⟨Z1464,(R Z5723 u107 107),Z1464,Z1464⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6620,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3866,Z7701,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4474 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5386 u107 107) u117 117),Z943,Z943⟩,⟨Z1768,Z5841,Z1768,Z1768⟩,⟨Z2837,Z6863,Z2837,Z2837⟩⟩,⟨⟨Z294,(R (R Z4727 u63 63) u127 127),Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z6064 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3102 116),(R Z7222 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u74 Z489 74),Z4932,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5653 u100 100),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,Z6440,Z2256,Z2256⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5254 u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,(R Z5748 u117 117),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4042,(R Z7741 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5410,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1823,(R (R Z5862 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u116 Z2905 116),Z6911,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4825 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6208,Z2052,Z2052⟩,⟨(R u126 Z3302 126),Z7265,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5000 u100 100),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1384,(R (R Z5674 u100 100) u107 107),Z1384,Z1384⟩,⟨(R (R Z2293 u100 100) u107 107),Z6502,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3610,Z7608,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z5279 u107 107),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1637,(R Z5770 u117 117),Z1637,Z1637⟩,⟨Z2629,(R Z6774 u104 104),Z2629,Z2629⟩,⟨Z4216,(R (R Z7762 u28 28) u104 104),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z5444 u100 100),Z1051,Z1051⟩,⟨Z1898,Z5976,Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z6977 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4856,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1213 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6280,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3352,(R (R Z7357 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z588 74),(R (R Z5046 u63 63) u127 127),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R u84 Z1429 84),(R Z5700 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2346 u110 110),(R Z6554 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3689,Z7654,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),Z5304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6821,Z2656,Z2656⟩,⟨Z4283,Z7793,Z4283,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4380,(R Z7834 u104 104),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5359 u100 100) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,(R (R Z5822 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6847 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z265,(R (R Z4690 u63 63) u127 127),Z265,Z265⟩,⟨Z1112,(R (R Z5472 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨(R u57 Z3032 57),Z7012,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z477 74),Z4891,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u121 Z1270 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,Z6408,Z2244,Z2244⟩,⟨Z3428,(R Z7530 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z649 u79 79),Z5224,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1484,Z5733,Z1484,Z1484⟩,⟨(R u80 Z2490 80),(R Z6636 u104 104),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3975,(R Z7713 u104 104),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4488 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5391,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1787,(R Z5848 u117 117),Z1787,Z1787⟩,⟨(R Z2851 u63 63),Z6868,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z298,(R Z4747 u117 117),Z298,Z298⟩,⟨(R u7 Z1145 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6082 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3115 116),Z7235,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z499,Z4946,Z499,Z499⟩,⟨(R Z1336 u94 94),(R Z5660 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2260,(R Z6456 u28 28),Z2260,Z2260⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R Z5264 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,(R (R Z5752 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6725,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7745 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4576 u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1013 84),Z5415,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,(R (R Z5867 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u116 Z2922 116),(R Z6922 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z334,(R Z4839 u100 100),Z334,Z334⟩,⟨Z1191,(R (R Z5541 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z7273 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u74 Z573 74) 80),Z5015,(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨Z1389,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1389,Z1389⟩,⟨Z2308,(R Z6514 u104 104),Z2308,Z2308⟩,⟨Z3641,Z7627,Z3641,Z3641⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u80 Z1642 80),Z5774,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2633,Z6799,Z2633,Z2633⟩,⟨Z4228,Z7769,Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z156,(R Z4633 u117 117),Z156,Z156⟩,⟨(R Z1072 u117 117),(R Z5448 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1919,Z5986,Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z6985,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4861,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),Z5578,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u74 Z2166 74),Z6352,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3359,(R Z7378 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z599,(R (R (R Z5053 u63 63) u117 117) u127 127),Z599,Z599⟩,⟨Z1433,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z1433,Z1433⟩,⟨Z2414,Z6572,Z2414,Z2414⟩,⟨Z3696,Z7660,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5796 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2694 116),Z6828,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4300 u117 117),Z7799,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4408 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5367,Z915,Z915⟩,⟨Z1758,Z5829,Z1758,Z1758⟩,⟨(R u126 Z2813 126),Z6852,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,(R (R Z4706 u63 63) u127 127),Z270,Z270⟩,⟨(R Z1123 u94 94),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),Z6036,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3048 121),Z7033,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z481 74),(R Z4899 u117 117),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1277 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6418,Z2248,Z2248⟩,⟨Z3445,Z7538,Z3445,Z3445⟩⟩,⟨⟨(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142),Z5245,(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),Z5738,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6656 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3988,Z7729,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5397,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5852 u63 63) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6875 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5513,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6172,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7251 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z515,(R (R Z4951 u63 63) u127 127),Z515,Z515⟩,⟨Z1358,(R Z5665 u100 100),Z1358,Z1358⟩,⟨Z2267,Z6472,Z2267,Z2267⟩,⟨Z3521,(R (R Z7592 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z797 80),Z5269,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5757 u107 107) u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u116 Z2589 116),Z6755,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4079,(R Z7750 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4592 u107 107),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1017 84),(R Z5422 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6952,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4844 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z5549,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z6248,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7286 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z578 80),(R Z5023 u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1393,(R Z5691 u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6532,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3647,Z7639,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5291 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1654 u94 94),(R (R Z5778 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2642 116),(R Z6808 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4246,Z7775,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4648 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z5454,Z1076,Z1076⟩,⟨(R Z1923 u117 117),Z5994,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6993 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4866,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1226 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2194,(R Z6364 u28 28),Z2194,Z2194⟩,⟨Z3376,(R Z7502 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z615,Z5202,Z615,Z615⟩,⟨(R u84 Z1438 84),Z5710,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2449 u79 79) u107 107),Z6588,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3754,Z7682,Z3754,Z3754⟩⟩,⟨⟨(R Z885 u20 20),(R Z5315 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6832,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R (R Z4309 u63 63) u127 127),(R Z7808 u104 104),(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4434 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),Z5375,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1762 u100 100),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2821 u117 117),(R Z6858 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z290,(R Z4716 u117 117),Z290,Z290⟩,⟨(R Z1128 u94 94),Z5494,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z6052,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7185,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z485 74),Z4921,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1288,(R (R Z5646 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2252,Z6428,Z2252,Z2252⟩,⟨Z3488,(R Z7547 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R Z5249 u100 100) u107 107),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1499,(R (R Z5742 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u121 Z2535 121),(R Z6676 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4014 u107 107),(R (R Z7736 u28 28) u104 104),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5403,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1817 u107 107),(R (R Z5856 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2888,Z6901,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4798 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5524 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6192,Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z7256 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4984,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,(R Z5670 u100 100),Z1373,Z1373⟩,⟨Z2287,Z6492,Z2287,Z2287⟩,⟨Z3547,Z7597,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z801 80),Z5274,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5764 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6760,Z2611,Z2611⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7755 u28 28),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5429,Z1046,Z1046⟩,⟨Z1893,Z5962,Z1893,Z1893⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6967,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1207 u20 20),Z5561,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7337,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u74 Z583 74) 80),Z5040,(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨(R u84 Z1425 84),(R Z5695 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2339,(R Z6544 u28 28),Z2339,Z2339⟩,⟨Z3663,(R Z7648 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R Z5299 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5784 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),(R Z6813 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4256,Z7783,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4662,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5463 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4874 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5596 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z6376,Z2206,Z2206⟩,⟨Z3384,(R Z7512 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z5210 u100 100),Z623,Z623⟩,⟨Z1447,Z5715,Z1447,Z1447⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6604,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3823,(R Z7693 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u84 Z894 84),Z5334,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,(R Z5805 u107 107),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6838,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4322 u100 100),Z7819,(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4344,(R Z7826 u104 104),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R Z5354 u100 100) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1735,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1735,Z1735⟩,⟨Z2738,(R (R Z6843 u28 28) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5469 u117 117),Z1105,Z1105⟩,⟨Z1956,(R Z6012 u104 104),Z1956,Z1956⟩,⟨(R u57 Z3020 57),Z7008,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z472 74),Z4887,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1251 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u171 171),Z6400,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3422,(R (R Z7526 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z644,Z5219,Z644,Z644⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6628,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7705,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4476 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R Z5388 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R (R Z5842 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2848,(R Z6864 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z295,(R (R Z4729 u63 63) u127 127),Z295,Z295⟩,⟨(R u7 Z1139 7),Z5500,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3105 116),Z7227,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4933 u117 117),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u74 Z1317 74),(R Z5656 u100 100),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2257,Z6446,Z2257,Z2257⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z5256 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2556 u117 117),(R Z6721 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7742 u28 28),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4559,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1010 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R Z5863 u117 117),Z1825,Z1825⟩,⟨(R u116 Z2909 116),(R Z6912 u104 104),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4827,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5532,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,Z6212,Z2053,Z2053⟩,⟨(R u126 Z3303 126),Z7266,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,(R Z5008 u117 117),Z546,Z546⟩,⟨Z1385,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1385,Z1385⟩,⟨(R Z2294 u100 100),Z6506,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3613,(R Z7613 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5280 u107 107),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u80 Z1638 80),Z5771,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2630,Z6775,Z2630,Z2630⟩,⟨(R Z4218 u107 107),(R Z7763 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z5445 u100 100) u107 107),Z1054,Z1054⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R u121 Z2954 121),Z6978,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4857,Z387,Z387⟩,⟨(R u84 Z1215 84),Z5575,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6284,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7358 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z589 80),(R Z5047 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1430,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1430,Z1430⟩,⟨Z2347,(R Z6556 u28 28),Z2347,Z2347⟩,⟨Z3690,(R Z7655 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),Z5305,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6822,Z2658,Z2658⟩,⟨Z4288,Z7795,Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4391,(R Z7836 u104 104),(R u1 Z15 1)⟩,⟨Z908,(R Z5361 u100 100),Z908,Z908⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6848,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,(R (R Z4691 u63 63) u127 127),Z267,Z267⟩,⟨Z1114,(R Z5473 u107 107),Z1114,Z1114⟩,⟨(R (R Z1971 u104 104) u110 110),Z6020,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3033 57),(R Z7017 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z478 74),Z4892,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u121 Z1271 121),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨Z3430,Z7531,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u79 79),Z5227,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1485,(R Z5734 u117 117),Z1485,Z1485⟩,⟨(R u80 Z2499 80),Z6638,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3976,Z7714,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4499 u100 100) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R Z5393 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1788,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1788,Z1788⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6869 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4772 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6084 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3117 116),(R Z7248 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z500,Z4947,Z500,Z500⟩,⟨Z1341,(R Z5661 u100 100),Z1341,Z1341⟩,⟨Z2261,Z6460,Z2261,Z2261⟩,⟨Z3506,(R Z7589 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R Z5754 u107 107),Z1590,Z1590⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6726 u104 104),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4059,(R Z7747 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4588 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5416 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1833,(R (R Z5868 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2928 u104 104),Z6925,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4840 u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5542 u107 107),Z1196,Z1196⟩,⟨(R u57 Z2086 57),Z6232,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3315 u127 127),Z7274,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u74 Z574 74),(R Z5017 u117 117),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1390,(R Z5680 u100 100),Z1390,Z1390⟩,⟨Z2310,(R Z6516 u104 104),Z2310,Z2310⟩,⟨Z3642,(R Z7633 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z811,Z5285,Z811,Z811⟩,⟨(R u80 Z1649 80),(R Z5775 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6801 u104 104),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R Z4239 u117 117),Z7770,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4645 u63 63) u127 127),Z159,Z159⟩,⟨(R Z1073 u117 117),(R (R Z5450 u100 100) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),Z5988,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),(R Z6987 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4862,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1222,(R (R Z5580 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u74 Z2171 74),Z6356,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3372,(R Z7388 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z606,(R (R Z5055 u63 63) u127 127),Z606,Z606⟩,⟨(R u84 Z1434 84),(R Z5705 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2425 u63 63),Z6576,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3725,(R Z7668 u104 104),Z3725,Z3725⟩⟩,⟨⟨Z859,Z5310,Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4303,Z7800,Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5369 u117 117),Z917,Z917⟩,⟨(R Z1759 u100 100),(R (R Z5831 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2815 126),Z6855,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z271,(R (R Z4707 u63 63) u127 127),Z271,Z271⟩,⟨(R Z1124 u94 94),(R (R Z5487 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6040,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z3059 121),Z7176,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z482 74),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1279 121),(R Z5639 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,Z6420,Z2249,Z2249⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5246 u63 63) u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),(R Z5739 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2512 57),Z6664,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3992,(R Z7733 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z35,Z4516,Z35,Z35⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5399 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1814 u100 100),(R Z5853 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2876 u127 127),(R Z6877 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4783 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5517 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6180,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z518,Z4964,Z518,Z518⟩,⟨Z1359,(R Z5667 u100 100),Z1359,Z1359⟩,⟨Z2280,(R Z6476 u104 104),Z2280,Z2280⟩,⟨Z3524,(R Z7593 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z798 80),Z5270,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5758 u107 107),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2598 116),Z6756,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4083,(R Z7751 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4594 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5423,Z1023,Z1023⟩,⟨Z1876,(R (R Z5872 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z6955,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4845 u100 100) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1204 u20 20),(R (R Z5550 u63 63) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2117 121),Z6252,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z5025 u107 107) u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1421,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1421,Z1421⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6536 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R Z7644 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),(R Z5294 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,(R Z5779 u117 117),Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z6810,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4248,(R Z7777 u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4654,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,(R Z5455 u107 107),Z1077,Z1077⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6994 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4867 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z5584,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,⟨Z3378,Z7503,Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z5204 u117 117),Z618,Z618⟩,⟨Z1439,Z5712,Z1439,Z1439⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6592,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3756,(R Z7689 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z887 u20 20),Z5320,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1718,(R Z5802 u107 107),Z1718,Z1718⟩,⟨(R u116 Z2703 116),Z6833,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R (R Z4310 u63 63) u127 127),(R Z7809 u104 104),(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4456 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z5376,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,(R (R Z5836 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2825,Z6859,Z2825,Z2825⟩⟩,⟨⟨Z291,(R (R (R Z4718 u63 63) u117 117) u127 127),Z291,Z291⟩,⟨Z1129,(R Z5495 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6056,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7203,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z486 74),Z4926,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6430 u104 104),Z2253,Z2253⟩,⟨Z3489,Z7548,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z680 80),(R Z5251 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1553,(R Z5743 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6680 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4019,(R Z7737 u28 28),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4539 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5404 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,(R Z5858 u117 117),Z1819,Z1819⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6905,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4812 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5526 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,(R Z6196 u28 28),Z2042,Z2042⟩,⟨(R u126 Z3204 126),Z7257,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4985,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1378,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1378,Z1378⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6494 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3550,Z7601,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z802 80),Z5275,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5765,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6761,Z2613,Z2613⟩,⟨Z4192,(R Z7756 u28 28),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R (R Z5430 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1894,Z5964,Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z6972 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4849,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),(R Z5562 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2131 u107 107),Z6268,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,(R Z7353 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u74 Z584 74) 80),Z5042,(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1426,(R Z5696 u100 100),Z1426,Z1426⟩,⟨(R Z2342 u110 110),(R Z6548 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3665,(R Z7649 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2649 116),Z6814,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4260,(R Z7787 u104 104),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5464 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z6004,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7000 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6380,Z2207,Z2207⟩,⟨Z3385,Z7515,Z3385,Z3385⟩⟩,⟨⟨Z625,Z5214,Z625,Z625⟩,⟨Z1458,(R (R Z5716 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2454,(R Z6612 u104 104),Z2454,Z2454⟩,⟨Z3824,(R Z7694 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z897,(R Z5336 u117 117),Z897,Z897⟩,⟨Z1726,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1726,Z1726⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6839 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4328,Z7820,Z4328,Z4328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4356 u117 117),Z7827,(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5356 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6844 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4683,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,Z5470,Z1106,Z1106⟩,⟨Z1957,Z6014,Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z7009,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4888 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1265 121),Z5609,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3425,(R Z7527 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u79 79),Z5220,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5730,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6632,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z3939 u107 107),(R Z7707 u104 104),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4478 u100 100) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,(R Z5843 u117 117),Z1773,Z1773⟩,⟨(R Z2849 u63 63),Z6865,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z296,(R (R Z4731 u63 63) u127 127),Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3106 116),(R Z7228 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u74 Z491 74),Z4935,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1322 74),(R Z5658 u100 100),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2258,Z6448,Z2258,Z2258⟩,⟨Z3501,Z7572,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z5750,Z1580,Z1580⟩,⟨Z2560,Z6723,Z2560,Z2560⟩,⟨(R (R Z4048 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5413 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1827,(R Z5864 u117 117),Z1827,Z1827⟩,⟨(R u116 Z2911 116),Z6920,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4837 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,Z5534,Z1177,Z1177⟩,⟨Z2054,(R Z6216 u104 104),Z2054,Z2054⟩,⟨(R u126 Z3304 126),(R Z7267 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z555,Z5010,Z555,Z555⟩,⟨Z1387,(R (R Z5677 u100 100) u107 107),Z1387,Z1387⟩,⟨Z2295,Z6508,Z2295,Z2295⟩,⟨Z3633,Z7614,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R Z5281 u107 107) u117 117),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1639,Z5772,Z1639,Z1639⟩,⟨Z2631,(R Z6796 u28 28),Z2631,Z2631⟩,⟨(R Z4220 u107 107),(R Z7765 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R Z5446 u100 100),Z1060,Z1060⟩,⟨Z1902,Z5980,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z6982 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4858 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6292,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7359 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z5050 u63 63) u127 127),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u84 Z1431 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z6560 u28 28),Z2401,Z2401⟩,⟨Z3691,Z7656,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5306 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5794 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6824 u104 104),Z2659,Z2659⟩,⟨Z4291,Z7797,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4392,(R Z7843 u104 104),(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z5362 u63 63) u100 100) u127 127),Z909,Z909⟩,⟨Z1756,(R (R Z5827 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u126 Z2809 126),Z6849,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,(R (R Z4692 u63 63) u127 127),Z268,Z268⟩,⟨Z1118,(R Z5474 u107 107),Z1118,Z1118⟩,⟨(R (R Z1972 u104 104) u110 110),Z6026,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3034 57),Z7018,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z4893 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u121 Z1274 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,(R Z6412 u28 28),Z2246,Z2246⟩,⟨Z3441,(R Z7534 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1487,Z5736,Z1487,Z1487⟩,⟨(R (R Z2501 u104 104) u110 110),Z6644,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3982,(R Z7723 u104 104),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4506 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5395,Z958,Z958⟩,⟨Z1790,Z5850,Z1790,Z1790⟩,⟨(R (R Z2873 u117 117) u127 127),Z6870,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4774,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6092,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3120,(R Z7249 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z503,(R Z4948 u117 117),Z503,Z503⟩,⟨Z1352,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1352,Z1352⟩,⟨Z2262,Z6464,Z2262,Z2262⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z5267 u63 63) u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1600 u79 79),(R Z5755 u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6727,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4064,(R Z7748 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4590 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5417 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1836,(R Z5869 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6929,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4842 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,Z5545,Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z7278 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z576 74),(R (R Z5020 u63 63) u127 127),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1391,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1391,Z1391⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,⟨Z3644,Z7634,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5288 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1651 80),Z5776,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6802,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨(R Z4240 u117 117),(R Z7771 u104 104),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4646 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1074 u117 117),(R Z5452 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5990 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),Z6988,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4863,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1223,(R Z5581 u117 117),Z1223,Z1223⟩,⟨(R u74 Z2177 74),Z6358,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3373,Z7489,Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R Z5056 u63 63) u127 127),Z609,Z609⟩,⟨(R u84 Z1435 84),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2427 u63 63),Z6580,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3729,Z7672,Z3729,Z3729⟩⟩,⟨⟨Z864,(R (R Z5311 u63 63) u127 127),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5799 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2697 116),Z6830,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4306,Z7802,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4419 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5371,Z932,Z932⟩,⟨(R Z1760 u100 100),(R Z5832 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2816 126),Z6856,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R Z4709 u117 117),Z288,Z288⟩,⟨(R Z1126 u94 94),Z5492,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z6048,Z1977,Z1977⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7178 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4902 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1280 121),Z5641,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z6422,Z2250,Z2250⟩,⟨Z3447,(R Z7541 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R Z5247 u100 100),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u94 94),Z5740,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2515 57),Z6672,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4002 u100 100),(R Z7734 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4519 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5401,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5854,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6878,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4790 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5521 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6184,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),(R Z7253 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,(R (R Z4965 u63 63) u127 127),Z519,Z519⟩,⟨Z1368,(R (R Z5668 u100 100) u117 117),Z1368,Z1368⟩,⟨Z2281,Z6480,Z2281,Z2281⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z799 80),Z5271,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5759 u107 107),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u116 Z2599 116),Z6757,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4084,(R Z7753 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z88,(R Z4595 u107 107),Z88,Z88⟩,⟨Z1032,(R Z5427 u117 117),Z1032,Z1032⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6959,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4846 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R Z5553 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z581,(R (R (R Z5028 u63 63) u107 107) u127 127),Z581,Z581⟩,⟨(R u84 Z1422 84),(R Z5693 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z6538 u28 28),Z2334,Z2334⟩,⟨Z3651,(R Z7645 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z6811,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R (R Z4251 u63 63) u127 127),Z7778,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4656,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1079,Z5461,Z1079,Z1079⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6995 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4869 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,(R (R Z5585 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨Z3380,Z7505,Z3380,Z3380⟩⟩,⟨⟨Z620,Z5206,Z620,Z620⟩,⟨(R u84 Z1440 84),(R Z5713 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6600,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3820,(R Z7690 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u84 Z891 84),(R Z5323 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1720,(R (R Z5803 u107 107) u117 117),Z1720,Z1720⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6834 u104 104),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R (R Z4311 u63 63) u127 127),Z7814,(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4467 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R Z5378 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1764 u100 100),(R (R Z5837 u63 63) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2826,Z6860,Z2826,Z2826⟩⟩,⟨⟨Z292,(R (R (R Z4719 u63 63) u117 117) u127 127),Z292,Z292⟩,⟨(R u7 Z1132 7),Z5496,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6058,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7211,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z487 74),Z4927,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5651 u63 63) u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z6432 u104 104),Z2254,Z2254⟩,⟨Z3491,Z7553,Z3491,Z3491⟩⟩,⟨⟨(R u74 Z683 74),(R Z5252 u100 100),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1554,Z5745,Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z6688 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4022,(R Z7738 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4551 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5406,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1820,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1820,Z1820⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6907 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),Z4816,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5527 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6200,Z2044,Z2044⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7258,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4995 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1379,(R (R Z5672 u100 100) u107 107),Z1379,Z1379⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6496 u28 28),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3551,Z7605,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5276 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R Z5767 u63 63) u127 127),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2625,(R Z6769 u28 28),Z2625,Z2625⟩,⟨Z4196,(R (R Z7759 u28 28) u104 104),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4616 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z5431 u100 100),Z1049,Z1049⟩,⟨Z1895,Z5968,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6973,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4852,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1209 84),Z5563,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨Z3328,(R Z7354 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u74 Z585 74) 80),(R Z5043 u117 117),(R u80 (R u74 Z585 74) 80),(R u80 (R u74 Z585 74) 80)⟩,⟨Z1427,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1427,Z1427⟩,⟨(R Z2344 u110 110),(R (R Z6550 u28 28) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3668,(R Z7651 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5302 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6817,Z2651,Z2651⟩,⟨(R Z4267 u100 100),(R Z7790 u104 104),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4668,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5466,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6006,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7001,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 Z467 74),Z4881,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u57 Z1244 57),Z5598,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2208,(R Z6382 u104 104),Z2208,Z2208⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨Z631,Z5215,Z631,Z631⟩,⟨Z1459,(R Z5717 u107 107),Z1459,Z1459⟩,⟨Z2459,Z6614,Z2459,Z2459⟩,⟨Z3825,(R Z7696 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z899,(R (R Z5339 u63 63) u127 127),Z899,Z899⟩,⟨Z1729,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1729,Z1729⟩,⟨Z2731,(R Z6840 u28 28),Z2731,Z2731⟩,⟨Z4332,Z7822,Z4332,Z4332⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36399 ok36399)
