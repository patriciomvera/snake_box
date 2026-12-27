import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40084 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080947482513244184) (lf 7674728331454972461094) (lf 90117)) (node (lf 88521223381137) (lf 9150638988642703196188) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161600707) (lf 1080990361923141728) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482279) (lf 6125012663782550487052) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 81000834017446539126980612) (lf 1035944469373550603) (lf 1071971072872398928) (lf 81000834017446539126980612)) (node (lf 101166882275492) (lf 1080962874132054068) (lf 101166882275492) (lf 101166882275492)) (node (lf 129206509478091) (lf 134700241584150) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 882790193923571732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 7822230218754297856024) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 112156897542198) (lf 16040452267) (lf 16040452267)) (node (lf 7584096337) (lf 134704670769240) (lf 7584096337) (lf 7584096337)) (node (lf 140754200461496) (lf 828759098526138390) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 102815008792731) (lf 8855473066865280729112) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 8855419045659984740416) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 828753600028393480) (lf 8120901657) (lf 8120901657)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 1053936877918584843) (lf 792726999885283370) (lf 1204359)) (node (lf 12013838499) (lf 1080958476085542956) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366530) (lf 1103464381204840456) (lf 116561924366530) (lf 116561924366530)) (node (lf 66527500755045) (lf 7305649320498383061004) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 136348502524000) (lf 7969930296323065118788) (lf 139275)) (node (lf 102815948431523) (lf 8043699249423435006004) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 1103500666968145956) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 936838887815544852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83417800140907063963435012) (lf 1080947480969265176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 126450683084854) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 630578721601978376) (lf 6107586579) (lf 6107586579)) (node (lf 15973728446) (lf 891795196571336726) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143888236557) (lf 810733701276532764) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 8855392030659290234956) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 7674701293364533772296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 7453376406470775062560) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 1116991672695062580) (lf 855785096081817648) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 8633995055385167888428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047012421) (lf 1103512759717183496) (lf 7047012421) (lf 7047012421)) (node (lf 58830449360938) (lf 7969786150348663422988) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302663) (lf 1117021358502264843) (lf 972888577166475338) (lf 1302663)) (node (lf 26391299309604) (lf 8855419039062914973748) (lf 26391299309604) (lf 26391299309604)) (node (lf 936861435992506508) (lf 1103490772168654896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153054011731837104) (lf 909834881834975252) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48929945346069) (lf 8633941001194523066392) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187619) (lf 9150503897146556252218) (lf 3557187619) (lf 3557187619)) (node (lf 46734747664404) (lf 6124994647185017716744) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178761) (lf 6494019610548032061466) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 7822284264148849655836) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 8855419056655101018196) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 7969930263337716285448) (lf 14967070927) (lf 14967070927)) (node (lf 3260747) (lf 765702103586127908) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 954868683179196480) (lf 8781541988576371720240) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1116987273641721900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094281) (lf 134701583253524) (lf 7047094281) (lf 7047094281)) (node (lf 16175177933) (lf 8781541968785162420236) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 6641602569237720039448) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 134702925938750) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 6493974572352735019030) (lf 1859763) (lf 1859763))) (node (node (lf 119307817394313) (lf 9150539907251877609496) (lf 119307817394313) (lf 119307817394313)) (node (lf 1098979476296319140) (lf 8043699256020504772672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14966907031) (lf 6493974564656153624584) (lf 14966907031) (lf 14966907031)) (node (lf 3195157) (lf 936833391868379162) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 8486484144393913319452) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 9150666041026793046100) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 891789696731086860) (lf 7181492323) (lf 7181492323)) (node (lf 3187075) (lf 7969930278730879074340) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 1035913685262712860) (lf 7969885243834116915238) (lf 548871)) (node (lf 7084274890716363292816) (lf 7822230229749414133804) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8338874188302428700867) (lf 1117024657037197408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 7231817308207136849932) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293082253) (lf 1117009264881107028) (lf 7674737351848366751806) (lf 95118293082253)) (node (lf 101166882259080) (lf 8633913994989921583156) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416439491) (lf 134702523744288) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192058031) (lf 84669374873620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 981901273039798326) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 630578715964833800) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105589) (lf 7969786155846221561878) (lf 2105589) (lf 2105589))) (node (node (lf 120409073885339) (lf 6641602571436743295004) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 1053947873035288640) (lf 16711622809) (lf 16711622809)) (node (lf 136903762026649) (lf 747672311913824264) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162407) (lf 855785095008075808) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 1116987273641295883) (lf 7453340383171314171946) (lf 1597587)) (node (lf 15235080355) (lf 7527136367765052981292) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 1103473177297993736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032807) (lf 828753600296828940) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 128649974808587) (lf 972885278631592004) (lf 253963)) (node (lf 129205167055019) (lf 8855355988668131672116) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336164282380) (lf 1103489671985922086) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789796432) (lf 936839987327189012) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1237015) (lf 7822257240352062128152) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 126450683117622) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 747672307484491784) (lf 14295916691) (lf 14295916691)) (node (lf 17249018097) (lf 972859989864153110) (lf 17249018097) (lf 17249018097))) (node (node (lf 17594132414476) (lf 8855247889082935050268) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564735) (lf 8634058123372137234508) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 7674728314962298044424) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244351) (lf 909815092638990368) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 105557411676171) (lf 972878686393663536) (lf 13221568645)) (node (lf 12148056227) (lf 954857685445673004) (lf 12148056227) (lf 12148056227)) (node (lf 5436399625) (lf 1103469879031496716) (lf 5436399625) (lf 5436399625)) (node (lf 131407411962059) (lf 936849886958714892) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 6641530511643681980440) (lf 999913473465630800) (lf 1695903)) (node (lf 97318390292645) (lf 1053941275965521972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 134701986414640) (lf 1695823) (lf 1695823)) (node (lf 1153054011597390000) (lf 936857579513495572) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 18143619751945) (lf 8043699234030272217112) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 8634058113476532584506) (lf 12550840499) (lf 12550840499)) (node (lf 134154915848402) (lf 7305586267904576503816) (lf 134154915848402) (lf 134154915848402)) (node (lf 3293449) (lf 7453250302382673575962) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 8633941003393546321948) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 1053958868151566420) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 999873891047030792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211615) (lf 855785095276511268) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9731907717) (lf 1035933476472012864) (lf 891820490707484740) (lf 9731907717)) (node (lf 1035923583015338118) (lf 8855473077860397006892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 134703328296980) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 936825695286984716) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 7527046284777389129752) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1116994970222805046) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1103503967650562116) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 7969714098252183502870) (lf 2007253) (lf 2007253))) (node (node (lf 972865490711134344) (lf 8634058094784834912280) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638307680295) (lf 9150503900445091135552) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060287819926) (lf 7305631303900850290696) (lf 122060287819926) (lf 122060287819926)) (node (lf 3211543) (lf 828752502127362080) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293663) (lf 1035913683048071196) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231119008) (lf 1080983764853325914) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772475619) (lf 999876089398591500) (lf 15772475619) (lf 15772475619)) (node (lf 9060483083) (lf 828759099599880230) (lf 9060483083) (lf 9060483083))))) (node (node (node (node (lf 286739) (lf 1116978477548142603) (lf 8781559997477323096102) (lf 286739)) (node (lf 864779649745617040) (lf 9150395803058917769260) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5704884293) (lf 1080992560946430052) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 8781343810401557757964) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 6711672839) (lf 7453376426261984362564) (lf 112710479093893)) (node (lf 58826892337187) (lf 8043645206227906461748) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982156300482) (lf 1103500666699710496) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407411994831) (lf 882793492458504212) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 29139004465171) (lf 864774695634255896) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 1053958868151468086) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118928) (lf 6051162634893771505672) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248936159) (lf 936849887629803542) (lf 17248936159) (lf 17248936159))) (node (node (lf 120409073868947) (lf 774704904257503260) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293674) (lf 1080969471202197568) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033349713947) (lf 7305703361494888349704) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 936849888300892192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 918833285130780683) (lf 7674737340853250474026) (lf 872488965)) (node (lf 1351717) (lf 864785693166534700) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 1103486371437723656) (lf 6912860231) (lf 6912860231)) (node (lf 8121098345) (lf 7231889365801174908940) (lf 8121098345) (lf 8121098345))) (node (node (lf 385055) (lf 136348502524004) (lf 8781560015069509140550) (lf 385055)) (node (lf 1053944579064430763) (lf 954862083760619572) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724082829) (lf 1103512761730449446) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107217) (lf 93465468026900) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256632915856673923078) (lf 8486340027006813945880) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953460881) (lf 1080990361923141686) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 882780298318872584) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7231844337501482516506) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575436) (lf 85768349859868) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356211759) (lf 1053954470105088076) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 7453376393276635529224) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 999887085186564128) (lf 3162439) (lf 3162439)))) (node (node (node (lf 882795696314450053) (lf 6711328779) (lf 7305766433879904206896) (lf 882795696314450053)) (node (lf 12148056197) (lf 9150539918246993887276) (lf 12148056197) (lf 12148056197)) (node (lf 5973352517) (lf 134702523580428) (lf 5973352517) (lf 5973352517)) (node (lf 1071986469458690250) (lf 7305793435686459179020) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1140957193) (lf 7526974227183351070744) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 1053941275965554740) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 134703731900490) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 972891874627551252) (lf 811091) (lf 811091))) (node (node (lf 396334361072549896) (lf 8855355973274968883224) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 12550824083) (lf 1035930175722520634) (lf 12550824083) (lf 12550824083)) (node (lf 14564352199) (lf 5903651732698609958920) (lf 14564352199) (lf 14564352199)) (node (lf 3260685) (lf 7969786158045244817434) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 8486421093999130017820) (lf 10805829787) (lf 10805829787)) (node (lf 4362584096) (lf 1053958868151599188) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901328) (lf 720652908340871180) (lf 53332622901328) (lf 53332622901328)) (node (lf 3309929) (lf 101166076461092) (lf 3309929) (lf 3309929)))) (node (node (node (lf 106507) (lf 112156897542155) (lf 972886383511928902) (lf 106507)) (node (lf 12416589991) (lf 864790088797044788) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 16442523668) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897071) (lf 101165136265236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940553) (lf 774702705502683160) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 105559559241782) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1103500669249847366) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 6494001593950499291158) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1035911484024815640) (lf 1269787) (lf 1269787)) (node (lf 531458844581576742) (lf 8486457142587358347328) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526963769429) (lf 8191075019440519381000) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 7305658338692754096160) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293661) (lf 1035913683048103964) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1117012562409193562) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 6051207673089068548108) (lf 15772442787) (lf 15772442787)) (node (lf 83571943850008) (lf 891813892429758502) (lf 83571943850008) (lf 83571943850008))))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1071947978162110502) (lf 1106053)) (node (lf 2885984291) (lf 94564442882092) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 9150666050922397696102) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008761233574) (lf 7231844329804901122060) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 918820095555379332) (lf 126450683084811) (lf 891820485338775620) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 8633941016587685855284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 1103478676735262756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 87967909806100) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 83569326604312) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 119853479051318) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 7231754255613330292744) (lf 6107603027) (lf 6107603027)) (node (lf 17181819102) (lf 7674728322658879438870) (lf 17181819102) (lf 17181819102))) (node (node (lf 981886983818403986) (lf 7084360458003596869660) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276715) (lf 9150666030031676768320) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033282596890) (lf 891813890416492552) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244331) (lf 855771897110446112) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 1053941277911760948) (lf 8191264189316566958122) (lf 1409392645)) (node (lf 29140078338053) (lf 7822338316140471222316) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843527) (lf 1103496267042521096) (lf 15503843527) (lf 15503843527)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1080990361923141643) (lf 999907975907491910) (lf 1187975)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1103500667370799146) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 104465953177620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 711652314142883974) (lf 7822284261949826400280) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497320592) (lf 1117024657037197366) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 972852292208459784) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 6272631660065350516762) (lf 3260675) (lf 3260675))) (node (node (lf 10738704524) (lf 837755299040804892) (lf 10738704524) (lf 10738704524)) (node (lf 11732412989545260630046) (lf 9150639015030982262860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312102422429726) (lf 891787499989942280) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3293511) (lf 7305676355290286866468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 136347495350283) (lf 7453376415266868084784) (lf 319495)) (node (lf 56628540203047) (lf 9150566939844758159404) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973254153) (lf 1103503963892465676) (lf 5973254153) (lf 5973254153)) (node (lf 1071985919098699946) (lf 7453376395475658784780) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 8486204919017992585240) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 8855473082258443518004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 16443179112) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 118754235842580) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462601) (lf 954846690597830680) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557179412) (lf 9150620990736868098106) (lf 3557179412) (lf 3557179412)) (node (lf 14564253847) (lf 693629116385280008) (lf 14564253847) (lf 14564253847)) (node (lf 3260687) (lf 7674728324857902694426) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8486457122796149047324) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 8855473099850629562452) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332220182560) (lf 792710503452540940) (lf 53332220182560) (lf 53332220182560)) (node (lf 3285391) (lf 882795693897973796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 116557293027412) (lf 111063023288394) (lf 1155085)) (node (lf 11879620745) (lf 98962489393204) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 1103490770423824406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143398363182) (lf 999881586956746772) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 810731499434704920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 1116998268757737526) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 134703731245130) (lf 6510223437) (lf 6510223437)) (node (lf 8121139288) (lf 747680008495218710) (lf 8121139288) (lf 8121139288))) (node (node (lf 85231410240267290920763402) (lf 1035911484024848408) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 981890278326222912) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865689) (lf 6493992579054663139336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 7453250305681208459296) (lf 3277083) (lf 3277083))) (node (node (lf 87046200935750735069642768) (lf 8634112140179386712092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 126450683117664) (lf 13624713411) (lf 13624713411)) (node (lf 57181383442468) (lf 7305586270103599759372) (lf 57181383442468) (lf 57181383442468)) (node (lf 83571944194072) (lf 999900283486847014) (lf 83571944194072) (lf 83571944194072)))))) (node (node (node (node (node (lf 155653) (lf 1116976279532273688) (lf 882796793409601574) (lf 155653)) (node (lf 106113677893785) (lf 9150666010240467468316) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235342531) (lf 1117019159478976608) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 6272586616372495335436) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017453136196747268) (lf 1053958870097805396) (lf 118759604682840) (lf 81000834017453136196747268)) (node (lf 96768164659336) (lf 1116991671687888948) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 1103469879971020826) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090799) (lf 891797393312530452) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812127763) (lf 8043591147639215128600) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1035940071326974006) (lf 12819226791) (lf 12819226791)) (node (lf 6510223377) (lf 1103512765085892696) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410180837560) (lf 7305703369191469744150) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120407194837147) (lf 9150620972045170425880) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 9150566950839874437184) (lf 12953526425) (lf 12953526425)) (node (lf 16711885013) (lf 7305658325498614562824) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 7674638256163890004000) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 1080958476085461003) (lf 936849888971980842) (lf 1335431)) (node (lf 15235063971) (lf 1116987273641377836) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 1103466580228128776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274597) (lf 7453223273088327909388) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 136347495694347) (lf 8191291225207982391364) (lf 253969)) (node (lf 129204227498147) (lf 918833286473154612) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 1103503965503078436) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 90166933094420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980732527781374738436) (lf 1116976278525100056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 128649974775862) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 675614712372822024) (lf 1745107) (lf 1745107)) (node (lf 2105593) (lf 7674755344256643710998) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 810733701544968220) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 9150539935839179931724) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410684874907) (lf 855758702970912776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260721) (lf 7674737335355692335136) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 1116991671687872523) (lf 891813893100847152) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8855355984270085161004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4765294601) (lf 134699569807372) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245323) (lf 792710507210866700) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433735) (lf 1117024658043895920) (lf 1071967769371410506) (lf 1433735)) (node (lf 26391299309580) (lf 9150566944242804670516) (lf 26391299309580) (lf 26391299309580)) (node (lf 1062963875027697804) (lf 1103496269726875696) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1085498367919390896) (lf 936856480001851412) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143619768329) (lf 8855301930079440338968) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 954865382027067450) (lf 3959873587) (lf 3959873587)) (node (lf 48384216432660) (lf 6493929528659879837704) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211529) (lf 828755800259641370) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 864776896805077020) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 9150566961834990714964) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 8191291192222633558024) (lf 14967070879) (lf 14967070879)) (node (lf 3342667) (lf 7305703376888051138596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 105559559241739) (lf 7969903263730184568880) (lf 1630343)) (node (lf 11745419427) (lf 1035922479141126188) (lf 11745419427) (lf 11745419427)) (node (lf 7047159817) (lf 134701985955860) (lf 7047159817) (lf 7047159817)) (node (lf 16175177901) (lf 7674755338759085572108) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 774702702415675416) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 102261024309302) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1103490773510832196) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 828750302432985110) (lf 1728691) (lf 1728691))) (node (node (lf 119309428072601) (lf 981868288093667352) (lf 119309428072601) (lf 119309428072601)) (node (lf 134152768102578) (lf 918839883542921280) (lf 134152768102578) (lf 134152768102578)) (node (lf 122060287918278) (lf 828750301493461000) (lf 122060287918278) (lf 122060287918278)) (node (lf 3227925) (lf 8781587012478017601562) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 8634058096983858167836) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 119853479100506) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 909804095509004300) (lf 6913024067) (lf 6913024067)) (node (lf 3219847) (lf 936838889426518052) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 891803992664358950) (lf 155659)) (node (lf 725166411895472272) (lf 810742497369554988) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1613893) (lf 1053968763756265572) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 1117009263874179083) (lf 7969885257028256448574) (lf 112710479126669)) (node (lf 1400875) (lf 9150422829054728552500) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 1103489671583268896) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194319) (lf 792721498568917012) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 8633886957998994522136) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 116554675683382) (lf 35737416622125) (lf 35737416622125)) (node (lf 131955422773452) (lf 5534653800828964536328) (lf 131955422773452) (lf 131955422773452)) (node (lf 2105581) (lf 8781442895090918227990) (lf 2105581) (lf 2105581))) (node (node (lf 102815008776339) (lf 7084324429206577840156) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116998273120764056) (lf 1080969471202164800) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 136354006204568) (lf 6494019600652427411464) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211559) (lf 882806692772347936) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 98959670804491) (lf 7969849217236121141290) (lf 1597603)) (node (lf 12013887651) (lf 7822284272944942678060) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366468) (lf 1103475376321282056) (lf 116561924366468) (lf 116561924366468)) (node (lf 66528037642341) (lf 7305658327697637818380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385035) (lf 131948912345095) (lf 999906876395864132) (lf 385035)) (node (lf 129205167022243) (lf 9150503893848021368884) (lf 129205167022243) (lf 129205167022243)) (node (lf 43985633050636) (lf 1103490771497566246) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129789796400) (lf 91266444738580) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 30238650343447) (lf 8043618169236979400728) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766673) (lf 128649974808630) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 792708304429285384) (lf 1794259) (lf 1794259)) (node (lf 17249018049) (lf 1071939182069088278) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944663597068) (lf 9150395794262824747036) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244535) (lf 9150566957436944203852) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 7969876220142187741192) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277119) (lf 936836690403262496) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 119852807667723) (lf 999900284157935664) (lf 11074117765)) (node (lf 99517413499043) (lf 954857685714108460) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159879) (lf 1103472078054785036) (lf 7047159879) (lf 7047159879)) (node (lf 131407411962027) (lf 101164465848332) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 702645108377616408) (lf 1071971067906293840) (lf 1695919)) (node (lf 97318390292621) (lf 1080962874132398132) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 134702926594110) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 108858631045140) (lf 974947) (lf 974947))) (node (node (lf 48930482233365) (lf 918817893310365720) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170915) (lf 102261293056058) (lf 12148170915) (lf 12148170915)) (node (lf 134154714497220) (lf 7674521149379438624776) (lf 134154714497220) (lf 134154714497220)) (node (lf 3178765) (lf 7674611231267590848538) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 8855301932278463594524) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1080980466318442580) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1071931485487693832) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277151) (lf 882806693040783396) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10268778629) (lf 1035933474257109003) (lf 936856486981271620) (lf 10268778629)) (node (lf 11879637157) (lf 9150620983040286703660) (lf 11879637157) (lf 11879637157)) (node (lf 50033081294923) (lf 134703462531092) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 720658405899026452) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 7822194189957278826520) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 918839882200645686) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 134703328591940) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 720658410730946582) (lf 2007221) (lf 2007221))) (node (node (lf 972878685320454294) (lf 8855419023669752184856) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 34638307581975) (lf 8043735284817523802176) (lf 34638307581975) (lf 34638307581975)) (node (lf 122059885166742) (lf 7453205256490795139080) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227927) (lf 7305649331493499338784) (lf 3227927) (lf 3227927))) (node (node (lf 18143888220177) (lf 1053928081825988636) (lf 18143888220177) (lf 18143888220177)) (node (lf 1153027620231053472) (lf 1117012562409160794) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007363) (lf 76972793430028) (lf 15504007363) (lf 15504007363)) (node (lf 131950455947275) (lf 7969786164642314584102) (lf 131950455947275) (lf 131950455947275))))) (node (node (node (node (lf 548883) (lf 864785690750451723) (lf 7969930279830390702118) (lf 548883)) (node (lf 864779649611399312) (lf 864785690750533676) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 6778626117) (lf 1117021358502264932) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 6493974566855176880140) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 9060515936) (lf 7674737355146901635140) (lf 112711552835717)) (node (lf 58827831877675) (lf 864790090944610356) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228418) (lf 1103503965234642976) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411994799) (lf 891800691847462932) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801122323) (lf 918817891968008216) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 1080980466318344246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131955422773392) (lf 6124949611188743929864) (lf 131955422773392) (lf 131955422773392)) (node (lf 17248936127) (lf 101165136936982) (lf 17248936127) (lf 17248936127))) (node (node (lf 837756402579759250) (lf 8486276978811053899804) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34088820293658) (lf 1116998268758032448) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154083914) (lf 7674638242969750470664) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326247) (lf 972878685319921696) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 98965106982964) (lf 891806191687614506) (lf 1409359877)) (node (lf 29140078338083) (lf 8633941012189639344172) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 1103489669972656136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 7305676342096147333132) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 647199) (lf 136347495727115) (lf 7969930297422576746566) (lf 647199)) (node (lf 1053944578930204834) (lf 8486457135990288580660) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871749) (lf 1103478677137915946) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107185) (lf 891809487940616212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256632915856606773254) (lf 8633913979596758794264) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174817457) (lf 1117019159478976566) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 891787497707831304) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 7305631313796454940698) (lf 3219847) (lf 3219847))) (node (node (lf 10738704538) (lf 85768618295324) (lf 10738704538) (lf 10738704538)) (node (lf 35738356211743) (lf 1080976068271964236) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 7674737322161552801800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 1071944679627227168) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 126452897726518) (lf 7305793455477668479024) (lf 1105927)) (node (lf 810742502000967812) (lf 981879283209945132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047094341) (lf 1103490769752735756) (lf 7047094341) (lf 7047094341)) (node (lf 1071986469458690218) (lf 7453367388276404027404) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731789) (lf 7822122132363240767512) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 1080962874132430900) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 134704134553680) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 999913472794427412) (lf 811059) (lf 811059))) (node (node (lf 88520954929289) (lf 9150503878454858579992) (lf 88520954929289) (lf 88520954929289)) (node (lf 837768498751226002) (lf 1080966172667314234) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564352151) (lf 7231817306008113594376) (lf 14564352151) (lf 14564352151)) (node (lf 3162383) (lf 8781442897289941483546) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 8633995046589074866204) (lf 10805829783) (lf 10805829783)) (node (lf 35738289045536) (lf 1080980466318475348) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332622901280) (lf 738667307118788620) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342697) (lf 1071957877390688292) (lf 3342697) (lf 3342697)))) (node (node (node (lf 221195) (lf 1035940071326973963) (lf 108864000032838) (lf 221195)) (node (lf 11879637129) (lf 918833285130797108) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 1103478675795738646) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143666995246) (lf 891795194289242132) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11879587985) (lf 8633850929201975492632) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 105559827677238) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1103503967784779846) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 1053925882802733080) (lf 32437673631771) (lf 32437673631771)) (node (lf 531458844581576726) (lf 8634031095177303195712) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287332377) (lf 720650714149552136) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 7674593220167616217120) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 1053928081826021404) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 9150621008329054142554) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 6272568601973985820684) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 918817895927611416) (lf 909828290939273254) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1204357) (lf 94564442800139) (lf 828759099868315690) (lf 1204357)) (node (lf 2886000675) (lf 94564711317548) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 9150666053121420951658) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857387475110) (lf 7305631306099873546252) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918828891648401540) (lf 128651921014880) (lf 8781541999571487998020) (lf 918828891648401540)) (node (lf 90068884532267569981440010) (lf 8855301945472603127860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 134702523777060) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 765702099425329172) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 83569595039768) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 1053962166686400566) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 7305541231908302716936) (lf 5704933443) (lf 5704933443)) (node (lf 17181819070) (lf 882787997316579350) (lf 17181819070) (lf 17181819070))) (node (node (lf 981886983952621714) (lf 7527082315773431414812) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276699) (lf 954875277631717452) (lf 105015911276699) (lf 105015911276699)) (node (lf 423388398255423514) (lf 936849886690279432) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3260715) (lf 7305793446681575456800) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 1053941275965161483) (lf 909820590197129258) (lf 2483134469)) (node (lf 55528894341157) (lf 8043699245025388494892) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1103500665089097736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320979018) (lf 765688909446594572) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1302673) (lf 1117019160485757030) (lf 1071965570348154950) (lf 1302673)) (node (lf 26941055131661) (lf 981883681256456244) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 134701583761450) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 114361557975060) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 8043645190834743672856) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 864793389747929146) (lf 1466419) (lf 1466419)) (node (lf 48384216547396) (lf 999873890375335944) (lf 48384216547396) (lf 48384216547396)) (node (lf 3285391) (lf 828752501724708890) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 837755299309240348) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 9150666036628746534988) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070927) (lf 8781541966586139164680) (lf 14967070927) (lf 14967070927)) (node (lf 3342663) (lf 7674611236765148987428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 102261292744715) (lf 7674737344151785357360) (lf 581639)) (node (lf 10846928735012479320070) (lf 94564711661612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7046995977) (lf 134699570495500) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 7674737324360576057356) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 8633778871607937433624) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 9150620987438333214772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 134706147819630) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 130849266532372) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507017) (lf 8486457120597125791768) (lf 119307280507017) (lf 119307280507017)) (node (lf 29140413874196) (lf 9150639005135377612858) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967005383) (lf 6051252706886319079432) (lf 14967005383) (lf 14967005383)) (node (lf 3293455) (lf 882790196339834906) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 8634031075386093895708) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 9150621005030519259220) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 101164465160204) (lf 1859683) (lf 1859683)) (node (lf 3309935) (lf 7674737337554715590692) (lf 3309935) (lf 3309935)))) (node (node (node (lf 42334217805837) (lf 116554675683339) (lf 972891881070067792) (lf 42334217805837)) (node (lf 12416491657) (lf 98962757828660) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 1103496267982045206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 82470351585300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 6862999526919656341528) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 954875276826345526) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 134704133898320) (lf 7583965261) (lf 7583965261)) (node (lf 8121024600) (lf 8781397859094644441110) (lf 8121024600) (lf 8121024600))) (node (node (lf 85232590831888008332066826) (lf 1053925882802765848) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288703129) (lf 981890278594658368) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120967257) (lf 828752500516749320) (lf 8120967257) (lf 8120967257)) (node (lf 3326235) (lf 7969759139746015428640) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919787536) (lf 8855473069064303984668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 128649974808672) (lf 14161584323) (lf 14161584323)) (node (lf 55531914428452) (lf 7453160222693544607756) (lf 55531914428452) (lf 55531914428452)) (node (lf 83571944226840) (lf 101166210678822) (lf 83571944226840) (lf 83571944226840)))))) (node (node (node (node (node (lf 286725) (lf 85770967449628) (lf 7453376409769309945894) (lf 286725)) (node (lf 106113677893777) (lf 810742494550982700) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 1080992560946430048) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 828747003226963980) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95117487743109) (lf 1080980467862077524) (lf 130854232637544) (lf 95117487743109)) (node (lf 101166211170440) (lf 837768493180338228) (lf 101166211170440) (lf 101166211170440)) (node (lf 129206375243971) (lf 134702523695130) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194343) (lf 936833390257324052) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 810731502253277208) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1053954470104891446) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 134705073422430) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905573990584) (lf 7453277321781414592534) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 102814874558611) (lf 9150638986443679940632) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 105559827939392) (lf 16711688377) (lf 16711688377)) (node (lf 14564368537) (lf 7453232278088559411208) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 792721502327144480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 1116987273641295879) (lf 101166479114282) (lf 1597575)) (node (lf 11476983971) (lf 837764095402262572) (lf 11476983971) (lf 11476983971)) (node (lf 112163408068740) (lf 1103469878763061256) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642343) (lf 7969732107153134878732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385041) (lf 126452897726564) (lf 936856481612562500) (lf 385041)) (node (lf 129205167038635) (lf 918833286741590068) (lf 129205167038635) (lf 129205167038635)) (node (lf 43985633099844) (lf 134701181108260) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856716849) (lf 101166210138132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 7084387477402337886232) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460909) (lf 131948912312374) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 693629111150739464) (lf 14698586323) (lf 14698586323)) (node (lf 2105585) (lf 936831192845123606) (lf 2105585) (lf 2105585))) (node (node (lf 18143888187405) (lf 8486313007608072929308) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 981896875395989580) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309873) (lf 891800694129475616) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 102258474139659) (lf 909828291610361904) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 9150503889449974857772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973352519) (lf 1103464381473275916) (lf 5973352519) (lf 5973352519)) (node (lf 131407546245291) (lf 855785093665898508) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695879) (lf 1117024657037197323) (lf 972891875701358672) (lf 1695879)) (node (lf 24741830492172) (lf 98962758172724) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062962225558880396) (lf 1103500667773452336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818464107209818288) (lf 107759119400980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48930482233367) (lf 9150449835259330035736) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405347) (lf 8634031091878768312378) (lf 3691405347) (lf 3691405347)) (node (lf 119311307530437) (lf 828744803935240200) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 7231889373497756303386) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 864776897073512476) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 116554944217172) (lf 12819325103) (lf 12819325103)) (node (lf 1827023) (lf 936823496263729160) (lf 1827023) (lf 1827023)) (node (lf 3244369) (lf 7969786163542802956324) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 105562176782400) (lf 936845486496284720) (lf 1122313)) (node (lf 15503515811) (lf 1080958476085919788) (lf 15503515811) (lf 15503515811)) (node (lf 468422745127436356) (lf 16443179028) (lf 468422745127436356) (lf 468422745127436356)) (node (lf 15906480301) (lf 909804097522712588) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 6862963498122637312024) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 102261292744758) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1103496271069052996) (lf 16040730831) (lf 16040730831)) (node (lf 134155586912434) (lf 7305631311597431685142) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 119309428007049) (lf 981868288362102808) (lf 119309428007049) (lf 119309428007049)) (node (lf 134152566751396) (lf 918839883811356736) (lf 134152566751396) (lf 134152566751396)) (node (lf 122060287918230) (lf 7010483398720960593928) (lf 122060287918230) (lf 122060287918230)) (node (lf 3277077) (lf 972862188887408666) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 9150566931048665137180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 1035947767908532314) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181459523) (lf 936825693675880460) (lf 7181459523) (lf 7181459523)) (node (lf 83571943604235) (lf 828755801064947750) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 286731) (lf 1053928083772227612) (lf 8781541983078813581350) (lf 286731)) (node (lf 864779649745649816) (lf 810742497637990444) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5167947843) (lf 1080990361923141732) (lf 5167947843) (lf 5167947843)) (node (lf 131407143526599) (lf 7453178237092054122508) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 1035947767908483083) (lf 891817186803892286) (lf 112711552868493)) (node (lf 25841543503907) (lf 7527136372163099492404) (lf 25841543503907) (lf 25841543503907)) (node (lf 129207314800843) (lf 1103490771094913056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 101165807435796) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 8855247886883911794712) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 116554944118838) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912791199888) (lf 5682227753418909384712) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007277) (lf 855785094336987158) (lf 2007277) (lf 2007277))) (node (node (lf 120407194820755) (lf 7527046286976412385308) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1116998268757999680) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 891813892027105312) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950718084) (lf 837768490630152203) (lf 7453367404769078444074) (lf 873787397950718084)) (node (lf 15235113123) (lf 8043645201829859950636) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1103478674856214536) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 7453232280287582666764) (lf 7584161893) (lf 7584161893))) (node (node (lf 647179) (lf 131948912345099) (lf 1071964470836527172) (lf 647179)) (node (lf 837765199746654370) (lf 8043735278220454035508) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724082885) (lf 1103500667102363686) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789599792) (lf 792726996127137812) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 84022336846697872777953286) (lf 837753100017549336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 131948912345142) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 101164196724744) (lf 1728707) (lf 1728707)) (node (lf 17248952513) (lf 828750302701420570) (lf 17248952513) (lf 17248952513))) (node (node (lf 17594132365324) (lf 864776894657511452) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244527) (lf 112156897706060) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 8191237149027105013768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309887) (lf 8781587015776552484896) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 9060483126) (lf 101166881767472) (lf 13221601413)) (node (lf 12148121765) (lf 8634031084182186917932) (lf 12148121765) (lf 12148121765)) (node (lf 5973270537) (lf 1103475376589717516) (lf 5973270537) (lf 5973270537)) (node (lf 131407411765419) (lf 1071957875780075532) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 927837191354318982) (lf 6862891440528599253016) (lf 999917871512141912) (lf 927837191354318982)) (node (lf 95119232770189) (lf 1116991671688233012) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 134703329247300) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 936859778536783892) (lf 974931) (lf 974931))) (node (node (lf 48929945329673) (lf 918817893578801176) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170899) (lf 1053944574500405306) (lf 12148170899) (lf 12148170899)) (node (lf 134154915848388) (lf 7969669054559328321544) (lf 134154915848388) (lf 134154915848388)) (node (lf 3195149) (lf 828759098794573850) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1117009263874277460) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 675616911396077580) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 909828290805055524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268844169) (lf 1053947874981527616) (lf 107764488405060) (lf 10268844169)) (node (lf 12416508069) (lf 9150638997438796218412) (lf 12416508069) (lf 12416508069)) (node (lf 58829174317131) (lf 134704133701652) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929871) (lf 747680004065902612) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715081) (lf 8043555118842196099096) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 954868679756480566) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1103512763743715396) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 6272631657866327261206) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576584) (lf 9150566928849641881624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 65425170161703) (lf 954868680561950784) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 7674566185375712411656) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 738678306798600224) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 1080949679992864796) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027619828400288) (lf 1035947767908565082) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 1071933684510261260) (lf 15504007331) (lf 15504007331)) (node (lf 702645113813434392) (lf 855785095410728998) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 548899) (lf 918828887084204043) (lf 936839988938145830) (lf 548899)) (node (lf 1335331) (lf 954857684640120876) (lf 1335331) (lf 1335331)) (node (lf 5167947781) (lf 1117024657037197412) (lf 5167947781) (lf 5167947781)) (node (lf 130857387704518) (lf 828750301761896460) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 112711552966797) (lf 6711672843) (lf 7969885260326791331908) (lf 112711552966797)) (node (lf 58827831894059) (lf 864790091213045812) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398221003) (lf 134700912672800) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943823) (lf 936836688792256532) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004497941) (lf 954846689523843096) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 1117009263874179126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131955422757008) (lf 6272523563778688778248) (lf 131955422757008) (lf 131955422757008)) (node (lf 17248805055) (lf 7305793441184017317910) (lf 17248805055) (lf 17248805055))) (node (node (lf 981871590655615122) (lf 8633850931400998748188) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34088820228122) (lf 9150620994035402981440) (lf 34088820228122) (lf 34088820228122)) (node (lf 51683154083866) (lf 792708308187611144) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162411) (lf 101165808025632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 98962757812235) (lf 8781541985277836836906) (lf 2483101701)) (node (lf 55528357404707) (lf 8855301941074556616748) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893165251) (lf 1103490769484300296) (lf 13893165251) (lf 13893165251)) (node (lf 1925227) (lf 7453250294686092181516) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 1053968763756265483) (lf 936857581124190278) (lf 647215)) (node (lf 1053944579064422562) (lf 8634031088580233429044) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713566560397) (lf 134702523826218) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 936845484885409812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268893331) (lf 8855274908481676066840) (lf 10268893331) (lf 10268893331)) (node (lf 16174686353) (lf 1080992560946430006) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 909801896485748744) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7969714100451206758426) (lf 3227907) (lf 3227907))) (node (node (lf 87971467575436) (lf 1053928081825644572) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576148527) (lf 1117004865827799116) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 7969885227341442498568) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 126450682740747) (lf 7674728336952530599984) (lf 73735)) (node (lf 1368103) (lf 8634058105779951190060) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 1103496267310956556) (lf 5436383241) (lf 5436383241)) (node (lf 1071986469458493610) (lf 7674728317161321299980) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473613) (lf 702645111196188696) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 1116991671688265780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 134704671424600) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 114356189265940) (lf 679987) (lf 679987))) (node (node (lf 101715631349911) (lf 8043735262827291246616) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 1116994970223149114) (lf 1482805) (lf 1482805)) (node (lf 14967054535) (lf 7305604282303086018568) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 855785094605422618) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 9150503880653881835548) (lf 12819112095) (lf 12819112095)) (node (lf 4362469408) (lf 1117009263874310228) (lf 4362469408) (lf 4362469408)) (node (lf 53332622835744) (lf 747674506507747340) (lf 53332622835744) (lf 53332622835744)) (node (lf 3162479) (lf 7305793448880598712356) (lf 3162479) (lf 3162479)))) (node (node (node (lf 352267) (lf 1053954470104891403) (lf 1071965575314260038) (lf 352267)) (node (lf 12416508041) (lf 954862082686631988) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 134702523662358) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 936831191234035732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 8855211858086892765208) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 1053947873035026486) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 134703462809670) (lf 6510223439) (lf 6510223439)) (node (lf 66528373178456) (lf 7305658333195195957270) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 50031738724379) (lf 1080947480969609240) (lf 50031738724379) (lf 50031738724379)) (node (lf 531454995955236886) (lf 8855392024062220468288) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 8120901717) (lf 8781370829800298774536) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 747685506053357600) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293649) (lf 1080949679992897564) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 9150639022727563657306) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789)) (node (lf 954846692946640920) (lf 936849888703545382) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1335429) (lf 94564711235595) (lf 7305703380186586021930) (lf 1335429)) (node (lf 11208532131) (lf 1035922479140749356) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1103458883646619656) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 7453205258689818394636) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828892453732493) (lf 128649974775819) (lf 7674755369545411149892) (lf 918828892453732493)) (node (lf 102816082665643) (lf 9150449850652492824628) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1103490771363348516) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 792723697592205332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 1035911484024471576) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 1117012562409111606) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 7453115184498247565320) (lf 5704933395) (lf 5704933395)) (node (lf 17181687998) (lf 7674737329858134196246) (lf 17181687998) (lf 17181687998))) (node (node (lf 1286173) (lf 7822230220953321111580) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 954875277900152908) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 101164197412872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 7674728328156437577760) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 1080962874132037643) (lf 7969930282029413957674) (lf 4630618117)) (node (lf 55528357404677) (lf 918828888426643500) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436399685) (lf 1103503963624030216) (lf 5436399685) (lf 5436399685)) (node (lf 60480320978986) (lf 7305703363693911605260) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433745) (lf 1117019159478976523) (lf 7969930299621600002122) (lf 1433745)) (node (lf 24741897609229) (lf 981883681524891700) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 134702523875376) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419117745) (lf 936853181466918932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768341) (lf 864774698050256920) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 48384216547348) (lf 74773770174472) (lf 48384216547348) (lf 48384216547348)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 8633913981795782049820) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 981901273710936148) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827035) (lf 7674755336560062316552) (lf 1827035) (lf 1827035)) (node (lf 3162443) (lf 7969759141945038684196) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 1035930175722176523) (lf 7969885249331675054128) (lf 1122439)) (node (lf 10847144907794593103878) (lf 1053936877919010860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047159889) (lf 134700912082964) (lf 7047159889) (lf 7047159889)) (node (lf 15906726093) (lf 7969885229540465754124) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 8855139800492854706200) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 8855491096656953032756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 1103489673596534846) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 6493947550754970746902) (lf 2007219) (lf 2007219))) (node (node (lf 119309428007063) (lf 8634031073187070640152) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557064724) (lf 9150666026733141884986) (lf 3557064724) (lf 3557064724)) (node (lf 14967005335) (lf 6125039683181291503624) (lf 14967005335) (lf 14967005335)) (node (lf 3326223) (lf 7674737332057157451802) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 8855392004271011168284) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 8855491114249139077204) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 855760899175251980) (lf 6913040483) (lf 6913040483)) (node (lf 3342703) (lf 891802893152731172) (lf 3342703) (lf 3342703)))) (node (node (node (lf 80999653353768227677749252) (lf 116554944118791) (lf 999913478834339920) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 1035926877187260468) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1103500666028621846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 101165404733460) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 7084360455804573614104) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 981896874993221686) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 1103512764549021776) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956054201) (lf 6494019608349008805910) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590957989897410068490) (lf 1080947480969642008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 8486484164185122619456) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510288921) (lf 7305649318299359805448) (lf 6510288921) (lf 6510288921)) (node (lf 3178785) (lf 765699904562872352) (lf 3178785) (lf 3178785))) (node (node (lf 88521357631641) (lf 9150620974244193681436) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235326147) (lf 131948912345184) (lf 15235326147) (lf 15235326147)) (node (lf 57181383196708) (lf 7674521151578461880332) (lf 57181383196708) (lf 57181383196708)) (node (lf 1035911486239457304) (lf 1071957877524906022) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 548869) (lf 85770967482396) (lf 7674737338654227218470) (lf 548869)) (node (lf 106113677861009) (lf 7527082324569524437036) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235375299) (lf 1117021358502264928) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 7010456379322219577356) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112709673787525) (lf 1117009263874179079) (lf 7453376422963449479230) (lf 112709673787525)) (node (lf 101166882275464) (lf 837768493448773684) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314784459) (lf 134700510019610) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192058063) (lf 972862187813158932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 810731502521712664) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1117004865827602486) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 134706147213416) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153058410180837560) (lf 7674638250666331865110) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120407060603027) (lf 9150666008041444212760) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184537) (lf 1035933474257371200) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711884953) (lf 7674593206973476683784) (lf 16711884953) (lf 16711884953)) (node (lf 3227941) (lf 8781442900588476366880) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 1116987274648551468) (lf 1071957877793341482) (lf 1335443)) (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 116561454579844) (lf 1103472077786349576) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161895) (lf 738667311682322444) (lf 7584161895) (lf 7584161895))) (node (node (lf 647185) (lf 126450683117579) (lf 8781587035567761784900) (lf 647185)) (node (lf 102816082649251) (lf 8633995059783214399540) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633099788) (lf 134702523793446) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129454063665) (lf 891803990382395412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840616371656237060) (lf 7527109335172172431384) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686289) (lf 136347495694390) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 720650709317615624) (lf 14295916739) (lf 14295916739)) (node (lf 2105537) (lf 8781587010278994346006) (lf 2105537) (lf 2105537))) (node (node (lf 17594132414484) (lf 8633886960198017777692) (lf 17594132414484) (lf 17594132414484)) (node (lf 102816283967642) (lf 981896875664425036) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489244826) (lf 7453367386077380771848) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162431) (lf 8781541979780278698016) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074084997) (lf 105562176487478) (lf 936849889374634032) (lf 11074084997)) (node (lf 11611185315) (lf 8043735273822407524396) (lf 11611185315) (lf 11611185315)) (node (lf 7047094343) (lf 1103466580496564236) (lf 7047094343) (lf 7047094343)) (node (lf 130307900137643) (lf 891813890684928012) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433759) (lf 6346382606463792283672) (lf 8781623070961850581072) (lf 1433759)) (node (lf 26391299260428) (lf 1035926877187604532) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062963875027648652) (lf 1103503966308384816) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153054011731607728) (lf 909835981346619412) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 48929945346057) (lf 7822338305145354944536) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691405331) (lf 9150539925943575281722) (lf 3691405331) (lf 3691405331)) (node (lf 1098997070630109380) (lf 7231799291609604079624) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260681) (lf 7305676349792728727578) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 1035944469373648980) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 972852293282758664) (lf 1826975) (lf 1826975)) (node (lf 3342673) (lf 792723701350400036) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 105559827677195) (lf 8781623053369664536624) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 1116987273641754668) (lf 15503581351) (lf 15503581351)) (node (lf 468422745127419912) (lf 134702925594644) (lf 468422745127419912) (lf 468422745127419912)) (node (lf 1080994218401956012) (lf 8781559983183671934988) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10805715085) (lf 7084324427007554584600) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 1035930175722176566) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1103500669115629636) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 7674566193072293806102) (lf 2040053) (lf 2040053))) (node (node (lf 828750302635278472) (lf 8486484142194890063896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134152768102564) (lf 8855355995265201438784) (lf 134152768102564) (lf 134152768102564)) (node (lf 118761350283414) (lf 7231844327605877866504) (lf 118761350283414) (lf 118761350283414)) (node (lf 3162391) (lf 6272631663363885400096) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 85768618639388) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 1053962166686449754) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181459491) (lf 972854491231715340) (lf 7181459491) (lf 7181459491)) (node (lf 112159246352395) (lf 7453250308979743342630) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548875) (lf 1116978477548142599) (lf 909818391173873702) (lf 548875)) (node (lf 864779649745649808) (lf 8633886968994110799916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412128323) (lf 1117019159478976612) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 693631315408535564) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 1117012562409111563) (lf 936853183077679166) (lf 95118293049477)) (node (lf 32438747504683) (lf 7822284277342989189172) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 1103496268653133856) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 855771894291628052) (lf 16040943847) (lf 16040943847))) (node (node (lf 945853788618670227) (lf 9150395792063801491480) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416605713) (lf 1035944469373550646) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080978823360118928) (lf 5903588682303826657288) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17181868268) (lf 891813891356016662) (lf 17181868268) (lf 17181868268))) (node (node (lf 120409073901723) (lf 7822194192156302082076) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 1053947873035321408) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 7453250292487068925960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 909828290536620064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 864790093561856052) (lf 7453376411968333201450) (lf 1089541)) (node (lf 8338730055520019054755) (lf 864785692898099244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912794691) (lf 134702523547656) (lf 6912794691) (lf 6912794691)) (node (lf 8121032805) (lf 828755799320117260) (lf 8121032805) (lf 8121032805))) (node (node (lf 385031) (lf 136347495727111) (lf 909835983359918150) (lf 385031)) (node (lf 1053937981860438178) (lf 954862083492184116) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 130306155323595) (lf 134701315325990) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129386946608) (lf 909820588183601172) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10256524826167014998022) (lf 837753100285984792) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030833297) (lf 136347495727158) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 855758700151996424) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7010483408616565243930) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 918820090991263772) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 1117004865827766348) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 882780300735184904) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 972865487422292000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 6711328775) (lf 1071957878195994672) (lf 13221798021)) (node (lf 11611185285) (lf 8855392013067104190508) (lf 11611185285) (lf 11611185285)) (node (lf 7047012361) (lf 1103478675124649996) (lf 7047012361) (lf 7047012361)) (node (lf 129207851638955) (lf 7453340366678639755276) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 7084252369413516525592) (lf 1071975465952804952) (lf 1187857)) (node (lf 97318390243469) (lf 1035926877187637300) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 134703463465030) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 111057654333460) (lf 974899) (lf 974899))) (node (node (lf 48930482233353) (lf 8633995044390051610648) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824099) (lf 1116994970223116346) (lf 12550824099) (lf 12550824099)) (node (lf 14967054547) (lf 675614717875765256) (lf 14967054547) (lf 14967054547)) (node (lf 3244301) (lf 7305703371390492999706) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 918820092602056732) (lf 6375858207) (lf 6375858207)) (node (lf 4362584112) (lf 1035944469373681748) (lf 4362584112) (lf 4362584112)) (node (lf 53332287299617) (lf 693631310173995020) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342687) (lf 936849888569327652) (lf 3342687) (lf 3342687)))) (node (node (node (lf 684626317392527492) (lf 1116998268757737483) (lf 936857586492899398) (lf 684626317392527492)) (node (lf 11208532105) (lf 9150666019036560490540) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 134704670638100) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929839) (lf 792716001010696212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456905) (lf 774702705234247704) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 981890277923356726) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1103496271203270726) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320454280) (lf 83569595383832) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 279253416822489110) (lf 954868680830386240) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 6510288981) (lf 7969714090555602108424) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 1116978477548699676) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1080983764853358682) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 5682272791614206427148) (lf 15772442819) (lf 15772442819)) (node (lf 810731504870522904) (lf 882806693175001126) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688062918700) (lf 972868785957175334) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 981879282806997036) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 9150639029324633423974) (lf 6778691653) (lf 6778691653)) (node (lf 130857387704486) (lf 7010483400919983849484) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 774704907479523460) (lf 126452897726560) (lf 8191246189211708604484) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 8486367063997741006900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173263995074) (lf 1103475378200330276) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943791) (lf 972865486348091412) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 981868287690719256) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 119853210615862) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 16040845503) (lf 7453367393773962166294) (lf 16040845503) (lf 16040845503))) (node (node (lf 981886983952629915) (lf 9150359765465805717532) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32438948806682) (lf 9150639008433912496192) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154018330) (lf 882806691161735176) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195179) (lf 7305766425083811184672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 1035926877187244043) (lf 7674755355251759988778) (lf 4630585349)) (node (lf 55528894275619) (lf 9150449846254446313516) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 1103492968507588616) (lf 15503777987) (lf 15503777987)) (node (lf 61030076801099) (lf 7674611223571009454092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 1080990363466727526) (lf 972886378143219782) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 8855392017465150701620) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1103496269324222506) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419363505) (lf 96764002959380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 9150422813661565763608) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 1117021358502264886) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 936823494652624904) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 720660609754202138) (lf 3252619) (lf 3252619))) (node (node (lf 10537353356) (lf 1116978477548355612) (lf 10537353356) (lf 10537353356)) (node (lf 11732417495893935505438) (lf 9150621000632472748108) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1576312652513787934) (lf 8191246156226359771144) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260743) (lf 828755800930730020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 131948911968267) (lf 882802290967740464) (lf 188423)) (node (lf 30239724199971) (lf 8855419034664868462636) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047159877) (lf 1103500665357533196) (lf 7047159877) (lf 7047159877)) (node (lf 1062978719843958954) (lf 882782499758440460) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957261) (lf 702645111464624152) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 8634112153373526245428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 134705074077790) (lf 7449731147) (lf 7449731147)) (node (lf 64877763379250) (lf 1071971067906097172) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 119307817394327) (lf 954846690329395224) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557179428) (lf 8855473085556978401338) (lf 3557179428) (lf 3557179428)) (node (lf 14967054487) (lf 7674539163777948139528) (lf 14967054487) (lf 14967054487)) (node (lf 3244303) (lf 936849887898239002) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 954848889621086236) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 8634112170965712289876) (lf 106115691389105) (lf 106115691389105)) (node (lf 436900846807679008) (lf 765688905285664780) (lf 436900846807679008) (lf 436900846807679008)) (node (lf 3260783) (lf 7674728330355460833316) (lf 3260783) (lf 3260783)))) (node (node (node (lf 614411) (lf 1117004865827602439) (lf 936859785516154954) (lf 614411)) (node (lf 12416589989) (lf 981883680853508148) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 1103489670912180246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666798638) (lf 972859988789870612) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14027202705) (lf 9150359763266782461976) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 1080969471201902646) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 1103512763877933126) (lf 7583965263) (lf 7583965263)) (node (lf 8121139304) (lf 7674593214670058078230) (lf 8121139304) (lf 8121139304))) (node (node (lf 50031738740763) (lf 1116976278525444120) (lf 50031738740763) (lf 50031738740763)) (node (lf 531458844581478422) (lf 9150539929242110165056) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 5973385241) (lf 6272631650169745866760) (lf 5973385241) (lf 5973385241)) (node (lf 3244315) (lf 7305676353091263610912) (lf 3244315) (lf 3244315))) (node (node (lf 87045020344130017658339344) (lf 1116978477548732444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 9150666044325327929434) (lf 13356277955) (lf 13356277955)) (node (lf 57181383442500) (lf 7231799293808627335180) (lf 57181383442500) (lf 57181383442500)) (node (lf 981868290710913048) (lf 972878685722574886) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1597573) (lf 1053936877918584839) (lf 7969786166841337839658) (lf 1597573)) (node (lf 11476967587) (lf 1053936877918666796) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 134699301371912) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 720652913172807692) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828892453707908) (lf 131950455947360) (lf 909834883848290372) (lf 918828892453707908)) (node (lf 129204361732267) (lf 7822338320538517733428) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 1103496268921569316) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 101166075904020) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122309) (lf 1053925882802389016) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460911) (lf 6711672886) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 7674476113383164837896) (lf 6107586627) (lf 6107586627)) (node (lf 140753462083774) (lf 7969885235038023893014) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 18143888236565) (lf 8043591149838238384156) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 8634031101774372962380) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7305766411889671651336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 882793494874718240) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 1116991671687872519) (lf 936842187961401386) (lf 2483200005)) (node (lf 55528894275589) (lf 918828888695078956) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973270597) (lf 134699302060040) (lf 5973270597) (lf 5973270597)) (node (lf 60480320782378) (lf 7453277316283856453644) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695889) (lf 1080992560946429963) (lf 936859780147445834) (lf 1695889)) (node (lf 26941055082509) (lf 8634058110177997701172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1103489672657010736) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153054011731837136) (lf 891820483057057812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13745439023113) (lf 8486367048604578218008) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 8855355991966666555450) (lf 3959857203) (lf 3959857203)) (node (lf 396363501956268052) (lf 5903633718300100444168) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3350935) (lf 7674593216869081333786) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 9150422815860589019164) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 8634058127770183745620) (lf 12953575611) (lf 12953575611)) (node (lf 14967070879) (lf 909801898499457032) (lf 14967070879) (lf 14967070879)) (node (lf 3195211) (lf 8191120070829955956772) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 1116994970222805003) (lf 891809490222497840) (lf 1237127)) (node (lf 10847144912193109417990) (lf 1080958476085887020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973352457) (lf 134701180551188) (lf 5973352457) (lf 5973352457)) (node (lf 15906726061) (lf 891789699013197836) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 9150287705672744402968) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 9150639001836842729524) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1103500668712976446) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7674539171474529533974) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 8855392002071987912728) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973740197) (lf 7822338327135587500096) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161600663) (lf 6272613635771236352008) (lf 14161600663) (lf 14161600663)) (node (lf 3178773) (lf 891797395594592282) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 9150639019429028773972) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 882782497342128140) (lf 7181475939) (lf 7181475939)) (node (lf 3252619) (lf 8781541981979301953572) (lf 3252619) (lf 3252619)))) (node (node (node (lf 81000833945388945089052676) (lf 116554944118795) (lf 114361558171728) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 1053941275965177908) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 1103503964563554326) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 855768595756695572) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 7527082313574408159256) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 112156629106742) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395921) (lf 1103503968992739416) (lf 53331750395921) (lf 53331750395921)) (node (lf 140754200461528) (lf 7453250300183650320406) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 87421711769747) (lf 1116976278525476888) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 8634058116775067467840) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 738665112659066888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 828759099197227040) (lf 3211553) (lf 3211553))) (node (node (lf 106113677910173) (lf 8855491083462813499420) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 136347495727200) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 675616916899020812) (lf 1892455) (lf 1892455)) (node (lf 1053925884748972056) (lf 7305793449980110340134) (lf 1053925884748972056) (lf 1053925884748972056)))))))
set_option maxRecDepth 524288 in
private def p40084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152e374854a86c71bac1b143678dd60d9a1b0c6eb06c11c0637387008e0b1b9c382511f8dd6447a92bc049221d435603090d4a4ab0c1c8e947958f2a0a62929c6f10dad49460a781f8a49f017c0e98155027147ae8f58066a49b01cc07f819f02f1492e2f7802ca387036c8e1524986f2094a923c05f03a6054c09c52458cca0b5a3cfc2e501be0f3418947978f3e1e5a8f3c1c700b20dac8f35243827601be022805d01ca01ba920c0f50a251ea68cf87a8a32b197c16c479b8e4a1c7a3bcc79b0ef11eb63e687ac8f871ebc3e147738fc21dca8bdd17b0526465291fc0fd027a04b291ec1dd245948ee0e980cca39f473c14d50fb809243ea91cc4ed0c3948de15f80d522f1097602c825ca46b03b43acc05d00dd02de3ac80b6a46701641b5919aa46303dc917c4e1019948b607b922b89c603328ddd1bb010148a627780cca44f0c7c066522586420332911c0ef01991d963ec8764a4430f340fb521f80ea1cda90ec7750f65486e075809ca43303ac04b52178b5e15aa8e0d1c103f547d61fa91f4a337466c05b521585d245ea909c0f7241d48463d987bf8fc61efa907c2f501990cbe19780cca41b013404c520b80c20bdc0665207838e01cc90352098096027a3c8c36b0f21481e081920586d61cda901c031010148063a28798a3ff03a436451fd8a1203328fdc30105691d763ae80b6a3f3013404b51f780aa050c09751f58c7211f23a9c753016d45fe8bf825ca3e301548f851f38e8a1e828f8c03500cd47be0a180d905c61e428d3c05522e946261e683168f2301548d387cd0f22096c00880052311469e02a87490ede469a8cdd19b04bd1eae3ec87aa8e67005c05b87330e611eee3d787baa37746ec05b47558eaa02da39dc38f016e1cec0bc51ed85f61afa8f5d1c903ed47a63a2874ea3cf040c096429780ea0a5a8e0d19f0f011e6e3ec879a8f8f03a416791c08e7f1cfc3e351e5844a0bf415a51e3a3c6242c55a8117134d478e8f181150232276a8f1c95d023a236a8f0c56b02ae158a3adc75b016d477e19f8358a3bb13bc2b5512b81d61b223cac79522560c4a8edc33f072d476610f82b2a3af188437b51d5867e0e4a8e9c4e5019946ce07291b2a3a3017c0ef8138a39f02dc3998796a39b1f843ca51cb83c603323c6c7df0f1947263c087458fbe1d128e1c0592385471e0a181f68e6f015c39b476b867e0d5a3abc0f504211cde05b87570e6e1dac09951c58f2e1e7c18a51c38066019a3a6c7e30e9945de8bb8314a383012c04b51bf8fc61e5a8cdd19b0f1946b602c91aca37b06f40d080b700fe46ee3a987e10e9546e607584b9236f013404d51b581aa0afc18a51b3808a025a4c9c993134a08ec4f851b1808a06da39fc0b70e7e1d728d7c757016d1ed63ef87b4a35b086c12e51ab87ea10ca8d4c2ff0569469e03380030259469603e831323471d343cfc7e30f3d468626f80cca33b467405b47a58f4a02da8cfc7df0ed546763b5919b8fbe1d5a3d2c759224204b239ec73d0f491d9e3f08766a31b015c8c6519980ae00d406c814322eb019c05b91750e81465e3ec8778a32b44b41895193838a04b23c4c7e10f111dd63f18774a323087c15a47b18fc21ec23e0c0b70e771dd4399c7e30ea900260bd87750ef21ccc39d87550f8202dc0048476a31f1df40fc518d8206462e05b87570e6e1dac097476d8eda1f643c75189825a019c3b387e10e81461e3bf87618fc61d828c2c4b10929460e39e8790a303177c31d517f8f2202dc39e875aa2fb0bfc158517b8436096a8bcc31322ef02dc3ce91758fc21d4a381c7250d0a1c6a114c6e90b061c0a113c22704521b928b9c5010ba145c6103833107d945be04584c6a2db1bb431486f4a2d705d40d3516986120f3a8b3c0f5041d459637387290e011bfe37387290dfd458e111802ca2c314642ca515f83e60f428aec2010365456e37485230b0a15228acc1f107a1455e27986bea2ab1cac37383850e05454e28486c4a2a304348a7c10b0dc9453637386fea2970e8c1d2834f055d45268a386e486470cdc19180cca28f009c01485f2a28b08b418082aea287081404581b4a2830bfc156451585fa0aba285c50b017e145289fc7230e010886110821f074d44f61d183a7043e44ee17f82aea2730efc1d151378ac2156c087510587fe441289ac4e707fe1262899c6eb06f20d82898d1311b82111c6da5131a24a37142258db2a25f0c54896c78922571f843ce47a78fc21e9a894c7270e1d449e05f80c90415449622e84451b71448e3db91218fb21db288fc34906c14476062802c8447088411186e4a23713a424c511982c6162a886c05d01ea443288bc6bf0d920bec88ac4f10199444e36f85648e0f1cac383511181da074c0a9820aa21f03b402e910d82c201ba109c0b90182083a106c21301760832885c6e70e0544262718512a20f03cc19c510589ce124287cc3f921f1440e270910180c60fdc21d50ff89c2144a87ec05d09c210ea87dc05d01e201ba87cc4ad09be124287bc6ef21eb15fc37c50f388e2164a878c64521df0c0415850ed844a0ab2875c4710c7d43a6332870ea1cf11c42cc50e58c264352871c10d036543860868194a1bf1bbc37c50dd8a4e14a401650db8df21b3c1ab50d986221aba86bc34307560e4286ac22505fa09a2869c3110581434627d8501175d) (ReplayFast.packedGroup 6 0x14648794efb84e23bea9c9d1e900f94b66068803122ce14340ce92d8a52f010494b539185fe03329c7d135220a4e3632e8652a717042c1cd85bd03354e2607e81031b9d4e1e0ea80cca317015c8c55201a4020a5a9c2c2bb2707086c14b5381838a49b43bb8178a6ff0cac332937d811a0b623cbc2e106261e5c14b537b85c2086415c8298a6c7139c9b14e799cee39e42aa8e72a33b06fc8ce8130a6f3076c1ce82ff07914dde1ce9140a6eb01ec25542d185a24dce074809aa6e302540dc536f83ce174a9b6c5dd0bf14dae1c08362a6d309341b0437b86f60d8a9b3c72b0e1d4d9632d870ea6c70ffc21d536180e201d49afc23b058910ae03b807109511086210801f08554d76394870ea6b70e041b3535981d6026a9abc04d096a0fe42115355867a0d5a885c38922154d4e2928548a6a314942a5534f831206da9a6c57b0df14d2e39683330d814d262b886f8a68f148c2a45345854a0e9a9a1c62b0ded4d0624385a4a67f06242d3533d80e601dc98f533b8e5a0ccc1f653398e5a1c3a99bc53d0d9a1be245ec24d06c922660f985d890ab1b2c2fb480b90161c8c45e88990af6202c39188bd21be215299ac5250b4922360c488818a56169a197c31d065d21ce34680cc90d70c44161480b9016226242ec11d035520de1528652901721cc440888d266a21ac41b885d0e1e1b6c993880b031216f42d3533590e64cd442e88378e1e01cc03a86eb23b620da99ac881111a0efc999c5bd0e392206439807300ee4c7c44093238dd21c3a45cc2a5074122d619686c490e721cc99188b8914f087c1574873a66221cc32e88b5265e229a998c07700e24ca2997c07700ea4c82996c37906cd4cae19283e6a65313f4253532780e601c4992c1f103514c8e03b80750cb6229c45a93218bbe190298fc5190b314c7602c87b90f6a460c8d7800d04b94c6e03b84d70ea54c6607380cca62f0e3c1dc531583ae03d4915512380ae44948918132a6271d9c3a55311834a01f2987c5e90ca14c36733860b1cb14c2e02280988b7716ec984c52b0b494c1e0ec810503254c1633284c4a607167c870530183960dac09652ff8272155c0b752fd8326065c08685a4a5f70ae410c91c4a5f302540da524b8be2492a97bc60d0dc94bd62f986e4a5e7031c10852f18d72144a977c40308021b92976c1d304211cee03a82eb0e75473e03a82eb071e473a8f3c36b23ce1db412d521586d603f490a876d02590f8e1f1870ea5d7138421d52e98d161c62973c5190b254b960f08138a5c7055410452e18cba195a96fc6950e314b761eb83c8a5b7196c33f8654a477017c91d52d9893601fa96bc6bd0d761c3a96ac5dd0bf54b4e068803100cd4b46065850ca59f16340be52cd8e4e1c6a965c1e307914b261c782eb0ee64734961801105354b1e33092c58e4a1c3a961c38f038e05e21dec3bd01994b0617c81e324594afe330870ea22b078c88a526184320a649308242a57b1a04066525583be017c92a52bb83f201fc3a6877ea57349a421352b785c618143518674a22b0c1c88a52b58ec61d3a959c76d04bd4ac632d8656a39347240fc52af894601fa956c76725054aae2e781f8a55304bc8908016a54f12e4952c4e10a194a8e19f8390a5431d048e1529f87ee108a94ec02b08494a6e1a18392a5331b9c387512f85c61814351912f04b9463e3a9918ea52f14e40915263a4c61d7a94ac765002d4a4e32b85f104a54a461c683c8a51f088c129510189de4402943c1d5250d4a3637586e707154a2e0238758a5130f241838718a50f0f6410852858cbe0b5a941c1c5020604ba940c3072451471617091c5053149fe890812ea4fb1974387527b87520f4293cc38d07960f2293bc74500cd49d61fb8426a4e7019c938c7410ece1f7a937d20100cd49b68cf812ea4d701d415c82190f2949a61fe83fb0dc90b4e02582d3097a026a933c1d504214996033874124c71d9c09752618f0e1e6292fc0d500760afc8d2525d81ea143292dc4fb094948fe208853aa46f1e3c918d1210265481e3c6825aa407040c099517b80b245ea004c07700111e561708794a34b01c48d251f780e248da8ddc071237545fe02c917ea33701648cd51bd81a646f28ccc1bf233146261729188a3eb01dc8fa51ef89ba16e28d5c2ef240d449626a91aa8fc706fc91f47e180c648c23efc1bf23ed1f760df91ee8fb701c490147d988be4492033c05500cd05e6039817884b7016412d408180e20202041c07101050a6603a829882f701cc0bd417d80e605f203ec07100f911e603b84788867016c219426180b2098212fc05904bd04ce02b8132825f015c097413180ae04c2096c057025911de03b847688f701dc23d407f80e201fa3eac4fd09490a6e03a829a88fb01dc23e47358fbe1cd23c3c7df0f0d1d8e3ef87628ea71f843a9472f8fc21cba3e9c7e10fa91ef63f087bc8f5f1ebc3ee47d18f5e1f4a3e7c7af0f9d1f363e687da8f971f343e847858fb21f2a3c1c7d90f051cc63f187308e731f8c3c240178e72005a39ac735002d1cc639880168e5f1cbc00b51eb81b201548f5521580b248528c9c10300ae464a926c1bd249944fe373913e8e0f1b9c38350ff81e243fa92cc0f522110d963758364a1cb0184872426980c209a22a4c6e90a9110ee031843a8273017c09c454d8dd215322a3c6e90a8d)) (q (ReplayFast.packedGroup 6 0x1fee31787faa93b199404a84c691871404a4e8447088a175c37d88c2a93f085ca42549d8e4a01742238449087a36bca4a8c3f0e1d525601280190cc21092a47c16304211fbe06280250fdd522e1fa8476a31b07148c654898a3214ea95acd0d1a4e34240d08d249a1b343468781a31aa134360d2819f1a191fde03f92b502451fbe330865b0925175ea1e85d70fde030405c813b04221fdc3f887fd027a1ffa400c06300ba36642238d9c8fff018c02e8d3d088e34ca3fec06300be01746a784471a911fde031805f08c2112479081431f491fc6031805d1ae6111c6b447efa9160e247d8948b0dfa175ca4484f310021fcca4986bf0cfe1ffc3fe85830b7a1fd43fb851907021fbc3f8833d2841522e2eb8fb10e021ca42c388008fe71fe440084f90cc21fca73cc05f00ba39e2a44c06300ba515485c84611b6d515622484471b9148de08c854290031fe4280880084b347c43a082590ea5175e2eb8fb18e46453273cce711cf234b402f805d1dc704f46a24e7980be39c402e8d629ce339e40a181491ce139e6746813f1dc535c691b82609a77352c09e8d369a5f214c3874869827e3c42429c0c50172144c330850c908f198c36045d78ada161c2eb9488905f06240d945d790a639e489f943d0702161c2b6806300c20174423882f03e620cc434858329163ec469781190bae34ec38b861a90d3018402f805d1a8204f4694482fa27e50f44298e790702161c030805d105e35c443485832916523c7d8c06300ba522c08c8d330c0e34f26b8d13f070250f44178853108e39e42c3806300c2017430d85832916046469d8d290e2e34be02f805d29160464691836b1a5d211e42681f3108d214e73c80c10b0e02e4a1e8211018a018c030805d1aba35cc6b68d690c0e35c44298f73a926144a6b8c587018202e4a1e82111cf201746b880631ad235cc0308d5d0c0e017c69f856d06d6359438b861b0bad39b6031806100be050c0a48e6d1ce6181c73d4e798b0e44fc1c08583018202e4a1e82110ada017ca4a85d71ee652240a181491cf6113c73c4f73818a02e4031806100be3dcc28694551dd63e947d88f751d32182c09f8fb30fe21c5ca4dc36b1f315156031805f089e116c7728e931f3604fca2a84b903713dce03180611ee63e8c3038faaa93303f48c55495818a02e402f80250032524c213851329125254a4bc143029239d2a4acf9d08b63eaa2ebc8970ffa21a40f985d6a927018c03086850c3552462278f24a91f0464694548d877e0faaa45c7f510f207cc43054898ba21fe2a43c64d0c9e1852a42c2e322fd520e08581b2a903085ca3fc2f104b951f600f8025005643742a3547b89de10ea7b9cf7108923dca974c72525d151e634885e90c2951de25a947587f21242a39c0ff034605eaa38c03b05da086415e87350f320a62a37c59f033551b62c7817ca8d7073ca34c2f30771480e0e29202a8cf015c0e6875aa8cb14b420386e4a8c70ba413046c38d861c2c3635461839604caa2fc47f0b755176a2c86e4a8b7079c1e8545989d619242038492a8af515ca2c88d70232275aa2cc115023a2562a2bc9071346045c55854558fda1fd408e87eea8a7238c03d88caa8a305d42ca544f80f606b2a26c6850e31512e37686f48a7f105c29f86d10bf5512620b94478bbe17daa22c52b0b4a4d8c2b554438c5651062fc86cb0ded50fe0ea93908a6f1b4429b85faa87b0e14a0c543b8c4650e62ee85f6a86f0d341b254358cd650ce2f0863aa863199404a82d8a85f013404f542d9b023fbc2218ff0a8573f947f986391ff950a612682d4a84f09341b354258b5e1752a11d0251c960aec82654218de2178436b541f87521c6aa0ec2bf1c5d3c6627d86a89bfb177436b4df79e3237f424e8df69e33127c2508f18a83713f42e854198e561c02a0bc4190bed505620c853aa82719f436054119d1a39f40d08ddaa81f04641ac540d823a0d62a05c6ab281319a438d54078dde1bdaa02c33d022a0d62a01c33d06b1381e26b86790f9a1d6a6f7cdef1c020dac70354018bbe17e2814c571266d3f9e238863a9dff0a4c23890291dfe0dac7f353ff8bbe0a4c9fec4710c814fee28c8573023214f29fcc5250b554fde19282d4a7eb16bc2ca53f18b0e4f8e391910a9e5f0a4c31e4e8f86864f8273fc34327e1385e73f93e31d1e068c70b4e7f9cfe3cba9f9c6eb0e1d4fc60ba8392a7df14ac2d553ed87560f429f5c57121bd4fa618486aca7cf18ac37a53e58b0e1c1a73fce7f034a381a9f1c19f034237722c8c5910bb61b5a9f0c29307214f7e38493dd845608b437253db8dca08b41d353d980ea0b843ad521189a60fd4219921108f94f5e02c82170e5d4f5626b83f50c1610ca9e9c88109314f4603b84d50ea54f3e17781cf235d4f3606a80df1a1d4f2e2e485b6a79303a4165809aa78f076c1ce8192a78b03cc9c353c3883e220424853c181e64efe0eb80cca77b0bd4164821f05594eee37686f6a773105c2fe53a980be4ea29dbc56b0a2e14ea9dac5df0bf54ece86a8282a763127c24e8ddea75f0c441e753ad9bce051c6e653ab8cb2197424853a980c615a29d3c4ef0e310dde07a80e71bc90dbe1b786cf06ed4e962aa84030e32183421d53a38d4a4e8631c92faa73f00c424f807ea73b163c23b539b8aaa18529ccc61304d14e5e17c83c8a72b) (q (ReplayFast.packedGroup 6 0x360c02982d31a3612e46d284b110c236c46c683f30fdd218605c8019012e0adc030806300ba360c1658d9105c6037c18a42d3834a0b4a40bc49b0ec21d3402e806300be35246b4813d01fa01846c180530032008c0ce93710fda346c25c84b11b4a36c402083f3024201dc00b8355042e094c6be47ef80ea086c39847ed80720b4e069807e80fb018c02e807d1b6a017c6a480fd186a523c1f082d31a5e36ca169d48f00ba018c02f8d4907b2367c0e580611b060f7c6c882e306d60b4c07187ed0e6e46ac0388d55035e346a3f6c05d00c630d427a84cb09ee36c444f87ef295d0b4e0b180c10172082a03ec07d0a6a018c02e85392992369203ec05d00c6017c6a481410ada030401094cb00fa346c1698d55032a06bc40b42d380ba018c02f8d490282532c03e8d1b186a02e400c82d30132025c3f686650e1e0f8410947ed80ba018c02f8d49028215b46b48169033e1fb2169c05d00c6017c6a4814101fa071409787690ec201f468d856d033a048c020803f1b4a35f4169881782d24d1c3fa42d381720b4c02e8063186a009400c870f07c209dc6c893470e4a21842118095102d01f602e806300be352407e807d1aaa071493194aa80fb00e402e806300be352407e80611b060304010819503360674091875f0ec61d9c3a79301025e367c051839d00fa3b6c6c654cb8ada018c02f93530ad216bc2eb888990f215ec44454ab8072068c09154938ec61dda698c1a52575225e01c80d30fed1ffea4988968d7b018c02e86bd0ffe34cc02e8d3100ba110469e54a5a976162a8e4c06300ba485c8e48da4a42f200c6d7843d1b8947266d984531b713b6e15d82bd1b2209dc6be4ecf80c6018430c4803888e200a6a3c43d1b5d34a66a384411a9d1ffe694845b0ffe5292763c36b0fb93afe0a191c900cd3ac63a080669cdb0afc0404d35a126118484c4d2980c61af43ff8ebe9a4b018c84c47ff8d7a110c2278ec48fd716cc3e787708d7b031405c86bd0fd61ffc224844f0a1a3b523ffc05d018a02e43ff850d1a6d1fae76387eb0d7a532ca778d25089e349424d84d9299e031405c806100be3b547558e7b110a12b425c8513039a3b3c6f5807707ea00c40688d2908664f5476d86b91d6e0b8c73694af1d3134a6068807700c23aac061805300461ecc3da87bf0e9a46bc23c87db05d218d415b82af1d61349602e849b09b2533c06280c10172018402980211a6e34a444284ad0972144c69a83f51a7a181c89287b30f7e11dc2c6858f1a4a0654a5781b89d8f1af402e8449088e34f239fc73f0a091af6031805d0d7a3b24a558d329d671d743e785b29d4f085c12d4e738526435a35ec063299653bc3f580c50172017c28684ad1ce63b1c0e684d50d7a1514031805f242d1af603180c50172143425c8de100e22214a67870f00c6017c73980611d4e017469980c50172144c02986fd0d7a162c759813b29d9532ea6780c50172018402e94cb1187230c28954cb80ba53c4a7a94cb1b3553d6a788449100153ce3b887cf0b6d53c602e80631b323cce799906ea9df1fac9d4c5af275153b606d82e329d71d4c8c587410006019aa74c44b08ae3692a6cc06300ba537ca6c54c1a98242542319098a9831164a6054e78886113c22690a8a9cb086c8bf54e384760d72a70d4cf19cd537e226844f08924312a6ec605290146b617491ac910b031405c84b7292a143a430c86106222212a6dc1cb0f2153668988dc700c6017489884451b89535e6dc843f1b5d5356331870ea98b53146da443185c6085c15f91bb010210c43a7878d04b9534e61d844b18695346347871aa99f009400c86e9084d53366de84a11a3d532e227907ea993009400c8426a98f3e442248f8ca98b36ac2208dc6a987113c37d54c188b642daa5ec6cf06b152b6a56845f08c242daa56d0b308c642d2a55c4611d951faea5587eb295952ee291854aa95b018c76585d729762282a55c7eb018a02e403094bd0892110c22794ab1daa3aac28988532926225c30594ad1db552fe93891f0a97b175c02e87eb114234f4a5dc62f11251fae3f387eb0ba152e63db87b5224246bc005812e8fd7175c3f54803888236a23fdc8030ff61bea452c6290c5e22928dec073237952de98d8740a96b0bbc3c84f73818a02e42268f73218952ce99c8210a963144c42994afa672523a736c0531cda06fc8ba54ad8d6a1c3aa47c0c10172523aa55c02500321ba42138c68a95300c48ba54a7a94e116c2219072a94f41a4227906c91874b5c14347e780c6017446187e71b323cce23090728fef06943fb4db79b6e3ccc0d18e1a9b6f06940cf8e0a8fcf36dc3f384611186018c02f94a7027e3c82a53c8c30fce1184a52c0631d95528e031805f1dca04fc7494db78fce230c2818db708c2117c031805f1e4242dc7658163006603f49398fa4a94300cc6ddc0fd24e536de230845f0bae1bec40147e78bae1f9c3f5c56d0af615bc9a388888fcf140427c88c300ba018c6db87e709ea140c6da94a10276058c6998d6900ba018c02f8d49037e03f40308d8323160bc41778dbb0e2e367a3f3c05d00c630d43f392c70fd5528603188c300ba01846c1805f1a9213d428180c1017252846b4820b04220f646cf81cb06d60bbc8d58d55035e346c699807101fa1cdaa50c5d700c6230c02e805f1a9236e4699813d1006) (ReplayFast.packedGroup 6 0x214c02e8c3b2589020635e80811cf204ec02e807d00be20046a28c750892230c434480180ba020435e813f027639e461788011187031406080b910a652cc289408180ba020446188019002366a461c05d0102018461780c50172230a6c6c1bf05a63556936874e98f3031405c8c78810301f406280b900c61124227808101a2529c83f8e4b18f312e428640818d7a00cc033807d089e112435e8033018a030c05c806300c2017c02980230e821d0c3de874d294e3fec789907f01fa143424d84ad097241e472584d307ea11e404087ef0c6a0adc157902490c306fc27bc0fd025d084e0e6812e80fb018c03e8861294e01f435e805f00c62184787813f199e13dc01980c5017241cc230906f110a1434289849b0972391c06880670e861d3403f819d2672084a430c4f700fa018c6c6886118f24174231905e98f3218427b86bd00fa31e403180c50172355428694ac98f331e407e813f018a030405c806300c252b472e8e1b08c6402c8e187410e861d9c3a69301211a0f6496c4e1b827e031406080b900c601848048e1b23860f643a1874d25b13b9625690f91db74d4c2114e5d9cbe118c72e4c7980c6017c78f84631e41218643094cf0d7a01f427b8e2b18f13afe0e6812c98f3363463c813f1d7e0f64a474ebf98f2018c0308ebf201642d482f908d05c60374a6d4ebf80c60184230900720b6422417180db29b531e6031805f18f1218627b807d00c62184a608e2b1a6938f618883d49c57031405c94b09c37036c031806100be3c7c804908b05c6536a6c6c8611b1934d669a845508b642d26c6c0631b1a52b46c8c0c501724b5c2894d8d87be523a6aad4ad09725302430c063299e218268dc45b19c513de03e86bd00c613dc7c68d1b1f0235546c68fa500c6031405c84610a1a3e8a6c6c0631b1a3e926aac06300be3b9407e80611ee2528c0198053004a006470d807101a236446aa874f00fe126c13b8f6b23e2085c3a187310ec210340918f9b0a6a108a6aac0631c360344a518d549b23018c70d80d100be3b940308f71294600cc0ce8db71b223e5c6d8c1cb2969364601080c103260e3403193c71eee364415e82771ed5364603080631ee2086c17480d124de0a5a68dc6bd00c6017c27b8ee501fa01847b8807d2946030401091c305c61d048e6876726023e5c68d819d1b22386c6db93c703263ddc1c693849b231af403e84f700c6346c0ce805f1dca03f4a5180611ee2470c3a0876726021d2439e82e301b602e400c8097056e0f441894d8d88c2116c7d184b91f35346e031805f1dca03f4a5180611ee2470c3a187610e9a036c01981230a6a346c7d18d8d1f36116c7d24d8d80c6009400c8423093612e403f8e1a9a37018c2308fa498f33c742308f208fd303f468d44f789ee1f9c03e84610fd21af406c803318f2018c02f8f2089ef13dc03e86bd00be018c78e8d8381fa05246bec0d9006649ca692c0fd24e11fa627b807d0d7a052406c80c10172018c030805f004200640ce81a5033e1fa48038f1d1cb63d740df809703260adc1c68d250f8e0b2c7ed903123e2085c17492009a4b00840608193071a017c0318f1d00c2401c82d8d8d23861e443a09089239a4f1c9c190308fd301f4031805f08c23c8403e846100c6018480586bd033a01f42308d7d034a018c3f48e5e9a3749c48e147e9818200840ca807d0d7a02e400c8099012e1fa43e382cb08c211540318d911a4a12d46c18fdd206601dc68d4d2588c211546924d9180c6133c2658d83096a168484b4d8380c642ba3f4c1bf004203040c98461029203640318d8d0fd236446c184cb215d1fa66c680b9003202640608021032a115403184b50b42425c2e684cf0fd2360a6c8c07500ee40bc1ce8791210d3636031802105c60bbc1749051278e40726c1c1bf02920364019805322e935f60cf80631ebd346e174919898f306fc75f48178fce201227bc4f7037e01f435e805f00c6052406c8033018a02e4286849b1e42116c78a806709721d0c6fc874d05a513de03e86bd0292036401980c50172143442985130936205c27b8c791a35355601992769a37126c0a480d90066018c029870f25ae1ad468d845b00ce1d043a1874d05a638f47308e5105c612b498d8e589a3705240198e5f20be0b4c8f491c298f3018c02f94cf18f2338c62981b901fa06943fb8417100d13de06280b90a26214c2868063097212c427b886199c6116c67a44f782920364019806300a61c3c96b86b509ee0bc4430845b212252dc033486185e2052406c806300a642bc82f931b2541205e06280b90a1a01f403186bd00c2205c71584b91ffe116c805481780be018c0308ef501fa031405c850d093600cc169874f233e1f7a27bd09b08b642ea03ec05d00c6017c6a486bd1b3201f46b481bf01fa04f4097919f0f021dbc39e91210ed2205c6d980e10fce07e40ce81a509ee346a3f3c5cd0fcd13de070805d00c6017c6a481bf01fa04f4097876f0e7a44840308d830172014c00c8097056e35546c688610596140427b8d910fd20b8c05b4d5581c20174031805f1a9206fc07e813d025e467c3c08769237e01846c180c1004201d4174821b23160a5c27a838d03f2064c0cf8d54902f01740318d69018a02e428685130d3e205c6be80390082346c25c8da49afb126c3a6805d00c6017c6a480fd00c2)))) (q (q (ReplayFast.packedGroup 6 0x227432f881b26be225240ec815265e4cc444a4815902a1c2c038807510e21994330865d103a22b445482c30622219c039807700ea18fc32086690da61c6c1cb83bf10b520569b088150cbe199441d4815902a1974997882090774cbc43a4831906201dc038883b107a13ec25348358c561bea418c8310cba20d241dc65b106b20ec99788349a970efc38d4d41a68e109a698d3ab0ca534be0a194b49a530d241d14d1385721e7a687c4eb0602193434e4d0d8436518a685c52b0b7a158a63cc5bd110122ee83c90850c72409245bc4192769229631686270c62303a450c4491a692216442913091130e9c164913c8fb322146e287d91b8d2216a6f94ac8fdf00c43f74853821a51ba40bc76d026120260ad806e9003085c177825a8ffb039498547fb94b6106452447f98a4a169a3fbc6e524d21fd62f6802c8fe715c437a47f18e5a1b1228ac2250a291fbe068939300cd1fb608291d08fd319742f784850ca11f9610e82688f0f0a9416b46bd84061c9c1f44257859647e2040c33d0dad01f6305947e80a7017c03e80530102095c226844f1e51095e02f805d1a9a112c6a7408180be0174029808100fa1af412b8c211a7e38ac3c3425788861f94227805f04ae38ac77546bd80be014c03e86bd03ce1fa42218449089e1f943f681b91e4a017c06280b900c6018442985130e1e1ad46ff8ef91e56186c0d2860b10111fb6221844f00be095c63c8f1a8fd31af4029805f00ba1fa468581a503ce01f406280b90372205c6a588530a26017402f80611a823084031870f0d6a353c30d860710111fa602e805300be01f43c3805d00be31e469447e580be533c63b47878ffa352a259c74f0f0e090a12bc05f08925242029c07d0966110c224844f00a6429412b880101021f9471587e78dd21b9c2c547e584ae1af4259813f0fca01f4227844300a6200407e80c50172018428994bb0b16175c7cf9003039a136406c87e92316415c17886b9215912ce029825710020204259807c8f7b06bc04c44b3a94a017437386fd1a5e485a218c56d0df510be07e803301b24992029c053299e2004040807d0d7a018402e842f0f7a04fc3f394c90b0610c42598d5d0c0e229445d44b3a99e018402e8e2b1b0e181c45d8631116e5254a574431827e03f4031806100ba17fc30d84b30fda22142188d6d1b7a134c1fa806100ba361ca4783d9086636843db81cb06d648c2259c0c5017201742598d6d0d6a144a3f6d4cf0e1d1f9e02e8dc51c5635ca3dec8010f7a160c40087bd0816095c2b6806300be1fd42eb85af276d1ef612b88010ada1fea217c257100215b435e813d0ff620042c194c880a7095c35e8053027a1fe2029c07d088e1124400808100a61fc4012801909661094a67805d0e1e12f4690405380fa095c40086bd010200e4a6780250032008c3de948f09660f7c38787f3084a126c332924901ae111c224806100ba014c6c48d95085e35fa3dec4490fe112ce1f0948e8863009400c84b3084910be10b82e31cda10c43a7812b240d095e03e86bd0102200421788890fda095c22381630ada161c3f887e70df6228212bc163027603f4030805d00a6009400c8d0f00e200e43de8dbd1b0e35b426983f5037e06940698d130936108c29a812329321d7c3b3872f04ae1f8a3decd0f299e102c0b1813b1c5a126c6c880390ada03f4030805d0fde35746c280d305a6134c1fa87f70e961ef4a4484768fdf00e403c80fd00ba344c6b08d6b279a0b8c26983f51a1a07140e58d511aca1fbc3d984330c0e35ca3f7c05d00a600843a687ef00fe357c0ce93c69a1b014c689803900f201c407e805d00421e946be836b0e9a1fbc6b2807f1abe06749e38d0c9a2700e407e8d8c9a1f058c09d80fd00c201746988c791a3a343c689807709a635547238d169aab533c6c84d3182c604ec07e806100ba36f46c38d6d09a60fd40df812f0ee21eec21986071b89347e07e8e468fdb2224400802500321fb42c284228fdb20044448d55085e02040b1813b0d7a03f402e849b096a347c6988d6d037e1fb2698c6bd007210bc400808102c604ec06b87f1037e1f9c6984d1f885e01f402e8d1f088e3482723c2e310d1386e2d081949aab12b471647ed834a35543f648c38db615aa434c1bf10d1222603e842f1186031405c88530a26017444492c49c271c9438c4d7d8ed204ba461c42f2391222661f8441186510be400808102c601f4221844f118622242178c791f3d10be444807d089e2004040816300c23dd4444807d0d7a00cc400808101fa35f422781630276387c21782771ed935f644488c3100202040b1807d0d7a35f406880db1c2535f6716849b02c604ec06280b91c3635f434f85129c5b031405c850c9c37113c7c24d7d889e470c17187490e7a0c5470f82b701fa470c3a0876726021d0c3a6844f0066008c03f82bb03463cdc7cc93771ef9222635e813b1111351603880771c59230e03e86bd100202040b1813b111211242278faa885f085c03880d123e21d043b3878927ae04bc21780b104b9222607e8d7c90034ea403e8889100253642eb844d088653842278449018a02e403088530a261c3c80b8f730d6a22ec30590ce911301f4400844d29852006400806300be15a49a385af0bae22242b7857511411fe63f387f890d3037c8c5480180fa536406280b90a26) (q (ReplayFast.packedGroup 6 0x3d1679582b49e7307cc4644f2b86021b02794c11d03e23172790c01d00360ad406381929e3f02f405d82b5004e064a78ec1f117313c6e40284c70906109a78ac3290d913bd640285a308fe120c0c882a11cba21e40168ef51e2703dc787c24f05b93be626e91ba9deb131c0278eaf864e0b72727c6e713e618bc500480582e211fc241828b08d201e4049808d1c9e201443c8e791d5e21744dc4eafa3b62d0a4dcd1db137139e65629321159121e614e818f01992016419880510ba21e2727c0791c9e05c414584691cf21c9c757932113ae4c945b74e799cf21c72757c9db264a2dca73cc2ff278e076c01080cc9cdb2ac49908ab49cc7079c1d483ea9c9f01e47318e4e9ccf14f4732c6d506b1398e0b8828b08d2398c42e91db137a4c844dd4e6382e20a2c234829d031e0334731885d2642201a731c85d1019397602f80630ad5393e2d18e4f004e00840c8818d27220ad418087209ca7190436985df072e2a1a727d3c70e424f1c38e8669051611a49ef802d0c7e20e2723c5710ae6243a71fc1f10bb138de03894709c6b078497f473b838e1cea719c1c7239d38c606a91a48f2b01d43ca4e2f8c424eea716c413287538ae02c93ce9c4703649284e1d899e4f2a70dc1e3271538460e691229c1b0bac98b4e0b83964852701c2ef23cd228627988a08f0f197c3c34e0181fe52aa6ffc03b1cd9200e22788029b23539ca604d8f839251b26c6c0d7255d362617c93c49b0f040c9c04d6580724c426a2c0df231122fe26991f49153073c8f7486780b64492429c1dd1c35095e074825685a700e4169483d8c3e4db241dc30527311f8e02b87e28fb703443ed483186920e82410c1dd10a5206e392944c870f0e1c9f2481583ba4c0a409c64b22891b1e391871a8d770bf487640a9904222fc04d40a18142196c40d88ad1062197c411823b01510b460258252815301c403a82c51045028640d88310d7620f4050807300e201dc4338e0d00ea38d4168870b0cc614546a280a901960ac41ce871f00ee01c434384ef1cca202c3038e5881530284433807100ee20c440a86c7107602a2363c071014201d403b88671c6a198c28a80731c1a20c438580bd055e0ac410f839d1c460cd46b240a980e201dc73188a91cb2198c03a8e3510621c2c0548e23043e0abc18082f50d8d02a6031807100ea01dc71a86630a2a35140398e0d0e1602a44098e671cca1b1c30282f5241e520415881d903b61e3c1c68dfb1c9e1eac1b59468915301c403a80771c6a198c28a88311152388c10f8253008e112468e48a9885a351403b80710892347402e8813261a186c40548138cc601cc03880771c1a01d471a870b0d6643c4180839d019a074440948679062206c40a849b1152219c3334d85892a124c29283f90a95216e43a885a9abb1254249802b080a4cfc15948679062205403b807110ce20ec050807100ea38dc41888150936357427584e71c66112468a8e2f1afb09f43614d5d80e201d471b849307f20ffc718843d1c6522fe00e801f055e032c24948679062206c45485150d76205424d88bf01960c0424983ff10cd22fe28a881509360abc015849309d6139c433c07700ea186c44e880a88571c2c38c40a19062206c168842b014203ac07380e90d76219c03b8075117e40e481b8f790b9a4cbc44a48bf817a145415782b1043e357243fc6d10b31028635d8867102a126c04d8045013a06740508001015201cc03b807100ea21fc81c8f491b1e3abc0d78f790292019c3a3878303f21734253487f8936026c00e8515055e0bd424d809b008a012c1414871831216a2215c83110360b4435d8815093621c405f80eb092600ac00f83f9080a219c410854b1062205424d809f04a610aa438c815093622a48db809d0136007400f804b10e2124c06584df055e10aa43dc1891033169c37183a68857205403980750856206479c8fbf1f7606bc7b385cd112a106443d48199032104443f481984762062454c8670d7701c403a86ba90eb01cc03a91da90e3007c9a88496904302f405f82af0056124a168c81b106201c403a82d10d7720849af88a885a320c440d887110ea22fc03b807500e238d440a8867093635f435d80e905a240dc8db8045205a11546c74d7d80ea01dc0388e35102a219c24d870b1afa03ac3638d7f8cd218fa6bec07100ea01dc71a809b236e01148168d8f08b640ea45fc8751062206c43888670a2a22fc05e82af0562087c19a8d5d8e1601cc03b80711aba3834711839d1acb204c07682829abb039414148bf9062205440d88670a2a21d4438849b00ee01c445f8d651aba087c1298e65008e013c68e845b1ca53596039807100ee38340ee85151a8a1acc17a8e651cce0abc3028023045a202c91c920e9abb01c403b80731c1a0774141805d1aa21b0c6aac4e30a193546278881d86020332409c07700e2393c71f8e1d07d60f3440e8812917f145440a849b01360074022804b055e0bd414148759062206c40a8867093601cc038807509d2124c24a802b003e0fe420383ff0b4221d47018f451e8e4d6421e8f4a913b1784320487580e601c428a82af017a0c0404d8e111c163804305861d101521c640a88670936199a433c663107b4cbc4564821917e198c41048198832206240ec23b10cd206e418881d102a4cc440d483b89e6129a40dc07100ea) (ReplayFast.packedGroup 6 0x3dcc40d909b113a4c846858bd797be38bc5eb4d0ba64239e440d89cf26424cdc717908a939f15b4685489d9036426c44e8bd10a56401c4e7489da24a22745e75125913a27c477a8b28a137426c8929321226338bc56b512595a222745674e65823a15067328540939f273c8928c13224627ca892c6410da248fa4e7cbb5139e448e08e9336a1e313e425250ed83e2433e27c85d8a15b0ffc2738492a1372b549908adea12f06242d388190a6610141508493223a023c0db509182e2165a817c6692301405e0ef856aa0070e840ed81949cbb024c16c401988fe0064805872501860f1438786db1cba0cbc9be80cc9ee302f405f8f709f7f07c40f6896e9f3320f460b4f5f83de1762795cf5f138939b62bd858112dd2fb637492c497bb07c446d4b45a1be2c7a58dc6e9225126f620f854a8fe715ec86f463f8e461c72062c0c90271006600c863f012a03143f98885033606da442c02700520ad406584988fe7031c0648f70880f05c48ed42558d961902062c63f0032221412a80c5012a0a2c23487f31689095612a80c5226a0a2c2348407264226f4a1a86410bb61b2c37c85710c2a2fe24decbfd27d62cb212ac25501891fce3f9887e84ab44d41458469202e101c4de94350c82176c36586d30bbe2cbc607861d0e4209541d48370937b4c8460a40c5937a03145e88b1b17b903164de80c517f630144f18b22818b15c406286fb0c562d4686f8b2a818b437c59a4025804a03124dec09508d2405c5fa89bd17bd2d169908bbc95131b541ab49e38c56501a203c09509d612642028407036e0e7c1ce86e50e121c720fec1fd019926f698f87f382e206da062c0c509311e6e39387188c7f00643f9879b137a278c73691e5226a0a2c2349321151221fc31f86410cd6176c30e8b5102ea27c2544cbd313ea3efc5a949e39cda479489a828b08d24c845f7863f0c8219ac2ed861d17d926f600c87f31512278c7368b45051626f45a6c3a90e412d167cc828b16922d145ad8519023a14f42b88b4c93c700643f989e315112d260ba91da93c72d244f18bbf116b04748ef479b9cda1c943cd82ff056a00ac24c80c90a0e22d41e44e6d89d60c047b8487f90fe1902544c0190fe62a22729c2f51e552a2614584691cda2a249908e53150e2af40ba89a295132a2455f89a71f7f05d498f4f998e461c7438c82ff09d63dc615a802b093139e673c8a009edb07647a3c10503293ca64f58a010ae2437c4da4e79823a2f22727c57113ff437c53f49db877e3efa3f9d091110a006414584690fe61c9c4ed89ff1eda393c80193210c7e275c334872107524562727ce4f264219044fb86cb2691393e990811d0c821b4429e85711e3d27fe4ff8bdd17be2f4458dc62b0dee1bbc58849ff963628044f989eb13fe15c441a4b1b823a2c6c6038bfb180a18ac6bfd4bd0ded2c6e58d8519023a14f42b88bc9a8062cda58dcbf527d62c6a4edc72708d239e473689db179235fc99089a29aff4c8431f864115aa2a54365857103e23e625e4d32115a5276e2348f70937345644eb47f38fe61c6414584691afd1fce38e83bf07521fcc5e489db22b22dca3f9c71d077e11a41458f71078e1c642758499212e101420383f9011a40bc7a384c701ea426c28c89b91402393c4da86ef0fe526e64dc8f29172d426e5bf8f2913c5425e24c802527213dc656f8e791cda29fc2b886ef1ee1424600c9016a11704744fc508783e206b2828c5dd0c3e17da825c519208f177481dc33d24a53dfe8238f7f0b9a412a81cc1390ad5405e37387230e3213ac24c8405080e40ba442c885202d40ce0168351206314bc372488589d6141c19486c28fb322143ec502d823a046446750178652006480b902ca05f1b941cc871ca02f0b3424c83f9004a0a7480b8509098d40b600c8499004a0b7414e808d202f0334805c3c7018540264f58ef51645401e2b68562a0072dcc9908b6e9ee71b9c9ae40c38e4a1c7200cc0c300312d46990863f16a619ac5a840c3812a06dc446847f0906061c0c180951ee60b740618327241d030e01180c305693dce10f8f729fff0cac16e4f73849e3dca7dfc7270e393eee3739366803300644404f998bb21a8437a4f978a124e427bcc32505b93dce15a80c3005926f695189bc9ee32b749f38ad09ecf013c2634f1f965e27dc77ac11d280526e62b88893823a14f243cca03023a2f82402c1d101991fc619687f0803305c41458469100a006477a887911263c7c4dc91db0c823d9c5a1489388d20a2c5428ac90c821b4c1cb487988fe0a2c23487250e46224c43c8e791e8e3db69908641178a279c7b3c6d328193d1e5fd8c07180a510c1188eae9127226c99088929e3f476c5a64f138c522fe246ac0572339219608c811d11a9006640280191de9201e08e835c8033201c23f8f1f00321c9428948078542064400c847f0906201c28980b91e25201e27985a308fe0a2c234872d0a1221e402f8f47100e38fc4324f139e2600b2790c4172769006600c84c709063c827afc1ef12793d2e18086c29e433c84213480d823a150a403c8072642203200cc4c708fe120c2138019009e3abc43c4f498c5a51227a2c1f11e3714042ec486d83e2069a432c865264221b277acef51e423c6c23f88051e3e144c983870f0db24794a228f450d72185a7a2c2dd043e3d127a3c56d0ac9))) (q (ReplayFast.packedGroup 6 0x1254062856aa97b0efc1f454b78a024362a59c171296306cc0db80e7042152be1d4871ca95b03ac28954ab85ea0abaa53c727077e452c1d294a386021c6aa4ac70b0e35204e1d088130dc952461fc8492a91f15f444c547f840a0faaa38c56d0a9951be28b854aa7d34fa41f552afa55e0d5a9efc52327bd51b60b88598a8d31b4c1ab54638b0e1c12a26d37d14b9512e33486aca8870c4428086310d5d50ee33486aaa8670c4493253e786221ab28ddd1bb0e411fde016834f0fed4f9627e8e3ea7bf160c2a353d78e461c62608c6310c5e30429bec23b26aa2c8a00cc01926fa4ba46c253cf89f24dd29e6d1cf166d4f2e37492bea78b160c37f53b784764ed29d5c2730c354ea611d935ea7332c748e78a58a72707cc2e9513b874e44ec1d1538b8dd24e163309338a70713e42e8538184e61b0a9bec01917db19845f6536788ba115c2259092a6c31b841d0535fa3ae17ea9acc413288d4cdea5e86f8a66304540d352d5a3ae4ed294cc56d26a5475e205854aa2db198c5f651318b0a25fa845d0df201715b42a44c0b8a4a220e027854a80334d643308f731816006440d888280334d64903801893730e1419982808033422c00c47f1961a393c50a40258cc61fc200ccc0b00322ddc6058aed10362dc437791d716dd006660580190e4a4cc401284691c2619a4275868d09320fe4805871d23020ea44dc8bc4a1370d441d0504b8612455a794c4130bed302e00c92990032206c84d913118163ca460b8b3720962fd2794c01921364d6440d9131004a44d497484991c2610141fc868d2016158c2b69337023a3ca2605c81b18262fec8b68c0aa2632b448988adea5334ba49038494a1371c949ac86612532426a903c6611ee5426e903801926b24ba440d802508d212641fc8e130cd21a34805918125aa426a805c66120160334284916ea40f1c942349207158a2b549aed3eb14f54d6600c9331a5d2125298dc41929114c5e20b853aa623013c213530d88224c2e2b79488a6074d5458e52d98476436a957c33b074148c601382aea05315c458f4e4f847650025ebc6d90c292276370861491072f5c5e8486d89e619a4361401980321c2c38686610e3a4ba438c849328b210142d3839b0dc900664368725136a0064709868d08fe227444192ae936b0f1c38e40198e4a393c00c9029136a384c33487251c9e11a440d9181213750cc4f8502990da0064918846925b2426c7b99028a5ff15b47d85029823a48948148a6ca5b3384c3348f7323024b5608e9217258b500c59752318e4a11fc91888390e3a0f141e392af819a142495052318e4a206c23487190cd248c2950c3350d9148c68c09230a4ef2b54939c62315b549c63768a7ca2d30ea48b4526f86660f9a932c1f107a947b68f686c8a4c7161c8a6525380f20b1a928cb27239e2982924c08b036d489611d8806a05340a452e5217823a4cdc2b891e7a8062c7a8abc1e707a9425e311944893f315d486f4995866a48924c6c62f289121ee0f881ed120921b600c886d10f622745268b11239e2f4244ec72508d2481c40d872508d2485c5e7487b8e4a21b42348ab5240e2ac2436c01910f6206c436889d131a274c4ca89f913e610646aec23b25a92636234887b10361c946ae909723ce26326aed21713e1227643d872508d2266c4d39097134521ee43d92e91ab921b600c886d22ae006443684690e4a481c44e5215a8062c1a44ec11d113a485403d841109514856a018a1a90db11a4436846910361c9490a909724632b3c90bc5e10e3219a431d5215954a481e8178718a3cf26bc8e7c23b26a9472629c93b4a33b106499084a9057a22da8abc469023a455c8ce807b280612a420c8b2aa33b538c5d85157823a500c50f4a058ae2437c50250978832460433491570949394e38082710d8126d64d3899513e608ec9aa89b49c9f06244e7c70f0db6169a4e1ce53055d2276a018b0090db283c5688aa70832217603d84a880333dcc42e8019212e2274856872510361c7484583a913862ae44ef8b7710da2f324e1c9c3233a393c4e789d8a33b2dc44e7c6ed139e1be2727c3cf10da0c2458582d7067a46724e1ca8f133a4564557486d83e2481c1ea833b0612473c1ab485d8032425c856885d10da270c08e8a01136a273c86f4bc986120b5a4e1cbc9139e4cda436ce4f15bd217600c90972116206c42e886d139a270c4e3916d8ae245b28e1c6690e3121b600c889d212e1c9438e885d0752206c234886d239227dc4ea89fd136e177c20c91810bee1bc419e91c2a3930f3c18482d704620d5c86d833d0ae226c2436d1c91355217644e80192116206c23491e7023a217443691f5a8062c9a42ec11d205221728f3d1f523ce15c486f8a7b14fa1884a25520783e20e9c1d0817107524c941e9807906120b62900c4191cc921768f3811d06ba0d64118833b05b60e9c03c817110b9479e56291e7154521b64368b9323ce2da2436c1f123ea047443681ad02e201e41d282d9075247ba8facad51556479e20c84a923ce4ed28f7c30907a5479e118807905b5473e11882d6a393268c71789a4a38718141b84e4f9c9e2b228ddc3a9079d469608e9028a33b08c41ab51898ffa0b728a2c4df09d61b12892c5330322169a84dc11d28062caa845c3bf018539e626f84929a1701e416e489d85160064856909708d2) (q (ReplayFast.packedGroup 6 0x2b2c5e58b9f84763c8252ac62d14a92e7601394c294ab393c5498a5515952e4604881b8971f29248e78b0a966b08ec41e4b0582e206ca57ec56f22e52bd620993b495d7160c8a64aa188e2467254dc8b7151308c41b24a5789fa1762527c5732635292e18893e70b9a0f5251ac5730232399a519c3a9275d28c6145887e941b11a418882c700f2434c9da86390816292c9f3494f80f221aa490c1b32962031c0ea914a91eb4f6c89d437d812206da054c6e70e4602a4387866111ea529c1df89db02e2062436385af06fa19a41c38229124228344a78bef12fa4fec5e9494f929e295c8b08a4e929f08ec4a78bc112d615bc20b9236941b14042ea81e727d1253e544859492431b9c387866112422b048b08ab69243248455e9161156108a63918385045124863348a46923f26f420e94c091eb4fc405487230dce1c3c330891f129e283447a89212ac225f247ac7232ac223d2490c23b26aa2cd44908e4f276a114ca474a0d941a28c44a488f094631404aa34a0d941a2bac3168501291e2a84479447588e611d43994a0d95d61404a4788eb1e9223ca4a7c91f01521c8c373870f0cc2253c5c88a35239e2bda4a7c91f0e461b9c054870f111a253c5bd893d0a0215f42ec93fb03ce2dbc0dc84bd27bd253e4a78a3315ea28cc5188a2a929f08ec1ab86d30c5a17e248fc0a90e461b9c3878661123e253c54d8a0d2ac22432506ca9b15fa2834aa2890695fb2a6c5758af5141d2a6e54c8a9515362bd63168aa195ea511a4a7c34926d5247e44680a90e461b9c38786612aa6247c4a78aa115a62bbc5604aa19542241c280954895432bac3168aa095d718b452a4aa1941e51245064a5586224ebc1d4943b0d8d292e27984c094633d245184a478a0218b4354494f92022adc4a4c501291d247e54c8a95151e3d2454d487f8bbe18f243ec4f10e3910360319228815302a4a5389db02e206242d7838706fa21f4206887f123e25244ae491f90fe15bc9c1487f97622ea44a78b9f0a324c5a206c40d10fe247c4ac8b9d129315f49c1491f8ade4e0c52a8ba690ff2ac4552930d1579103620695152aca54a452391cf161121f639186e70b061c3c37f8666881b15bc8b0840d27062bf48e78a3a882b08ec1ab440d8ade4e0c550437d877e0d241be88312a96087c1b040a99292247c0548bb1171e2f4427c948f2aba25ea054c91f1292554c5758b0527f213e4a47840d082a21f494c80a890fb456c4b24415911a2ef2206c4f9291e11c4a9484a5094e01cc2058415081a4f7c525887d161a0cf443f53f9973a558caae9554960b2d945b79559160a22345bd4b0588e2129457ac40b27bd2bae5588a95154a13e4a478aada2b6241a520c62326d9247e4a49553155a2bac57a8a4109f2523c48f8b0522b62932582c23b26aa5574588491f91e6473c48f4a419482473c5824af5954e2ad427c948f22b6242a575ca991466473c57a4aad9292554ca858aeb2ace13e42098aad291e4ed411d8fb10ada02a4476955d148d2ab627c948f1f6215b40548aad2aba240a575d50515d613e420984a5276a11a411d8a2b145a06249fc550baa4a542cab3d5632aaa557454f956595f6473c51c55638e4655862be955f83e6174caabc5af24f61c72a92d5572a4955762c48fb0aaaf542c575ca29239e2baaa92ca8d2a1713e4209950a9293554c9f88948aa0b22345484aef8ade2afe20b9488929354944a48abf15de2594a958ba6957f4c345528a55a7f625324a4d50515de252455f856f12d2295408c823b0a7d25264a484f9291e240caab88ec92932a844a4955b15f92bbe548893b15de556e08c9402aa0b1464aad84192a09556e28c9555262f15cc98b555989f22d92a92c1892a4a4cfc2e194b0aaaf08ec45b5555929a23fc47491cf1225554e1c0913eaaa31064a23511f869244f41c0911eaa9f15c437d554d81921432aa5c3bf1062552c1575515920215f4a8a553d8cd216bc9eb4b23aa7a1bbc591554b86024b32aa4c5731131551e18893e7079e19a41d486c6aa8b0c442f2554387520a2c41855418cd24f9aa9fc52d0dc954f637c85792a7225caa9dc3492a730dfc1b1553789d21252a9ac17122c154ce1c08700aa4b0624a925531875218faa97d5132a5b01340db552b89f2523aa94c47121ce165c36885af0c7619a49eb552786221aaaa92c6e329bd548e0b181b2aa430c3c18580b690331c2c1f640a9831217642e881e70b5e06d440c80a90b51547e2748492a997532c8b04a81a1be2a02a8ec5af0ba1546e1328618aa3316542f3c5af0e3905e69aa803f067a02042f381788bcb07cc1ea4179a1e61b5c87381c90bca03fc0bc551787061af294ac5af103521fe1ac835704660af443f80ff252a38020bcc179232e005aa8aca9f27062abaa89c1b3036e039c04d55118a32439aa87c04905055436238887eaa1711c4252488d8b7a2232a84c57729f5541e37786ed161d54162b7853aaa0715bc5934b6d8af62db2a80cbeb0a322f32a7fd4ff159a15bc55c54ff8af615d455754fd8aea2c2aa7dc97729f315bc4b054f7a9820e82a7ac0f522dd53c60c2913ca9df01e42554a77a1be29daa73c4e909d64f5aa70c6310c4e2b6aa6fd4b10746536e0ea81b2a9b3160c7d854cfa9820e8aa65c5af13b5532629186e4a987061489d54c1869e0d4401640c5a26a) (ReplayFast.packedGroup 6 0x299c609888d17e214641628b93116622bc597833d26aa50841ac82390466303c0898703182a0c449d783d507620ecc0f381f5036605c423a931e858b2e4c45883a9165e4ebc19e8c152842303c40d88950b5e19848798bb484ab0d241b886eb0152299c6098bff172622345f8851904aa34a441881710516544498f916108e62ed431b92c71496305212ac34907520f440f9953912fd08d6446823504aa147c16294a7077e276c9668171030216bc2e285970dae458452946d78ff619a439386d7110e08a441991cf10990b1628f8255111a08d416287f114ba282c52985df0a32286437780808fe308d4162851f04aa1fc43fd895d14f238bc3778ac70dee1c0c3158aca8fe30b1411a87fb111a08d412a851f058a1fc452a83a9275e221c330895d1c5e253a4aec23b29c6472486d494f906622545634887964a473c56547f19526473c57842c5846a0b1450c8255046a0b144468a5306921bac28f89e314be4b1c51e931b0af254e447742c58a3e095444682350fe234a40b882c5131a2f9c28c85950b5e1c7439087250cd2301431595268fe30d2444682c516460ea41a486eb275e1fc4963894f0af2221a4a7ca9b21be2bfa443c887154254e44a54887aa72258a3f8cb250dde1be42bc953912e90b161628af08b2f0efc5d3451f846a095458582c58dde18bc37b4255911a08d40548beb2a0209540548c070bbe0b14694883102e20a2c239c59508e618f212ac23501520954162d2511599095611a80a9179a223405483bf171a1bac1d48a6104aa4ebc9638c08846b223411a82c50a3e165c2b88a050fe215c486d94890bea1bea3f8d0df142d1b5e315841a8b2f08d428f8571058a22342cb8571157d165e96c8a768a3f08d4162888d0152147c2cb8a1114da29642ef8519144602043788a6b0e063d2453745978a3e02a411a82c50b2e253c36b888715421fc45cf8ae115561c94963871d0dba16bca9a83a28fe30c441ea83110a321fc24a7c2350b2e1464a5389db02e24fd2420c727108208a457046d781520b1454e823b26aa2be22cbc0a9111a0b142cb451f8152223411a851f15de296228fc0a9111a08d41628597110e22341d483bf0a3e253c2ef8aa10dae51244ae823b082e17ea4aec66110822254939494f95c2473c59c48958e4a1a1440d86c125821afa2cbd3991585147e28f8597110f4f3456f45978a32165c18883d30fe3079c44387f10d5e06cc2e69534910f079c28c85cb0b9e45842c993e702e218e443bc94f03691fc629d85f524a606e236bcaab239e2c1a2cbd19d1539147e9d78b82858b0d241b882c50c5e553a162c88d01520b1469488310a3e05c452c85970e4216bc8b04597847a29b228fc2c510620a2c69481710152223428f859717ea306c28c87252a31165e446887f0cd21c8438d85af0e4a45845fb451f9a5205c44468f49172e2fd428c85951c7a16bc2e695410e410b161a486eb01520b14536851f14de4b1c54d8a448a4308c49da451f858a02a47a48a6c86df171438c42c581520ea41a4836f058a2a24a00441ba8021aac15c887e86df2e5c1e881f32a722612162c3a9111a0d2437585df0c5a0dbc1e783d10b2e0c2c0f9864110fe19a426b85210e4a4b1c38c85af151222dc9da82c50a3e21dc20d91bd22c1148629083628b2f0d2437583cf07a20ae40f988b706c61484963837f12a514861bf89868a3f2fdc9638baa86df2e0c5cc92c715422da211ac0a9046a0dbc2908b110a3e2932290c5210fe62852290c51f14ea18bc3f8451fa1be473ca7f436f86920dbc1b8c3bf11290dbe11a834906de0dc4418828b0dd622343f98aed16222c24990847115f64b1c589862b296d11ce2d786690e410dbe1a4836f06e32854377953921ea23aa1b7c3a906920dc41b790df0afe54e44ae437195da0f440f9953912290dbe44683490752147c375838d0dde43dc99786f906de145c36a8521110e23d41b98371079e0f440b882e30b9621a4239859686df177c37786d7068a4cbc87b819d0df238bc44383cf07a20c3c0f485cb0b2a164c6c38473290a0dba443d5391271147e58490df0afe54e44aa42358152294411a8ab904764d5458a4235911a2f0c5ef82350e4e0efc38d8831047b19a45184235962a0d243758bdf0bbe222c4438a5116ee283428b85210a3e2ec41d483b1076620c4409828b0e361904392847317c2434c71e823d046a07d43994bb196ee0f440f9953912c128365bb834906ca29445ef83490dd608c489e817121ce16645d18a0d258e2f825d4c28b0cd218f25d3c349112b20c4aa5821f2265224686f8a7884ab301c5f58a6115422eba114c68d064605e6a3f80cc815350f411480a9163e2ea411480a917622eb452d8b8517f62254448819d071a22345f18471174e1464a888171223e2b1419e935506b20ae412a8178976302a41148b1f015208a45c28a5b240e2ff4188888d17c62e9c5d4d4d917892e9e28c8ba7158a0cf41ac811927e225ba5d3c3cf075234a40b887232a3108a6054822914ba554c3fdd37d159108a6aa980a904522234a6c8a5514a628f43fd8a49171f4bfca444a5594aa2e3c45b8aa104762aea5c7caa3239e2bfa52acb8f155d08a605492072aa629541148ba9174e2ec48cec62d1c9d2ec67a48aae94ab554c054920729b229545d4ca5f1e92292252aca55174f))))) (q (q (q (ReplayFast.packedGroup 6 0x41409c4e9783b6066a73bc29323b535361fc802c9a73353474b8d39028639da7e6c32d05b93ba62b889289a9b35bc6a681491dd135be09e813f1add2e9e5d38a10880b10142484f518af653f2490c6e30dc2248279acf51079a3cd27c9c4ed087505fe0bf81b303a6043a767c19b036538ce975947b0d853666297810e9b0f14cc0c38d872a3e16aa6c3c5a50b4e124c0c3911c8307060c2d34abf957e061408781b302ae537a591c6c916461b02694cb5106c5301617b861697a30fdc5a84bb1867e4f825d3ca8b05262b7a5cfd0b928aa43225cec44708c236625b6c54f04452d461a5834d00592c96530856f14a1154e2a986e4964713942864aef80b253b2540ca8129612b8ea8494fb0afa2f3256cd43706ca0d2c0164abfa1ba1522556c09509852aa6a818b1495432a845bb856f17192a862ba8b6c953741241e68f92951302fc064821083fb08040fe4a8183ae06ca53ec33f067a2b8a53cc1070acd29de10d8e3294eb13ec3574a5589f22952538c0890369297e29985a694bb13e45544a55882215bc8504a4da39a1df2525c08905b10ef61dd83bc946315d42c088ea895f12bc3874a2184764ee250fc56725ca158a50ec6210c562b6250ac28b1429285e0c485aa942b11a4320498d94d608ec56d497b897a06da490c4092981247e7db8fd30c723f32458c62d15c1226e143928b0501213e3118c18909b0de499d48418dae0d82419c3bf07d61acc38d453f823214fa412ca6f04762b82365c62d0d5511d61e38181074511ce1e2868d0e35106e41e8b9484ab187c335841a846b0f14a5183a0815308d423980a917fe095458f8523211511ce11a80a908e6304c23a85710afe2f448ad897a88eb08d42398b2b015208d423990df182511ce23a857b0d9611cc36e86e114391b2e239898d04a911ce419834904aa08d423a888d22b60cec371882521162bcc50d8b191236457c1ab857f03e624841d486f907aa05c436586cd08e520ce41982550dd2223423a82350a46456c37288f50bb605c4420908b15e6246c2bf81f322be1be486d83d507521b3450d8473857211ca420cb1921ee2592419c25508ea08d4419882594f6437c2bf8aac88eb08d405482550dd222c441287270e1e148c42684750cce247c2a54825846a02a412a86e91726209437185490ada44c444c85012a5630549638bb4904b08d40548b9304aa148c2a486e90ada44c40f9915f0ba60ea42d788130e4111d61df94a70e36060423a4235904a08d41a48841289a2b22420c841142e0952420c0a9104a08d41a48acd0dc609544278a60904b08d43718255201608d4412884111360cec1ab823b1429226e42088250152226c5364841904a08d41a480a913fe2b7a412c2350dc21b7441288410af6287639383bf294e276c387871b030216bc2e2936f07d60bec359869d06623b3c06640c5aa6e0312509c72d06460fb2420c825046a095442086e320161b8c4a7915b142521062bd915b0692437c53888f903e620d437c85d315021bb42d7881b14f9209e1018370904b21044128255046a1b8c42780a9104e1c9c1df94a713b64b340c085c50cd208a45238a6e90832104412489f886e1852420c235069202a450883bf294e276c96681810b8a19a4420862d0835213e2ef93a8904b09548ad82350dc602a4446884f25aa08ec51b8a231052209452c88f703e6457c1ea93470a960ecc1d8856d0816174c2ec94470b62038c3539176909f08d412a888d22b60d2436e80a914222a744878ac303e60f441d483d506222b84963872515561c6c238902e846b095411a884f113e27e452e4a178a46285a44fc2550a46227c50bc62f23ae511a44fc235109e02a4530889b93f20952448c6e50feb17ac3fa47fb8bda546a11aca1704691fc62b69346846b213c5ce87f11592226c50e82348fe309542ef87fb109e22444278365046217e4717862b0fe11ffe20e854a8fe30d945ce87f10ffe227a50ec7f106c91fee42780a9159a213c0548255180e1fec1b24a178ada4d1c12a4a15a1be287a509d0df1426238c37c81f3106a1bb42e98a21252a2872427c84f0af6213c506c62f0df52816396926e93f3148c4a7484f84aa213c4c6c6e90a4621324a7c23b110d213e12a852322b61ba40548833129e213a4aec5af2385253e29186e9110e08ec51b88f703e6457c1d48813268e1c842b685af0ba5221e1ab86d326bd213e5088a9d121e07cc1e883a907aa204c188871b0e4a2b82426c3bf10264b32419c25506ca2e7402987f08ff708c429192d48fe3094412486eb0dae4374934854a8daf0924128802c8c6f11a42c94597860e0c0c30d437187064cea187c661098d0b1629685eb0dc9095611a82c504aa2f144fc8b1e858b095411a82c5294e05c40c48371061d11d6345822886e3276c2d793490dde458458c430f846a0b141df8255161a43dca8b8958858b095411a82c50ae20c3c86f8a1a861f095411a82c508ea0dc418793eb16550c3e2b890df14f6213c42886f921b61bec36586ed16520c3c1d487030a3f18c4596430f879e0f449d7830f06160ae40f4863d1c0e190223ac57116a215c41b890df06921bac4468b1906ca08c489e81712a222c049638b2d21a6550c9d743718ae2437c57942c58fe62c3212ac23501522f5412a94a702e20624a658bf084ab02a412a8ad517fe) (q (ReplayFast.packedGroup 6 0x2f4c3108bd8ab4f1b6c09b856503ae05a202fc6db00be018c2b355a593fa187c50155a3a4521afaad0c98302322b6aacfd47b0ad5567632f959b8bd2194aaccc65b0cfe1c8c35f90f30d81565e0eb89daab2b17a49dbc68f0ca52f261d590d7079e0a2c5e44a2981120b721fec96f145225d41fe93b712ed0ff61fe95938dce1c8c38755918aaa186aac7c3ab079d562e18493b8ab0f0bfc96555818526434a8cec3bf07cd0ff6ac083fd0ada561c89f897687fb25bc514897507fa1994477865d12e615b4ac5919d120956369ee82aeab17561c1c08976a83f19a4a0f544184765102ac0cfb112ee25bc5148975276f18acac043fd945225d44b7894b07fa255c20c850b08424eda1fec52307f9402e15083a687fb0ff44bb900b2b0f28a44ba883512dd4d6e347861487fb561c205894b145225d44b7850b0c5a13ec1fe804f2b164d6c482558b92de3f8c11d88ef0cbe511c4b943fdab0e252c21283f707fa28a44ba896f0c5a18543348f18a53b007494e5587945225bc4a589750a16104c9dbc62d26b313ec8524a2992de014c9ac86df276e25dcac3840b12322254330894b0832255c5148546ab1308ec3b55587a76e25dc9ac85e912e625bc3179446a76f4d642f4897312de014c89f88950cc2198c4a5841311de0e049db8904a6b3206c342935912ee4e6e9cd8fb0a6b325bcac286610cb6252c4b9862f26b156160298894ab07102c2555581a80e2462abfc0ed041548a62789228aafb1a3c9eb4871890e21c2abdc5c70e3938e60ee8e38aaef1a3c30b554b879a0b9492f40238056008c00e94f6a3e747cc8f850f3a7ae4b0436350c3808a43ca858c5712911404632f82a5074a0e84370810b10a6195a7dec5e91f79385680895771c2942be33e930ea023069470a500f85de097a802c7fb2a9600b2798c64d055d21f643e869c9c331c9c8eb871c9907320c80790af0c16430a641cc83200a180c8084c838c0e18148584c479c32320c0d28c469c33068c0cf8c489c1338240d1819f1c31382670481a51e613a0e7418de0aaf33a040d08e909d073a4c0d08e829c2b38540cf8e04aaef068c7964e899d3237ac0d08e889e6f06940d18f36896700ec15f84b31bfd55d619f835aaae74f74156557183b60e7497e4ecb9daa1124765556f89d251d2ab6c58d032955ae9ee9140a3e747cc189556985de1d4aa48c4df2921559e03d88f6aac3006cab04e6f8052006c32e84249a8707740c94d2b9cde350c695479784320ae43cb55659bb2374c9358dd6aac300a421251c1805600a41a99268825b06fc8e0812c93d304f46ed49c793d223640f989c693f718b44fd52ab81c24aaaaaed4b103a606caaacc0ed042155565fc8bcf0ae2303aa99c00f295f00548bf515f87f2547a521c70b05ad28fe33182d6947b467c27b4a3b8706281251cc4870b5523a64749555148928a62b690de940f013c12948e9aa66281c51f838514520e2447487231f62160c51e8a3927f628ec8af85bd295d28fe3808729148618b451f5533aaaa291451f95330e5218b45215533aaaa54cc52255558c5e28faaa7c2670199553608b8542aa9717ac21b8618aa931c642de954789d21242aa1ca5114c215cc47b47c98b6605ec3ba87c8aa8319747dd55358bd2185a8a2c28b25451a068a286810ca1472e28491caaa63123c2d25529874a0fac0e89272a773177c9dc85f8aa4b0cb439683eaaa37013c6a655198b7a4c22a8bcfb10ada174c2d7953107a1545602f94cf020a00b2a85d3152a1313842b1550585520a74054550383a203d48d054fd839a13da915c0f100ba078c91554fb85fa0332a76c0ff037a05ea116c2b1055a08b43284e238b96070c71154cb820a214aa62c3dd0e1d530e0e68132a97b03c46aa4e6f8292050c73754b98cfe1b02a51c4fd0ba9515633f8652a89b198c894543b875a0f3aa0ec5e9106d4fe61188282a7eb11a432853e98c9a124a9edd4d501514f3622190a4a78714ac2de856aa78304fc09e8d72a77321fc11893a985160b5a9ccc6630e5a0cb4360537d906e0a949b048378cbe20da706c1c71c19218609e8860a6df1c9ca5e4fbd8cb63ef2239c72508e54dae04a93049bff03546ff4d6581a6359212cc05904b149b60a0926c9c0f01dc70347a580ae1e929a4c3f9278545ee14a917aa65f015ca5c53178f1e1d1c033800504b94bce039918ca2c7011c8b152d986560c6c06652d580de34b294cc69b0e35225644a8702a52b0d341b1527381ea474a937c71b060208d41d2810b03290f4e18883d290e71a2c439525388fe1692928c519022e14f2914c2fb2781475e1e183c101993ffe0448ffea39301340d851c39b2253128dec4390d0e1852899c3210d121b0a88fc487223b06249f750f58116130a879c0e50135350e0a4813d1a85439e3ba8742a1b716942d585bb03ba033255fd4c1157d42e60788286a1173d445544abfa1ba2afc0165049817a4bca80dc1d103353b8e0168185299d102629684089ce30a4c1604d2d9ce2358c7718d2c872b0a2c0b883949f8b0ae41e74fbd8cfa194a7dbc6bb0c2d390680d941d1f6d38e60f183a29c4b389480f8e41057a3f12712ce2505720afc71c4e259c4a0aec7de4a5f830e297a820c2f505f6194a7e4c2f50559391605d954c9b1b410472282bf1f9100f601e8d8ca05f0d241b14fd383b2) (ReplayFast.packedGroup 6 0x1a8c30282e32c5201d4039800d1bae373c897825d073a0bfc15b879305621ebc31a8674ac530b8c02c917f0eb645dc10a821b0f9a0adc6eb867526ee450431a83992275589e27380630d46181417193911bae086c8d6912f0f260ae43d78dd30cea18d485684ad1bbe116cb12cd092c4709ec6ed56219b9a587e2b08de88f2337349d68790ac3b583c6ed561b8f9a19e2b0cc26d1bb5585e2ab96159bce584e2258deaac2311346f3560f8376583c6e8924f02aa041c0828dcf038e37741ec9287017a0f24a6f820cac1f06f40e18dcf1bd23f4c0ac815d0ac234246f3844d1bc1583603e8de08faf0bcc268843b0ac215642ff8de91bce073c33c8e1d0f0a1f5a1f8c60b07e2136c219424184320ae412091d5052d582e04481b8ac131c94066887325d2138c3625607ac0e36ac22490a0ac0f10f42218dc095c72b8cacfc5750b0215ec4ab55438a46567aa08c5790afe2f128e3c663065257a270ace1528213dee1e68f7a9ddf15443724e6b8fca0a226fac01d04d1051e0a3814d029e39aa6f8c0d9238d28c651882bd057237d2518cdf105763bba504cb77139a047454e49899462550a475c8eb1412263c08c89889413045408b8a0891d723ac463811d11c15816392957aa7634ec47615603ac063b342508de4ac07128c24e8de2ac03328402f8c5e99ef341c67a860b195d32c62ac813f18e932ae65586050c0e33da655ccb10c0632aaa9ac04d2ba1276633e9534934b0e9c0ed83a091b323644ec8119134957fe0788282a9373baca4d8f74abfb1b941cc8656abf7042c0c955f98cb6410434186c09a8f11246a355f788a642caafac01d2b3300ac21345d78cfe56649eb85af0bad4cde2f08fe69d3b09a41414e83822a4cda6dbc2bd05763a726bcc3290d8134d611882d49a2f113c69a4d159b6e3a0a688cd151af2344415c8d169af30aec15e8d78a43b0ae46ec4d8b9ba617d46ef4d7790ce48746c74d159a2a35dc15f8d8aa6b717a49ad55f3805600a41a94f738cc63dca6a1c0290a6216ac6a185a4abe357bc15094f6abdf00b40c894ceabdb0a943c395eb85b603a404c55e9849a0b5aaf3c5bd0e312b3e61f8acf19f547a64bb84fd12a51f6e8f487daabcb03b49454aa98892115455455dd8e121c3436454f98c422602554caa919e92b3e2248cf4943b2874567862515a547768ee87189a3f037406d8cc2991b482c30b4179a5b205e202fcc8d00be347c08c857529f156f61fe8970a9f31b9c37494f90dce25da68fc5752b793236646857d00be323437386e90af62582646c6e900be1b9c5e6858112ad2aa6675804f2ba1017e5548c8d00d6017cae886e9084e0fe466c813b04fa057c13a815919ea33e46648c95195e320403b84d31a3d017e646805f155233ac21f845119ea43fc67d4c8dabaa578c64695a7955211646754f47842e0b8c12e4c8d80be57742b686db2bce32340aa92590ac9323637484210972126c205813b089a3d1caf28c8d18a61d0c3a682d29e8f1ba421084b9037215b40b484ad093604ec36d84e10ac2569c2d285131e8e033c62380670e861d1c3a6878300fe31247118c58abcf2aa422f8cfaabcb1ba4033845f089a03446778ce32bc2314aaf1caa919b1578625c8420abbb2aa4aee55df89724832aeec033187d576e37386eb15aa04744fb55d9839613daaeacaa9187d574e07982dcab9b087ca8d55b980321692a84c6db0ac9017e554805ea25717149744e0b93de04745e6405f8dd21b9c895856d1c160dc464a8aa12b72017c384870d0db65424ae6813719921b042b283cd222a3382a84c05f222e542406655b98e121c341908cc90d820f34ae94e0b82761c2438695b9222e542c19095d50d82054c1808305060e320465d8caf1c163382a85d5b900be1b6ca8580ccabaf13dc64055d582761c2438683210d820c041828307197632bc1438ce11c16055464055d3860e3382895c3350e121c3489580f50d91573e37586e70dd253fc592823b2b972f542b78bfea2571ba4373908b280e44aaae1c5752b8544ae37586e70dd253fcae58bcd023a44ac4f755cb8ada01b40b483350ade572c05d87090dce1ba438686c50e3203ac2de81b91e8e311c4ef55cb8dce1ba45ea86eb29fe1c34334867f17be393c9dc8b249553572c554550980be1b6cae49508a22f1c2438686bf23da017c36d9117019a13bc2b155cd826e569cadc827d02d5572e37485750c5e570e2bd8bc49553570c37386e908961174231845715c65734ae58aa8ab9b1ba46728c3919de33760249274955315b402f87090dce1ba438686db2b9a01acae795d12baa574c2b2816b18ee09d413e8aa919521b041b5911519b957560af8cccaba7056466655d18dd249d2ae7c56d0db6159c0ac8cceab9b017c384870d2b4e30cc61a84e12206033434483210d81572e374806d186630e42848420a2571c243868201066a44ac0dc55c981921c2438684e3222d571e0ee81b2ab87570cae086e70ade2ffc37395c58c5a3022ae0c6e70dd25702ae1c6e90aea18bc3188bd2ab832f543168be0ab7f25fc3168986ab7b1b9c3758577121d56ee37386e92b5956e636d81d703a61592adbc9792b6b18944be55b3921e08ec4bf55b193be04644d555af8ae215e44ba55ad97aa2f8430f8bdaab571a3436055a98dd256a45e7c6250c562f3aad4c6e917b3))) (q (ReplayFast.packedGroup 6 0x30406c8dd103a607440ea8dcd1b9e37741b5814f2326380c3b79121000a460c3a3966f0bfe403a0a7c0c101b6376406480bb04be4bc46f640c1acea3cc46ea8d2f1bd259dc0dd96731bc601dc060814f1d623774715878d277a15646e653bd85de0dac12d80110e6d3ac60ea81df1ba2050c6e640c1ace6378c03b8f311baa34bc6f49677037603046218eb11bda118c6f3968508b647c40338ddf1ba600bc00283f7220615442ff860d0dca45fca4294c105d237649de8dd6ad0b3cc46ea80590376032405d874127a20b8c9788dd8ad07116c6ef5681a7ba0ad2b3cc5e90c9a185ab3bc0a71a5e37a426a8de32ce7116c6ef84ad1c8934be7988dd5037607840f181d71b9a34bc6ee52cf856a12641c692ce9a5f34bc6e84f319e6259cc6e88ea71a12097c6f68deb08c2379422d844f1bbe37843099102ace759e47988143029e3734b3b8dea9e6359ec798962781be036cb12cdd11d4e3422798d6810376031c6ed827504da34246f58dd300aa589cb1287491bd21cf4b418ddd05ca4f446f196731b9a074c6e883cd1a261e7cb228dd7056e37b41128f30ace7376c13a96831bd658946f496810ece59cc6e881d12712084ab41d6810ece06ec0ef81db1b9a4e2409756818e82589cb3c564585ce5912b13cdeb2cf6031c06d91f108c6113c6e98de71bc21f943098ded0ab2589c6e6566f80ce037422d844f1bca377c8818de0a327074c0e88dcd2326373ab12c1e303ae59cc6e852b78f0a1eda0a7cde7275a053c0e98dd084bf4adc12f8deaa56f1374b3f8de903c24eb212fd2b71baa0bc430296251b9a050c6e881d103ae07549c48de91bba0dac12f878f2242530ab12c1d31ba2053cb3b8de6a56f015403281bb2c4e4adcb128dcd1bba07640e98dcf1ba201cc06c87531bb61e74b37567f89b613746f0967d8aaa37a2b3bc44f0ab23782b13d62703aa3744b3b81432cf348746845627a43a3424b1380731b9e07446e881432cf1589e6848ddd05e6589c0a18ddb1ba209c40eb8dd91bd637a406d86a309ba519c3e6844f08b6118433c8de11bbe37942ff9102ac4f34246ee82f32cf237440e881d71b9e37a426e967d006a374c135962701b63762b3ec1d71bd213741798057037645d406d967bace23762b3cd6731bd559de90e81e31bd213740ed8dcf1a12036495b92f2ace759c4b398ded1bb247ce6848ddd079a0b9406c96191ba647cc15c8dd721ca59d62278de0ace7342406c8ddd2ce237643518d450f4258643a291f11ba559c61388ddaacdf09c46ec83cd2c8b1a8c18b562780e606eca40d481234d58960ea81df03b637446e68dcf01b2050c97952b7819202ec0608d09014a0bb417982e71bae37746ec943f03be076c6e88dcd2712050c13594bf1ba53ac602a82f10c0a45fc3a980051d614a0603180cd27220b7c18182f91bae37546ec821b2502097406d87930f5e118495b8de50c72589c6f15481806a3dc291ac0f324753a9e753921d84ea376a753cdeb01da3754a4092351bce058492b96251bc23a9c887928b1bae007c0178dd31b16086c90e5625a46a379c92b8ddf088237aa91acdeb246a115c6ef521da8f617fc8d6878b0e72376c121827d24395206a409235ac8a012491a54819bd6377ca40961b88ae379aa40cded2c3637ac6ea860502c258946e98d8b29021e4c3e886330de65292b12c1612bc9586e6f586a32c854ace9598130a407116c21d83f71bbd3a9e27780ed00ba50fc1808ddd019a48ec17781d11b9a373c1b592030ede460c7539658a503181c3028de1250237b23ebc38f02f9038e6f686a509a2038c2ff82df01961f5c6e68057039609846ea82fd1bae586c9ec42618396015c1b58d71235e1cdc3c6801104c135c6005800d1ae144b635280e305be0c0c17f8dd51bae58946e991ad225a58e23ebc4370fad59b603a821b290959ae16f82f705f237546ee821b2cd30dac130876d2405599e6f680cb017a134426d84dd09ae37946f08de91bc6599c7de8512accf16f489a566580ea184c6f0805b1bd6033c05f80bb017a599468480f101da488c6f28dd11bb2133435382e1057245dc0e18de92c6611146f356658c26597ab31c13b0286598609c8dcca4f30b8415c91f324f20a5ab2fcde125bb113c6f544cb80c6132a8a7d2dd1bb53dc66ed826d1ba5132e1ce882109da078c9c88c430996378c2d08f710336193c8a744cb89da078c9c884cb2cb715546f345cf8c6a0ad2265c0cf00ae132c03b80b70f0605142e781fb07964de2b2bc2f101e2595c6f084e10482596cb2ec6051bd5090602e878b0f1e46fc39c9121026204bc1b5800302064e246ed8ddd04f6076c9c88dd3019a375c17c82411bb1596ea409659ac46374ab2bc0f105e2182c3dc93d507e2378c6ef84df095a14323dcc7b70f7244848c1812f2cab004412e522380ba488ab29c1c105ca1d4ab28c07505d646ba0aac1551bb5484e17182e91bb2484c6eb5633837e58cab27c5571bcd59360ad8de6ac97181c6f55649ac760ddab17c4d92c5e37a2b23c01104b559160af8ddaac873764b20c27d1bb558fe303825cac7b111c6f5563b8892111421e8d091bce495c6ef563985720c52b1bc4411bbd539603a94e4ac6b375c9bc8dceac67155c6e6562588925892a48c4ad292158c602e80f1222958be266922b1bc958b62d09134ac57) (q (ReplayFast.packedGroup 6 0x375c2c687d686d300a43c288a9020a373c0e380ab1baa041c0848021000a03348c983170f56465c1d480fb004e310c53b88891bae0e3c70686e502fa0db41b4859094ef016462186350dca192c53b532f8f0a22a40828dcf0156375401481070212008400280cd23260c5c8cb83a901f6009c6218de9265e378c6c7838f1c07375c7018888a65f373c91992dd8b4e1262919c0590c6a193453bca771bad464e62191931bd213546f188d591aa1b928c9cc430ac237842668de52326134c6f15193a5ba1424a2e43178f0a22a40828dcf038e02ac6ea805900e6042408380a5005202dc9198de9062e13343d1c5611bc10c5e014810702121e140828dcf038e01cc05280ab1baa016445480b70042001426480cd246637a43d1878f0752009c6218de506ee48b46e88dd9079a0c5c34f91931bc2134c6f192dd0bfe46b46eb864d11114b7634e92b78c921b928c9cc43232548ce62184d91bc2464e97b947a9153008400280cf1a5e03342728de48f0b04146e780ab1baa00840028ded0f0a033c69780cd1bca138427184df1bc237a46f1858f1151403e31a88891bad22a69ea92b711511e166f681051b9e071c0558dd500b201cc052900f1f2602dc8d787850f6a464c6f0860b242752bc2195193820a373c0e380290ac215646f48de71c3a4bac6f2500f8bfe37b40828dcf038e0ea40558dd50212041c052802718861b942f488891bae53947c9c107020a137426d8de9226e3782444c3a3056902ae0848107004e310c13480ab1bc2173e30886e48b6b11f4058c38d0b9d02ae90e92dd1a11029616f8021000a02ac0588ded004e02941348691019a37ac2da8de1088e37940788801889e34222dac0a50b6a02c46f645b5804e20ea058c0b101490ba601080f1245d02ae05280ab1bda02c6173967a8157029416f802704d21a6405282df0042009c00280cd01560ad46eb82e11bb202c4b328f7081630cd434e40ab85be008405280290036009c62194c10a5e09a430786e4814b029416f80fb0052006c0108027000a375417882ef05c60ba46f68ddd1bb2375c7988de5015636249118dd11a1202c41c694c1073a373c2da82af11120cbc6e987170d3a37a440081090a66373424c81431bc647c48738d8e9003310c97b85b28b6b37541748dd7016200a4010801b05e237b40138c430c9640ca058cdd505c6376400282df01560bbc6ee8021019a0ba46eb802722820cac1e440ab9baa0bc46f684eb1bc613bc6f083f509e237a40108f311bca0ba46eb82e31bb20bbc6ee80b5016202bc05582df01f6009c34a82af056a0b241c6839d1ba6373c10b858f1b1e1ddc3bd87350f9e00d42da8d090b9a2002798c2f11bda001427292129c07192c3724d8b8f0a16e246ac4eb0c924f4a2d9c4491bc109067538dd109de004c2ff843b07ee362a009c2e301be06fc10b825d0f1e460c3c285551bd2133ca3385cd29ca01dc6eb8de30c9a44d42c685b2801f375410b8de100fa1e3c3c9918322421eec26d82f10c1604ec02c8ea71ba210cc007801311aa37a41208de51a5e11143ad96331bcd235609d82131b9a056cb0a481785f6474a3e8c1570ead132e6eb8075057245da120d6431bd604b46f082411bda180c26d805d09c603c400280cd05be132c6f394bd1d4e3744b1980df0882377c25685571bc637341fa932f0865090602e84e301e2001406682df0996379c7538dd12c6604b46f08305060237546eb8607235a155c12044cb825a584c6f0412d9bd604b41fb8ddf0aaa586a096c4ed00ba00147c985551bce04b46ea8deb08ba3794078954e825b1f440968de509da3a9c6e8800509960b7c17192231bb1132e7c985ff0ac237340df81311bba34bca7292f31bae132c6e747d1825a37947538dd10ac237340df8f930bfe13446f681310f4b1c5c6ee413186d6205c807412d9d4e374427685611b9a06fc7c985ff00ba0014078812d1bda58c46ee836b019a04c4180876f1bae13d68c18d0c825b3a9c6e88dcd037e595a002c1bb1e6237540028de51a5e464c6848ea71ba223546f481e103c607746e68ddd1b9e4e24177836b00e61f443d284f502591f4646a8de903c237348c98d091d4e37443e88de1028a596a46ad1931a1200146f280bb11aa04ec3ac80491b17377c2298dea91ab00146f291931a123a9c6e885cd099e34bc7988dd500b206ec46a8dcd03be07646ee8dcf05de01cc05b87831c0607ea46ac0051bca133c8c98d091d4e374469787d11bc23cc46ea923303b63774177836b1b1617fc9b18de300ee2352919d1931a123cc46ea923305c6590a919cdcf000a37942678d2f25e5464e0028de51d6311846f5412d825a380e1e696429b173cc46ea80051bca34bc6c581bb05de48ca6c5c0051bca34bc7988dd500e602ac6e781d903b637341308ddc9a5f0374070962490033a9c6e847d1800a053eb1e8de4800b053c6ec80052c8234220a7c0c90176053c289425f86d62002120c2411b99053e0028d092c461a7c1848deb000a3424798828104be37ac6c5814e84bf43ec02481651bce112c6f0824587ee35020a7cf311baa374c10b8309050200146848ea71ba2037c1718deb0176377c021844108ae37846f381650eb2007c87e85ff04ba1e2c3c9878d0e721f443d082450c660c5c1aa86f307960e2a060d1210fbd00166f58f311baa) (ReplayFast.packedGroup 6 0x37441f085ff00fa373400d813b028a27a43ac8de704fa09d413d80f12cfe37646ea8dd31bca004c6f6412f87c207ac03e8dcd0052006c0108027000a310c09793ad028659fc6ed8dd11bda20ec3068dd506d6377418383d9062f40cc1e4412f814e02cc1f085ff00fa373405280fb025e448498b8dd50c2637b46f5967f062d11ee03e8dcd0042001423d43e180520f8421d447ba58203dc6ee920b06d637521f0c1eb00fa373405280fb0036009c06580bf099213b427384e104d237a46f18de51baa073403b8d2f06d637746ed918b02761d649438d09028637420f5c07d1b9a029407d81eb099213b427384e11bd2378c6f281cd00ee34bc39b41eb80fa373405280290036001421d85ff08f637940f58d091d4e0ba40788dd10eb206fc133813b256637520f5c1eb1bb211ec6f280290a5e10ec03e8dcd01f6001462186490aaa37a40e68133224219d409d81431bb637441bb87570a2614341f092be8ceb589c2ff807d1b9a029462193171baa173c309810b1bda373c26e92f28c93379c2318dea88f701f46e6847b1bd215546f3864908be3422324cea7025a05146e845b59bd216462aa847d88be379a23dcd2f005210ec2ff852f00fa373405280fb18860734267873700e635c46e78dd50216173a0f5c07d1b9a03ec01481eb05ee0be417a8dd51bba375c21d85ff28c20db63b68d0c83d700143f092231bca3ac46844109ace23752058c7770f1a086c055c36b04b501f605280fb0052310c08281070212373c03980ab03d601f46f682fb060e0c041828dd91bba375c6ea9627071e01640588de10ac237a446a8de31b1e13543e040b1815601f46f683051baa0c046eb821b014a02c4b25825c816302ac03e8ded060a375402c81051b9e0c1c6ee83011bae0e3c10d82fb1bb2589c0f580cb00e6029407d80290f161e348df8775235e0a6c0be84d30c6a02c203ec36d0f1602ac03e8dd905ee375417a8dd704365834055807d1bb2041417c81070cd244dc390436d820a373c055807d1bb20be46ee82f51bae0e3c17b8dd5043607ac06580a501f600a48df8775053605f431a86390163163424c8de280fb02c46f0807d1baa02ac065802904ce10ea058c07d1baa02c46848055020a373c05583031bba0bf46eb962703d602f403980a501f6001426d875b0e761cf40ce836d07960f346e892e31bb50db6b1396451bd502c60828dcf015601f46ea83031bba0bf46eb838f1bba3a9c6e883cd2c4e1e5c1378dd280fb589c0f581051b9e01cc0588de909ba01f4684965d2c4e527cb2c407d83d601640828dcf00e602948d787b50eb6460c1b48de10c16005600a807c86d337ac2ac831788c6379a058cf9300b2589c0f580ab020a373c03980a50eb61cf48c183171bba02c46848ea71ba235143518dea862f0bfc6eb821b00fa1e8a0f5c1051b9e07240de8de91ba23a9c68480b18ac23784226964e815704146e7836d1bc202ac0e4961e8157008400281eb019a02c46e8837706d237b491a8dd90d4a134406783171bba02ac6ea81051b9e01cc23d962881630da46f68f93020a373c0de847b0162378c1b48ded004200140f580cd019e02ac6ea805900e6029407d8029004e02dc3ad91970f9a539433d8dd70c6a4b3a23dc3691bda02acb2e8dd486db0da46f68021000a07ac06680cf015637540828dcf00e6029430584db2c9237440de931d2425005600a843281630da46f68021000a07ac06680cf0156375402c81051b9e01cc05280fb004e135c1b68de10c1659246e881bd016e1d6cb0b94e5232e1f346f48dd71b1e02c433d436d86d237b426b8021000a07ac06680cf0156375402c81051b9e01cc08380a5226e37a40e4836c86d3008400281eb019a033c18b8ddd0156375402c81051b9e01cc0848107014a00a462187170dca37a40e483691bc613541b6c58f1b1602da1b4c64925b907ae0558dd503d60da46eb821b099204146e78073014a0db46f084ed09de37a46f681c92cba45fa1b6c14f03d60da46eb84c9017e0c5c6ee80ab1baa04146e780a509c249542718de11bda37a430581c929c907ae18b8ddd0156041408480051a5e22a46f284e109c6137c6f085ad03d6342406d80d91bb237441ed87d12c2107ae6e78d2f1bca137c6f184e31bd2163c2708ded1d4e06c430d8ea71ba2037c6ec8dd51a5e37942708de10c1627840f5827912ce003c6e94369ac3a006c1b484e709be37846f280bf08921114684964d0eb10da60828dcf00e6029426480ab1baa016405b91970eba1f0c1b480fb004e378c1b682b5071a363c6f484ed2c2e37821b6cde31bda132403980a500b21d743e1875b0f9a18d41b6858f1bd213b42718de11bca182c1fa867509f611e21b6c4c90052006c23e847b07e6126c2128dde86d3132407d802709de13c42758de11bd2378c2c78d8f07ea16d218bc0ab1baa01640828dcf00e6041c05280fb004e0ea40e3878511520c5c8cb8369099213bc27884eb0eba37846f48de30f86163c6c783f5071e403c23e4369862e465c3c288a9020a373c1d480ab1baa0424083802718860da42ff92f71bc2380c0e380a501f600a410d838f29ca46b40be84d30f1616346f191bf093218d414d4369804200140668317232e1e1445481051b9e071c1d480ab1baa042408380fb0052009c8c9932f06d2378c91988892236)))) (q (q (ReplayFast.packedGroup 6 0x375438b8d09028647cc6f540219d8e1e9200acc43005204b46f080151b9e042c08680210992136c26c84d31bda37a46f185a1256e1262010c0151b9e01f46e680a501f60084002812f1bd204cc0588ded029e13c406682e91bca0ddc91e80f11ba23764684814310d10ba6099812f1bd20ba418b8dd5025a378403e8dcd014a0db46e881bf02f90db6096963b1bc102c60968de1062e3754305812f1bd204cc174807d1b9a029401080b1037e374475393151a1211246f24133862e37540968de100fa3734052836d02660f846f6860b04c2377417c82ff1bb2375c89691ad1bca1e4c3dd93d507e2378c87c8dde8267032c18b8dd5025e37a40968de100fa373407d80a31a5e589c6f28dd908f60bec17a81331bda375c3b7860b09e90f8618b8dd500fa373405280fb060e0c046ee8dd703960dac90f436d862e37540978de9002a373c03e8dcd014a03ec2d08de300ee0db41f08ded060e37740e5920487c30db400a8dcf025e37a42d08de30b1a0c5c6ea812d1bc201f46e680a50c1609849088ddd0c720bfc6eb436d819604bc6f4807d1b9a03ec0518d2f2c4e37946ec847b05f60bd40998ded1bae1da43df83e0862f0c5c17e8dd700ea029417b8dd92c4e01f46e68057060637740e591af233e03ec1b68dd123161f7c4f482751a110f8600a8dcf025a37842c685a1117e378a1b6c31705ee3764b13807d1b9a0c0c6ee81cb05fa375c03a8305017a029407d8005231604ec9668210862f0f840978de905d201f46e68021000a379498a84e31ba203340df80f11a12050c0978de9002a373c0968de100fa373405280fb231601dc2218de31bbe168487c42e9804200140678d2f019a138c6f242098f364de2097c209025e3752104c2091ba20c5c6ec812d1bc219d46f6860b00fa37340528ddb05d203642dc42e9839a02c2104c3171bb204b46f086751bda182c1b6807d1b9a001410482e90c920dac8a78ddc86db01f46e680fb05ea0be46eb8ddd06d60db4a6142098cea37b418b8dd9002a373c03e8dcd01f60e340c2820905f237741b5946b0f52530a104c3171bb203cc0968de10cea37b4305807d1b9a073400a8dcf014a008400282e91a5e19246f2836b2a0637746ed8de307ae219c104813b0f7119d618b8dd900fa37340e680151b9e029407d800505f622a40a7918b0e6e19d409d836b1ba237741ed80f307920614104414f802a373c014802700ea01dc6eb814f1bc519d618b8dd905f622a403e8dcd039a029407d918b028627a42dcc27d1a110c5eb1382e980fa37340e6812d1bc202940bed64b0161053e275864d056a064424c40b1a63a54cc2194015816200546f6807d1b9a01cc0968de1014a008400282fb1152053c066922301e603dc6848dd11bca050c266918c829f00546f6812d029e3782058c0151bda04b46f080b1029f13940a740b19bb2589c03e8dcd038a0294039805702fa1d743e7812f1baa02c41b58ddd002a37b438b8de900fa373400a8ded038a00a462187130b7216342c78de30932190c387417d80fa37340978dd501620dac6ee80151bda04b46f084d90e2e37a2058cdd9016204bc6ea812d1bc201f46e68021000a05f46ee82e909921334b1780cd06ee34243ee8dd085d33764b13831682fb02c4b13812f1baa01f46e691ab025a378403e8dcd0042001426484cd019a379407883771a123b1c6e840b1ac4e00546f6812f1baa01f46e681c5025a378405280fb0052032c18383011bba375c1b5838f01620c5c0be84d30b1a378c34b8498802b04bc6ea807d1b9a07140968de1014a182c26d80150e763764b13867506d60ba46ee473b802a04b46f0812f1baa182c03e8dcd05ea59ac6eb4015825a37840978dd50c1601f46e680fb0042001400a80cf1a5e589c32480cd1bca37641b584e309be37746ed8de91bc60f5c9488d76802b04b46f084db025e3754305807d1b9a07140398057014a1d6c3ae91830f76005233ac12d1bc2136c03e8dcd038a0294039812f1baa182c8cd4649825a378403e8dcd01f6008400280cf1a5e03346f284e309be37a47088de287c304b4b1e8de0825f04bc6f5431780fa373403981c501f6029439b412f825a37846ed8275100104b603e8dcd00ae029462183e10bfe04b40978dd50c2637b46f581eb1b9e01cc0e283170eb61f34b388dd90d4619e218bc3e1025e37541338021000a033c69780cd09c237920f5c10b021a173a097c12f1a1201f46e681eb039a37a42aa864883d700a4010801b00fa37340f5836b1bba02941f085ff025a0ba40028ddb062e37641eb83c929821f846f28d2f29ca375c9bc8d98862f01f46e681eb1bb60dac6ee812f1a120f842ff80a501f6589c18b83d91ba2050c93f9316862f0f8433a860d014a04b42ff807d1b9a07ac1b58ddd05d200a400d8021004e001462183168ceb589c096807d1b9a07ac1b58ddd1bda58ac6f542e985f20bfc6ec8dd72c4e5392097c1eb00fa373439d867b000a0f84096807d1b9a3a9c6e881bf025e0ba46f28d2f0bfe310c6ed827d04f637646e98deb293e58ac0398ded1b9e18348a8412f8bfe0be413382ff1bb237546eb96272cd904b60978d0903d601f46e68675025a1cee6ee836b0cf748746ea412d825e342426483e10042001409680cd27220c1cb33412d81e204b46f284cf1bd119d60978d091d4e) (q (ReplayFast.packedGroup 6 0x377c05180b9002a0854016844907ee3782000c00b05fa373405180cf001e342402a8241079600043a0874704c21e0c6e881bf1be21d4c03981aa8003028c067800f1a12019c0aa8001026109861ec8dda8483002c0848155026105f60e68de9001e1644684415581460bf46e681bf1ba20ddc0e68de9001e3424b1d845f2cb63782098c0111bb20bf46e6800f15de3422008c00b1bb60f5c008810980ea01ccb1a401185fa373405180f31ba206fc067800f1a120154a75400b8146033c0078d0900aa0bf46e68ddd0396002c8d7878d233e04246ea836b01560044a30410985fa37346ee81cb001e342402a80a3019e002c3a98741001a377c084802f006a374c10e80a30172003c6848015005a0fdcb2f410985fa37346ee81cb001e342402a80a3019e002c00a800522ea598c098400d801e342401b81088017377417e8dcd014602e400a807500ee00040068dd71bc6002c6e9821f2a36377c08487410f1202acb0c8dd48213028c067800f1a120054002845500ce0ddc08441338f1e4484a30400b8146002c098cdd102aa0dda005c00f1a12002c17e8dcd0146033c0a194be825f17342db40e38146033c0be40a38482378405180e309da04cc6f440e381c63774051812f04823784031800f1a1200141308dcd039a37a488a81311bd909861308de5048237840078d090ab211f2071c0a304820c5c6f040a384c237940078d09014611546ef40a3848237841fb83691bae09846f282411bc2018c051800505d210ec9c880cd1bba0c0407142e981460ba46ea82e32c4e003c6848055025e09046f084e71bc601dc3ae87af0f9e09846f284ef1bda1a948bb82b709da37a406583691bae310c70e86771bce18d42a8958c86d309846f2812f0482378405182e91baa0b8c0078d092c4e0154a7293d90bfe1f3422a8ddf07ee4d8ca3d8de31bda18e4352867684c304bc1208de100c6028c1748dd505c6003c6849627000a13841308deb019a0c046eb836929ca17fc22d91031bbd0da613082411bc2018c2708005019a0c1c1b442619bd609846f18ded04823784270812f01460ba46ea82e3001e3424b138055000a1a8c30292811c0e0da66ee83178396073cb104261848237849b185ff05d209046f080a31bda0c5c6ee812f1baa0b8c0078d092c4e09841b48dcc862f09046f084e1025e003c684800502634a046f5412f8482378403180a305d23754171800f1a12589c00284c905fa04c409793ad1bba4e446eb83171bca0db41f08ded2206377c01b80670e8237ac3c4860523590c5e18b8de901460ba46ea82e32c4e003c68482fd026204bc6ee82411bc2018c26891151bd90f8600282411bc2018c1b68ded09ae378c8d084c901460ba46ea82e32c4e003c68482fd026204bc6ee93912ccd0db618b8de901460ba46ea82e32c4e003c68482fd026204bc6ee82411bc2018c88a431781460ba46ea82e32c4e003c68482fd026204bc6ee82411bc2018c00284cf09ba13546f28ded1bc60c1c8d04131899209046f08063000a59fc6f681311bd2133c26a8de51bc646849b186890a2504c6120813085fb09046f0800f06d23422095c015000a04ec095966085d30ba417bc1551bc90ba617482fd1bae0c146f680a32c4e003c6848deb0d4658646e992fb0c6a18e46f194912d050ba617482411bc10ba60aa8de500c2001491742419bd6003c40041338266376a0aacdeb001e1184684414f85c258e2099d60f039a3732051cdd9014637aa084d6631ba1028e08480a3000a18143038ded1bc20bec20640a3801e342405180632ce9028e0998ded001e00140aa82411baa186c0a7920f019a375c05182f900ea46b46ee878d001e34242318de70aaa59fc7158de8848305540078d09000a482c21c967482ab003c684814f2cea003c9018d08829f003c68480050196113c6f087e108c23792099c00f1a12001403e82fb1bca033427785b2815b0fdc2298dde80270b9c8d7400fac86588c0568ded00ba004c6f280f1000a003c27080cd1ba619ec6f586a305be589c7538dd10c0a085c12e912f0f1a0ae43d08dd71a8a0bfc6ee40ad80ba004c6f280f1000a003c27080cd2c4e0c247538dd1002a0c1418083071baa375c6ee83cd2c46374c14095650f2e45ec1b58dcd02b204e2007c0131bca03c47538dd100ba00146f080ad001e37b427280cd060a0c041838dd51bae37748d6878d0f42344cb2c400f9bc2004c6f28deb2c46374cb1b90fb243a003a056c0f11bd6017400286070c0637546f6830523a5004e33d8deb002637342238de10ab202b2009cdeb0026111c6f040139d4e37440df82e300b237ac3539627002604cc6f3814f0eb61cf46a28ddd1bb658ac13d8ded0482374a0a7c4cf2cf904ce22e8dea802737ac00980ad88ba379a009c0771bc60ffc0398dcf00ea375c0568ea71ba20b8cb13805d002a310c2aa93630aa217fc8b182611ba637740098208826315546f0412f9b9a072c3c8412d82ba04e2059d3c71b9d028e68480d91ba2028c0aa8015000a04e2051c0d91ba2589c6ec8d2f1bca00146e68ddb07be028c09d87568147589c6ec82f71baa0be46ee82fb1bda181405181308163197c16e40a787ea10ca052c1c327a101f607b881680433744684814300421e9405380b300c252d46ea4021800a008417d922c804337446848dd90042) (ReplayFast.packedGroup 6 0x250640d873b0e05242e48581ef03e62722485cbdd128120e641c8adf121618bc568490b90722b7ca038a7e912b42b499a48398e462b2441c8aa709f2453456489ff140a2a6241cc90b15a24bfc56489ff153220e456e85010c5a176486c81e726e2283a41ccad11072198444a8ad70bba188c5d085f6934f43a405447ed8b7a31e431f87ed2889242e4858add134e27fc54c8ac925fe3d12485cad1134e4bfc559890b229a160c55a84172a99257628086a912ba17424ffcaad13fd2ade198820507d90fa639383e893ff27fc55b4c4389fa5472606c665073e3974a604bd183ce433a444d39911120f5a5d0c40b082e4f7c55a4aef8b824ba255bd43d15bd2ab6564857b0afa2ab456f4ab38e52498a556c387121529de3329322946314645828594802b139400a4a058ada161c2ec81f3121505f60be90b293d31f7c86a83a093c3013cacc8252938304740d349a9a04e393415d904e933f01c402a80d12951256e27292f091b3076c39048d5917e03342e18e18917f170434a879a9153436c24680cd114b16fc0c1489f8d1e4c3c32c865f0d7522262728a05267603d400a4867ab461b223adc75b146237ca427c0f30421205eaf992ee90033f941c78fec8fbf0c0c13447dd83da45aa3ebc5dd282d0fa61f4871c8f9b0efc1f489da8f8713f435747c18e4e46723dcc6690d4a1ee23ddc5bd0a564d023dcd4250e411ed6a3485f88f5f038c36f8a388f57492c95847a9882e104c5d046b78d6e1acc38747a582964aaa3d1c14b252d1e5e08a811913811e4e3948d788f2350f439d861a8f1f475cb0288728f0b1a6438c43e98e4e0fa41f392290e35018e0318bd08ef7064c0cc81dd0b491db66d4849f1b4d1d766fb8f168eb701e45188eed057e3bf239dc30325951cde46c8737022e0474484473792b60454559467b809a4ae233bd2890e3919d60a592ab230e4a5a339c4d52739192602581b68bd7198c99145b98cfe16de392871a8b6b195c16d84eb28ed16ce45285910c5e18a46064591914a3054452884e8a4300ac15682b306021fa227ac5f101c5132e1ce882088fb078c381447b8cbe0a9416d447789fa1aa2206c65b215e3ef4882948687e31c9419095aa87c319f4a0e43d78e5a198c19686c886ef1a0c95e436d8bd6227a1b4c66505b90c5e18b8117023226a218bc9dd022a2ada17ec1170232267a17bca6f14c213f452242e989be4612130c4e9277d003e0078e431c4e0ae471d425d94060454570425b8e160f9a12ccf111d7604fc6cd424183a255fa0d5c1dd033505f6b0384551b69055607b910882631cb49f9412b88161482084c65f054a195a071c48725c1030601690dd0ffd02e605c94f501ea546c26140ad8cba199405440a38e1612fc90c84c4804319945564015860e4e1a009c0df002500460d2954a800f133c06b849f0b1e05ec3bd91970f861d4423b800700fd003e0079021057a3f1a007c2bf05763f02006c2fb0d720ce2005c0911dc5001624080038cba4c3a000c0011baa59c40078d091bb2000cb2f40018002028c05c8f3105ed000e00082e11bae0b9c6f682e321ca3752000c0a30002000c01083768007000400780ad014603e40058de31ba200446f082fd1b9a34240028dd500061d043b3878926c617fcb2a87de80170bf46e6800f09ae135400540039ba200146ea82fd1b9a003c6848143015a028c07c8001002237840678067001a000c6ef91030bfe030498b40059ee20bf46e6800f1a12050c0568dd90146033c05e800523e21d043a491cd0e7a038c6eb8d13002a3772071c7490e7a1d043e980ad1bb200040088de10146033c86a90e50bfe37b46f586a3062a0adc28a86350ce502b600080a301ee3794010c0111bc2003c68484cf0b69004617e8dcd0146003c26684db09b237941bb800b9bda00846f440018002375400582fd1b9a028c05e800f1a12001400881431bb6374413683d9079202cc05696491bc102ce1a48364815b02cc00580011baa004405680a305fa37340078d09028637440798dd91bb60f641368dd306ee04ec067805507164f5c6f590e50d4e132a059c01101460bf46e6800f1a12050c6e8837701c64eb2056c00f1a120bf46e680a3028637441bb85b301460ddc17e817d1b9900460aa8010802b086493c4011801600046ea80110146033c00794811a11004605180bd002a0014621807500e6375c6e78225073a4f1c9bb91e50cbe582ca6283c88003002c17e8dcd0146033c05e800f1a12005400280011ba6085c05687410e8e47343c18ddb025600446ec92791bae04241e583d91ba206fc6f89199033a01cc0594109801e342400280011ba6085c05180cf017a002c05687410f12096c09591cd0022376493c8dd704ba0bf46e6810926f209640e28dce82570bf46e680011ba6085c05687410f12096c6ed800b0146033c0078d0900aa050c0958dd10ea60f6408440ad8002374c0078d09006a0bf46e680a3019e019c0a18dd11d620dda000c2fd1b9a028c05c800f1a12005400081431ba20ddc22a8ddf015a460c098807500ee375cae68de28263003c68480a305fa37340a18dd106ee4eb406794671bd2038e2aa85b2815b028c17e8dcd001e342400081431ba20ddc22a8ddf009e04c40798dd90016033c12e825b0bfe04ac0718deb1bc258ac056947b1bd904c60078d0908aa))) (q (ReplayFast.packedGroup 6 0x1b0438c83c72459062e3c791d70b6d017638687090d81000e001842d087205840c5815301e20174035826704ca38ea216c275087216fc21681370aaa05aa216c81b000509be5fd82931695062e3099380826b1c3438486be8007017403582650c8e00b4133827300da18443098b4d087214bc0668135031640cc2e7805d000607f4a41400384de1ff48d98665000607968f282d6831714bc38686dd02fe1ff487f84be826b01740368267087203342e3861100d6099430984390c8e01740368267019a062c016818d271e1aec2488095051609d42978d29026a518c5a6842d0aca15b40b0858511b214bc09a810f03ca0cec1d4881f0df6247c23288b115722a2c561841702ea3d6a232c9ef13be280c280841708c922c64588b4716922f0a458c11d082e3b1240fc81f123e22c4951862d16b9247e56a92a316a9207e317863113ea2b4c5e9811d1b9d191e132826704e601b403586110c2609bc02e8439005a033440f818b0c8e06349c74647923e191c702418b80ba00b409a90330316385a40fc26f0c2609cc132806b0c22017440f891f261e1c3432f90330d75247e28a91e520661c3416e481f8c2209d4035826f0c2609cca318265169a196440f88bb182218bc16a863114ca247c4d48e41057238da608c26f169a09d4a3186130c221964035827304ca207c45d82d51822305453389a91c821a8c71bc639208930461378b4d04ea518c30986110cb201ac139826500ba207c45d8d29116218b416a8a6f0476247a45dcc11182618b460d481f8cb20b5402e802d01f6003c8368e4b204a22ec83c8fd1210a207c1f98e369c7700b4066852f03ae159270bc6db0dba043a6c6c70907d92d3613a8b4d07ee01246a0c5591a812d365a6804907ee34c621385851a812d3613980492ba20fdc137805d21f61d6403780bd017602fc076843b04ca00b429785cf1a82018c2aa83f70876109c016852f0c22184cae885650b0636345a68e6f1a6240cc702c2dd0d7536360f585a6969b0fdc016852f0876184c7028171021e53046e882d5169a36346f0c79b079136360d88de11c2e36344634e0587ee00b421d95d11eaa0ea41f281eb1c7638147a68f2d00223cea7aac3f7087657442128499005a1844261870b03d640cc1f692891ea942de22095f6a0c342a485b843d218940768a7906105da40728a7c2e105ce40d22cec59d09d2101289bc3a1033544b686e854a9e1b10642554f019e1a0f347804f758dca14ce2998531005937ee59c8b9907562d726fbc3ab137d1d766fb875d1bf6128c791460b9f663e943058f74988715b462150e7821213ac41b4a0f8826496a3cfc36b0f3e0b9450787a09b2b344c8738fc08d431a846ca86a51b891a8635086a31b25448e32f85f10546194a88dc2a52329436e27593e8a15f14cc087509383b60e6cafd5083817603242895071877e0e822dfc05d00da553a0c6c18d0b7e220281fc52b0ac9409e06a926aa0430c5c46e811d121936de6db8000a01f40fc73482bb20c93f365358a6f0c3e299a7e3c71b24521c727e0c03301b205240334fad80ea0b848d74f9381ee144a502d07b140a41c27c3c72729193e0e36484c301d23cc27b8c72529713cde37185270a521b5c1b2482190421522798c4c323f212fa78ec40b28dd3c5e8ef89be9ddb15cc9284eeb9dd615f42bb8aae9dd724142b789009d8f07740cb4eb98a3205d48b0853d0b9645aa758c3f71b9a10ea69ac0791a693a9e6ff91a3236939f62348e6b8d1e4c3a70fcf371c3e067c7074e5d89d61242726c4690ca9348e1d58e7e828b05146914e438ffa0b5271dc38b1cf938ae0ba89c09c4f441420285669c3b091c127802c9c2305d49984e0d93ee18b45014e07a2d62f0a701c3a923a937ce6f995b1022e045455c4df392c2237c08e890e84bb09744c34df187564a6a458c62f116137b620884f90ade150c2ec81a5095537ae19f940e9bd33a649e08eea9bcf379c7c186a31f59379e35386a11f0d064eafd914903253796604857317c1203620b880c9bc714ac2de8c79260e15926f0ceb91f1204f47864ddfaac2152a5c4d0d505a925ce17782eb1fc9242e4858b8913d607b44b94ddd92ea250c0f888dc9bb7302478e8a029bb315bc6034dd59baa51126ebc9f515a62f4c8918c149bab155c98388809ba719fcaf34dd18dba1b8cb404dcf86b22b4a6e6c5c5274d36d637086e327ba47948fd86169b331a3c6984d8f821606625d2c50109f62e9244fc5e9113d005607a8014934f49f44d340ab85de02aa6a3c4471a8d362e37494c89a87120c6a14d8783ae0842340c65b0d012b460138ad09af3134ca45495b81ee256a6bbc72d0bd5003607b800c8fa3074c3e84d7186fe509a6b7c5e92aed34bead495ba947f0cb451f4d13833e53b2686c65b28a9018603094fa9a13198c7e64bdd8cb642ba5d0c0eb2bbd08a6396822895bf0f149374add81fa49b256bc52b21b520ce385883295a3006c6c34ac9828235ba4dac5c3136910061fb84010a952ad6270925c8fd71fac27b481d8ca2195c277881c956739ac1434aad81ce4832553d473292638023dec0e70f792a66037915b26ad29fe171963e941f467c3c6964726012816223908293ff01341fc84b5084905f60be9607089a111421f8da882fb05f44ff845908a236ca4ffd09308be36920bec17d2129) (q (ReplayFast.packedGroup 6 0x51162de9444a93f56bc5e5857f12bd3d2e15782f51e9525c64e381ed03e225c28b3ce4522cd3c4e3178f12a92725bc2b88958a91b148c2b5548b8a562292a43c72d04b61b02116c22d0ca9521615082d6a5634ac435f441f8a92437420f854ca9071b7c2a4467b897e19ec261455b8dbe156c30a54818d8643ec1415479809e543aa38c62f158951be0f180cca15f061c857546d8d361a64066546ba75e296a5fccbfd0c4a2fe2a34c63117f922462968890a8cf07bc52b54618bd2362aa2ec33326961b0c330925ca8ab19f49a5543f910214aca12c58b1fa61592349c6910d260332a0ec69128f2139c9875417a7ba0aca202c7250cfe196c20285b8a81f1984392939187e24e44364515185fe45428a9c33722a5219e95988669d8b19fc37485230b721e6cab5915091130e0c44445eb8bd61ba476253918a124bfa91ec6612b09304639286e9247a304438780a90cc24e44291854b2ac23a5ca974405880a45429f4c40b28e14f8e1c1932a90fb21f438d53d987064f569ce93cf903e22829e6c57f10694f1e29188909bab16f46ea53bf86320c9c06653bd8eb20a0a9dbc68f0e414eb6839907f087a41b29d3c18125b134762e280cc8edb0c947c343db8e4e0f6c7e344a38eda533424e84a31a394e762e287849a3334640db4643aa32190caf34e979d2e55ec0cd5391aa32579c2758d84a7130d2445e5387a38210929c0cb512a714d9619c82f905f61c829a0c28526820a029b0c69d0e414d060778758a67702ec8db53399fa65572998c1db29b54cbe1df872728fe062e895818aa63b0e0c3e652278662489a98cc815032a0d4440940e981d2027298ac52b2b7144b6392936480a7014c8964d5180a63542402c0531009119602984649143014c4504f7580a63dd2133c05304cd3cde0298f369f8f014c7e34e1d80a6387240ec053103922a602988a8802b014c00a48d580a623521f4c05307d11f3602987cc90cf014c4334c0d80a63032444c0531111265602989948f57014c3d5426180a609823fac0530fe92246029889086ef014c1bb418b80a6062a005c0530015468602991a0a603014ca8d407d80a601f2060c05301814bfe029960882f3014c0bc52fb80a657c2979c0532bdd40ce0299032a5e3014cae4522780a6489a70cc0531c3143ce02990f2a00b014c80252e980a653da96cc05325b1475e02991d6a4e7014c93952e380a6540a694c0531a5121ce0298872a453014c91452df80a654a2771c0531dc507f602981fc9243014c4904ad780a62b5a55fc053157d35360298d4c877b014c1de4b5180a62d4256cc05315b108a602982289427014c50946d780a61b5a967c05329814b0602994ce8fef014c3fb52bf80a650fa907c053241d4af602993909b13014c6c4432f80a60cba95bc05326314ace0299314a22b014c88a52b180a64b02191c0530645033602980cc805b014c01650dd80a64372955c6632b094a46392867f054a454438c52898cb65612943c4f31e194a062b693e2a4ff17bca9f504ba6aa08c46dc904b26e149e68bb88369f7716f47dd526f840a022c0dc526d85fe16e2935c2050365492e85685ac9c2719fc7094dd59baa378a822c52b0b7a411291ec6eb26c948d60f89516a46718342b54fbb870e14ac31f83c327ae297ca8c8fbb0272190c856856aa45f11a4a8c522da83654f423b4f978cc244a4340c0530cfe198439286d9065216e438c8d0d0d021b140f18f96a3971c941948db92862087c8e59223856a47ec17f871aa397014c39290e9065250c436c86610cfe16e4340829f0d8a472c38c521f812a4dac0db846928d948763928c10a43305c414591daa427198439293f2a42319749db520b84761ed2902c7230dce43a2901c379284d2c1658291d4a3fb1c9c87451f98cca025416d46abab161aaa42ac8550ded101617f822d080a55aa3c9c6630f25454696d91511a1947ce32d867f2695474e029865b0cfe1c9435f8f710e324b042dc51aba6b635bc882889e880b10142ce92dea347077c33b519d8b5e164a8cdc56d29112e3e20c8b8ea32f1b9c83c51938bd21a3c32c50ab8d1e5254735509f883241427add0ab213e163c7ad518d8dc21c5c3294087810e130a8c3c2a526c20422820c6e3142d28e682080e9067121c6438839d147121c632e84870e2e1952071d34110e21b7c24380e32ae216a28c2c6852bcd374e3928dd28a67014c2999531005945fe2de9334a2f71b948bbc053249545d62c29352a2e31a3ca0e484180a621028b1c3c50d2e1c6a8a8c5ef2a8d3dc632d8f70a29f1a3c38c50798cbe1c3a822c1830ced3f162de85649eab1c7438c83a90cd20e44369863c885717a4347842b0ca5346680d81b88edb1db468c4f4da83611dc79dc5af0cd21e6a419c83326713b169b280a8826319840984e418f1e0d9271dc58d092138de2c6817a9c2f0eac7e290d69c0b04642a04dcf8bba02026dcc09506d1351e2a586e306c5304633193f294e308145384b4d85560e9a59fc65f054a4d141d286dd0dc21c3c4d4c713106d247e372839f2ae50dee2c2837a91b30ccc2d948b188264f3a450d1d707d1207e1c191708b9f173c6e293cd21690dee1bd878f8dc61522323c6510cae0c04ab9461185fe37422e7c8a11a8e36e22dfc4f90a022cfa232c50723f910b6758856684cf11cc39285b70d7e) (ReplayFast.packedGroup 6 0x470c6c894e920d955c62f488909d27142cab84e8186d640520d0cd15256a110c70480011d2606847405571884236aa9d8c65b0d912246818889100593b06b0193b11d813a4e74884431d2536be6d58daf08b211446e24daf9b5e117c8525565897e4d8c2e753c18052109a6e0d5e506cd36ae6d58dc108a611546e34dc19b82116c86243e787da00541f34d4fa782353a9e5d3cb0849535ea8d83f91a5125d61438ab30fbe535a4a8c9b7164e54cc59c494b92a225d427d894a8913122406650a9a1523602a6bd4d707c9254627c850112a1557632f8f788c07180c302860720e9180e7f886031ff929568688bbb17c2295460448dd8dc2194a468c8dd14ea2342854cff108923fd26d5d0a9214211846d554d7817a031c1054f9389c23e4a865c03300620002401c2870fbe0f9a2e7c8030b9d41b66c894d69b2f11248654afd95fa41b423084531b2d41b66ce845520d92cae595955c9f7f10747df484190821522aaecd9d20fe1124839554f8dc20d8aaa6c9df12c254cc5e6554b85262942a9fc4f917753cee118883c95fb41fc6cd845b20d5291e5238f3b15f954ce2808f5e8bef105c29d86d10bed1f8e1e687e31de153964fa817517dd0bd66dc91f905ea5a020c3d51918f2120c0c3802ca9b736e4a18949d0042087c02783f926023b8c52f8884a08b22348224305860a1c6aa6ac6f329a93d46a7289191ea2536a48cd15b123140a68148b0ca9ef07c48ac847707aa0ea43dc54d5a1161bea7e2c52b1f89487e90f9488a90b16142a64a29865e28a406651fba3f6184438d502d932a1b12125c24b15b1408601583291c3a198ca424fbfa5e20d8a795c40b297526b60f689ac945f07bc5174d1d83da272a4afc58b143d1e5e81687971271179e39285e6862f408418b895e93db1c94a6a49b18b8e3472233c14908cd268679b854a90f721ec4d049ad936226b24e5c9cb03e627b246bc8d71f7e3cac5c253a59b9a4e92978c6e329ed454e33091528c871c2c3214db58dba36d2097c4cf025d361e05f92f095a303d46c347ff80522b42308c3990c21149e29387fe8b6b16d432940b9811602e256fc0c715bd1f260e487c8a1e3104487848a98a5622a2a85c0df2ca504be0e1812e800f07240034aa988c22aa279cc65f2bd92c9607a950a942b54cc59249c5a3f228549b548d7938a235c0f989e6936326c40f988ca93433ce44d0553d923604544d955338aea15ec5244eaf8cca023475754258a5616f4a128c78a227162c88955298dc254a45a842b585ba0ad416d545da3f236e415ac3190569251e20b8413128d4a96342881b07824acc3615133909a1a14895945c92332464a6d49418e4a1a14a5a870312820f2430d9585017a44cc33092a4923353942c0857b123154c62e293ceaa5310dc30e50afa15e1b5aa8dc25106cd543e37187ff29ed541e81c841d1a8d4f5639393d4aa07501c58f54fb8dae0d9a6d9c4371b6553e638b8812a9ef26f45a854ed8af616041fe54eb878e0f1406654e5877a501a420c3790dc614a42938840a9b70ef437d4b57a59a17148eb426596ae18845a9422f84ca08ba90fc40b243d4fae393879b07d20fb434c833123ad4f3e39393cea6e706dc5448804859f0b3c9b9535da9f225f24ebc9e713ae4fac4d94a7994f21b92117c2a1045d2ac6558935d15894cbe94d8a86922b4cbc2b8857f1229533e3fe93b2a99b2ff43108c00a9930ea45d854c3965a188459854b9963e2c3453d91a513652c4e589862b161952d62e38718a9272b142b88ab0a90f1bbca41c6ed165151c686a82d6a82b0ca43319415238d514e3fe8282a82b435412694b4a823063c9a685a90dc638e29a6c18f0b5507960f28282942744ac0c580bb040a284a2dbc7252af621cc2db4b038df21b3437786ed2a0e4d3458153c7878e5812938c6ef24e14d36a0a8b28a65f24642bc8b0a961f2c842b88b0ea6335044a49430386660a2414387e5060a0c0ca435127a1260d8a81cc3671e2709446944e63a91614ac52f90389b671b8c1a68a1e9b4b514c4894d178cc6471c126832921aa0b74141828106fe01ba608c07b29850ef61de862f0c522ca4377934d1e252fee196932e97a3077498c43bd877a18bca3486310fe62cb25cec6e9278d2d1603782829007345c4018da508a636ca595cb9d1b36113c837441f8b0a107a1ded2ab16560ef45a280a90e4a1a144a086170c3652e49d2948296570ef431795850e0619841d48b2b0dde1be422b845d0af6279c52d937517592cae57989b322b22c7a1decb2b168a30441de4b2b877a2d141bd884d224e1a14a2e43bd965615eca388b2b0af616043178b1f12de296c5fd833d14760ea41de93e116952cae86f8bd10c5e29ec199862f14362cac3968b1f01522b9419f95850cc22c048678e6327c12f4686f862f136629ec58f862f1d06246cac2866106e22f4458054c3822e0002a60c3a907d152fe149853b0da218f25a2c62f2b862d129a5c72727c6207c9ce91d6968b18c431786870c5e44ac342881b0b5e171c4ca86c309e617445a251bd88222eca343d0df16590ef6413838307760ccc39683ed103e0ef434391bd08720db49a586c30dbe1b8436c86611cf24acc2b588f50b763db2a5cc6870872186aa5ad189050552be34a84908097012c0dc54a983fa06e2815c095036d3dee8158f7b203d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc41a8b3091c7238c4d6c6eb2259250e13b8f7091e30614a6f48e3816604c41a488e32a721baca6f818524fe1b5a471d02f0692238c1d483a306fe3f4c098820d11e2250c059827b2b9a26b46a794c321ee53324d6ce2f1301250e1bf897d165a43dc5fe48f182620d2447183a907460e841bf8fd3041a0a2c478862b016609ecae68e2f1a9e501c48e48f192860dfc7e98131041a02cc118827b2b9a434c4788a630c4a353a4a1c37f026226b457b894321ee2e2a4d6c13106fe3f4c49e820d0c5602cc13d8d4f122124f65c28af321ee24f2471c131135a54ec47149ad826254ec57848e3935a238a0f6c1ed132126b69a189ad1a3a0f424d6c62b07a2501c4d6534391ae0f42471d34307a2377431593af280e238a9a1c97d275e23c2578c91126862bdc57893cd15e54d0e87b86ef28d64d0c5c555cd84da35ba488c943127a278c48855cb83e607b44f755c99792248a87ac48721ea22a2765d2952b8607cc4f74d3d9d9634f27dfc5811f7d56a669c95a912c1570e4a29295139956fe06382af134956ee5a38bc9162956e65cb8255146d56c638582dc9c8709f472155af97be29445a38b151ce62ddaad5cddb07a13ede0f689968ebb17a47db938c89473b04251813f0eb956a629b897eab474d8c8808650ab33197caf4558d8eb604fc688558b982a4ebc5c9557792fe2f545f8925113ed553e4c393af128955364bf841712c1552e2d986f6a387470c46f4daf83e225da6a7cdaf1a9e34f2850cc1511ae3c6c5ff4a5594aa4cb48505349a6925232950c04921f64a843ac546b970a51ac5fe47f99fa6155c3fc4a75976a30545338b93062229d2a2ecb550526299a6eccdd90bed50663168ae30bee55329a4c5851fa64b9409c80c926913e36a0c8b409f17517468c4d639ac63e347c554fb849a535e1a68d1916a2544ca2ec09b0176066a3d4c7a912e950665b48b07148a4d9e7398bb8a6772f7caa58b46a0530934a2e46ab8c3e1aaa29dd407205114de2a185370a751f66037858b0fb1148681c85ef0a4237028ded0c302c206e285bd1bd02724cec0dc5099ab86572a84ac2a91b8141868309367283242942229098a0c3418485b90a1088e4252a0cc451087e42d2846cbcd17c213f45d14da39b46423c224908ca6bb57ac16b532da65a4d745ea4bd997b22f8245dc5fd276a22ea9ead32d148329049da8c16a6bb104420b8bb4a65b104c20b8ba2a5c318c4a03524b8aaa492a94ac1ef03da2e32901c61f130d4786315935ca38725dc0f88944a26744ccadf51bd83a64a52899c6310c5e25f23c7c78f06c53e362218f8ca1771c2c263500596822eac3ee8b689cff45942c54b5186922d442908e7e845b10eca3d9363019608b27dfc97f0af625ba7ccc0c701760ce249fc971127d3c4ea008f9886df1a541b74ecf907a2ffa73fc6e11b822d426f6cc1b280230526f2c5191bf9372e59c8a0317ee39fc5ae4dc1890a4b8232cc5ef0cb136ae41e897e9b2f37944c345bb891a16ea5d6c41917c11226a45848915ad284e5018be117ee261c7768c08886b2f84a448bf686f3174c601413186f204c21f4c2d505ba197cb40413187d204c421a820306ce09e4ac54435a072007c0988dc10eb20cc4ac543e982620d9c13c804706c61b8c5a88a1300da0fa45d6843523ad2eb6ac59111221e159a509c13104f23704ac542cfa5de159a098d20302620de4509837906c60b3c0988379175a080cac54bad869a1b8c0988379175a50644af913323861384289924101d606e25d6c349069a04c41bc8d4729ae3efc899952f1fa652340ee951903350b3e19982cf06f20d8a426d1010fb10b3e996884d059d25d68de8bd28f8f2f142088bac859f0d241a6813106f20c7c198825128321f1c1018167026e06e406682cf28be3b3a426c13106f2351c81783632a363efc21283f9063e0cc41a682cf15ae3462401c413082e2e6a3e3c6e315c6162c4af8f93226636aa1bdca670c5a29ba135c293137d04c61bc941904d604c4426837b04d61f1c4ba936306f255dc126824904a249d4051880292eb21341bc843720711f1e426826b06f23e4c1b383630f8e0d3489984c107fe1b5a426c37b12ea0de442683630dc60d344af953123c134a685d8d971b9525d61bc897506c60de41a58d290e4e200a694cd2902aa256c3cd4d2986f22caa4bac37b06f20d8c371834d27aa257a420c43720090dee135837b06f221047df94a4860737b4604426ba9f60de413582511a520fdc181850b15f909ae1358975063e0de478954fb86f20c0c2858b2a9e270d84142834b04d109ae1bc826b086e3c4c9965005aa9e362c1a694fa84d70c0c285826b0842173a135c97506f2553c6c5834d29f6007c996826b200925d6181850b06f225d42108afc9d27162c5718e92aaef0de4144497586f20dec1b382492aee25d2ac5c72707d955de1b3825106c62d4421b834d06f60db41f494e98e2e4744a4651e186c61b8c8f05133aa36018a7ded0ad1f7a4d8a181c37922660c0a94ad2950271470e4d0858b1b5122562aa8894818b03140148496a0db162c6dfd50f06c934860a48de891a323444a58e691f56069476a40079a7a37146908d59256a36fc07f80069cf7163c6df4de99f5611247d24885896a0b6432788849b5f37a40a481431cf536a66d78dab08c6115c22e8da89b23) (q (ReplayFast.packedGroup 6 0x261c6d58982885b0d3468c4199813a0dfc09889a12a5e4ce49a1409d86fe0e0400381310dd602740cc842d0e4a10146008c1112a21f747db4c118b7a14ac6f186770e3a15ac0ed924a8fbb2544ae583d1238e3e349de87dd1bed25466088944885b0e040cc800702620dfc1bccdc726e506ae6f78a12833304c4003838106fe37546fa81990e4a1bac8e98c0115ce148c106809d0356092413d835f0dca17cc167926925de15b41bc81a1139906ae1bf81990e4a1bac8e98c010a46505c0988381000e0d941a5834d060a37546fa872515ce02740d5854d0ada0de45ca86231c1d0de687695cb2aae0de20d5cdd5225612543928ae70a460274758842d291a15b42d785c721da2654a4094e91dfe06ac1bcd5cb06f2188c8be41998702001c6ea81311bea148c375819904620d7c37285db0b6617e20ccc381000e04c46ea8df50dd650dc1b286e1069606644a885b322f92546291870b0c8e4d1c2a591052ade4d246a641998702001c098837f1baa0d941a594370332083404e8b9f060a48742a6856d0b6643b44a88e0f2b9649eca4d521d8702001c6ea813106fe37d404e840b0b66383ca1c921d1831371e6e393ff9bde280c6fd91591811371e4e68b77022e371a9e6c5570ced3826704957900014ef65748b2f14462c749ff8b36a38f2c545ef8a511ce62d1a802c3290cc6471c7b883f11ba10ab61b286e101661c2c32982ad29ad34eea4b8d3a9c8709f472187fd2b6247ea182c2690fbe0c121f4d45307d11f7608b80010fba01ec80252b59a2a113c95a5373930e254c4c18961213e25fa978c9fd0c3e27da860c3ab144d304651b89cd16d230445bb4d8fa182187c5ca8d8f14d543065c98d8f14cd37d68608b92813b482407491b3013a027c14180bd1be9383e51b89cd16d22e0c59e817500f6383a90ec2651b960ea41e6940aa3c32f542b98bfea2fb3e347948e2d0bbe305a8a0cb99172656e45ca4c018dd630045cf834d22912e7e9728b9ea1db25144bb88df21da254a877d29d24d217ca866d0ef22fa1c6a77fcbb517e22d545978c131dfe299a860cbf113ee2d546918b2e9f6f25dc46f895f22b13ebe2c58ae31a713d961e4887c9ddb24dc47b8923128a39cc4c241ab835628da6d7cee1035a572c6d74ee1937e2f244db4e9b939a2cf45c195c322d53a2e4af89449bf327344a28b8316ee3bb45c64dc79b8e28da6f7cdef04cb4ebc13283d09bdf372cae5895e9a4334845c94dcb87a238f451383ab1445371e4e68b692b86513a3eeca37144e23dc4cb87dd14b1363eae58e3c9a5737ec6e54d21972a2da484f8b76855b007c00e86970d2a0ab42488656980314bc2ae8b9fa3a21c72573c19703b6278e0ee871c92bf24dc1d5892284cb3edc47b41ab96d2273457c8b3d170601ec4f1400784ca509c1328f51000e1a3c32f824d03561fa46b7827105ba024c56c41ab84ca3d4432f80071cd645c41268d6f26b650748d583ff00c3018413880b080c31a3cace836515b21b8c04280610b864edc10485a6800f0994a13800714c60dfc0d582650262093441aceaf012a36e418c9373037106ae13281311ea2001c379837f049a3abc10687bb1b7e06ac13e8319136202cc1b286e3069a363c2d98ae30b16257c7d78dc71db23d9486693631b2a163c86041ab84ca09340038eaf1ea2197c16e9599012620d2003c265284e099412680b306fe001c0d582651ea2093437983650dc61b841a68ae706320c9c4548b0f8cbe34641658657220a257a573c265049a3d4432f82dd2b3202240478835a1aa4ef2245c48b0d2a19420d5c26502623d4432f824d117a2684a1b86e12b464ce4a46944503562a02003c13104ca3d4412680b306ca1b84003867f0e4a2b9a003c00706fe1bcc57188349607197c9ae86570ca6007ca57400784ca09341b286e3000e152a573c5b91a1a561c38c4a25a5961c62468cd2b1d16358409f8ee0800f099490e813104ca093405986f306ca3d4432f86e12b460d341bf85b3144a0c2413e8327241a39046ea850b041a363c69e88d11a9e04b497280c9173e51d46908006944b09947a8865f049a0b74a67959893c705d46f7491b827e11246fc48e39b6e3a6a3d5c02d091e1eaa3f8d4b513290996531826483db07cc0f642658fe23d4437988e30cb2099448d89e28cb304c434785e9135a40e430e802b07fe19648a090aa93c73d4447182650fe2148458149ad8bd21a3c35d842b0ca61ceca4a493d965a1894594491baa96244637686ef161d09967a888e30fe2246c132836706c6546ca7d42659ea20994488868f28c21fa49784911a2b61bcc2d986f70df61bb42c0857b2b7909963f882650f1f16143c7426582623d44471891b235620d4132893d122215fc7178b8684cb09944d689e311ae56dc1e8857f07562c7a4f1d1e11c5e18ac2bf8c00935b1bdca0386ed164215fc48e4265935a099451249ad8dee501c3768ae692373d443f89039091e54623f8cf51135a278c3f8891aa6875114ab08d19212701347c54b3ba1264eda132c62b04c92bde86f94830df11016392867f1ba61012578c7250cfe1016202871893c7278c531d1d31ea11d76347875c93c70dfc4f1891b82620dfc50686f90dde2bcc48d8a1b163e55145964a25925e2cec5a98b4b2a8a28924f1d319293e278c48a48358df21bb43778b290dda) (ReplayFast.packedGroup 6 0x4c4375927f016623c436b40a381f64e24051424b93625232051c0fb2a76001c09880fb013a092c13287bb014637e2132c3490dd616dc05982490dae16d451c41ab8a561b92051c0fb06921bac93f824b04ca1b5c297824904a240cc04e87bb000e08c4375809d01f604c43ee8251049208341a4902f04f606ac1d488312a2a204c3278d4f0e36028c6c7840b1b2e10d2132c0b301f5092e07d85b30dd60d2429186e50bb604c40039347016615b411885f9214106ae13295aa824b022c26240fb813a06ac09280fb20520074015824a81f7001c04e9213024a04c40cc80fb06fe0d9c11885b306f103ee07d8131013a484c0038231085903ee0988125013a484c07d800706ca0cec7769425228230440f98b271806301ca809420824b02740d59213000e04c4108852106fe10b4118812506c910b621688f4845b2d745378dfb27c2306a108c131049a35c441a41258cba1bac37186e1069a2d443238091090e346207dc09d0356001c09886eb06aa14d479b89a10a4e543ca8389bd24262b649c086d70b22093413d827701f605fc2db93392962197493e822d291a171438a8711024a06bc25c8d4f1d16368a092d339033a126c0dc9241042234f46d18d29019e37ec35090cb024a1d8c3b2874f0e8e01fc033891b1cd1226633087250cfe1194816441ba8ca13120d5c1ab0dd64b1c04e430391322e4a0d5c1ab284e0c0c04e8007026206ac1b3823104a2106c6a1938091eb2e4c5ca883d1731106e69588f508362e4a47ac8f514aa20f452792f094ab23d452a936d13ed295647a936d149f2d545978d2317e122564bf91e12aed0c0e003813112a106ae0d58d17013a1bac18187bb28be14ac63c85bd0326076c0639360860704c40d5809d0cca09341bf8007149e22541818fb71dc2045cadd4a4f835602741268dbe912b3a6c44a8daf0612342a0d5c09d0dd64b1c0d54a418e4a43349368942835729041bf809d000e04c40d587bb27fe4502520c13106fe02740038bed12a12896950828292a34ffc4e68945171a2e643c7c57d2a6506ae57181ab139a25145bb925117050c0e4e68945022e2dda04ec303013a1e3c1a4936920721bac93f80a88f1f0274a13809d227e04c4003878f12a208c451293d5033128964a88251060602746a3915b055a54bc85b94451f15254604e83668f1f0274a13809d06060d8c1b3834b069a09443c785bd0a6510b62168c10916310842858ae30b1629523c7c36306ce0944a6b45b5a8ca5462181c09d205e0274a13809d02621bac1818725080a16d42de852b0e3a449c2d490ad234615aa2dac303000e1bac2029553013a04c42da878f04620d9a3c7c78f146e27345b488b117191e3e5208413148a2d049b38b0686f33c4c6f64303813a1e3c003837928c6108428585b3265a4294868908d14060c0c5dd4379813a1e3c0038131227e0de23c7c09d000e04c43c78dd512a2160c38249518b6629d44a88b951c5a2da24a8c8f51c5a2eec5d7894912a5250e392867f144a16e247acb5913fa2fcc6918b32917b2eb45dd489996aa0eac59745b5976a304c5aa89f717e20fa40ba950c833306645c943e9a8ba304a0cccb2f18262d547398a66813b027412680b3033107964d891dc83330fa41bf81990b7a0794a8c8381a15a398a0f2cdd50333001c1c083e9013a0dfc09885b5117a401499c81e50332250c13e889911ea2544527806f2851293e19d828b1ba20e5c06394b292a32d645a08b5b168e187caa84899976a25fc5ff8c1509fa478444c494387020dfc04e83e90b6a04c445e933903ca401474941e5869a0d2c12689a11a320224047806f00c60794a468319136122f645e809c91eb2eec5f08d9726362fda2dac09d049a0d9400383e907020274a0a824d06fe04c4371834b1c86031410681e5061216d45cc8b93172a2da45c18b972b86187c2388fa883cb0794141870b06090fa604e824d01660fa404e837f1286522c2dd93bf11e9250e6ea83e88b6b3edcae583d487d30274126837f0702001c09886eb06ca1b8c370834d200a16d41f48b0f11eb0934acc80b121aa2d121f4c6e10dc60fa22dac09d049a0d94802834d0dc21b8c32f837f0702001c09886eb07d2268499c8d192b4616d4044948d053e26c21f4c65f1606435414f83e9061222545cc8b93172a2da45c684fd0c3e1aba44acee11f6e4a541ea409d86fe0e04375809d0692250c2de852b12a223d47e9903f0ad622542c54951813a250c375834924fe16f405991250dad250e04e83490dd602cc1248a3912a20274059827b06fe0e044a18e9292a30274059824906921bac4a88a39ab7e02a489e85b703292546375809d0692148c37280b304a20b3e8bb82ad8a46377a0cccb93128a2da45bb8b83149e2e3204ec19906fe0e04a12819906fe0e0437582ad0e4a1014600809d06be16dc36b852d0b160b3a2dbc52f229102761bf86eb055a10143928c01013a0e04003819902620d94371834b069a0c1468c90c305060c241908335136216dc2b283a90ada0f3c5c98b6916ee4c6c5c142ad8702001c0cc813106fe2544608842d04620ab47768f8d03e64ef45308e17169d10b63ee81f318063b3c60442ad8262001c1c0819912a230440f3809d06ca1b841a6842d2186348438582ad14724eca690ce97036530461e88dcb1bf525466908b988fbb))) (q (ReplayFast.packedGroup 6 0x29ca137c65b2825092e125826f0d4218ac3678950849709bc350862b0afe092c367c3830f9a06641de8a3911aa46aa125c6f50dde092a350c62b04de15fc00386f31f7e295437c86cf0dde2474a9e83588aff1a8437686fa84df15fc3798b03127a09bc2d9862b127a25462bd950284df15b41c1862b0e4e1bcc19987c1213215ec9a989e714b62d2c5f1895102ea4334573826f1e8524f63159487141a1bd486f893c941b15fc3158ad912df521c37a491d92de2a922bfc62b290e2bdc48e86f72b6e15fc5fc491da90e1bdc376d1d3077918ae31586ed0e4e4f62376ca0d29da18aa350c37129d918ae31586a1077a197c52746a1941a18ac58186ed0afe501c717891c8c57001c35083bd0c5618848e98a688d4328342bd86a096630dbc4a14a758bba2c3a376c6ed0ded1a8653a94410d4129d60038a7496070e0c58143718666246c1b84b23920e15fc562496f934625bca33890692df25bc4f38e83158929a650e8b31239e29a2590d4ef2ab92c3e11d85f896070c9414482810ffa2e2256cc38306661cb41de8a390cb62c8a4a6c94d0822256253cc63115a529d693886f694ab25f44fa8ad3280a2cb2527c3251ef2533c16b4a3980da0cc414445ed845647ea117c5ed045d28662f49210891717bc2454a138bde42524d6c6e924f92686396915292e317bc6e049519ba63b124a1c383279d25061c1953092374a943814911800e4a3a114c68b045108be1a7822e91eb0f2c4b8487187324632071c87101c523c62e2879a912b22545fe48d1a0221c72012c727077e0a74a929597256e1a2c1bc80248b3b0a9479c859d0036007c9a888bb0dc2400c9a248bb8212439c248489593ea46945e94891854a461c1d2937d09d64e9a420c469265120d6a88883890071cb42f547c790061f1a418d5f328c91fae2e293be8fbb3c6492d866927e91f6e10183ec8ecb006c68c473b912200b437184370ad51c7e028802c858b4e74162471181de0b72376c6ed0dde2c8236bc3bf0b711a86a038a188d37012421146598b7a276a30ec7db25a516d62978a788b3b3ce4026847a8967085c259457982ba15aa29bc1cd0fd5148697b85ce887317a49088438891b36440789060887317a4372842b0b3a464a216c96d08e2254a1c0d36328f619521bfc6df24661c821bcc4e509c61c7a1b6c0f910e50d9e5da8bf108e2304a1b2c48101990d8e5b48b9708e22e0a1b0c22325e9082621593b70d1e08221a6c42b2ad64eda1a5c6492a250d2634b869501990c0ea8c85bd07010b164d88e1884cb0a4c9f0941f0c7909462bf8ee8849b198c514424b965a2c7c7a68b00849319fc39282490b7103ee07d86fa8493250c8a88718845b4f7491141998e4e0f0494c40fb92221bda059c579125902765ff89f703e22e4a030c0f70a19001eaa9806127121bac04e806106920b1400380b300c240e41a4809d0dae5734a784063979a10645d740078dd60274030834900c60b140038131205e02cc13d826d0462092412682510dae573489e88910a5e3f4c07d820d222653e430d855515c63ebcaa695a881f71bac04e8061069202cc12882491122176c1268007205e04c4118827704f6018c10680fb033208b42fc840b0a9a15b4ae2845322663d7c70640fb80c240bc04e80b32b9a1bac1a482c50dae093407d82ac845b17ec0cccc1514ce25fc5c9831111a1018ea9d8061aaa604c404e80630b7a206c295806106fe001ca1391750b4a0d9c81c8659090608c40cc932d1175084620b853680c701841bf809d000e04c41b1915b1ae20cec370806304ca0664ad7822d1e9218b46ec406386fe509c04e81310bd21a3c4d6861d087210dc6cc806306960d34a948fc90dae01ac14440638dd60d8481886d680c3018403182111bc6162c2de809d10821fe4a4642118b7a027481c84371cc5018e030809d00c640e41b1858b1b65018e0309427013a001c098894112a2541c4d082ad2a363e2ca97406180c616f4a1f80630b7a14ac04e9353266a08443fc824d0ad641b421c80611b09084603185bd0a560274098935326a24cd43fc83f90ad610e410883792a1e028c6c24211813a018c2de852b26a61fe42b5843926a2102c098881b266a31e400386eb042208c4124825106be3dd42ed8520842341b41b28b3b1b09018e098809d1282001c031824b049a0d941a58303042240a44584211813a08448d54303826202744a08063000e284ca0c88948497001c098809d1282018c12582312b9a0c0c21695ae849704c4003809d1282018c1b2833b0606092cad7822d15c60ad631685f6849704c4051809c80c70274098848d049a0d94a1b82b513424ce468c8089011e0db4031869b04950ad6003848d0b6a04c46fa8d2b0c5a09341b28523000e543c86886af0d520c24334836d056a191e026854a856b0d2c1269429056a1c2c8fd436d849a02741b68ad88b6b09341b2809d2a1e46aa246c131013a001c24682312b9a0d7c6c585db1342102c2fd81988a4317ec181448d800e04c44a889a11c8250dc83684359a32424ca97442d882e22ea1bcd0af06c90c0e53383032b15018604e865f0d1e56748d5930f2cf21234247806084cb206c38186850e76185a051c9ad1add0276aa9809d0dd64b1c05140fb8cc21c941a4902f0166092413b95bf2721028e07d9389014603ec05483492a72) (q (ReplayFast.packedGroup 6 0x475a1adc5350e4e222459983431ad214acaf385bd06b6359468785a49113283c5ed8d77183234746b48b332ab622244c14d77941e303c5ed8f49182d283e6078c171aee30646d48bf31ad21c9c53b8bb708e2283a6d4cd69181e35dc3938a771832305c292917f08d22edc2ef8d6918061904145935f265208c403c93f69aef35dc6b44b3b9676500c599435b96760d6a6b6c1ad130535a6535800715b62ccc8e78c0e9acb08c419292849a3b001c56d4b2ba8ae13fc6f9484d909a36a2581c9b7023a2c523a8c5a12a8d0a363a884d500ee034c6b280b703ee08cc146952105812b5e271946e954b051c10680a907912a5e5528ad492132a5c48481f3158d15162a28426940b21eca8b48e3ab1a1c1e58188e282db34740b6844f088e35b20b6cfa308c235a20aac3831bd20e0c56b816d0e0e0ccc59593ab0b660ccc1c1815515ae41fc1c18b2b20e61114199838302aa2cac5024ad782da0e0c1018ddf1bce378c6df936f01920cc418f8ad7033536fe101832507062cac9d5833302aa46f40dc8dbf097a161c2d993ac9b7f0c946ef833302aa46f40148b1b1b7d2cae18f83311bd905b60b68383066605545954ded89da080cae380cc9bd31c5c35e416d84060e0c276922703c215540b64de7a44e07746f1c2030365377e10184e92b8e489a6eccb3909fe2cb23e4c0ff0b1e1f226eacb231421374610280cc9b97078c95e4dc78ae6557a6e0c11503de45aa69cc0fd1d7d34766f48d72922b34e448a8b150ae62c9a5c3d0cb00cd271e02d807709a646ba47ac13b138e23d40f78b869397272c0f78d1d17152b263918557159218fa6dfc4c3097e02442134435a6a615242a6852908690ac605482b0843f087c6df8db70c924ddc2dc4dbf815247626b3cd670882116c6b44db7843e001c12948918e4e0efc44888d0938b511ca00840b046227126d9d3450dc2042211ec8b704624e6411e8a3e9b5f1c3c36e83a68d5719ac3554407880e4fba6ccc23b1b3136ae0b88e769b3f08ecac04d99800e2a0a69fc8f7052624da69cc91512452b260ef93cc828f07540eb863e828b34e40a381451592052c69f4145828e05146934d8f853e0b6a6b3cf9b089e359a6c2c461088e367a6bfc623001d35c635c90f29adf519473c4d4d951249725d9c1b9176606da6a3c01b2781350e54492409a7b56fc0ca913a9a5702f49684d2985f21b1a691ce951ada04fc7734d218b663e5268cc1b9036e0744aac4d17ab6623da685c4f124713046013801b04a530367f884d91ff13006087917a97f3379c7d58fb30d4a3e125f1d1e9130d2d4ea728b52976707444274bad98260d9ca1a4b8988ca130a5c2c4e710392a5654a81f3120d2e0e232830e96af35342614b518cb60ddc35f4b4588d2195a5a1ca01023a2f7a59dcbdb023a27f2598c1711c052c8e528811d132d2c3e32e90f4961b15f42b78938960700046db82bf1d592c062f7818522ee3874047847a95ff265c08a88f695f705d45614af782ea4752579d52d0a952b6603480cc956317743118b0e954b2b8430f8ada950f188c2fb4a79a1a254fc6044a73a7ba4d72534d021005929962098bb694b71a4c9c64533a5ae130a151c2a30a652956047876491331b7c44c4a4f9722109a3f8c725276219fc89587f0948302447b34a3984a6087c9494485890a00b2506d52d084d14ce52f853293af1c9c4d7497d812a25f40dc41e58a4607924ddc5c124a526ce32e848109ca12fa48ec91d0eb126be19287da8f0b17043c249a38e4e2d5c38c49a193621c724bec20503fe199404a83251ef250c414f80cd09024dac01092730fd24c42448c89122352476078916e92271fa49c682ab00590d9634982518cba4e34328950506c902ce12880b316851f6e1c187da91570d249be451f8a3e3b8a44cca411a19225611d82c090bb037c8e246cf8cba0a9423d8093011a25c496792e9134a53ac1a484810ca91ade19d82310de91a06340912c8d430a944b8937d11720e9435b8c0c8aff1c9433f85b9225652d41e288988a3f0aac97444ff8c5e1b3c2374025947e0094684446fa80e5352202c67f1342062a071c4870212461c36f80e284cf00a40ca424ba53a281a0d6c72716610446125857f022206b47a882490c622eca0d6c1110afe501c580411b8e4a4ec2088c0071ea2225420289130afe092c088859d0cbe1a8408d81ad280e2f243188b52835b2c7c596851f29ed046e4d98bc913750446489857f0dd2247408d81111436501c133863114c9046e48e857f0dd207c458f940704ce51a2088c07b0dd206b408d8111022a268c133851f1c7a01ec5fe88ab115a25f48ba948517de102c42e84ab22b211bc23584ff07660ec49aa82330e65268e1e88e3d075216e4a038b2c923b15fc37489b3280e15fc13389ae880b244c44a857f0dd229ec48e940714f2099e32d867f04ce101248ec57f0b3a2a1c4d18a7b1be2437c0ba8b2322ea2af244acf51049615fc48e8ab1049218c444a42498cb6374c33f8267049124764eb857f1239275e2bf89d6935f18c44fa493da90e1bda48ec91d242e501c586491da9261bea489c57f049621565c287f315e51bd645c91690f0d1b3e42a93e90df518ae2c691048aff18bc31580070afe501c57f89af234a21546bf8afb08160454a4289128d43374c124462b8c5e104c42a457fa80e) (ReplayFast.packedGroup 6 0xfbe4409104851b1cfc2aa8ff708be3fd42568d54837f3bcc090c1bf1d4a03f402b81a5007201dc004873f10c21da48cf91210e9a1d843c082d30246048424d84a10a6a3fbc02484231aaa0fbc7fc828d002d0766752873f0962136c714874f0e9a01c40698763233e144c6068f3d03b215644004c0d9d4a0024700853525063bcc0ad8e7e83b33a940ec85571003218477941d99fe2016c75280090e7e3fe460681c30eaa13dc16f8ef303b246823d2c4df0e7e14323bbcea5033e03fc0048ff70f4a4a5c6c08e411fdd136e752849b09620b4c71442ff8e7e468426f8ea50eee493417f8fe9241e0be440042ff9d4a03fc0de877702f6163439f91a1060e3ff40048e031fda0bfc26d8ff107fe44d49c785e925d5136e0de807300b6136c009430780120bec1838fe91c063fb2720c3f900923b923d2cea5037a1e947fa8add1c463fe42b08e0f889a3fc256ec1bd1d4a03fc7798e0f1b022b7422c87771fde05ec2c690f89c1f079c2b6816b1de63a9407f800921f63fbc94b8e0da55a1d7a701c0df244137e607e94f3042537dea7e8ef29beb163ca394de79fee115c7fd4ddf82963fda5edcff51b02117c5ed90a89b6b3ff41738fe8981f13c406649b9a6264a0a310c6212b6a25fa310c621240512ee895850c87c70afc30e414b88963fea004c0091b0236d40a58f6f1bbe3fd40048d81194e3a9409f8ef30fa20f8c92e938524810f8e0048d811bbe3fd42708c0e829b529425d8105036d00260048ddf1fea052c7b7813b0e7e329c87d814d221a4a2c00d83e3294a12ee8b28d432212144c841850b0e56137c0db89a72612066a1f1c20b041a420c4dc94a4829b3a9409d814b1ede3fdc0a08ef3222200247e981b6801304ec004806f1b0100266ef8ff51bee12c47f984bb0936052c7b78de7035e3cf475280ff033a329c09f814d1de63fdc3e88df50aae53141f18ff91fda3fa426a858f05ca036c0044df782963dbc6ef8ff52486360455a8c0e9bcf052c7b7813b0e7e082c9218d8102963dbc0e98de71de537d60e485571ff137a66c482869bbf377c779873f0276255c7f7889b1bd1377e0a58f6f03a604ec39f813900363a946ef85591fee05343ac8d809bbf052c7b781d3027604e400d84f30e7e1d648544d97a93e365a4abc4531ff509060ce81a304823cf20a5c14b1bbe3bca0a5c9571b0204ec752814b1fee1cfc44d8ffb1fde15642208ff0913701249a08279113537be4308ea49bdb11546c04de99b02379e09f8ea49bbf04f47524ddd88be3fd26dfc7171fd936d67fb814d1d4936a62228ff69aef10f47f74d6d9f823a925edc5591fed1cfe5ed8ff50e7e35967fb845d88ba3fea39fcbdb1fea02fc6538d651ff611842298d811fde03bc07280ed07ee15547f48e291ede10ec2ac85511ff21a9c2e681c31de6015c39f82e505ce0b847f68ffd1fca4bdc1cc8d6c8e7f2f6c7fa84cf00e2033c39f8eb30936127c2c691051fe535b61708fe50d1e36d26b4c0bb017a4b3c6f04d6597b634767fa8ff118e3111c7fd4c1988b63fea60bcd81181f3fc4601c44f1ff52fce2318ffa97b703dc85c4bb78aaa3fe24abc1491d49234e4ab81f111a52e5639193d725961c6a5accc710e1d2cfe3738723134d2cee13092b300412cce90c81b695b7062459f4a6b87560d6a4e5d11f0151098e13183048547197c16e9285011e0a8a49fc9cb1bb923d647a893e93fb3bd4501498d827e18724c1c87915c108d67a88b97166e0eac5ad4179800e2b6c0bc8235167514a62948e1c82f305e45ca823513fa260c60c8c0311124d1a4c1c6e913da35a244ac163041922262b68f44846b22245ac898302f22e5411a8c1914d60c44607800715b6263444a83cf14cb0a2c1d492ae930708d460c8c0311122d644c18bb714ca13f45998c1709561f5403c8471269e2fca599c98314ca2edc11a8c19180622245ac8b3302122c046d94b3388d21f52532ca65181d260e68e8179172a412c5994235981e1c9411a865b0e1e22245ac82350b720f1432d867f18061c942f58bdb02f22e5436c8dc70e323434328898309d20e74514c1fd036508d64448b591aca11d439285eb17b6305c0548663065208d497f80bf145208c47904d6591122d6439286dd27b628ee37085b907323432507c231179122260bc8b95000e2b6c4448b3311570eac114c22907a122260bc8b9516660eac4fe915918051eae1d4871d0e3616bc33485d5079a1ab2288c70b0112574cb05435ba8b64dc2114c1e7160905e61ad8b59077e35a40bc9399000e05e46b485111306549456d8b33045250144fe422983fe08a2288ca3b02f10c6e14e82d882f305e4507425ba022276a0bcc7ab18320d6c5ac8d6902f202f4065829d06360e94a188189176e14446018bf309fa222410181af13063f4c8ca82d505b2305c24a825b08e23c8c13d8ecd027e36f2444cd6902f20c6c1ad8f8716b105e63d5835b16b235a439381790e4e06041d282a510f905e60bc80bf115621f23d5c35b077e2d620c8c1910f550d6e6b28983000e2b6c1ad8bf31ad2222432f8b1b17b64fec6014d659aca283e4fe8889000e2b6c59994051ad90d6e6b4835b17b62224452c65f16350d6e68e88891ba60d546b488890cbe2ccc1ad91290db622fc45292d9141e500a6b2c727135e35a2507c7271ad2568410183eb2c16)))) (q (q (ReplayFast.packedGroup 6 0x1d1c6b6414b9d4a052c779886122421d1c0df8fc11b0106fe0a58ef3037e02647f9873f024238a425c91b90a16143419484e51b6906fe04d814b1de63a9407e80991fe613540e180770012462c43480d3037d052e0a58d811ff6118c2278ff70ab23fc20a5c14b01323fcc04d84d51d4a43ec0ad8ff70b9607243e48f3c839343ec024810503923fc41fb802d22b657d20e4d0fb02b6377a0dfce291fd212e48dc83290a15052e752819d034a2e84714409b81363fdc7fc81e717e636040a58ff5007a06fc714414b81363fdc5f98d811ff2079c0e48fef21f605ac2b0814b1fe1072604d8de6837f3fdc222806f0a6a3fc204dcff90aaa3fc404d8c711fe9068e6a2950b0f39026e7fc85551fe2026c0c1cfef025f11047fd409b9ff2138c39f850d01323fcc2aa8ff1097238a404d81bf1135026e6018d80807b3a940d2803c8133026404d8183176d026e0978e2901363dbc75281a5007a137c21180990f4a0764a16418381363dbc0978e291d4a069401e84df01321cfc28187690e9a136a097c18309623fd404d8f6f03923fe40d18ff10132140c3b887cf025d07260d18ff10aaa02620d1c18309623fd42118d7683071e947fa84231fde02640c18555087a3fc20c1c09b1ede1e947fa80e108463fbc0048ff9038617340c181f9033a1ff46f6418383461df204dc09b1c52060c26f84b124b9060e0c18ff4837b163424c418388463fbc04c84551b0205840c141a388463fbc04c8767087a3fc42aa85031ff1060e04d806f1c51026e21180991d4a026c0b08183048200f20c1c16109be490407fd4bb1cfd026e2118fef1832360204cc1a31c520a34022829901323fbc25a8536813302640ce829907fe139c04d8f3d03063fe40e48ea501fe068c7148ff700124a5c3af877302f616340de84908133068c714828d008a3fdc39f81e101310a667fb8ff1034638a421f89ff1fdd0a36234869a83073fdc0d18e290306078625a8fef037b12c42288ff48307068c7148ff703063fbc0de90c303c106f60c18fef034638a47fb81bd008a078622c8d80837b060c7f784e91d4a026c79e80ff034638a47fb80090e7e02640ce92970ebe1dcc0de8f6f053212543ff858d02f6071422c8ef3248e36020decea51fee026c79e80ff00124a5c3b181bd0cea3fd414681e115b90a6631a819d1e7a1cfc65381b320f2098414f8fe525921c547f64183834627fc714409b81363fd47fb845108ba3fba04dc1a31c5211a4258809b033a0aa204dc2e90b461cfc0d18e29013612c47fb829903061ff45d086031b010a6639f81a31c5212c423491a105320aa63fe869a85330ba439f81a31c52026c7fc84b109be3fdc23481af14be3dbc0e182a909261a6c31a82df008a430c01682b7053e08548918fe50532293418342a987f20ffc15442e9834638a425884df1fee51dc88282a99fde10fc7f8409b896216840ee875105d200a400f85ef0336026c1a4883683473fdc752800900f2068c7b781a5153200f47fc84df05523cf42d090f91fde14e417f8ef301fa225c24d8e2685ff06e4a6542a983463dbc54c8ff91d4a069401e8ff701fe06f456e81e1051a1d8c3d187771fde1dfc87c87751c6d0a363c082fe83473fdc0d18d811c1e068c6c08ff708b20a347f741a39fee3a94004873f194e13341ff82451fde14e40d190fd100226e42af8ef305523cf47068e00855344d42f481d125c61c1452d82a92035068e2668ea5194e00f40ce81a31e7a0744888870510a640fc0ca4705a6c6009c00d810d02161594ab8962c848b012412244cd8e0a3fbc72084cc8e0b3fc42e4c43f1fed13367f88ff71d4a00247fa803d033a068c79e91111de61c147fc85c909991c1640a8566899b13340e68df88abf054c7fb873f0eb2157c02487050a8e2b8a54cc4690d363a9401c8ff700121cfc06981c3034a172c95d803d093639047f7843f10023fc24dccea51fee1cfc40084ad1fde14e427389b9207e144c7fc8ea51fee3fbc29c93470dfe2b8c84c84ff179a11642e58d8102a63dba4dcc58d1d4a00242b085a11de63cf40e28aa69003139c28644db89b6143234dcff71fe636046ee8ff71b021cfc26f850d095a180e22c8fee837f056c0df453787f23b6c882445d888a0a347f8403d807a11747fb45358ac205aa01ecff501ae3a9401c873f0a6e00f47f8843d1fde495c44d84231ede056c7f98ef3093e2184989807e807b035c7528039001215542ac8ff91de6140c07e87690e9a1d8401e807f02463fbc24d853500924a7a29bcff51b0211547f780d721520a342aa8ff31ff24e7c3a7919f0a073a9400485591bed108e14684231fea12b43d244cf8c063fea211c3f909e63fc4752873f088a42a47fb80491532495c44d8585084638a47b7815b09360b4c779874f07df467c430428d87de15541468ff71b02390422ec45d1fe90fbe1fc873f1ff2133c1f780491a621d62267c3f909ce1cfc40091050b1a133c2868ff4899f3a94004873f09e6133c34d8ef30a6e140c2e684f900e23dbc71481af24191a6e2ac8bdb268e1a6a400c4e707f2126c25684b51fea38a406b84cf00e23bcc2ac8bdb268e0124213407180e23a94004873f01fa07348c584f705be1da4402874d05a63dba1f7cd81051a3a9401980091e7a0fbc24d84ad096a3fd45ed8e2901ae3bcc0d189b900fd) (q (ReplayFast.packedGroup 6 0x11fc03881c901261c3a0e4c6dd065238e41d183a7257a023428481c881270ca403884830cc2387416e8a4301260a84016407181c6120c23f85a10cc2009c00d835125e638e41d392bd065e0a7404682dd17061c9400d807081c7038c89285a50db614c40e7809314d1073ea088661098614cc18d84648393198416c82dd061e0a8498040e381c6001c00c41c5a0820e9a0dfc7bb1639060e6f9800082f701bc0d8415380de06e20a6cda31b0a42242278da082970a741dd83a4825f13fc56940e181c22432090c139020e16da070d207121e13fc48340dd91fa23ec480890501c2048448280dd2a2d0486775890d12020ad448340dd9202241407080dd0dfd03fe03c80fe81c3391c07040ff83ce06e2070c90f21be23e206ec1f3120215b42c580e101ba240ca448417120d03760f3887b03e6037447f80ff0ba216bc44081711be223e207fc4f308a61404a44890d12061ca433091ed161e4dc435f883911c219a4a5f40e18bee241a06ec411247e43c49c194890a2e11a42d785a5120502de28c921e815f025459991f8813300ac00f8252812f287454b4083811e0b62038d3cb262101160388723008a292404b8bc701064aac5e54083808a292404180710dce43a434f8b9b0a1610843e39358812f01c40228a49240a2e6c7168bc4810701145248083178e4aac5e5862d1789020e3118bc480e32f3427f8bc4808b2c2c0038aaf239e2f1201ec7271a95005e05e82fb191900260228d81001230647f74009808a360401e80171ede02647f98ea50e7e3fec0418ff509c2002477992a71c5203442318ff70aaa2ad47fc849b09aa073428180710ed23cf43ba8df4801300f42708ea5008a360401980171ede02647f9807700121cfc0e9856124763fe416f84d5012e3fb40e7872100fa3fa406d91a6812f00f42708045002e37a47b740839ff601142308d80808b01147fa8d65008a3fd400b8f6f24ae255c7f74045807a005c7b7804502c2495c07f90fe808b00f4122812e807b005c7b7873f194e3fc401e80451a3a305c0a990fb1fde17240a990fb10120532022c0171ede00f40e98ff10e7e44441058d8102ae11347fb403d982e00f47528ef301fa02647f98ff107ea134c02d80171ede01dc04b87690f7e1d346bc84790b1a18d40228ff90b1e3cf4057819d035e38a401c807f01aa020c3988fe9056e085414894ab1fc902be00b8f6f03a2065400d910f1bbd01167f880991fe63bcc01e80970ed21efc6bc858d0ede1eb43a68775002e3dbc39f81d7008a35447f280b7015e1c5c7f680dd1e7a065484d8ec681bb0bac1e581c5071e0eda05bc19d01ba02dc79e40dd833a005c7b78ea5035e48a47148fe90072035403f40b7802e3dbc0eb873f1aa23f9475280fd258636fa022cff101323fcc1fa84d31de600f402284cf086502be00b8f6f03ae1cfc107409b873a46a204bc0991fe63fc4779803d008a0fd426984331d4a03f4004873f042657647fc8fed222a133a022cea501fa02647f983f509a6005c7b780090e7e329c3d987b70f7e448423c82132506576431a8ff91e7a3fb488a942b09964de41ce83dd045900f677980991fe63fc401e8ff5012e3fbc2508e29285a005c7b78045221a172204bcef3007a3fd424d8ff1002e3dbc39f8c031b02495c6aa8568807b126c04c8ff31fe2005c7b7873f093e12747148fef009a2ab48db87bd033a3cf401e80dd1b02495c6d4403d838a3a9407e8ff1002e3dbc04c8ff3007a1da48cf8775138e05ec16f858f1ff2075c95b84f11ffa0b9c1768fe905963f9201ec1c51d4a002427b40179d4a002439f809b0386005c7fa803d01c2173471480af1fde025c24d920d033a07e43c0919f016e04846fb40b7802e00f471480af1fde025c24d804d07ee109204bc017007a38a47fa809700ae01547798d8100de056c6b240978136005c7fa85cd01c202647f984d5038601dc7528009016e1d548c791bf033a067c79e80970242052a04bc017015e3fbc7fa80e101323fcc04d84d5038601dc752800907ee025c0a5d4991de5025e39f8017007a38a40578fef009a025c15b81051eda4c1c01692fb071a0e7410a82971fc902de00b803d1c5202bc7f7804d016e3bcc0a58121802e00f47148ff51fe242a4222812100dd052e1fb8d40816f005c01e8e29015e3fbc04d8ff50b9a03840e18009016e3fa46f7919f0f0207e40fd819d04ae25cc1e740b79d4a026c00b8ff50b9a038404c8ff309aa02dc28283ef0f8902de75280fd0136005c7fa85cd01c2070c004830d03f61e048cf8212815f005c4ab8ff4802f06fc0a58fef013602647f98ea5002e38a425082d30e9e467c0c185031fe1005e00b81831fe1005e0df80af01323fcc0a58fef07e63a94020809b09aa070c03b80090e7e13842ac85031de61da4890805701fa1efc05b801710d203647f48d8103b20c8428941838296060a0dfc14b025f379c7f7412182b63fda057c0af1de604847f482df02963fbc4ad8ffd05e63fb40ef87e1025e3fc2090c73f05ca0b9c7f692551ff902be05782df01323fcc0a58fef07e63a94020809b09aa070c03b800901fa218495487690f7e06fc6c081211c5207647f482e103923f9414082cd043e46ca0ecc045042a02647f982791f6a08647f282cb27920abc24d863508f1072639f82e71ffa139428941bfa242) (ReplayFast.packedGroup 6 0x1d5c7c793c7031e04e496a8e148253001c1c5810f18f21a0c1068f2d1d1a04a40378151085a04547458506885b2bec54541518716237c4db89cd137e34b41d5810723a23e22094ce15136e27349f689be821f1ba429186e518f21a0c106838b021e04a49638d2082531a0c106838b018a1d7c7c78663031e43bc3828e1525de10b2087cb9d25560e2c10686830ebe1d8c27980070a464d1c746810f0ada097409485590a02531c0a883fc8ec70e2c10686831f2252ec25c93471c2a15b42ec89ee8ebf142c53c8f908eaf0e2c1068f5101261a0c7c74751800e2cbca028ad48e9f1abc153473f805a4b3c8054711aa32024c83b47058be60d8400e8a728d7f148c4de46b58d6a142a288c6531cba195a21fc65f2646023c3b28c0b0a2210fc454469b80de1c443ac45398a722752216c06f1ac505fe1ab82988183148c2a5809526e203040bf8757109e10b426146919be63a32341cecb238519d66f9835c8c071c9c198947e8ba3117470c89a30d2e26c22e4cc650e1d170e57f8a108b6f075c60745a1a3ea0a622bcc76b039d0da62108427009a0da202cc0592ad115a629590e08abf041c8184545804e006c8a390328a73254c5558bab1c222d0229acd891f8d14ce16a91e50505141e1e889448a0b001c21a45038baa17440f3856d0372153403c958289eb001c0bc862324ee25fc08a89f689cf56944fb44db97b22f3cad644cf8c422604316897885f321cc066871b05f21b1217dc2fb1a5113360a387568997051caac41ed83da231c47381f111dd07b60f68a2f131512864698938893f013c488449d8e52198c78a449189fa1eac1e741c58312071222ec0bf0d2a268a1ddc18512e249f48bb865d25d21c4c32940138386137400941cf839e0a3212ac65f0775073e0e788cd0166095491a892484ab50f405941cf8166095449985d701661c8c22e89350922239424e8927093e24947dd892b261a25740e78928893f0c443e1449d926a140424888e504aa24cc22e80b32a824364492449184aa24cc0598723232d0956248825512611246059845d125e1274902849111c9127649780b30e46117449394d912522e3c2b7922d1256461449a4491a802001c241c23b01c10956241892b016624bc12a8927171e536449444838bfe1fb4059425581664814472845d04aa393c49a921301c111fea73849288bb24bc23f845d278a02ca22ec92f08ba11fe316893488bb11744998929000e03840598417276a08ec7b988e488bb24bc22e89350166188c1fa893088bb18b4497438b800e0e2a059c937125e18bc37d856d268e02ca228c3cf0ed60c24118914505ad11162be8577008907ee6b381fa87eb19f41fa43fb87f6151221fc65f1b1d091e07a8d54845f091c1174435825e2b82002c691000910ce2bc858a885b199444243f197a23b1a1eec3bf11710eee79484130bb61f7209fc13f1e490a66562829909fe2b3214ccac51f620eec565856d05310eee1f88ac707ba19f41dd8ac509fe1e4c56643f187e2188c56243f1877610b45658f7307e110b656290510816105c02293df07e1108e79d86ce87e34eec56643bb87762b347d8856d07762b342c18045158a0fc45438ac687e30eec56683f10d1e1c8c8a785e927350fd639489d90cb6394a1f8c3dd1596282c1dd8acd287a2a4c39183f10cd228cc38d43f187762b3441c8a0b07ba2b2c562943d15264fc42ef8f2f051a02a443d8e3c87bb2b141f88ac72b0a1a1433083dc87e30eec5668729158a2bac41c909700890fbe22d8e9881d34824074828287bb0eec56687291f62579c5518abb171e160c02243bb89fe2b1218dc68f0fd10c3e4d386d904a10c1e11d8311058e0d740d28e3c85ff1ba4aa182e9abe649fa154c261113e342a153cddb07aa2e62148cb99181238fc501428d96960a441468b4a853318b42c185f700890a36a6c828c852313fc5a7428d9f62011420b856d27e224b400392371509095e12b89fb13e1095e311862713e9091651190c1146d090661f822b99ea110c675421391ee284408c8a50841f1e5c4cc41fb9f4a3e7c2218d7283c30d2493c40e381c6288a0ecc11513dd074e9aa80e0839f15b421a40e1920e03740e780e081bb241c06e890d039f18b40e740dd920e13fc487943d120a23e447f88fd0e46175c41c80dd0bbe2814209916d0bd617ec4708e1711f5037639486e7120a50f447e80dd27b628120e7c4ff121e50f427f890f0e46453427f890f0b06073c2b6890509fe243c39186e701ba48b44d388fe839f2414464888911f9072669a9324832304f46a4418f9402279423889d4812710b44c2408792a6559c46f4071a0b6113c6c940198e4a024c00c8661090e1ebc27a86550322063c341837708ca021a00cc0710cc2006405483f1136a11943308f8281c736645974019812619849f980190b4236ba049c6610126121c07185a10e1e1bac00c40e38cc201c4049848713860a9c11589cf0cc2170c23286bf0e2e0e8a049c6610e1e198436d934d0b4a024c26185070a12483c6a886c081271b6c2d2934d0126141c284920f1aa2198436040938db6285c038866123fe3cc2038c66101c601c4a0887250652024c16e82d7011a0a746a884650d89024e03886610e4a1c3ca0880e301260a741668b8881270ca436e866105b20e8404691150d8101c607186610b42))) (q (ReplayFast.packedGroup 6 0x1de55589ab00f6284203ac4bd037101ce050807325c2214427f80a080e701d442b807700e60ea42dc407380ea215c03b8073079e0c247b8407581421bbc37b80750c52202a03ac0a100ea01dc133800722e204bc41191cf1159099e944807684c7197424089b30ca108b63718527137a4b3a03bcf51014101ce1318073014213fc4564073814201cc31886f680e702843778073000e20aa039c0a10dde1b34133822d00e601dc43a884b108a276c2d7859a84cf01d432c822c80eb001c039807504ce20ac4168343072d099e05084ff10b5098e050822d09fe21443778263077a18a432d94551015098e37b80a0845b218c050857b0142437c42440a1800e0284ac98263102208b443793271145098e131885904c6099c13182cb1052098c03b8075059e230499088b2859f098c43a885f067a2b6c459888f22e2202c37882cf118a37f482885170a32102c2a5888a859f1a0494842cb84c6473c45942c982320112151d345054a0d441d283c703c1098e39186e705461c3a116c263045a223c99e888b000e028458d422d800e1cac373822c8547001c0504267800e210a131c007287a210c32c887510bd08b6050870e81f7136c07d420b8b7a522c2dd93bf054507961c58288838f197425f84c7012212120c7ce0713bd06361ae81878ed624dc08c8b46829b1ba42c58ae319a904864ea8b6903e22eba088ca7102961222060cd3b1a45009e37481110cbe04840a6802722b62c6c06081871fa62ecc21f809505960b3caca94450a21061e01381110cbe2c6c090915b000e4ce4a588a8126624edc17f87208183148c2a580c1004e04443748121000e10fc9c340c1804e456c088865f16361ba4090814d0a461eec6dc89bd012a088c01681b7021603043724027a97604440c79461004e53643748121029a04e489681870bd21a3c891802d0abe042c63c935b0cbe4c3c0c69105268e15549db8d690ada08341c584b505ba38549458d2d22661bec46f418d805a1ba42c2818d2909063e8ad81110dd204e489694d9031d061e08886e9027244b4a6c818722b6063e2d98150830f52ec01381390dd20444090814d29b2197c347959528c24c3c2f4912305160b24165802d0abe042c0c38585031b107c29b85b4830f0e2c106869b1a5a38540e788cf21ae232a0a8c38b041a3e54042c68309fe235a013c523137a53640888121000e007400d835328c21ba409c912d0b66009c184808514f21d3a013c1110dd204e4896850b0cbe009c0239188804f53640a88027009a0e2c57e41518222197c787414d800e0ba209cc8a502210486088865f1636044415291710cbe148c3748121135a1eec36789710446220c9748381083e2afc38a81392919048608882a50cbe4c8c0909345074a1b844d4412182220484446916d0a1653648b885b322b60e2c0a686e1117604241fc91052759053609081110a461ba458086e482430444152917129b2197c374859d268e16141c581212522142c0a6815124fe26941c081950b6655849d641518dd2148c11181110dc20d4408493010a95053608893470b0a45c40908139054a197c9a28db3074a4414438948c82730a947b69345074a0d441e38138824316143fc94448223536401240c5a14e11648634085849e0442012cf510a461ba4012915b010a0c0c44689bd05ea088c0c34085804a45b48ad8523010a0e2c0908a891a86053453c80c50e22152c2a4933924ae09620a6c665012a130ca4e841d093104860128121004a456c042838b22da148c9b88a79018a1d7c388907706c607cc6038beb08e22eba090d16d26e2142a042c02502420c9437491fd000e148c7c38a5501090486012915b0dd247f48b68a790a161c9c10281ff134651b409085b31e4a054406691d7029a098c8478e811bb1054606581e4829b45b44d1946d0b661ba48fe8a790a161c9c06691d71c324d1c131908f0b5e15b480a917306d62c9a087c5c70fd501c639389db0b7a171c2e28adf25b226c41038f86804f0134a424025a2b6148c0138727004a043c374822d0a46191c291832511060b52012c10f0036009c3938a770796148c15b838d13b60efc5cf85bd0b8e1714127832515be03340ca80251f0e033c076850b14f215242aa8070821f009c3938a770796148c15b86e9064a043c1c68f8713b60efc1239597041655fc2de9537259a033c094815122724b041a88139031a0fdca268a7900e3053403882e506261e743d383b7038e072c76f407180e241920c6c9210aaa51f20a8c195073e00a42a295610a4104a697482670749043e3748007004e1c9c53b8523010b4e1c2a5402787160834341802722da1d7a013c38b041a1a0c042810f0a461ba43328527258e04a4013802d0ef652ec11193dd13fe0b6a013c0070a4e3f4c341820d0716148c374802702163a34a5d86e504ba17cc0a8818d278616f4a8c860d06fe52449cb8bf882a33b1c0cb81db06fd04a60038527041a1a0c29186e9259e1b9409480271d1a4d1c12e85f30ada3c6c14c81d907f904a65ce8e8d09ea3e52087d16d0d7e1d7a042c683041a0e2c003852318f23cb40878e8d137a021406287571f1e063c08a842c810b043c63c8683041a0e2c29189bd018a1d7c7c7866322564f1c239818f065e4bfc0428e14821f31e4341820d0716148c0878129259e0d4429380c50ebe) (q (ReplayFast.packedGroup 6 0x1cc0e181a51f8200e48f5874500aa1374009899f05e60f3a095c1c3034a034c7e087470f0607e42e5907b1f821d043b98767034a1fbc0e1803923d60adc2d781e702fe0c2c7bf812b079d05fe03985cb20f63f043a0876701a600e40e191a709b241bc43085591e2104ae66982ef07620eb417582f3001234e49269023210214541128f111eae3f24325839f0aa504a614c8a7d02fd04260f9804481672ef427f943d178502869628ad48127065c0ca801b0251021e043922f01422514393812b021226140e28987000e02cc04386e9286a05e43c286592a3220c4249408792ee07144c3812b17c6254c0848985016602844a280930e4e4ca4a1a8179033200949ce8087092a02a41588d3f0a1640da0e2c1d32a3211a40e241d3821204ac04981c5821225fc0958953016602844a280250316071420984a8838b23dc0848985025602cc0508945000e038403c8087100608140e78dab036904ae00380a1128a02cc37491fd12fe04ac07088f7021226148998e4e825702844a2938b0167001c05988df12c225dc070940d0daa15bc44940b3816604244c280a91a7e073c00380e103a611a44b091db02e24fbc4b6858f0256079c518412b800e03840848985016602a40e78d3f12ee476c0e9846902e24fbc4b6858f15c6174a059c0b303a611a49b881e7004213cc4bb8ae30bb102ce095898712fe0adc05081d308d225840848985000e03844a98be3012610640e2821f223a02ca10fc1d308d2001c20380e0838b177c0ce8469051618e40e281cf052a17ec255823f1c621ab2095c97f0142251419681d308d225840848985047a254c04a8db902564c120e9c1d30516042410f898483a702844a281d312c208b41188a3f12fe0c9492282d512a62f8c03c8f0c845b02844a281d312fe0c94084898512c2001c07088b712a60d74a188df283a7001c68b800701c2074c2bc421fa64225fa0e9c109000e03840548674821325fc0508945000e038439381d31246042405983bf11a2345c9aa41099246074c46f80a1128a1c9c0848987043e1a3c8a7871b0752099c116895284cf087c05089450e4e1a3c38d83a9000e03848a28a18845b16bc00380e112ee13f42ea91df033e4a6a10fc1790212133c00380e1130e02844a28b35107a23dc118955d004e17444b0808d0fae254a0e9c0a1128a1c9c0e98ab70ba1074e0e980a1128a1c9c084898705fe23dc32f932312fa087c0bc883d04623ffc2e8421f8cbe0664ae691ab1ffe23520e9c0a1128a1c9c0848987000e0efc0c38d17107a53440bc4187877e1c9c44882a50e3a4df404483a503ba0d22084c00701c20ba408480a1128a001c07081870dc21dac1ee80b2830f02844a2832d02121cb400380e107ae57e49cc876b01660a941df92de821308c432d80a1128a1cb4003897f1a2e342403c810926462582084c0a1128a04244a9928707ad04260508945000e04247cb8d168213248c00381d28143001c07083cb0212087c0c383630141061e084821f004a0f2c00380e10212237c133868307aa0b94050849b12ee061c4b08df3100e3a9c843421f92fe04244c288f7000e03842ef823b043e02a446f92250bf63cac4b0421f91ee001c0709589039d061e0848985000e03844bf821f030e23dc68b8311060e39c446f80a90165087e084800701c20f2c0504187830e001c084898512fe1a7c10f8df32266511c20594a50a99087e003836301c1061e003831301c1042610f8109059605e2084c5e9000e03840c3821f059e261c11680b307964d6c882810911ee345caa78a6521a50b3e11680b3000e038416783e105d323dc17a897e859f05e410f82cb92a638b44bf422d800e03843b58d170cbe08c4ae4421f843e073c116895f030e25b446f8175000e4754070422d843e08b44af83cb06b6553c47b422d843e073c00380e11f6e472c167421f800e0f2c11682cb130e0ba4152821f1a2e44b41c58c9a85d30b2c4c38d0d0db24b1a165c22d0cba061c4b682cb12c20ba41a588f7012a50c4184915703710d2e9d783a9074a0e840b886e1168a4c7a174c00705160a9447b83111a2e0b02165c97f0596001c68b82e901c10b2e11682a523f225c4118800701c214a4443422d800e038446f82cb12c20d2c4c3837f02f225fc183883d11ee08c411686f486ff25fc1a58987000e237c070830722e223da1a5c2cb12c21ba400380e107960d2c47b89f912fd0d2e35083a904cd0b2e46f800701c225fc91288f70417503435b8806831b503436a8892830f25fc00380e1079606344a980a10596258420c85411be60d2c0c382310416345a1a5c3cb000e0384050818915b60e2c68b834b2a5e3f2a165c2cb000e0384013888d1a2e15e2165c18d12a625dc1e5868326a615b4867418d800e03840c68525129e009c47b418d831a1eec4c2418d800e038431a82cb06fe073c0c68231015e345a1bfc00701c202a41b1d04b12450b2e00383cb07160b2a189d40312450bfe00380e105eb08ec174d35512450b3e68b876a85970834341869084cf251434183d0814325dc4a9897f130a0d5413389612402106445b80a111be08c468b898717c61f54786809300f2522c5d981b9269e5564299426792fe26144a983550bbe009c68b812f882617ea050c97f06aa22dc1188d170cc60ca416e82d700f20a2c786886d10fd) (ReplayFast.packedGroup 6 0x1c9c27f871b0d1e0d7e1de834b92a21bea08bc5bd022d05560aa87da822f1c9c08b834b103e190c27f81170e4e453ca43932326321be21a5c8bf1c31045e32c84ff0e4e001c08b834b02e21c741d4835f265e29ea1afc3bd280e4754572435b8e4e4cca1a5c7270b4e1e6c2d4853109d61c74249914323ad045e29586590b4e4c1c1de84311f89037606e899b022e2a7a1a0c7250d821c6c958871883574ccc0d5839b27dd0c762bd856f17850c4e0b889c086170bfc5ba830b16ee18c4189430b85fe2dd49f8830a8627501c57642ff96de0bfc5b883131c5e2dda189c2ff06262dc217fc00716de2a3c27f8b7707ea56145b986610cc62d7c17f8a2a86272dbc2eb8b73000e2a3c3118e4f1456198c3c983290cd24ee2185c04516de18b4586872312b90bfe11d8af485fb171c80b957a832303046a7816d08c2111c0c88d3285eb15ec02242f38dd2127c2a340938e4e276ca5383bf0cb202a456f85c7032a48c404942e9800e2ae458a91cf17a9068e537895d14c101ce03981a2859f01cc95442cb80e6469a158c0730e650a6e039886884cf01cc398425b80e61d5211fc0730ea508f603991ae845b01cc39a422580e64662111c07322f1087eaf18cd4843716fc14641679a5a059c04341f98a0229720e9d5950e1a10e2095c723287a45342c1812a834b1bfc34295911035065e23e881a82574fc4059412383b6077431f40b381661bfc2b68723024601144aa955f16d5048e00380b30dfe1c8c091812b032e175c40d87030d0a45942aa85570ff61e4430d889d0b2e1e4c157827104da09d455280a90d821b0c17e8d3d0cc2486c6a78d470e0e07b46b341978e462f946e38b7c825702cc37f856d150d048e05987230256175c091412b800e038420b9449276a188c11d8967255623b2059c12b17d253640958bc101661c8c6e3926312d5061e2b785f6825702cca6c8723025601144a4926312a904ae0958417030e38144b1862d0e4615bc4ae4187a5020ad2095c72324c6001c0708577056902cea6c812b030e18b400380b316d62a445108a2c816702cc0038a47070e069414c91550ada065c29f41a5948e258a0cbca470476294a095c12b030f2e041c38007158245542b694d91782105c91b896a825753640958b6b0c5a44fc1c4893b0aee48145b0922d16f104aea6c80b3082e53649028385174a142c210906a824f0cfc132412397ce2dfc5df8dc712d1041e392868d063a1b02082c4ff17dd040627e85d503ce1ab41848f86818b0efc0c3825a816b501c58c40a785760afc7dc40a5814a0af415f8cb2814b325c15d8c9880c31c241f5928c80270524009405982ba474494681070aa500e6083924e8027029403980a70026070c0d280d31f821d1c3c181f90b9a1d0c3a682d30936388c3f7803923d61d044cf830b079e065c6c18059016a04ac827806109c242142279074816b02d477d80c51ec605fc86340c580c21384138900d089e4062052cfc10e861d340e181a501a61d1c3c181f905a61fbc01c91eb014e004c2e6849b1c461d843a0876700aa132426a85b110c212948788d950816049c05280c500aa06943f781c3007247ac7e087410e861d843a682d301a61d1c3c181f90b9a13548788127014a13240538013093604ac030904e818b02d403080c51ec605fc79340b59ea6419c0bf8f0a814b01cc06981a500720afc18580b506ae02940898341094a103c39740a7838606940698fc10e8e1e0c0fc87430e9a0b4c3b087410fde00e48f58055014e0afc18580a521e202d6091812702020d5a053c1c3034a034c7e087470f0607e42e68e230fde00e48f583cb056e079c1e783a91b06029c095800d15363c04826844f0ab2410a053c039034a070c8f587ef1f821d0c3a682d301a61d1c3c181f9079e173471183cb0e820adc053800d016a041417782712025041603982b7001a126c02a80d30386469c05284d9217a42cc1ff90db207a0af413b8fe0816b06943f782b7038600e48f583cb001a360c0cb80d31f821d1c3c181f90b9a1d0c3a682d30e8202d4138805501a63c9477b82ef014a116c25240b5856e0f2c00682710ab205fc0398f3f1eba136402c40a7832e070c0d280d31f821d1c3c181f90b9a1d0c3a682d30936388c3a08767239a00e48f587450fde01e40f380a703a602d426c84d510c2041476e821f1e690416112901f1c4a41747849063020a516488290ad0b4618d466286e5044620ec1af83531fd60e3410d829a844b05fc7838f051e063ef428541d387521d9c02a899f2ca20ec47bd8f411a7205fc77e419780e6070c0d280d31f821d1c3c181f90e821dcc01c91eb249a344c1d685b1234d029e03981a51f821d0c3a682d309361d1c3c18e230386034c3a08055014e0bbc02c8db1014a13640e9819702fe087e2ac8f4e832f41740cb906283a73c14781819787fe436a053c1a51f821d1c3c18e230e821d9c05384d910c2065c11290e50ab23bc2053c1c3034a034c7e087470f0607e42e687430e9a0b4c24d8e230e821d9c3d887ef056e00e48f581e7133e0ec469c821f032e08b40e98feb0a2a193486a90630bfe029a0e9c1d3056e126c28a864502fe3c1c63986b50e1d08b603c81b11dba3cd40ae8da4843f089410f85591db908968728fea843f43940e9c17f0fc5065e82e8f031e9e05fe0ae8fd28027))))) (q (q (q (ReplayFast.packedGroup 6 0x30fa0c3c1870d720494194832103c209dc0f0813b03ca32bc61f8d07194a0bc40fc8ceb0886116467a8d010aaa15640b18d051902325426e822483f31ba421084ad0972119467c8c5b0376135c4cf41e58db21b9c374870d03f2079421084ad220619446558f5102f107e6373845708b6309c6148c410bea181459490df02f1079636c86e70e1a30cc6768ca9089e1814671817926c619447a841e18dd21bac1428cd9185e026422d844f25d64c44834418d959e440422a8cea830f0cd489586e900a204d438687090dce1b6c17c82fd220255949968c3319d61184672412584e609c46178cd908b611842278ccd19a6440c66740b783f20a62048c0b712b21114022805117aa1c8c04840b780a22f54391910b00a2161c5ea4091aabe50f4185406b812201ac02880b71402049402883830f9a2d6c00388b510710496003883900a202dc5008087280a2cda05bd43d00d502460358051287a2f7a035c007107201ac588809123c6500a048c05127e22f7a035c091000e20e40288a0100d639942fa880681233ec42b680071072063439189eb1392371c93188da80d7001c41c818720110146028800709fe52e40ec90de80a301ac02880b714c63d44048831b141a0c6c00285e90cba088412983650a260f1c00584c6812302447a880b700a201ac53181e1022e07941be865d04a60884104802906a2147c23a83a713d20f14092830f06720944384828305021b7c3ac81591801094e04594f50369049632e83490c9a0492104d17712261a5c1044221869e2d32104d17704c6093c28981c683cb02447a886f314c602dc028806b0cba078408b952d084e49d4afa83f91a8e122c50987e9049e144c2618a290fb1024602880b703c2001c110864904a501ae05b888d00d5014602880b7031201ae531825c80a301ac00f801d016e06040c2818914c607847a881170de60a8c0288049149e0aa40489505078a0822048c01f149e0124048910704d20014a5481e484d30074134947885533d4408b86970d1e441c74e40519ea20a8c0c0811700a22e42104c20927190a8e048865d030206140c4804f1482012c26294f525c60d24a8283c504a20826370913680d7082427f8a63016e07847a880071b6e094c237834f03a601aa104c0b70312298c104825d84ba11ba035d48700d61be212ec4ff0c622fbc5fe8bd312ea42c2104c11709fe298c05b81e11ea206148bb81810de6197448986970d1e0d240458209049e0aac01186570e2e1b6c2d9909926c633642198d00849f022c32e848504d2130c00695fe841319740c283bb05560e7c09c802c83c33d4407dc2a50cbe023c16d911b064e093c07d408f8112023c07dc2a3030a06040f040b789fe02dc07d820903b21be2104cf51290e082463c40fb8b7a02de07d8a6309fe3d440ec846f0df21bbca438b13163202dc8d5406b8de601aa07dc6f314c63d4427f846f06fe521c37c806b80d655543128bfc80d71bcc2b880fa80a306bc028806b2ab108161b493be837f0cbc0df41d98aea0bd20dfc66314964bfa0d1cdcf1769063e023936e823717742f08c12822b06fc59b4047877e0d6c023820704060efc39389db0e362b7c2db40478072011c073c0270125011ea1e8117077e079c39380072666276c2d7804715c6174c14c89ef008a540444940478072024ca1e811717f622c201cd43d0072039c1038117008e021a073c7270d1e1c6c1ec83bf229e17a40cc82a91141011e01c87270d1e1c6c1df83db229e0664959811b0b5e079c08b80070ba2081408a80070276079c02395e70a71011e08d81d9000e079caf394a3034500e60238385022e0e0c04383df07b2079c39380070ba216e496693330e3a02f4076820501ce03d433485af031e031401c8115242a045c8fa810103b32ce4a028a02822b10d414c94a3155500e608b800707b21c9c999871d259a021c0bc825d1be6170c374852307e2204c1d280391a1e076408a8aab00ee128c27e9582822b045459a89f683b3076414c418f810e079c003818f03472fac14682991c2227ba0c7c00703ce14e404381a305e637cc1cb8573031e2d1a179c00703ce14e404386e9004e148cab982f30afa389452b8a6e8347001c29c856d0a9e0e5c37480272ae629e42c8900f03450e5e6f98a5716ba280c8b58bf685a33c5c4d5428796aa08ec54540478e4e011c192932b07822acc07685d0808f045c89f817923a618d400383cb072e0eb43e0904d07620b4414390c3008e392c1298db701aa085481294230f290b46118821d0d760b44a118a67107a29ba1d8d04d05120a047e890c30d76392c8139024875b0cc42e84397a3a644fc2d9413f827e37121c0c0fd0535045e27f81170e4e0e041de8397075a080c0aa838327d614ec4b743ad877a567c37d439792320e0627f8397000e0e041d68a7b21ee06b407043ad87021fcc27f811715ca1744102860307522c121cbc117070f0efc30185d0870313fc58f86ef0dee1bb4a3443698e3a13c438d435fa6220da208bc11706be0e0437988d8870313fc08b893c86c739b437c435f89fe045ca4386f70de60ef47b885b2827349a420d411782724d2c08b84ff06c60efc1af4139822e13fc1b183bf02720d7e1af837f8eba46aa09cc727022e0d8c1df8ae709fe04e4a7686f3000e162c5958ed91d0e18c49558b5286c7) (q (ReplayFast.packedGroup 6 0x28430980ef1a8e287a050c0170dce16cc008801500121b643868615026a5704050857705ba30eca9a8186826b1b643868581077a30ec32884ad030d02860088017002a002437395c106f615dc6508c3b198a0afc0c384b918ad004600b801500121b9c3748289002203bc2c5838300c313840ab84f3295a15b40dc86e90dce1bac03084ff0c62375a030c6e70dd60a44ae0862d2bb60282008c0150012005c37382830b660a240ab86d90dd21c34210849b095a12e416e813500c204ec00886130ca207861de8515014a0792008c009019607840f18c2d1862309c0088c2483c70024227861d19820afc64e41358dd2005c00a80090dce0a2414185b30db604d45eb871708650786635844f183d04d638486130aaa1c62052c009014a313c62582b9189903d607a92be802f078461f81e3002a0024374801705061f7c01595f525d6067a00bc017026a30fc0ab8015001233246528c9517ae341c2ac82e709ba08946404017987e055c00a801683cb1b9c3748a6d14de29447a48a66802f139400486e91992329414181e5033e108425c801709360f8c62d41e58c2620ec015843a826b30fc00a80090dce1ba468284e30a16126c2c58513027615540678eaf01d62e1c3a1874d199232946ff813482af1b9c374815683c7078c61f415783ca055c2c542098dce1ba488c41e383c6078400a80090dce1ba414491190012332467080350ada1c2437386e90e1a1bac1f58c9500c207041e6813b23d62d640ce86fb1411079607a92590a26138446141e3802a32920ecc6e903b2573a0f0cd0103bf1c24386805f16b1076e00480db01a2313a0eac009050500de11d8a9c802b002436c87090dce1c3437581d5006e013cae881db04da18640fc817903be078451c8657056e0a7c0f18cf519f230fc6648caf00b6134c06d82e3002a1c7467092b3192a07041e68222802b075401b826d0db2013cae8861903f21b9c0bc81df0dd607840ed870d1472195c14f81e3187e0b3462d8caf001233241718cf519f2134c38b80151a0a32540e18017133d078e16684e5081634bc37586e7012e05e47028e650c4252a427341e183aa00dc13686d9009e574430c86e703f205e40ef84e50d3a02f428941df995633da089d1df16a900de08981d503be078461f95a7030e00dc37386e90ab232042c580091992036c384870d0276058c0338b591a4a32520f0c1df09c20754374845b08ae30ec3f38163183e144c07580510372570420b95da83bf075437386e91866569c67381df0706162a0efc6e719d6569c2d98ce704da17fc2ac8c7703be44cc6a181431915077e0048cbf19520b8cad38ce701b604ec0b1931718d2322c890886083b71ba41fc84ad085107560ea8c2f199a013c66c95d1089e333a0eacc2f038b116c66c41bb80121c241f341a3999a12e4628419f80ca03bc115418799ce116c6804135819646e4089c24101df03bc68d8c3481df11042278c328197316c629844f1839024622d845318710206374870d19f630fc21e8ceb0842351cafa804916ad005e384870d187e024464a40098012005c198831f0e120b1200bc009002e1c34ac24017810200247cc8017067203bc067910701961b64384870d022609c494686190c2e04ec3348135192a33ec61f81e508be47c468087410ab21d9c640886116b104d637386eb026a061c27f8825181257042b78210830f1b9c3748c1521321a1a09ac6e70c5a18c45c98a6717fe14049f3411399b2334c2308c2e802f1b6400b40cb9f321b6407b807d180a0ce2040c6e701020e2c0a640818012020438480cb03c6077c46186db0aca076c0ea81bb0e1a3e4c08981350b92078c0ed81d50dce4cc466b8c89190a061c669413582761b9c13e9523026a308c61c8c25187a307c0c3c5cd033e27bc31789e6826b11846478c6d085e31ea089c13b0e121c3464a8c8719024a0c66c912104fa1d1c61f8fc116b1032e9ce93be81030c6419387091341005e06580168013002437385b3010207e438486e70e1a33641ef8c9504fa0e0c61f8087012305245ac40818dce07e40bc80090dd6024404b8d2f0dce0c2438480810c3e2ce4378833d1dea280c8228de517ed02063738709115e30545ff8b931b8e2cbc378833d1dea27dc8228bf10a3212440d1818714ce0f3ca01808106ae08e411983b30226178c30082cf06e9024637380090dd207e40bc83090e121bac66c8271195e04d40488c1515aa2ffc5c98491176a2cbc3788ef513ee41145f88519030e299c04086092a4d061e37386eb20962b5209accd904fa30fc0f286e700121ba40fc81790e121bac09a8be1086a20946048b990fae29d46e38bbb0c3a316c59c809513f904d666c827d0dce07e40bc8309187e414422a86ae824b1b9c2d94009838a002419089951b0e04d44614009838a061c07781250db21c24373870d064209f41108cd9199e00243038179077a0ddc5a891a10ca107160fc8125030e09f413c833301921b9c0bc83290dce326c0048cd90c0e18146678cdb001a334c07181c518ea0dac66587171b12335c64485cd0c462ffa0e2c559043d061e09286e7030e0ccc0fc8179038a078410441358fc213bc09a42218ab21f8488b420983ca4a34384870d185e00243038ccf043e32c42e441f98dd201420f2cca504ee33620f0c231251a0a120c6ccfb031a) (ReplayFast.packedGroup 6 0x10402e8017236606cc1c1816503f2580401b805f0012331402d82b926f232e200bc011008201740ac816500ca07e40dc8073014a020400b805f1941005e008804100ba01940dc81f9002e05940ac80730dce1bac11d838313562a74623937900be016a040c00918be318c15f800080e7004437386e90dd61b6c5338a511baa105c634804924ea159a02ec06503f2010400880090e121b9c374870d0dd609ec037815305ba37cc0c18c5f18c60afc13a805d16b228941bd406583f20104008806500121b6437386e90e1a1bac076815f04f61d64037801d00920b7402e82131be602948d88301055e19340e8881d098a0ddc3499273265a16cc0408ce280bb1c3400482dd0e121b9c5ac8c5f18c631a400085f5057e299a02dc00919be33141e68c9080af01144328298809f1ba4af0404199b21b9c0a680110e121ba43868041199e112c220844719aa3334669925702b610842e48c8918ea126c0d1886126260b4a020c6e7029a002465e80110e121c342778031199a115c2298cd519a615540b0815b01e243fc2e48cd7191231d4286869f0082037c0e1805701fa218424d87690ede467c3df874d0e7a0b4c62884b119a235141f984d508f2332c13386731f5a18d410a8c85013632d2018c0110dd23372009c00900b9004600881bb2baa00460188c3b0122028401886e90e1a108461d8091186a016c0048c2d0026004434f87090d921b042568509186e44542698c3100e630bc1048c248063004c00486e90062013c0488cc519ce1084a9a83f70ac2126c62b931118fa31bc0928ca081231554009404f8062116c00985551a0100c601886e90842067a018c19f0936002437386e90dd600c46788cc1009e12e42c58c530276187415b82bf13c23272018c04f0dce1ba4386844f1a02162c09d80130aae004400487090a1212b425c81db0d8233240658c8119f2445401884d319c20b940e582ca80271b6c09a8563012204d400995a7030d004e09b813501de024402780110d3e0024374842109720fdc24d931106be58040ec8c5718de3a9c00982df164a324209bc135012200246628463199104d63748137026a1b6c373804f0022108421983f7262212e4256910317ba49d400e800906be351c2d286dd041206e469e82b3014a0244865858b027615640ed849b01de050c0e180670c3a1d0462280010ece13da0a1c61d189104de0488135026e116c1048c95026a024409b845b0e121c345ac80ef03861b9c374858b027604d436d84330ab2024409b845b1f821d043b395d6826f082400486e70dd21b6c65f8c8b01b610cc2c58559027631dca508c6881df04d404886e70dd21b6c0778c7f026e33fc2ac8432826f02442318d0481df34140048cc70dd2118c227845b19fe33cc67482092a6a0fdc2108c9318b24c4424d814301dd04d60c68c8919ae04d4048804f002205bc0e18009197a036c02a87090dce1ba4386814d0ab204dc2e48ccf0886333421084ad0936068c2328cd105a60b7c9e8874a82df0634373816f02990636008804f012204d40c687d119aa06ee23181de831b0024384870d03761b0209ac091038a230c04880090e121ba43868c75197a3334a9a83f708424c44628849b19361724092c2bf131903be1f18ca281231b6c0488565012230f44618c210dce1ba42c58c2f0276073402b8009185a08246128c1f01be13dc3b7919f0e7a460c0048c2d00221a7c384870d0d8203bc2ff867d0d12184c61482e31e8e46b418a8c2718560adc45340ef8022002438687090d8230b47199363005630dc41d84d518520b8c11e40918dce1ba404895d50b1630ea050c0ef187d0246617815d2baa30ea027c0110012577200acb9f2785004600a800905061ba402780911866004461c931107ee30d42238c3e812300440278c3908a630fa027c011009e0284672809119f50286008804f014233bc2278cfa81431ba400a800928f249d2027caa9002a075200bc6e70dd2576c5ea4015802a004400480171986013c05082b921aa32da050c0090022005400b8cfb026a09b4386947103c1005e00a80a1002e435409280091992329415c8cba802f005486a80a10012004400b8d1f002a1c3416b81e11992329465d8acf031a4d8c68393a319f1078637381f91f9904d60508009051100de37386eb006e2e4a050c21d002a1c241824017802e09b46174017802a30fc0fc86e7001230b40088c390d4e3054375870d184e51c44124015802e005400880a1026a184c67d8d0703c232941368cd883c31a9417386e908aa33ac210953509363a9c62d41358022005456740a1802a30fa00bc0150012332200ac009002a30b40088461198500560088017002a1a8c3538cfd0c2600442278cee802b005c0088014809f327c1368cd2802b1ba4048844f08c233bc67292750c261084a9a804f19fa126c62a8015193d005e00886e918721a9c0488447186630d4210953524ea184c24d8c1d009e3104613801585ce3a9a008c011002e005400486d90dce1c342d98283014204ec0f0849b0422079425684b9026a194430980cb03c6534a108c45708b630ea0f2cc3308c6339a0f0c017002a002437382830b66004436c87090dd21c342108d9109c2184c28780eb026a19441ff9548826b1c3400482dd03c1028628580150012005c37382830b6644cc00886e90db6))) (q (ReplayFast.packedGroup 6 0x4060f08bb5071a0f2c0ec800723e62b5460a81e312fe040408281d50025078e39383830d7a055440f83c307820d246f041e194ce2e4c597800715aa385c3b541dfa5ce2f520eccb930e4e076402f41dba61a004a0ecc0ff17fe1c9c333818b24d6209c4bf8303020a0ab474b41a7982a2ed40d381d583aa11a499a8c4326a507563ea840b26a1069e60a8bb509fa004c0ba81a726ea06a20d3c40b034e01ec0d4c02714cd069e0d481ef226215320adca67000e2b54082897f02b627dc07f8b55067e0d5c0d38b931c2e2cba0d3c20307065304582415b800e2b545ea819d023a056c04e80ef0e4e2d5475c80130f7616f460983e91ea9056e5ea800715aa04745338c15034e05c40ad80ef16aa3ae40e2cc790025056ea198b92820b2f540038a3515a904065aa897f1b8227dc19f93fb17aa0d6429193470a9615b420581010b5e384c0ad8c150b663c6c2808466820315b44bf93930ba64e0c5c981e7176a01d458d40ff811e02a2077c00715aa2cbc39380cb13ee024c4d68ef517a9023e07d8a67011e1c9c4ed83bf17fe1b5c38d80df0b5e305433481011769023e4468013000e2b540478c150e4a28ec70980090cb619fc2f581052a8e2cbc2068bd50ca205e428c85db2075023e5c9808f275e0ea471e83a503ce0a2c43b408f9726001c5ff8ad502e203bc5da84fd038a2d54047828b054a299c71e80ff10d5023e0038ad5165e4d54118808f14ce4ebc9f383a90f5619a41d0870b11b9023e047847a838b13f431a876b23b6477c8ea803f05d61eac385926105160af49f384a70cd23932077c1c502e22e4c0038ad501de2d543b581391be2038a077c18503aa299c71e93af03ce0ea45c8851f22ee284c29680ef12e107560038ad50397412c59741c597262ffc4fb943314ce27dc0038ad5004e06ae5ea811d2589067e0e2819f08a610f472f8fdd057e417a0cfc19f0356111c72b82bf1fb107160e281cb088241547eb82bf1ca9072e8328fe3057e39a20e2ce5b20b60afc7ed41c383863e8c7d584411f39070e0e18f9f088e3e6a0e1c453087a3e920ddd47905060fec09241ab9faa0afc72841a39aa6163c6d3419fa0ae111c8294193a8ae0c5c39b8b3511d504e63b58231015d000e0018138831b000c0d54187800620c20c1c003270d05be001881682d7000c2574165800635ba0b0c00320f1057e001873a82b7000c1a64159800614820abc00306c10536001867a8287000c57841378006519209ac0032ae104be00189ec8257000ca2641258006244208bc00310650416001927e81fb000c8fe40ef8006247a072c0030325037e001927c8197000c4d340b5800607aa059c0031ddd029600195fc8147000c8e040a1800655aa04dc003257102460018b6c8103000c9c2407380061fda032c003044d0186001912880bf000c387405180061b92027c01d003e17ca008c4ff022e2154027811700a22c7c0138a1b28862cb402f801115c9017e08b8051009e009c1c6834b1ea218a40518b28809f01448ad86ef06c5010600188831221004e009804f008204ac5bd404fa87a004a020c0070082013c55e405d836a0e5416c404f8256004a020c04100261c8c575804f00ba0114aad896280bb004c1e580b312ca004c39184452abd013e00987231612245c6e38b1680834fc4009c003002601048968f508027004c02784ff0081013e02780b50081016e3a6825a809f18c4020c04f00ba2fc45fb862d00822eac209805b288e09545fa405d80822eac5f884130462016c331832905ba01e425584f917d5016e0038ac300822eac5f88a5904760d5c369812e809f4c0c0038ac2808301040048bf68083013c0208bf10c5a001c9058ac2809f2fac0048bf7063a2f0c15a8bf08083009c52c40379e3a37f2018c3a1074a0cec0b881c906ad005e00190e8802704145fb40119ea215fc1248f5080134b1c001c0130012005c00886d90dce000c01885b28007077c001403184ea185a004d5e30007005c00487090e1a1b0400180110dce1ba4018815b0b1500c600b80110db21b9c0184003802e004436c86e70006004c018cd010b66185c13a8cd48027005c00940038006005c00880090e121c3401886c1006e005c5eb80090e1a1c2436080110dce16cc6838c81199233ec67a82e709a210f46759257192a2d6409e8380806f03c488440318aaa000e00187e72a11000e00180170012004409d816502be00dc6818cc518fa33fc64880fd05ce137414d40038082000c0088031001236340b5801700121c3438486c10db21b9c66c85b300c21852020c01700121c3438486c100061b9c66a8cd918ea055c89985c9027a3222018c16119a9000ea84801700221b6437386e9118600c421b86170006162a018c031002e0024384870d0d8a1b9c37485b326c6341c6648cfb19d612fc35287a8806f00440b28c6e802f010400887090e1a01740b2801718de2d64225845718d600c4634401780ba010400880370e1a002400b82dd04ea039415b815902ca04ec03286db00be32446628c7d195a1e7c66f91150ac900de13d8010802f0044020805d02ca07e400486e70dd2005c01b8a6714a2105c02d805f1a02339c1bd804f2bb9016e62f81d918dd00de03280110082017400b91b303660e0c0fc800900b6317c6318c5d006e0ae41e68c6126f2319a02dc0650022) (q (ReplayFast.packedGroup 6 0x35d20aed23d0d0a0b14361872504de22740b2881b1aaa03ac0678247000e1a7c0ae81ed02d2113c6a78fb31efa3ea431c88f282d33e047b58f771f4e4e847d0415d8bfe1a7c007844f02ba432c471806701c21d2411d87cb047905767dc8e2105763f0a053c14b2806063a02ec81b0e0648f40b38685058a1b0c6aa838b02ba0064392826f1a56065c1e480a90752005c090813b0a2a09b407580cf0596091c2d785ff0d3e05a42b68555113a059402e8d11001e1d6c227901d014e3e0482c8af508da0892053c44f0512029c2368e5880bb01740ec4289889e2e1c80e87410e921f4c39e8679062a3f7c73082bd206905762ae815d0a9210842b0848c82cf1a1416286c3247a1c0c40d800722ca091c1658289182238d40b342cb9a5648aa162c1972256265215cc227047608a2159c019024222dc111c04506164564089412182420f4411142afa806078202ec5d327060482008c01100b90ab60088e0a8033004400c411580220452143c011050d0aa600882d0854f00441744077802201da151c0110b85059e0088166810f004404341218022048214fc0110b41038e00880e2848b004412242138022084a14dc011054d0a460088b02850b00444c14179802205e2140c011174d09e6008882484e7004457f426b80222c8a134c0111161099e008887880c700440314263802229e2130c01111790976008932c84b7004499d4255802237ea129c0112b89094600882f6849b00445044249802220fa120c011101d08f600886328473004459e423580222e32119c011173108b60088ba284570044583422980222912113c0111555088e0088b68844300445dd421f80222eba10ec01113a9085600889ee8423004450142098022265a103c0111539080e0088a8a83f3004454141eb80222ae20f2c01115f107860088b1483bf004452841db802229ba0ecc01114c107560088a368397004460441c780222c9a0dfc011168106d60088a26835700445ae41a980222ba20d3c011168d063e0088a22831700444e6415b802226fa0a5c0111421050e00889aa823700444db41138022277a082c01117c104060c38492802f00440038839002e280459b81011dea2f7a080c011166e00940088007107229b407fc011067a105400c40178022005c5cb80071072040411a80fe802f00440828113002e00945ef411393ae0412088c7db02aa0c24a25879a802f00446038017000e20e404393fb0606004a082c01114da001c41c8101020a2d6a00bc0110e4e04045ad80071072005c5368105ab120062080c101002204140658bb9111a004c60385eb00322f7c20c930a820b1c94080c011003202a401280111836301c0778bde81ff00441148b5a81df15bc15a40e58b7a004a061ca5f002502f6292801280b7016c03f40a1aa5a071a04ec5a90025024e2d28012811f0c34a1d407b845a1e6203cc19f03da070a02ecdd526762e9c08e826b1685006600c808717fe01e45c9857d03e60f4478d93930752179c60a4019a2b6001c56a8bd51e3e2f5400c8bb517fe01740ed401980f22ffc03d805d013a023c02e89f700f22e4c00c8c1524ca0c440d4401980f22e4c00c8b5527da2cba047cbd500f2017404e89f7000e2b541898c7880f701e40038ad5172601ec04781cb01fd023e0038ad513ee456c0d5407b802601e40038ad516aa01ec4fb809d1c56456c5ea407b96aa01e45c9807b14d62cba03dcbff022601ec8ad801300f22f5428c8e130b5e023c31b92da811f16e444c80a080f72d545ff800715aa304c8ad813914ce056c3928661024e561408d817880f302f403c807b0e4e023c4fb80df07d2017c5aa8093000e2b545ff815b23b605c44bd94ba811f2ffc03d8079012630540ad878f22b625fa03dc0bd16aa01e45338093182a0f2c0038ad5176a023c60981d913ee01ec5ff93291cee11a41b3817127dd023e03c81ad011d02f603c80ef011e0e0c0c7407980f202ee07e8081808e1db203ccbff000e2b545aa833f012601e402e80fd13ee069c040407996aa01e44fb800715aa009c45a8bd480f3004c0498c15000e2b543938017176a13f405d8c13175a0d9c0bc84a700f2009c9ce8bd503be4feca8885af12fe05c470c8207036902ee3938160811f02ec4fb83cb03b2023c5aa810117fd02ee3a88086812702ec0498dd3080a1b5c0a140bb865a3dc4049cc13079618d4895818b017a02ec0498b55018649bc0ec81bf23220932049c18b066e02f439289db01263e1c33188668187001c56a89f70c6a030c00981751cee04ac53340c3831602ec895800700ba14ac2de8659103603949f7818727a50206a068bd480bb0204a45805d1726001c56a888d0b7a31e4a8c8bff16aa05c408082290ed6476c1d4823105164ccc3908a4309d64efa040c05d1726001c56a888d0b7a2ffc5aa82290752030c60a80810272056a040c02722b6299caa2808680bb04440408bff00ba0414089d15b02b5044602e8bff02022d540c48de30209017607e800715aa2ed4089852b00ba2d540c4933f142e2b6c088951e80bb080c5ff812b182a0c941c183e510320ea48ea805d02e201e442085aa822714ac0438ad5004e2f5408c811303124cfc50b814b14e20984417410597fe021c082852503aa2d544e5818915e6544a0eac08717fe04140808525137649bc39391d72665) (ReplayFast.packedGroup 6 0x7ac072879b0e3a19a40fc83a90d5a0d0c94d839105c205cc0a3883900323c3445b918108da47da0a6c009012d051e393914f001210d43cd81458cd2025c23b412f804a080c0a181750e4e04ac113802703d6058441a412b81fa04ac0e2812d840e0094101814302ea0492095c025040605c407e8207024b37c40fc41218b1a125a08bc58d0335004e2d38012820f16ac00940f98b5a004a07bc487002503b6247801281d3062400940c78a62004a04fc52b00250246004887c80f300249b2406d8fea057a02dca4f0841009601281eb001210d402d80171e920062035c1f12945009602d802480d3089c0048435012e11dc14c4065a2e205e43678f3b0031016e004843522e205e400c84230255013e027805a80bb1eec009405b886a0a64a7094b7040e016c393805c809f013c15b875c80bb53fc4ae405b809e197458d404f8406005c027866900b61c9c38d81f907523a3a02dc04f086a005c337866d056e0a04101829909360924103831105820b0c01d93af286638f41d781f500b5013e15b8281002e21fc00c403d8d1e00f2023c29f055a0a62018c62d0f860a62016c355049a07c48ac83d507520c24018828b054a005c00c87b910fd0076234943502f10056a01822a801b473c0e34009801204bc00a800d0e4a03dc364400d802a1fc400e872500ba1b8c032835101521984023806b00da453438093f1112a04b400680e9005a1acc38c8995112a001c27685cf081605b40c888d703da120c0cf402d86da1b0a006c0150e4a01b43808d7d04f609f43f880a9236600741a78f4b00d60d448a68047112a4fc4330805d10e601a4016800d009e070c2c18420809f001c8568eb10802013c048406d8e4a00543f8801d069e01ac02e86e300ca02a403686c310e6049402e8007050602645038e330b9d01b600a87f1002e198402e8179008e1c9419a86b3132a031c38d85c109d213b41d480130242320a023c661008e045a00ec0150fe200747a5805d0152001c89d95bf0742051c57789950d861c5c98a401d8056007423980150fe202a402e872501ee1b2436186610d16027c08380f900da03b494e843b1f0e0494380827b00f10496092817881f303e45598047041a058c4264125803201b40768f870c460542083c0c71c7221ca07bc473066a26c4063c7250e321c741e38872802b031c00a805d0e4a43540ae830500ca0d3c02f80a900ba1c94358806b074e1c642cf8146818f198c083801500ba0d0435c90d50fca0b5a00ad3c7002901ae1e380c713c6452a00ac47308ca01ac8e9812f002901ae39283bf008e3e1c1bc8322802b051423280a924361c948b380f7229a35c425d80bf024a00544e989eb13e62724a95806b0b12236a092c0070152017400a812513e227444c98af4824b001c054805d0506092c04c843b000e4fc43928c1103f62e7c0f688d70c46353c07091cf11950056392914d000e02a402e8125002605341418c1127e200520a6c43b26c6100c0c64125800e16340924147832a43840858168824b0a0c0dd8099182210ec0ca81a081ef051402e8179002e049407b80190c464fe4a00412588ca1c94092414588ca1c94078812590e6355438c412188e20482051c007030d02460f688eb028a3a62027c707001e1cdc3119456801b235c47a8d7f03d90026392805d024a001c0d286ff032e44ac027800d0a9e19dc0a381991c2614bc371852d00123a5c9e98091240e3912048c7250e0205ec21086610299013e0b7843a801b04947b981250e4a0bf40cb8007034a1bfc564856b009e017403287010bae024405182fb04fa173c0068b948147028c10982828123024404c815718220d4a109d40f2979028e39287010b9e09ec03784cb037201e2027c1250332017400380a31a8e109c00e835300a2175c02741a5a7e204920ccd3c5024905ee24e85cf038609f413d806f02f606620cfc8d7276a242a0ccc19f03d9065ea1e8124830f028c2134169a28e01420a2c7071d8223a2032c06506090026092814500125464003818708fd05162eb8125824a474c00b4125800e049402e817900320024095ce2d044d04960958145024a006402e817917da38b41144145803256240a24125824a01740bc8ab10031049609581250032077c20b8007029e077c4138a15101a08220a7c1df042626242a14125825605a400c8125067e053c20a818e829f05a40928007025601740bc87250d3e065c12281d503b21bc419f80a70ed6563c9f681f503e607a41b990d7029e28f43d04197867e17841324125800e04ac09241698256059e0038203028a06d2095c0190256198c02e81790bc2188c01394490bf207840d38a0f05fd059619f833d0351057602e90d50e4a34342f88304828b03fc0d4412583f2080c0a58e73040d017609292ab0e0601741628199077e1c94342923d103609bc0b38371219a1b0c48d808715ae48ac07595e703723b1c0ae85610aaa05120aec0870c3609b40ae855711c6353c95a820882bb4d1c2108d90824b50f402ec7250d0a0b144238685058a1b0c91e872504de1c0c1d4881b048e0b2c02e8283034a156c1188017024a010402582b280bb1a1416286c3247a206c6aa80eb019e1c0c16582471a56059c392826f032e1a7c1368515079202a402e86ff0712155c2aa889d02ca057468881ed1ab635846b58d5f2742)))) (q (q (ReplayFast.packedGroup 6 0x1c2c002801f0106022c00c803700620dbc1538e3b007a05e48a791932156372c1ce915d04d100f604b909f057220f2018c52300e500160028021015200c40e982ab026900160458007004202a4001865b0e1600c4041803700321b8c8a7868f0b5e1c6c96783990736464c00284690b2601cc03e4031801200c41a7803c806300840548031007a17c46c5403d8042022c0038179010600dc00c803121ba00f403c8099107a025415c4099929e10d2018c007004200640bc85dd010600c413c82610bf500c604581790106006401b862d14ea081c11383110061025e21a82611ab90256188862d0f85022e01083870151020e056800280e7253c21a820702ba0c4431686ae80d3411c0bc40618042197405440378042000c0568229015200640048251000e1c2c01b81df0832458c0a7836f29de52a201bc02103b2000c05682290152006400482510e16076c28185af229e05e4209905080374d540f0400b83fe3742001c00300a5001606380ed020d000e010803700fa0014054801b08d2000c37186e1069e194432b80a50cd20a2c1cf806100e60254771800b2a5a131202dc56f054e2852021c5c7244d000e03080210152006c234803700fa001400183a30752025c0bc8009000e194400c85db00f200f40448083107a038c8238043029500f60ea8233166a081a001c03700120084054803d055611d400d846900fa05c49bb85950b5e1c8434a834900d2022c26184c50006490402d4069804200dc002807d007a0a2c05482ab26ee05c42ca85af0e4219a4039403d803611a4010803700fa00140bc80070152002432b865520e20e841d380190bb619a438983a902e201e40658069007a165200dc01b004200dc03e80a90b3205c41d283a70dc2194c04bc71300bd00f6823808303c9006e010803700fa02a42c985af13b616640b8801b007a17bc32880958cd2007c014802101520aaca82828b006e01f40028179000e002400c80730132093c1a48475067637f437880e3107a376201ec037004201f42c985af0b3205c400d89db000a4354a8280a90012025437092cf0ca2192434a803c812b001c01b802100fa164c2d7859902e2006c4ed800502f202a400483a30752017c38986510032176c03c808303ca40ec1034083803205e4044883d0106038c81d814a8113376421a827926a9020e31683d30b9a436203cc1cb03b22cd414c407382f20024003801900d2411c0c780e31bb2434c0f2403d836646c488381fd071609fa00dc9db000a435401080a92a0a0024687864f0e420f1c1cc8137007a544c324801a807b120492480cc803738ec08080bf02de01e4a8981b3236254b4544827f2a4605f2002c037004202a4aca8e6b08d2014c03e85930b5e00149db8399026d0016010803700a601f40548e6b08d2565403980050b3205c4155868f007a17a400d92cf1226147c23a805129d652c410090e280fb146403e401b803600142c985990b5e05c49db81b301ea0282039d41d1c7500de01080a9006e56547358021015217a46c5852329760d441cf952d07f201ca01bc021001205e4041808903b6063c19e86f1003200dc828408981062c6c00c823b0042456c291838b008204ac7e840838042001c58d8009029610d414c82070622456c2f28086808705e43788009000e10d418882490032025c6fe9051107a164c1ea9527068e0d141f9804309ae07d40f48671056101f615381de8043008403e8665012a020c0c2839d07360622041d02b00fb009c01083bf075203ec004804b00a703a40e2404b8032012c10f822d04ba4c2a025c471009608cc11a830b08321f52025c4712302008c0e58063079e1a8ca23402388e2008c0bd8261020a0f442e594888047104c3ea40218176008408780230e41008601082a1053a03ec31a80530cca02546dc807d0096020c2e280891361012e04a866505424be4025839f00063b8a044d2b30172130c01481bc8107536c14e80090e42420c939407d8cca0a8414e80e907464be4324835101722cec061405380420a7414580fb000e009400c80230e421c6c4d880e50e16022416e823126aa4c84238822a8047006407d85df1752008600c80fb0bbe0e94011817101d20084a18807d0e16290c0418231276a102c029825c80fb1c7438d85af0cd23f9c0c34021874a0604010870b040900860048309074a03a40c0801901f60c649df832713621c84a3684eb00fa05e401081730d56088207dc0fb002d06268fc80031c39030e0618013018e1cfa0c3c02722c208b20a3c14720ed05ee9ca810482e726c499b86690cd646ec119416f819202fc5c2416d907a05e20b4c11b15ee06a20b0d4030235035ea018dd881ab035c06a8eb482bf251c4a6415d886a13ec11341579b9239ec6ac4147a0fa163c7ab412f91ae18b449f40a7829609cc053412d86120ca4192829a825705e43118018824b112483f410189be38ea07bc09f012502f607b809c80d700740a58143053207c40048e3d0869007600e806b025a027c05e8171002502f600e8207004a0494101406b801210d409582270286007410385af00d60a6200ec12b044e002421a80250e4e04bc14c8147017a058441c81570126040400e4157817a16bca0d856d1042151c8af810682031e6c04986990201051e1138009086a0a6427e87270796009410181430492) (q (ReplayFast.packedGroup 6 0xcac1f583a90ed64a8c118828b2509002e00b800d00c60054013801900d6008c39383cb0102078401b8087280a4d54089808b0cd2502447889a30782002cb05408b89fa21fc23b86ad052a17d492f84aa806f008c3938015071a207c4a18941135e268c06484eb006e4bf404e408180c60064035862d2aa101ae013801500461c9c1168deb010e207c4a18941135e4f8c4d184eb043a0ea457b80f680c7001c013801d03d6089c00680230e4e018c2d7941b135e391a031c00d000e005400e822700461c9c3cd871d0cd207e41d4847706860e4c0a6817114e201e2012c007004e003401187270012009421a822703d6052c031801700d61e6c8a7814480d7008c0038009086a089c01381eb002a003403180170ba2033c12483cb0b5e03948b0941b29464b9c0bb81750ae607dc235877d03f208fc1a1828f076a0e42031c01500461c9c1498f550b5e4e540724025802a009c012833f00c650340ef4063802a009c153811d2aea00c611d8018804b009c0118727002a0e340318025045a0874018822880c70054013838d00461c9c004821103b60414018cdeb010e05540f1871d2992005a012c015004e008c0188113041237ac0438025035a005a012c01500461c9c31a8bb107520094072871c8063003427e8015004e008c031803103bd018e011800d09fa005401382a7006337ac04387270221008e013800904c6142c01180190842097431690a48047001c00a838d001210d401181c502e209548ea4023801a001c0048435002a0cfc1c6823306ae08840138031003208dc6ec825521ae563c9f6802310b900c600a8007001210d419f83571c2e3762006c00903960064006800904a5003600680170032511c0138062804b005c238801505264ff487586d10cd246743cd400d801a00940358179003218b4013803080d7005411a865f0d1e566c14590d7038d00960038299001a1c9c01c80270ba2011419583ed0706021caad81c6801b001c14c81d9001a006200ac01500920092025cb35003100960b38015811600540df80090356005c00c84130c5a511a00ac0810029008600480d6802b009c0108007004a012c004801500d6029c23490ad015a0584a018dd903ca4f9404f80e5200d02b60108007004a0024142802d0faa044c20c8018814f027c056404b800e00940108017009611c400a404b8042012c00c406b800e011a025c00923024c84334828b00960ea41d083a50e420d440ee956c802b01ac00a408b814e009c32f8003003202e4316808a8173197c0018007004a031400482110466082c08240a7804e0a340d38009037e06ac32f80190832427c3ea8e7d02f102660d4815b1dea069a045c007004a00643da82310f0e1674184812d0116500c11587c3038d022e15687c300d50216042844f088e366a042c1251b3901de126940303c901260028048802703a40094049801201246ec80270086099ca01404980ee01240c7811b038e50cc0f240498086009c02480ff008501de03b80432806038c1ae40778086009c1aa931d165501ae116811d0439012613594028087001c020804903ce1c9c4ed83bf1f0e0da402140498082009c0f587cd13b60a642d785d30706391a020c06b040d009e00494d9004e148c00c80410c5a001c04c81da8083009c024852300810126a6c80190092002400380270116021403b91cf0a023762045c1db0a020762042c2990a0210d2024c00729b2022c024915b02a101268ad80a7009202e4a5d80490116029c25c840b29b23de400c80850bf9022e0538049011602e458d408b8092029c04580b9896e52ea056c0e50125022e29180a7137a456c024808b21f62472045d15b29b20e2c02480a7004e002404380050032350c0458f691af6052474f40a7809200242854049a2b60122042c087014e08ec14c81430afa3d7a024c049000e02e404280bb015a3f8a05dc72701be039a05cc049010a536404380070032009c00280091636197405c804f04f207642be86a90cd254743cd40b9a802005a056d4d90032009c02780a6810b5364003838b1f9e02b40028084815b536400c8087004e022e02781d9291e0752027c0090476013a03bc299001a0762024cfe30092456ca6c80190a46021c83f838b026202b401480b900ee104c04990a525ca3c9405d90c50afa0504013808a81773c9476a813f027a495c7d540ada9b2021c83f838b026202b400c4077a9b202fc00c40499fc6536400c80770c5601242c280bb017f0fe405c8413214902ee03b862b00921614a6c907f071638ec22e8120809342d48629061089a0fe421280491b8901de85f915b0176007c7f194d9003241fc1c581310172104c23890a5002e01dc002818280ef536400c8fe30172104c852907f071604c476a80bf285e038c1518e69239e01da05fd4d90032104c59040b9a9b241fc1c581310172006205dcfe329b200649a38585010e41fc1c58131015b02b485284130173009c15c40adaac2109476a80491b8a04fc0a4924f1f5502967b090c90b1e42fa050cd371da2118c76a40979a6e3b542278ec8810b0e2c10680851f2102566de858f1b85022e0ec94e3053102261aa808880f31c9c38c86991c3101ce0a5838d009d014e0b881c4807b056c08e81a6806f19a4a36834902f24cdc00b403180c650e2002c00300a6001c01080a90cb6) (ReplayFast.packedGroup 6 0xd6001800b1daa09c475482771d42085c13e8389000e00d43a087670f12537476b809709de010473a80ab1d7a362406080e125063a148ea8713039e45341cd8039a74a02ca01ac0350032000c00582711d5209dc750827d1a6e0e2406780d91d2a00f454490490072201473a8ebd1d0a0dac12f8103026500d60018019001609c475482771d42085c13e8d37006a3b541c4845b00ce028404b8ec30ab20fdc73a80c101e62a248248039100a10ec75e8e850bfe0bbcb344041812e1564050403f804a277201ec01901e64bb201cc01924cd00de012899c8017000ca318019006e002c6cd806f1a31002e005907b08c641fa01bc019006600fc7c8403380320832005c019007a0834005800320d6009c01b907f08b6366c037815f21761c02005c03d004e3aec92b8d9b0066495c6cd819d006e002c2aa80411c924d5c0d780388083034496987430e9a01fc24d8420807b3e4401e8019007f000c83f87010e5204ba01ec1531f22366c06c8ebb006600dc00585591b763c4201cc147013900de01b8259004e00e4222907a807300dc6cd8559001500de00c8007006e3e4409d8ebb004e005403781ef03e606e410740378006006409d84ca8063011420b8045002a15dc2a1402da7e2000a012c04500320c2c0f88023aa2e000a010ce091a2a110470f8e88803b44fc001401b8c461f5a00cd43d00050056164829880233f647f1843d1fb900360068011002a005c22d80951aad005e84e858f1eb10056230845303450046008846108a636b2008cdc308b6428a006c1571eb61154052400b810a3cca002c30b02121282001c02700060034002869f000e002c03980490405000e00180fd001500360068003035a0092006c003000a00340088015036a005c00c800b004a4d2c3328046801b0124006800300e2009200ac2b700920044006809880230cfc0088359001a0ab2008c00d06aa004459591de802300341c680030016004400a86650b8e171496c803d04620b7416b808d1aa2268a00ac0030e4e008c00885af00060034002807d0b26514423482090706530419f92a327c20a2c00b9193009605e2008c01900061c9c38e83a925460a2c00883250016000c9bf8665000a0b5c03c823102d9004600680030e4e1c741d492a3051647540b8800b071a004400b842b017a05e403e904702d1004600680030e4e1c741d491d502e24a8c3cd8669071a0d5431a85df024e4604008825b041211a475c809c801b00140018727004a00640aa87db0f360c2433486ca800b0024001800b000a020c0038435004a01c402440058a0a06ac082800d0356002c00281390a09001600c81ab000e10d413c876a8007002400285050006002400282670041001600e8355000601dc001802d003a002c24d801b000a082418893af1c7a00c43b5935500290016005800500ca00b4001800b003a001432e835502b60aa422883ab052100b6002801d003604748ef940d00320c1c016820b02c900b602481b480370014016801b0462002c36780488037006c00e402d803a000c0898005034e1dac118800b0cba00b4184831103be000c01b93a9169100b69328044803b001c0018040800b000c0048007001600b400e80050086080a016c017005a177c00c402d8006005c01f803902260abc022822303e250cc1d483d503be0c243dc802d0c7a069c01e828b071e072201cc0170072145c36a85190a3614741ac8003023a047c1208357006e03941c6804901260adc23486410c760bb40294039800600e408e804f0429014e10c807b052d013e07780188073000c01c853c808f1aac0bc403f800e000c103818b061600fc36a940c807f001c001820703160c2c01c8892802b07041ae82c1058e047c17580d300fe0ee43d3874a800b001c0394003800a00540018009001600fc1198dd9003229ac044403f80160054001803f0616078453580ff03bd00fe001800b002a00fc023813903a9011e001803f01fe079201fc003002a011c01f804f1156063c149805321a5013e027801880a70adc071403f8a32000c005803f00a60a2c8ed817100b6038c09c800a80b7434c815818e80a7002c3b5823123f2038a01fc00b002e19741d5935521ae500c04793af007e0a2c930959500d1011e00180150016011c08a83ab25364d5486b9403079e0f44689877926f5011e00c8003002a013c6cf8046809f177c005862d1389011e0c7824500a64a6a00ac003047206a41aa8015036a0a1c9aa4015a096002a001c0470006001c1014003808e000c0308014808f001c10381f907564a6c0b890d70516011c00592f92862079c8f74047840e07e4004843507564ebc0a5403d8ed600f41ae40398012013c550800729fe002c84580470ade00e4089935504620cf43328bc9034e00b41ac404f839615bc0824039800e016c02340378012039404f81c5260e15942b680370356056c1468f45047100de072800b013e024c23481c502e2017400b91d507521c8433491810031009604380250232399caad89148047039401181c4804b001c0128b2b055d009600c800b000e00140d3876b0462013c05781de80472cc438e400b800e00240058435004e041401280230e4e00dc4d780871b2e006408c82610a8500de0048027001604140038435002a003645a8210801700940118727002a018c00580390ba2))) (q (ReplayFast.packedGroup 5 0x1bc260856d0062003403784c10dc200542048029004a00ac30c8017009a1b8c17e80030015005e02682d5016218442f6829d0121000e01386e100de0204003804d002e0dbc00181930362023408b92cf22c62b62001c027000e0a6407080530ada1764001807300f2012c00d8046802f009c003801703261cdc18b945701ba427c01b4017836202a40468116802b009c0038053001a1b8c037856d0aaa010c02480f9098200c400b801902be000c00a82988063009c003804d129602dc019955f002b00c400a91e68093014c2aa804d1b9a0122006c053009a173c6e685510aaa4e940598043001a01261ff936300ca4b72006c00d01f1010e02a804d0736022403340358c4601aa019c043009213ec01a401d82fe0072017c059003900ae13a801c805309f400e402584f6007200fc025131d004e00e805302c600cc00e80270026351c0038053005e108406595f506a6026c00f81d12a59007e00e805324ae009c6a380072bea0d4c04d801f005e019a00fc0530a9e01f40284013803a014c0b1801300c6075c2aa80610b9d004e00e805302c600bc009807b010e198402f4013803a023c029816300ba15b40f3801f005207440d7807100c2173c00980f7098200ac0548185045e387438f402b800e045c04680b50c1a0a0c3618231011617640944013803a173c2a8802f037a004c033402980ba4f4c049401f803a00ac014801f249e01b2049c0f7001a01bc0db408f80a601969ad855500c901f600e86e10dbe014c0b1805d010a00bc041807d0a6a0564307947880b71714272805a8087140427c8042811b04340858050811702dc3b5821a8083108403f80a28033012c20b84110081005e00b90a2800b00640024003aac6000a044c1230005021e00c8d4c80b3006402c408580324122041c019099a000a040c0190996000a03fcb3f000501f600c8b95000501ee00c8d4280f30064484407780323d92039c019152901c600c884e80d7006446b4069803224fa033c0190ced0196abe800280c7006456840618032556202ec0191511016e9eb800280ab18fc00140539f62000a027c6c700050136391800280970064185404980322d8a023c0191519010e00c8b66808300645b2403d8032262a01ac019171500be37e80028017000c0058389006a3ad476a802f04ea09ec7548ea105c6085c037800101aa0afc01d912f14fe3d1c76b8ec90bfe189c9b191011d823a9a017c0351d6a34dc06d8055012e3b5401380a108b615642aa8ec31cea3b4c1fb9275084257d40e69311005e0134a3c849b10763a840008ed7057e0b9c77c403b80760afc3c5878d0e721e84121862d2369) (q (ReplayFast.packedGroup 4 0x402680050006004c042805f000e01fc21040078112013408b8e6f00ed0016044804d01ca03a4033400380020134001802708420002001c07500bd0006000808300b6144c07581b9004e014c000850b000a016c28980f10106001c2b68003001e105ca2b806b07de349a002c04d01ca05ac07b4003804e014c00084f30ada000c02280050bb1000e8cd80528003009c00380530ada00340378081000606c4007802b004a00a40088057001600042a1841708a63aac7518eb7082212ca008c0530ada00340378081000606c4007802b004a00a400885d9002a400485290551caa3f5c10b80351e8e0b8c01d4015882e01aa008c027001a01bc04080030362001c2808069062e3a442298e98801f009c02280051e3600fa001c00300a600340378081009a05c400e800f0dbe4e942b580e50b5e45840138045009601bc04081b9000a008a007c08900a206e42b4400380a60034015802500de00a437186e1002a186400b800308d200642d780e50022013c6879091004e009403780290102013401081b104ae003c00f88c7007a371c4c84011804e014c37186e1002a0064006802900de0094003802b0c32005c040856d1c361c5c01081b104ae00444c9860b000a01a415a806a80330154017856a80071b8c00180e5008603e2001c053001a) (ReplayFast.packedGroup 2 0x2401680010006014c2b68171011215a400285af01ca45840074005803a010c002856a8003014c0e280030002102c2b69489001d001602680388007009c0008003038a00148e48040800b00040f3840b00a615b4a4480270096008c0224003804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40084 : (runProg 6 (evenMask 217) (s40084,get4 s40084 0) p40084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h74 h84 h91 h94 h100 h107 h110 h112 h114 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40084 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,Z7607,(R u1 Z4 1)⟩,⟨Z795,Z5052,Z795,Z795⟩,⟨(R u65 Z1700 65),(R Z5844 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2617,Z6919,Z2617,Z2617⟩⟩,⟨⟨Z270,Z4571,(R Z7762 u28 28),Z270⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5324 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1900,(R Z6226 u116 116),Z1900,Z1900⟩,⟨Z2854,(R Z7060 u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z395 1),Z4789,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1171 71),(R (R Z5458 u91 91) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2047 36),(R Z6694 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7238 u28 28),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z628,Z4895,Z628,Z628⟩,⟨(R u84 Z1435 84),Z5629,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u36 Z2262 36),(R Z6808 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3471,Z7437,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4239,(R Z7641 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5219 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5962,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2668,Z6952,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),(R Z4666 u112 112),Z7808,(R u7 Z302 7)⟩,⟨Z1054,Z5365,Z1054,Z1054⟩,⟨Z1931,Z6386,Z1931,Z1931⟩,⟨Z2884,(R Z7090 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z461,(R Z4810 u91 91),Z461,Z461⟩,⟨(R u84 Z1215 84),(R (R Z5489 u91 91) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2102 57),(R Z6729 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7276 u116 116),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z654,(R Z4945 u112 112),Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z5714,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,Z6851,Z2336,Z2336⟩,⟨Z3547,Z7468,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5264,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1821 36),Z6026,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6988,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),Z4715,(R Z7838 u116 116),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5394,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1972 u110 110),Z6506,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2926 u116 116),(R Z7146 u74 74),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z550,Z4834,Z550,Z550⟩,⟨(R u57 Z1244 57),Z5540,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6751,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z4981,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),Z5765,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),Z6874,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3666,(R Z7510 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4430,Z7717,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5296 u112 112),Z943,Z943⟩,⟨(R u36 Z1837 36),(R Z6122 u74 74),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2812 126),Z7021,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4768,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z6594 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7191,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z590,Z4866,Z590,Z590⟩,⟨(R Z1336 u94 94),Z5600,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2233 107),Z6782,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3413,(R Z7390 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z5031,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,Z5786,Z1651,Z1651⟩,⟨(R u57 Z2518 57),(R Z6894 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3866,Z7557,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,Z7614,(R u1 Z11 1)⟩,⟨Z805,Z5198,Z805,Z805⟩,⟨Z1706,(R Z5850 u112 112),Z1706,Z1706⟩,⟨Z2626,Z6924,Z2626,Z2626⟩⟩,⟨⟨Z287,Z4582,Z7777,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),Z5336,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1908,(R Z6310 u28 28),Z1908,Z1908⟩,⟨Z2858,(R (R Z7066 u74 74) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5465 u91 91),Z1182,Z1182⟩,⟨Z2072,(R Z6713 u74 74),Z2072,Z2072⟩,⟨(R u126 Z3200 126),Z7244,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z635,Z4921,Z635,Z635⟩,⟨(R u84 Z1440 84),(R Z5634 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2284,(R Z6816 u116 116),Z2284,Z2284⟩,⟨Z3498,(R Z7444 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4247,Z7654,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5236,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),Z5978,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u36 Z2674 36),(R Z6961 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4679 u114 114),(R Z7813 u116 116),(R u7 Z308 7)⟩,⟨Z1064,Z5370,Z1064,Z1064⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6418,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7102 u74 74),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z493,Z4816,Z493,Z493⟩,⟨(R u84 Z1221 84),(R (R Z5494 u91 91) u114 114),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2119 121),(R Z6735 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3301 126),(R Z7288 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4949,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z5728,Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),Z6858,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3609,(R Z7477 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4319 u91 91),(R Z7693 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z5270 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1825 36),Z6042,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2757,(R Z6996 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z4735,(R Z7846 u116 116),(R u71 Z331 71)⟩,⟨Z1103,(R Z5399 u112 112),Z1103,Z1103⟩,⟨Z1977,(R Z6526 u116 116),Z1977,Z1977⟩,⟨(R Z2930 u116 116),(R Z7153 u74 74),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z557,Z4851,Z557,Z557⟩,⟨(R u121 Z1268 121),Z5562,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6757,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3357,Z7337,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4987,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u91 91),(R Z5770 u112 112),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2459,(R Z6881 u116 116),Z2459,Z2459⟩,⟨Z3752,(R Z7522 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4450,(R Z7741 u28 28),(R u84 Z179 84)⟩,⟨(R Z969 u91 91),Z5304,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R Z6138 u74 74),Z1871,Z1871⟩,⟨Z2825,(R Z7029 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5429 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6618,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7198,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z594 u74 74),Z4879,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1352,Z5606,Z1352,Z1352⟩,⟨(R (R u107 Z2240 107) u123 123),Z6786,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3424,(R Z7401 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z768,(R Z5037 u112 112),Z768,Z768⟩,⟨(R Z1655 u94 94),(R Z5820 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2544 121),(R Z6898 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z3947 u112 112),(R Z7578 u28 28),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4115,Z7622,(R u1 Z15 1)⟩,⟨(R Z809 u112 112),Z5206,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u36 Z1723 36),(R Z5857 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2655,Z6931,Z2655,Z2655⟩⟩,⟨⟨Z291,(R (R Z4649 u112 112) u114 114),Z7797,Z291⟩,⟨Z1030,Z5344,Z1030,Z1030⟩,⟨(R Z1919 u69 69),Z6334,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2863,(R Z7074 u74 74),Z2863,Z2863⟩⟩,⟨⟨Z446,(R Z4800 u91 91),Z446,Z446⟩,⟨Z1197,(R Z5469 u91 91),Z1197,Z1197⟩,⟨(R Z2080 u112 112),Z6717,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u127 Z3245 127),(R Z7252 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z644,(R Z4930 u112 112),Z644,Z644⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5640 u114 114),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2313,Z6832,Z2313,Z2313⟩,⟨Z3505,(R Z7448 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,Z7668,(R u1 Z36 1)⟩,⟨Z864,(R Z5241 u114 114),Z864,Z864⟩,⟨(R u36 Z1771 36),Z5994,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2683 36),Z6974,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4686 u114 114),Z7822,(R u7 Z314 7)⟩,⟨(R Z1073 u69 69),(R Z5376 u114 114),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1954,Z6446,Z1954,Z1954⟩,⟨Z2907,(R (R Z7116 u74 74) u116 116),Z2907,Z2907⟩⟩,⟨⟨(R Z518 u43 43),Z4821,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1225 84),(R Z5500 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R Z6740 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7299,Z3319,Z3319⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4959 u91 91) u112 112),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1558,(R Z5739 u114 114),Z1558,Z1558⟩,⟨Z2403,Z6863,Z2403,Z2403⟩,⟨Z3642,(R Z7486 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4347 u91 91) u114 114),Z7698,(R Z87 u74 74)⟩,⟨(R u84 Z904 84),Z5275,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1829 36),(R Z6062 u28 28),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2766 u125 125),Z7009,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4740,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R Z5404 u114 114),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z6546 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7163 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4856,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R u121 Z1280 121),(R Z5572 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2217 107),Z6764,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3376,Z7349,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),Z5007,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5775 u114 114),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6886 u74 74),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3799,(R (R Z7529 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4531 u114 114),(R Z7750 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5314 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R (R Z6162 u74 74) u116 116),Z1879,Z1879⟩,⟨Z2832,(R (R Z7043 u28 28) u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z367 71),(R Z4778 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5436 u91 91) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6638,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7216,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R Z4884 u112 112),Z599,Z599⟩,⟨(R (R Z1363 u28 28) u155 155),Z5612,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2254,Z6790,Z2254,Z2254⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩,⟨⟨Z774,(R Z5042 u114 114),Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z5826 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6903,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z3990 u91 91),(R Z7590 u28 28),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R Z7632 u116 116),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5215 u91 91) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z5866,Z1729,Z1729⟩,⟨(R (R Z2663 u116 116) u123 123),Z6938,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4655 u112 112),(R Z7801 u116 116),(R Z295 u69 69)⟩,⟨Z1046,Z5348,Z1046,Z1046⟩,⟨(R Z1923 u69 69),Z6358,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u127 Z2868 127),(R (R Z7080 u74 74) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z456,(R (R Z4806 u91 91) u112 112),Z456,Z456⟩,⟨(R u84 Z1209 84),(R (R Z5482 u91 91) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z6723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7267,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z650 u69 69),Z4939,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1484,Z5650,Z1484,Z1484⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6841 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7459 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4298,Z7675,(R u1 Z40 1)⟩,⟨Z881,Z5258,Z881,Z881⟩,⟨(R u107 Z1808 107),Z6010,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2735,Z6978,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4699,(R Z7830 u116 116),(R u71 Z319 71)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨Z1963,Z6478,Z1963,Z1963⟩,⟨Z2914,(R (R Z7128 u28 28) u74 74),Z2914,Z2914⟩⟩,⟨⟨(R Z540 u91 91),Z4828,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1232,(R Z5506 u91 91),Z1232,Z1232⟩,⟨Z2151,(R Z6744 u74 74),Z2151,Z2151⟩,⟨Z3323,Z7308,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4972 u112 112),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z1579 u63 63),Z5748,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6867 u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3649,Z7505,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4363 u91 91),Z7712,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z5290,Z935,Z935⟩,⟨(R u36 Z1833 36),Z6090,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2771 u125 125),Z7016,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4746,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5409,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R (R Z7168 u74 74) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z580,(R Z4862 u114 114),Z580,Z580⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5579,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2224 107),(R Z6777 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3386,Z7372,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z5016,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z5780,Z1638,Z1638⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6890 u74 74),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3823,(R Z7544 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z247,(R Z4562 u112 112),(R (R Z7757 u28 28) u116 116),Z247⟩,⟨(R u84 Z1008 84),(R (R Z5320 u91 91) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,Z6206,Z1894,Z1894⟩,⟨(R Z2850 u63 63),(R Z7050 u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z386,(R Z4784 u91 91),Z386,Z386⟩,⟨(R u71 Z1163 71),(R Z5441 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2041 36),(R Z6666 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7225 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z620,(R Z4889 u114 114),Z620,Z620⟩,⟨(R u84 Z1431 84),(R Z5625 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2258,Z6795,Z2258,Z2258⟩,⟨Z3446,Z7428,Z3446,Z3446⟩⟩,⟨⟨Z780,Z5047,Z780,Z780⟩,⟨(R u65 Z1692 65),(R (R Z5838 u112 112) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6910,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4022 u112 112),(R Z7594 u28 28),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R Z7610 u116 116),(R u1 Z5 1)⟩,⟨Z796,Z5054,Z796,Z796⟩,⟨(R u65 Z1701 65),(R Z5845 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6920,Z2619,Z2619⟩⟩,⟨⟨Z272,Z4574,(R (R Z7764 u28 28) u116 116),Z272⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5325 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1902,Z6234,Z1902,Z1902⟩,⟨Z2855,(R Z7061 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z398 1),Z4791,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5459 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2048 36),Z6698,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3120 u123 123),Z7241,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z629,Z4896,Z629,Z629⟩,⟨(R u84 Z1437 84),Z5630,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2271 107),Z6811,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3472,Z7439,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4243,(R Z7647 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5220 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),Z5966,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2669 36),Z6953,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4667 u112 112),Z7809,(R u7 Z304 7)⟩,⟨Z1056,(R Z5366 u112 112),Z1056,Z1056⟩,⟨Z1937,Z6390,Z1937,Z1937⟩,⟨Z2885,(R (R Z7093 u74 74) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z462,(R Z4811 u91 91),Z462,Z462⟩,⟨Z1217,(R (R Z5490 u91 91) u112 112),Z1217,Z1217⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6731 u74 74),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7278,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z657,(R Z4946 u114 114),Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z5715,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2339,(R Z6854 u116 116),Z2339,Z2339⟩,⟨Z3548,Z7469,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4307,(R Z7690 u28 28),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5265,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1822 36),(R Z6030 u74 74),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2748,(R Z6990 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z328 71),Z4722,(R Z7842 u116 116),(R u71 Z328 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5395,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1974 u110 110),Z6514,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2927 u116 116),(R Z7147 u74 74),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z551,Z4835,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5544 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6753,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7333 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4984 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),Z5766,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),Z6875,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3670,Z7515,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4443 u112 112),Z7719,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z944 84),(R Z5298 u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1838 36),(R Z6126 u74 74),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2813 126),Z7022,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4769 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R Z5424 u91 91) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6602,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z7192 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z591,(R Z4876 u112 112),Z591,Z591⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5601 u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z6783 u28 28),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3415,Z7391,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),Z5032,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R (R Z5817 u112 112) u114 114),Z1652,Z1652⟩,⟨(R u57 Z2521 57),(R Z6895 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3868,(R Z7559 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R Z7616 u116 116),(R u1 Z12 1)⟩,⟨(R Z806 u112 112),(R Z5201 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1712,(R Z5853 u114 114),Z1712,Z1712⟩,⟨Z2632,Z6925,Z2632,Z2632⟩⟩,⟨⟨Z288,Z4583,Z7778,Z288⟩,⟨Z1023,Z5338,Z1023,Z1023⟩,⟨Z1909,Z6318,Z1909,Z1909⟩,⟨(R u127 Z2859 127),(R Z7071 u74 74),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4795,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R (R Z5466 u91 91) u112 112),Z1184,Z1184⟩,⟨(R (R Z2077 u100 100) u112 112),Z6714,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u126 Z3201 126),Z7247,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z637,Z4924,Z637,Z637⟩,⟨(R Z1443 u91 91),(R Z5635 u112 112),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6818,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3500,(R Z7445 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4255 u91 91),Z7656,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5237,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5982,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2677,Z6964,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z309 7),(R Z4681 u114 114),(R Z7815 u116 116),(R u7 Z309 7)⟩,⟨Z1067,Z5371,Z1067,Z1067⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6422,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7105 u74 74) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z499,Z4818,Z499,Z499⟩,⟨Z1222,(R (R Z5495 u91 91) u114 114),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6737 u74 74),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7292 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4950,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z5730,Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),Z6859,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3610,(R Z7481 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4339 u91 91),(R Z7694 u28 28),(R u65 Z67 65)⟩,⟨Z895,(R Z5271 u114 114),Z895,Z895⟩,⟨(R u36 Z1826 36),Z6046,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2758,(R (R Z6999 u28 28) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),(R Z4736 u91 91),(R Z7848 u116 116),(R u71 Z332 71)⟩,⟨Z1105,(R Z5400 u112 112),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6534 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R (R Z7156 u74 74) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z559,(R Z4852 u112 112),Z559,Z559⟩,⟨(R u121 Z1270 121),(R (R Z5566 u112 112) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6759,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3372,Z7338,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4988,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5771 u112 112),Z1606,Z1606⟩,⟨Z2461,(R Z6883 u116 116),Z2461,Z2461⟩,⟨Z3754,(R Z7523 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4451,(R Z7743 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5305,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1873,(R Z6142 u74 74),Z1873,Z1873⟩,⟨Z2826,(R Z7038 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),Z4774,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5432 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z6622 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7200 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z595 u74 74),Z4880,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1358,Z5609,Z1358,Z1358⟩,⟨(R (R u107 Z2241 107) u123 123),Z6787,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3425,Z7404,Z3425,Z3425⟩⟩,⟨⟨Z769,(R Z5038 u112 112),Z769,Z769⟩,⟨(R Z1656 u94 94),(R Z5821 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z6899 u74 74) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3963,Z7584,Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4203,Z7623,(R u1 Z16 1)⟩,⟨(R Z810 u112 112),(R Z5209 u91 91),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u36 Z1724 36),(R Z5858 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2658,Z6935,Z2658,Z2658⟩⟩,⟨⟨Z292,(R (R Z4650 u112 112) u114 114),Z7798,Z292⟩,⟨Z1032,(R Z5345 u112 112),Z1032,Z1032⟩,⟨(R Z1920 u69 69),Z6338,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2864,(R Z7075 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z450,(R Z4802 u91 91),Z450,Z450⟩,⟨(R Z1203 u20 20),(R Z5470 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6718,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3246 127),(R (R Z7255 u28 28) u116 116),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z646 u69 69),Z4932,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5641 u114 114),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6834,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7449 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4286 u112 112),(R Z7671 u116 116),(R u1 Z37 1)⟩,⟨Z869,Z5243,Z869,Z869⟩,⟨(R Z1791 u43 43),Z5998,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2688 u20 20),Z6975,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4687 u114 114),Z7823,(R u7 Z315 7)⟩,⟨(R Z1074 u69 69),Z5377,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1956,Z6450,Z1956,Z1956⟩,⟨Z2908,(R Z7121 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R Z519 u43 43),Z4822,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1226 84),(R Z5501 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),(R Z6741 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7300,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4960 u91 91) u114 114),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1559,(R Z5740 u114 114),Z1559,Z1559⟩,⟨(R Z2423 u43 43),Z6864,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,(R Z7488 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4350 u91 91),Z7705,Z88⟩,⟨(R Z915 u114 114),(R Z5285 u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1830 36),Z6074,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2767 u125 125),Z7010,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4741,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R Z5405 u114 114),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z6550 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7164 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z577,Z4857,Z577,Z577⟩,⟨(R Z1282 u91 91),(R Z5574 u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2219 107),Z6771,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3382,Z7352,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),Z5008,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5776 u114 114),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6887 u74 74),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3800,(R Z7530 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5316 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z6190,Z1885,Z1885⟩,⟨(R Z2847 u63 63),(R Z7046 u74 74),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4780,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R (R Z5437 u91 91) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6642,Z2030,Z2030⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z602,(R Z4885 u112 112),Z602,Z602⟩,⟨(R (R Z1364 u28 28) u155 155),Z5613,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2255,(R Z6791 u116 116),Z2255,Z2255⟩,⟨Z3441,Z7418,Z3441,Z3441⟩⟩,⟨⟨Z777,(R Z5043 u114 114),Z777,Z777⟩,⟨(R u1 Z1666 1),Z5830,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),Z6905,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z4006,(R Z7591 u28 28),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4227 u112 112),(R Z7633 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z5216 u91 91) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,Z5869,Z1732,Z1732⟩,⟨(R (R Z2664 u116 116) u123 123),Z6939,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4658 u112 112),Z7802,(R Z296 u69 69)⟩,⟨Z1049,Z5349,Z1049,Z1049⟩,⟨Z1924,(R Z6362 u28 28),Z1924,Z1924⟩,⟨(R u127 Z2869 127),(R Z7083 u74 74),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z457,(R (R Z4807 u91 91) u114 114),Z457,Z457⟩,⟨Z1210,(R Z5484 u91 91),Z1210,Z1210⟩,⟨(R u57 Z2091 57),Z6724,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7270 u116 116),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z651 u69 69),Z4941,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1485,(R Z5710 u112 112),Z1485,Z1485⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6843 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3522,Z7461,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4299,(R Z7676 u116 116),(R u1 Z41 1)⟩,⟨Z882,Z5260,Z882,Z882⟩,⟨(R Z1814 u100 100),Z6014,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6980 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),Z4702,(R Z7832 u116 116),(R u71 Z320 71)⟩,⟨Z1079,(R Z5390 u112 112),Z1079,Z1079⟩,⟨Z1966,(R Z6486 u116 116),Z1966,Z1966⟩,⟨Z2920,(R (R Z7132 u28 28) u74 74),Z2920,Z2920⟩⟩,⟨⟨Z546,Z4830,Z546,Z546⟩,⟨Z1235,(R Z5515 u114 114),Z1235,Z1235⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6745 u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3324,(R Z7310 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z705,(R Z4973 u114 114),Z705,Z705⟩,⟨Z1581,Z5750,Z1581,Z1581⟩,⟨(R u107 Z2438 107),Z6868,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3651,Z7507,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4399 u114 114),Z7713,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5292 u112 112) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1834 36),(R Z6094 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2800 126),Z7017,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4747,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),Z5410,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6566 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R (R Z7172 u74 74) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z581,Z4863,Z581,Z581⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5582,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2226 107),Z6779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3388,(R Z7375 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z5017,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z5781,Z1640,Z1640⟩,⟨Z2507,(R (R Z6891 u28 28) u74 74),Z2507,Z2507⟩,⟨Z3824,Z7547,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z267,(R Z4563 u112 112),(R Z7759 u28 28),Z267⟩,⟨(R u84 Z1010 84),(R (R Z5321 u91 91) u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z6214,Z1895,Z1895⟩,⟨(R Z2851 u63 63),(R (R Z7051 u74 74) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z387,Z4785,Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5454 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2042 36),(R Z6682 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7226,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z621,(R Z4890 u114 114),Z621,Z621⟩,⟨Z1432,(R Z5626 u114 114),Z1432,Z1432⟩,⟨(R u36 Z2259 36),(R Z6796 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3449,Z7430,Z3449,Z3449⟩⟩,⟨⟨Z783,Z5048,Z783,Z783⟩,⟨(R u65 Z1694 65),(R (R Z5839 u112 112) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6911,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4026 u114 114),(R (R Z7595 u28 28) u116 116),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4094 u112 112),Z7612,(R u1 Z6 1)⟩,⟨Z798,(R Z5193 u91 91),Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5847 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z6922 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z285,Z4578,(R (R Z7768 u28 28) u116 116),Z285⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5333 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1903,(R Z6254 u28 28),Z1903,Z1903⟩,⟨(R u127 Z2856 127),(R Z7063 u74 74),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4792 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5460 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,(R Z6702 u116 116),Z2054,Z2054⟩,⟨(R (R Z3121 u116 116) u123 123),Z7242,(R (R Z3121 u116 116) u123 123),(R (R Z3121 u116 116) u123 123)⟩⟩,⟨⟨Z631,Z4899,Z631,Z631⟩,⟨(R u84 Z1438 84),(R (R Z5632 u112 112) u114 114),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2272 107),Z6812,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3489,(R Z7442 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4245,(R (R Z7650 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5229 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5970,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2671,Z6955,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z305 7),(R Z4674 u114 114),(R Z7810 u116 116),(R u7 Z305 7)⟩,⟨Z1058,(R Z5367 u114 114),Z1058,Z1058⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6394 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2888,(R (R Z7097 u28 28) u74 74),Z2888,Z2888⟩⟩,⟨⟨Z465,Z4813,Z465,Z465⟩,⟨(R u84 Z1219 84),(R (R Z5491 u91 91) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),(R Z6732 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7285 u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z663,Z4947,Z663,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5725 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3550,(R Z7472 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4315 u91 91),(R Z7691 u28 28),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z5266,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1823 36),Z6034,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2749,(R Z6992 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z329 71),Z4723,(R Z7844 u116 116),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5397 u112 112) u114 114),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),Z6518,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2928,(R (R Z7150 u74 74) u116 116),Z2928,Z2928⟩⟩,⟨⟨Z553,Z4836,Z553,Z553⟩,⟨(R u57 Z1250 57),Z5547,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2164,(R Z6754 u28 28),Z2164,Z2164⟩,⟨Z3353,Z7335,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4985 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),(R (R Z5768 u112 112) u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6876 u116 116),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3691,Z7518,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R Z4446 u114 114),(R Z7725 u116 116),Z141⟩,⟨(R u84 Z947 84),(R Z5300 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u36 Z1839 36) u164 164),(R (R Z6130 u28 28) u74 74),(R (R u36 Z1839 36) u164 164),(R (R u36 Z1839 36) u164 164)⟩,⟨(R u126 Z2818 126),(R Z7025 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4770,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5425 u91 91) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6610,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7195,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z592,(R Z4877 u114 114),Z592,Z592⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5602 u114 114),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R u107 Z2238 107) u123 123),Z6784,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3417,(R Z7393 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z754,Z5034,Z754,Z754⟩,⟨(R Z1653 u94 94),(R Z5818 u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2524 57),(R Z6896 u74 74),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3895,(R Z7568 u28 28),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4106,Z7617,(R u1 Z13 1)⟩,⟨(R Z807 u112 112),(R Z5202 u114 114),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u36 Z1713 36),(R Z5854 u114 114),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2651,Z6926,Z2651,Z2651⟩⟩,⟨⟨Z289,Z4631,(R Z7780 u116 116),Z289⟩,⟨Z1024,Z5341,Z1024,Z1024⟩,⟨Z1911,Z6322,Z1911,Z1911⟩,⟨(R u127 Z2860 127),(R (R Z7072 u28 28) u74 74),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4796,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,(R (R Z5467 u91 91) u114 114),Z1191,Z1191⟩,⟨(R (R Z2078 u100 100) u112 112),Z6715,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3204 126),(R Z7248 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z638,Z4926,Z638,Z638⟩,⟨Z1447,(R Z5636 u112 112),Z1447,Z1447⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,⟨Z3501,(R Z7446 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4259,Z7661,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z5239,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u36 Z2678 36),Z6965,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4683 u114 114),(R Z7817 u116 116),(R u7 Z310 7)⟩,⟨(R Z1070 u69 69),Z5374,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1951,Z6434,Z1951,Z1951⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7107 u74 74),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z514,(R Z4819 u112 112),Z514,Z514⟩,⟨Z1223,(R (R Z5496 u91 91) u114 114),Z1223,Z1223⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6738 u28 28) u74 74),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3305 126),(R Z7297 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4953 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1555,(R (R Z5732 u112 112) u114 114),Z1555,Z1555⟩,⟨(R Z2347 u125 125),Z6860,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3611,Z7482,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4342 u91 91) u112 112),(R (R Z7695 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z5273,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1827 36),Z6054,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2761,(R Z7000 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4737,(R Z7849 u116 116),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1108,(R Z5401 u112 112),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z6538 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7158 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z561,(R Z4853 u114 114),Z561,Z561⟩,⟨(R u121 Z1271 121),(R Z5568 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6760,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3373,(R Z7343 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5772 u112 112),Z1614,Z1614⟩,⟨Z2463,(R Z6884 u74 74),Z2463,Z2463⟩,⟨Z3756,(R Z7525 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4454,(R (R Z7746 u28 28) u116 116),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),Z5308,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1874,(R Z6150 u74 74),Z1874,Z1874⟩,⟨Z2828,(R Z7040 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z365 71),Z4776,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5433 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6626,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7203,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z597,Z4881,Z597,Z597⟩,⟨Z1359,(R Z5610 u112 112),Z1359,Z1359⟩,⟨Z2242,Z6788,Z2242,Z2242⟩,⟨Z3427,(R Z7409 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z770,(R Z5039 u112 112),Z770,Z770⟩,⟨(R Z1658 u94 94),(R Z5823 u114 114),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6900 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3974,(R Z7588 u28 28),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4211,(R Z7625 u116 116),(R u1 Z17 1)⟩,⟨Z811,(R Z5212 u91 91),Z811,Z811⟩,⟨(R u36 Z1725 36),(R Z5860 u114 114),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6936 u28 28),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z293,(R (R Z4651 u112 112) u114 114),Z7799,Z293⟩,⟨Z1038,(R Z5346 u114 114),Z1038,Z1038⟩,⟨(R Z1921 u69 69),(R Z6342 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u127 Z2865 127),(R Z7077 u74 74),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z452,(R Z4803 u91 91),Z452,Z452⟩,⟨(R Z1205 u20 20),(R Z5471 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6719,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u127 Z3247 127),Z7265,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z647 u69 69),Z4933,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5645,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6837 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R (R Z7451 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4291 u114 114),Z7672,(R u1 Z38 1)⟩,⟨Z871,Z5244,Z871,Z871⟩,⟨(R u107 Z1802 107),Z6002,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2719,Z6976,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z4695,(R Z7825 u116 116),(R u7 Z316 7)⟩,⟨(R Z1075 u69 69),Z5378,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1957,(R Z6454 u28 28),Z1957,Z1957⟩,⟨Z2912,(R Z7123 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u107 Z523 107),Z4823,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1227 84),(R Z5503 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,(R Z6742 u74 74),Z2136,Z2136⟩,⟨Z3321,Z7303,Z3321,Z3321⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4962 u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1564,(R Z5741 u114 114),Z1564,Z1564⟩,⟨(R Z2425 u63 63),Z6865,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4351 u91 91),Z7707,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5288,Z917,Z917⟩,⟨(R u36 Z1831 36),Z6082,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2769 u125 125),Z7011,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4744 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z5406 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6554 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R (R Z7165 u74 74) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z578,Z4860,Z578,Z578⟩,⟨Z1288,(R Z5575 u114 114),Z1288,Z1288⟩,⟨(R u107 Z2220 107),Z6772,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,(R Z7353 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z5010,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5777 u114 114),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6888 u74 74),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3818,Z7539,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4539,(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5317 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,(R Z6194 u28 28),Z1888,Z1888⟩,⟨Z2848,(R Z7048 u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),Z4781,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z5439 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2035 36),(R Z6646 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7220,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z609,(R Z4886 u112 112),Z609,Z609⟩,⟨(R (R Z1365 u28 28) u155 155),Z5614,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u36 Z2256 36),Z6792,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3443,(R Z7421 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z778,(R Z5044 u114 114),Z778,Z778⟩,⟨(R u1 Z1672 1),Z5833,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6906,Z2576,Z2576⟩,⟨Z4010,(R Z7592 u28 28),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4231 u114 114),Z7636,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5217 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z5954,Z1743,Z1743⟩,⟨(R Z2665 u123 123),Z6940,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4659 u112 112),Z7803,(R Z297 u69 69)⟩,⟨Z1051,Z5350,Z1051,Z1051⟩,⟨Z1925,Z6374,Z1925,Z1925⟩,⟨Z2874,(R Z7084 u74 74),Z2874,Z2874⟩⟩,⟨⟨Z459,(R Z4808 u91 91),Z459,Z459⟩,⟨Z1212,(R Z5486 u91 91),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z6725,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7273,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z652,Z4942,Z652,Z652⟩,⟨Z1487,(R Z5711 u114 114),Z1487,Z1487⟩,⟨Z2332,(R (R Z6846 u28 28) u116 116),Z2332,Z2332⟩,⟨Z3545,Z7463,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4303,Z7678,(R u1 Z42 1)⟩,⟨Z883,(R Z5261 u112 112),Z883,Z883⟩,⟨(R u36 Z1819 36),Z6018,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6985,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4703,Z7833,(R u71 Z321 71)⟩,⟨Z1082,(R Z5391 u114 114),Z1082,Z1082⟩,⟨Z1969,(R Z6494 u28 28),Z1969,Z1969⟩,⟨Z2924,(R Z7140 u74 74),Z2924,Z2924⟩⟩,⟨⟨Z547,(R Z4832 u114 114),Z547,Z547⟩,⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6746 u74 74) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),Z4975,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R Z5762 u114 114),Z1582,Z1582⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6869,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3661,Z7508,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4403,Z7714,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),(R Z5294 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1835 36),(R Z6110 u74 74),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2806 126),Z7018,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4748,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),Z5412,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z6570,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7177,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z582,Z4864,Z582,Z582⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5584,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2228 107),Z6780,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3390,Z7378,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z5018,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,Z5783,Z1642,Z1642⟩,⟨(R u57 Z2509 57),(R Z6892 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3825,(R Z7550 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z268,(R Z4565 u114 114),(R Z7760 u28 28),Z268⟩,⟨(R u84 Z1013 84),(R Z5322 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z6218,Z1897,Z1897⟩,⟨Z2852,(R (R Z7058 u28 28) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),Z4786,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5456 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z6686,Z2044,Z2044⟩,⟨Z3116,Z7227,Z3116,Z3116⟩⟩,⟨⟨Z625,(R Z4891 u114 114),Z625,Z625⟩,⟨Z1433,Z5627,Z1433,Z1433⟩,⟨(R u36 Z2260 36),Z6799,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3469,(R Z7432 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z785,Z5049,Z785,Z785⟩,⟨(R u65 Z1695 65),(R (R Z5840 u112 112) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6912,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4030,(R Z7596 u28 28),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4098 u114 114),Z7613,(R u1 Z7 1)⟩,⟨Z801,Z5197,Z801,Z801⟩,⟨(R u65 Z1704 65),(R Z5848 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6923,Z2623,Z2623⟩⟩,⟨⟨Z286,Z4581,Z7776,Z286⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5334 u114 114),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1905,(R Z6286 u116 116),Z1905,Z1905⟩,⟨Z2857,(R Z7064 u74 74),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4793 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5462 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R Z6710 u116 116),Z2059,Z2059⟩,⟨(R Z3123 u116 116),Z7243,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z632,Z4901,Z632,Z632⟩,⟨Z1439,(R Z5633 u112 112),Z1439,Z1439⟩,⟨(R u107 Z2278 107),Z6813,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3491,Z7443,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R Z7651 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5974,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u36 Z2672 36),(R Z6957 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4675 u114 114),Z7811,(R u7 Z306 7)⟩,⟨Z1060,Z5369,Z1060,Z1060⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6410 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2897,(R Z7100 u74 74),Z2897,Z2897⟩⟩,⟨⟨Z466,Z4815,Z466,Z466⟩,⟨(R u84 Z1220 84),(R (R Z5492 u91 91) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),(R Z6733 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7286,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4948,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5726 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6857,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3606,Z7473,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4318 u91 91),(R Z7692 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z5269,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1824 36),Z6038,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2755,(R Z6994 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z330 71),Z4734,Z7845,(R u71 Z330 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5398 u112 112),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1976 u110 110),Z6522,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2929 u116 116),(R Z7152 u74 74),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z555,Z4849,Z555,Z555⟩,⟨(R u57 Z1251 57),Z5549,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2183 u110 110),Z6756,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3355,Z7336,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4986,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),(R Z5769 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6879 u116 116),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3696,(R Z7520 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4447 u114 114),Z7729,(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R Z5301 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u36 Z1844 36) u164 164),(R Z6134 u74 74),(R (R u36 Z1844 36) u164 164),(R (R u36 Z1844 36) u164 164)⟩,⟨(R Z2821 u114 114),Z7026,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z362 71),Z4771,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5426 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7197,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z593 u74 74),Z4878,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5605,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6785,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3422,Z7399,Z3422,Z3422⟩⟩,⟨⟨Z758,(R (R Z5036 u112 112) u114 114),Z758,Z758⟩,⟨(R Z1654 u94 94),(R Z5819 u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2525 57),(R Z6897 u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3931,Z7572,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4113,(R Z7621 u116 116),(R u1 Z14 1)⟩,⟨(R Z808 u112 112),Z5204,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1717,(R Z5855 u114 114),Z1717,Z1717⟩,⟨Z2652,(R Z6930 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z290,Z4643,(R Z7789 u116 116),Z290⟩,⟨Z1025,Z5342,Z1025,Z1025⟩,⟨Z1914,Z6330,Z1914,Z1914⟩,⟨(R u127 Z2862 127),(R Z7073 u74 74),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4797,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1196,(R Z5468 u91 91),Z1196,Z1196⟩,⟨(R Z2079 u100 100),Z6716,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7250 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z641,Z4927,Z641,Z641⟩,⟨Z1461,(R Z5639 u114 114),Z1461,Z1461⟩,⟨Z2310,Z6823,Z2310,Z2310⟩,⟨Z3503,(R Z7447 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z4262,Z7667,Z35⟩,⟨Z859,(R Z5240 u112 112),Z859,Z859⟩,⟨(R u36 Z1768 36),(R Z5990 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u36 Z2680 36),(R Z6972 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4685 u114 114),(R Z7821 u116 116),(R u7 Z312 7)⟩,⟨(R Z1072 u69 69),(R Z5375 u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1953,(R Z6442 u116 116),Z1953,Z1953⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7112 u74 74),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4820 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1224,(R (R Z5497 u91 91) u114 114),Z1224,Z1224⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6739 u74 74),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4955 u91 91),Z680,Z680⟩,⟨Z1556,(R Z5736 u112 112),Z1556,Z1556⟩,⟨Z2401,(R Z6861 u116 116),Z2401,Z2401⟩,⟨Z3613,(R Z7484 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4345 u91 91) u114 114),(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z5274,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1828 36),Z6058,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2764,Z7003,Z2764,Z2764⟩⟩,⟨⟨Z334,Z4738,(R Z7851 u116 116),Z334⟩,⟨Z1114,(R Z5403 u114 114),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z6542 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R (R Z7161 u74 74) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z564,Z4855,Z564,Z564⟩,⟨(R u121 Z1279 121),(R Z5570 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2216 107),(R Z6762 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3375,Z7346,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z5006 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5774 u114 114),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2472,(R Z6885 u74 74),Z2472,Z2472⟩,⟨Z3757,(R Z7526 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4463,(R Z7749 u28 28),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),Z5310,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,(R Z6154 u74 74),Z1876,Z1876⟩,⟨Z2829,(R Z7042 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z366 71),(R Z4777 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5435 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6634,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z598 u74 74),(R (R Z4883 u112 112) u114 114),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5611 u114 114),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u36 Z2253 36),Z6789,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3428,(R Z7413 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z771,(R Z5040 u112 112),Z771,Z771⟩,⟨Z1659,(R Z5825 u114 114),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6901,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3986,(R Z7589 u28 28),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4214,(R Z7628 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5214 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),Z5864,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6937,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4654 u112 112),Z7800,(R Z294 u69 69)⟩,⟨Z1044,Z5347,Z1044,Z1044⟩,⟨(R Z1922 u69 69),Z6354,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u127 Z2866 127),(R Z7078 u74 74),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z453,(R Z4805 u91 91),Z453,Z453⟩,⟨(R Z1207 u20 20),(R (R Z5481 u91 91) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨(R u127 Z3257 127),Z7266,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z649 u69 69),Z4935,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5648,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6840 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3519,Z7454,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4295,Z7673,(R u1 Z39 1)⟩,⟨Z873,Z5245,Z873,Z873⟩,⟨(R u107 Z1805 107),Z6006,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2731,Z6977,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),Z4698,(R Z7828 u116 116),(R u7 Z317 7)⟩,⟨Z1076,Z5379,Z1076,Z1076⟩,⟨Z1962,Z6474,Z1962,Z1962⟩,⟨Z2913,(R (R Z7126 u74 74) u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u107 Z526 107),Z4824,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1228,(R Z5504 u91 91),Z1228,Z1228⟩,⟨Z2145,(R Z6743 u74 74),Z2145,Z2145⟩,⟨Z3322,(R Z7305 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z4964 u91 91),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1577 u63 63),Z5745,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6866,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3647,(R Z7502 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4359 u91 91),(R Z7710 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z5289,Z928,Z928⟩,⟨(R u36 Z1832 36),Z6086,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2770 u125 125),(R Z7014 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4745 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),Z5408,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R Z6558 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7166 u74 74),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z579,(R Z4861 u112 112),Z579,Z579⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5578,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2222 107),Z6774,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3385,(R Z7357 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z5015 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,Z5779,Z1637,Z1637⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z6889 u74 74),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,⟨Z3822,Z7541,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4545,(R Z7754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5319 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z6202,Z1893,Z1893⟩,⟨(R Z2849 u63 63),(R Z7049 u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4782,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5440 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2036 36),Z6650,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7222,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z615,(R Z4887 u112 112),Z615,Z615⟩,⟨(R (R Z1366 u28 28) u155 155),Z5615,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u36 Z2257 36),Z6794,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3445,Z7427,Z3445,Z3445⟩⟩,⟨⟨Z779,(R Z5045 u114 114),Z779,Z779⟩,⟨(R u65 Z1689 65),Z5835,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6909,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4018,(R Z7593 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4237,Z7639,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5218 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5958 u74 74),Z1756,Z1756⟩,⟨Z2667,(R Z6944 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R Z298 u69 69),(R Z4662 u112 112),(R Z7806 u116 116),(R Z298 u69 69)⟩,⟨Z1053,Z5363,Z1053,Z1053⟩,⟨Z1928,Z6382,Z1928,Z1928⟩,⟨Z2878,(R (R Z7085 u28 28) u74 74),Z2878,Z2878⟩⟩,⟨⟨Z460,(R Z4809 u91 91),Z460,Z460⟩,⟨(R u84 Z1213 84),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2100 57),Z6726,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7274,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z653,Z4944,Z653,Z653⟩,⟨Z1490,Z5713,Z1490,Z1490⟩,⟨Z2334,Z6849,Z2334,Z2334⟩,⟨Z3546,(R Z7466 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4305,(R Z7680 u116 116),(R u1 Z43 1)⟩,⟨Z884,(R Z5262 u114 114),Z884,Z884⟩,⟨(R u36 Z1820 36),(R Z6022 u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6986,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),Z4711,(R Z7835 u116 116),(R u71 Z322 71)⟩,⟨Z1088,Z5393,Z1088,Z1088⟩,⟨(R Z1971 u110 110),Z6502,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2925 u116 116),(R Z7145 u74 74),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z548,Z4833,Z548,Z548⟩,⟨(R u57 Z1242 57),Z5539,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6749,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3328,Z7327,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),Z4977,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),Z5764,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u107 Z2440 107),(R Z6872 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3663,Z7509,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4415,(R Z7716 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R Z5295 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1836 36),(R Z6114 u74 74),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2807 126),(R Z7020 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4749,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5413,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6586,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7183,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z589,Z4865,Z589,Z589⟩,⟨Z1316,Z5598,Z1316,Z1316⟩,⟨(R u107 Z2230 107),Z6781,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3412,(R Z7381 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5784,Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z6893 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3854,Z7551,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z269,(R Z4567 u114 114),(R (R Z7761 u28 28) u116 116),Z269⟩,⟨(R u84 Z1017 84),(R Z5323 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,Z6222,Z1899,Z1899⟩,⟨(R u127 Z2853 127),(R Z7059 u74 74),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4788,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5457 u91 91) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2045,Z6690,Z2045,Z2045⟩,⟨(R (R Z3118 u116 116) u123 123),Z7232,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨Z626,(R Z4892 u114 114),Z626,Z626⟩,⟨(R u84 Z1434 84),Z5628,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,(R Z6804 u116 116),Z2261,Z2261⟩,⟨Z3470,(R Z7434 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z787,Z5051,Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R Z5841 u112 112) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6915 u116 116),Z2613,Z2613⟩,⟨Z4034,Z7605,Z4034,Z4034⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40084 ok40084)
