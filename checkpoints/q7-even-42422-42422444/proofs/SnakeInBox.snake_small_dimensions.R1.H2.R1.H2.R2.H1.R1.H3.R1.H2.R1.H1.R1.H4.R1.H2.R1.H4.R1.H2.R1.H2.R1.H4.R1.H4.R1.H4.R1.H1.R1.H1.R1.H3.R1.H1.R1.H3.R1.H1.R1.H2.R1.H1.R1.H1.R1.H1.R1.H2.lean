import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937872572366920) (lf 90117) (lf 90117)) (lf 8265006124671624773784) (lf 44535120453701) (lf 3293463)) (node (node (lf 614411) (lf 15436021862) (lf 614411) (lf 614411)) (lf 90068884532267569981440010) (lf 62127843418185) (lf 94567060668460)) (node (node (lf 46731190542357) (lf 8781325800401094754324) (lf 46731190542357) (lf 46731190542357)) (lf 12550824099) (lf 1576312652513787934) (lf 810733702887145500)) (node (node (lf 85232590957989897410068490) (lf 107764488208452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 4362469408) (lf 58830449360938) (lf 8412670159695316156468))) (node (node (node (lf 1597575) (lf 123158993305676) (lf 1597575) (lf 1597575)) (lf 55528894275619) (lf 57730333810761) (lf 3162411)) (node (node (lf 647179) (lf 720650713075810312) (lf 647179) (lf 647179)) (lf 95119165653132) (lf 14698569875) (lf 15435874315)) (node (node (lf 117110136348821) (lf 882786897804951572) (lf 117110136348821) (lf 117110136348821)) (lf 12819308711) (lf 6913040483) (lf 116558702215196)) (node (node (lf 17594132414476) (lf 107759119564868) (lf 17594132414476) (lf 17594132414476)) (lf 14161584323) (lf 1974385) (lf 918836586618650682))) (node (node (node (lf 11074084997) (lf 1080980466318524500) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 119860593524939) (lf 3211591)) (node (node (lf 1140957193) (lf 5903624713299868942348) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 14899789974) (lf 105563317338136)) (node (node (lf 10671562903) (lf 738678305187987488) (lf 10671562903) (lf 10671562903)) (lf 12953526453) (lf 15369781412) (lf 810742498980167724)) (node (lf 6375858207) (lf 117111478853827) (lf 811059) (lf 119859653066816))) (node (node (node (lf 1122313) (lf 1080987063388291168) (lf 1122313) (lf 1122313)) (lf 12416508041) (lf 5436465223) (lf 3309935)) (node (node (lf 792721505079361672) (lf 828747003226963980) (lf 792721505079361672) (lf 792721505079361672)) (lf 12953460909) (lf 51683154018330) (lf 119856968712216)) (node (node (lf 88520954929301) (lf 87966836457504) (lf 88520954929301) (lf 88520954929301)) (lf 35738356244527) (lf 130857387475110) (lf 11543593004)) (node (lf 87045020344130017658339344) (lf 8412670172895966150788) (lf 3227913) (lf 8265096218100487585864)))) (node (node (node (node (lf 155659) (lf 109959216709704) (lf 155659) (lf 155659)) (lf 2617548835) (lf 48933703852103) (lf 3277083)) (node (node (lf 81000833945388945089052676) (lf 5903588682303826657288) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 102266259726498) (lf 101553310987325458780586000) (lf 900825487650652224)) (node (node (lf 99516071190675) (lf 828750302298767380) (lf 99516071190675) (lf 99516071190675)) (lf 3557179412) (lf 15101321375) (lf 8486367050803601473564)) (node (node (lf 120409073868947) (lf 111063023091786) (lf 120409073868947) (lf 120409073868947)) (lf 106115288670369) (lf 62129856929839) (lf 981883682867068980))) (node (node (node (lf 873787397950718084) (lf 13691076684) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056227) (lf 110514274869385) (lf 3211569)) (node (node (lf 81605370723245044590002182) (lf 7305793433487435923464) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3288719399) (lf 48384216547348) (lf 8412417942723020161048)) (node (node (lf 7822230220957885309074) (lf 909808495569223700) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819161239) (lf 15369789635) (lf 1008892085552283676)) (node (node (lf 10805813397) (lf 909835983359918150) (lf 10805813397) (lf 10805813397)) (lf 15235342531) (lf 62129454063665) (lf 1026922977675739194))) (node (node (node (lf 13221601413) (lf 131955623329876) (lf 13221601413) (lf 13221601413)) (lf 1324114368627269638) (lf 44535388921925) (lf 3342663)) (node (node (lf 2214731785) (lf 6493920523659648335884) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 53332287332377) (lf 8486403077401597247512)) (node (node (lf 1302679) (lf 792721502327144480) (lf 1302679) (lf 1302679)) (lf 1531963) (lf 1892455) (lf 900814491527741484)) (node (lf 14966595743) (lf 125908377182403) (lf 1728691) (lf 125357211287616))) (node (node (node (lf 9740205143287027277830) (lf 15033368672) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12416589961) (lf 6375989323) (lf 3219847)) (node (node (lf 10134659219) (lf 828752500785184780) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 1843419) (lf 1008889887468552216)) (node (node (lf 88520954912905) (lf 101166210547750) (lf 88520954912905) (lf 88520954912905)) (lf 12953575611) (lf 66528037642343) (lf 105565196386356)) (node (lf 106113677910169) (lf 12027736542807803314182) (lf 3178765) (lf 116561655005256)))) (node (node (node (node (lf 548883) (lf 13422755912) (lf 548883) (lf 548883)) (lf 11476967587) (lf 48933166964745) (lf 3277089)) (node (node (lf 918820095555379332) (lf 666607517547266056) (lf 918820095555379332) (lf 918820095555379332)) (lf 24741897609229) (lf 6107603027) (lf 109960223457352)) (node (node (lf 117110136283283) (lf 828759098391920660) (lf 117110136283283) (lf 117110136283283)) (lf 101716973625493) (lf 53332690018385) (lf 900805695434719260)) (node (node (lf 981886983818403986) (lf 130854232637544) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115624206496) (lf 132507192058063) (lf 123157382692916))) (node (node (node (lf 2483101701) (lf 119860995244116) (lf 2483101701) (lf 2483101701)) (lf 12148121765) (lf 110514207752328) (lf 3326257)) (node (node (lf 1695889) (lf 891787498379329544) (lf 1695889) (lf 1695889)) (lf 4228243499) (lf 117112082825364) (lf 774702706844860440)) (node (node (lf 10256524826167014998022) (lf 1071938082557329428) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104465954029718) (lf 1035953273856082082) (lf 126454307012636)) (node (node (lf 2214846487) (lf 1071965570348154950) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 16175186096) (lf 8486421113790339317824))) (node (node (node (lf 73735) (lf 123159932829786) (lf 73735) (lf 73735)) (lf 15503581351) (lf 43985633099844) (lf 3342673)) (node (node (lf 5436088337) (lf 7305577262904345001996) (lf 5436088337) (lf 5436088337)) (lf 62126769446957) (lf 66526963769417) (lf 918817894920978456)) (node (node (lf 48929945346069) (lf 101165807894560) (lf 48929945346069) (lf 48929945346069)) (lf 105015911276715) (lf 61029808136231) (lf 954857687056285740)) (node (lf 12819095703) (lf 117111478853765) (lf 8121139304) (lf 7822338331533634011208))) (node (node (node (lf 10268844169) (lf 15301689444) (lf 10268844169) (lf 10268844169)) (lf 101166211170440) (lf 7449862223) (lf 900803497418096664)) (node (node (lf 10403111059) (lf 101164465651724) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 1843413) (lf 1080947480969691160)) (node (node (lf 720660063086346376) (lf 891803992664358950) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819325103) (lf 62129454227529) (lf 8486403092794760036404)) (node (lf 123705863938201) (lf 127007083520195) (lf 3211535) (lf 8412724213885960978504)))) (node (node (node (node (lf 1335429) (lf 981896877006602316) (lf 1335429) (lf 1335429)) (lf 12013887651) (lf 44535120437257) (lf 3227943)) (node (node (lf 253969) (lf 828744803935240200) (lf 253969) (lf 253969)) (lf 24741830492172) (lf 1794259) (lf 1008926172358901850)) (node (node (lf 117108257235077) (lf 101165002719252) (lf 117108257235077) (lf 117108257235077)) (lf 99517749035156) (lf 53332622901280) (lf 918820093004709916)) (node (node (lf 18143888236557) (lf 891820485338775620) (lf 18143888236557) (lf 18143888236557)) (lf 5033730115) (lf 1080995317645164718) (lf 98964100431924))) (node (node (node (lf 4630618117) (lf 123159530176596) (lf 4630618117) (lf 4630618117)) (lf 15369412773) (lf 58829979623499) (lf 3350935)) (node (node (lf 1695903) (lf 74773770665992) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 14966907031) (lf 102264782405656)) (node (node (lf 1252017190627065862) (lf 6051252716781923729434) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12416622745) (lf 57181383442468) (lf 1080949680529866780)) (node (node (lf 4228112411) (lf 130849266532432) (lf 4228112411) (lf 4228112411)) (lf 55531042086981) (lf 974947) (lf 954868682172563520))) (node (node (node (lf 1122439) (lf 131956025983066) (lf 1122439) (lf 1122439)) (lf 12416508069) (lf 13758980293) (lf 3342697)) (node (node (lf 11879456909) (lf 8191020978444014092300) (lf 11879456909) (lf 11879456909)) (lf 11879702701) (lf 1794139) (lf 8486457120597125791768)) (node (node (lf 18143619751945) (lf 882793494874718240) (lf 18143619751945) (lf 18143619751945)) (lf 104466155389082) (lf 131407143297191) (lf 1008900882584829996)) (node (lf 35736342732825) (lf 8412670172896167502018) (lf 3252619) (lf 918844282260521032))) (node (node (node (lf 7379382255801213173892) (lf 126451891126374) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 16040714439) (lf 83571944390680)) (node (node (lf 7748434236364146507923) (lf 1071933684510949388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 1745053) (lf 10201530392)) (node (node (lf 828750302635262088) (lf 1071950177185366058) (lf 828750302635262088) (lf 828750302635262088)) (lf 35738356162593) (lf 61030076604459) (lf 8412634130898297126964)) (node (lf 123708011454617) (lf 15503777987) (lf 3326223) (lf 8486529204579442917448))))) (node (node (node (node (node (lf 155653) (lf 8855473093253559795784) (lf 155653) (lf 155653)) (lf 8265006124671624773776) (lf 48933166964805) (lf 3326231)) (node (node (lf 1155085) (lf 983146) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 62128917192781) (lf 954862086109429812)) (node (node (lf 46732801155093) (lf 6051225691885624573972) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 1576312102422429726) (lf 98966515908636)) (node (node (lf 102815008792731) (lf 107764488405060) (lf 102815008792731) (lf 102815008792731)) (lf 106115691389105) (lf 1957999) (lf 954862085102796852))) (node (node (node (lf 1335443) (lf 1026932873280389196) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 48933703852041) (lf 3195179)) (node (node (lf 385055) (lf 720650714149552136) (lf 385055) (lf 385055)) (lf 96768634421388) (lf 1744981) (lf 1106026)) (node (node (lf 117110136283269) (lf 891794097059708948) (lf 117110136283269) (lf 117110136283269)) (lf 12819308695) (lf 7181475939) (lf 981870488727535644)) (node (node (lf 15944663597068) (lf 1071964470836527172) (lf 15944663597068) (lf 15944663597068)) (lf 15235326147) (lf 62129856913489) (lf 954865383637680186))) (node (node (node (lf 13221568645) (lf 116556286476372) (lf 13221568645) (lf 13221568645)) (lf 1324083581831888902) (lf 119860459299010) (lf 3227975)) (node (node (lf 2214731789) (lf 6051198665889813790732) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 122059885166742) (lf 7822320290746845429784)) (node (node (lf 1253527) (lf 747685504442744864) (lf 1253527) (lf 1253527)) (lf 106115288703129) (lf 125909249589412) (lf 98967589650476)) (node (lf 10805829787) (lf 125907571876035) (lf 679987) (lf 8412724209487914467392))) (node (node (node (lf 9739988966106397196292) (lf 123153356243040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12416589989) (lf 6376005711) (lf 3342703)) (node (node (lf 1204243) (lf 6051252709085342334988) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 50033282596890) (lf 8412724187497681911832)) (node (node (lf 84122774184073) (lf 87967910199328) (lf 84122774184073) (lf 84122774184073)) (lf 35738356244511) (lf 62129454243941) (lf 11543707692)) (node (lf 87046200935750735069642768) (lf 8412670172896167501956) (lf 3260681) (lf 8412670170690432434248)))) (node (node (node (node (lf 286731) (lf 13422641224) (lf 286731) (lf 286731)) (lf 2885984291) (lf 57729796874311) (lf 3293467)) (node (node (lf 112711552835717) (lf 5534689829625983565832) (lf 112711552835717) (lf 112711552835717)) (lf 1417261) (lf 101553901283135817486237712) (lf 954873081225707592)) (node (node (lf 117108257235091) (lf 720657310145576980) (lf 117108257235091) (lf 117108257235091)) (lf 29140413874196) (lf 14967070879) (lf 864776898415689756)) (node (node (lf 837756402579759250) (lf 111063023288394) (lf 837756402579759250) (lf 837756402579759250)) (lf 869299194036617376) (lf 110620845065368920025317422) (lf 119858847760436))) (node (node (node (lf 1089541) (lf 1080976068808933452) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 13490503876) (lf 3244337)) (node (node (lf 1187975) (lf 882780299124572168) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 46734747664404) (lf 702645112806801432)) (node (node (lf 7822230218758660702340) (lf 81369766690836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104465954128038) (lf 15369789603) (lf 1008892086491807772)) (node (node (lf 720662262378037388) (lf 108857557385286) (lf 720662262378037388) (lf 720662262378037388)) (lf 14161633475) (lf 62129789796400) (lf 126456320278586))) (node (node (node (lf 11074183301) (lf 14228062292) (lf 11074183301) (lf 11074183301)) (lf 1368227) (lf 44535388921869) (lf 3178833)) (node (node (lf 3288473609) (lf 828743704692031500) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 66526426865737) (lf 900803496411463704)) (node (node (lf 1253401) (lf 882806692772347936) (lf 1253401) (lf 1253401)) (lf 34638576050203) (lf 61029942616135) (lf 109962706092076)) (node (lf 10671579287) (lf 125907840344261) (lf 15168323762) (lf 126456722931776))) (node (node (node (lf 10268778629) (lf 8855473108646722584676) (lf 10268778629) (lf 10268778629)) (lf 828759099600830600) (lf 7449731147) (lf 702645113813434392)) (node (node (lf 10403094675) (lf 7231862344203410636812) (lf 10403094675) (lf 10403094675)) (lf 12953460881) (lf 1794261) (lf 123155503644696)) (node (node (lf 101715631349909) (lf 101166210678822) (lf 101715631349909) (lf 101715631349909)) (lf 106115691405487) (lf 62129454243913) (lf 7822320306140008218676)) (node (lf 123705863954585) (lf 12027736546106405347334) (lf 3260685) (lf 8486484168583169130568)))) (node (node (node (node (lf 548899) (lf 8412670172889455689804) (lf 548899) (lf 548899)) (lf 12013838499) (lf 57729259986953) (lf 3195173)) (node (node (lf 918828891648401540) (lf 666607518621007880) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055082509) (lf 1745107) (lf 13691314252)) (node (node (lf 86321931657349) (lf 891813891221798932) (lf 86321931657349) (lf 86321931657349)) (lf 101167217918116) (lf 53332690018337) (lf 109961632350236)) (node (node (lf 981886983952621714) (lf 891817186803892286) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115221553312) (lf 132507192058031) (lf 1026919679140855860))) (node (node (node (lf 4630585349) (lf 8412724220483030745172) (lf 4630585349) (lf 4630585349)) (lf 11611185285) (lf 13490503816) (lf 3244351)) (node (node (lf 1302663) (lf 891787498916200456) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 14967005383) (lf 8412526029114077249560)) (node (node (lf 10256524826167014998022) (lf 7453205264187376533526) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104465551376534) (lf 1876069) (lf 1080949679992946716)) (node (node (lf 4228128799) (lf 999910174259544138) (lf 4228128799) (lf 4228128799)) (lf 46734412161093) (lf 16175186096) (lf 918839885153534016))) (node (node (node (lf 188423) (lf 125358956118106) (lf 188423) (lf 188423)) (lf 1892519) (lf 43985633099788) (lf 3277151)) (node (node (lf 5436219409) (lf 7453151215494289850380) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681342992) (lf 53332287234073) (lf 112160387203096)) (node (node (lf 18143619768329) (lf 101165808025632) (lf 18143619768329) (lf 18143619768329)) (lf 105015911211163) (lf 131407143526599) (lf 116559775957036)) (node (lf 14966579351) (lf 125907571875973) (lf 8121139288) (lf 8043699260418551283784))) (node (node (node (lf 110511187435657) (lf 1080989262948466788) (lf 110511187435657) (lf 110511187435657)) (lf 101166882275464) (lf 13893198023) (lf 918817895927611416)) (node (node (lf 12013723795) (lf 101164465848332) (lf 12013723795) (lf 12013723795)) (lf 1482931) (lf 1843405) (lf 83570937643032)) (node (node (lf 828750302635278484) (lf 91266445082662) (lf 828750302635278484) (lf 828750302635278484)) (lf 12819325087) (lf 66527500738633) (lf 900818889574252596)) (node (lf 123708011454621) (lf 13893181639) (lf 3244303) (lf 1008916274808094792)))) (node (node (node (node (lf 1597573) (lf 119860458373196) (lf 1597573) (lf 1597573)) (lf 15235113123) (lf 57730333745221) (lf 3260711)) (node (node (lf 647185) (lf 675614716802023432) (lf 647185) (lf 647185)) (lf 97318390292645) (lf 1728707) (lf 14630838362)) (node (node (lf 117110136316053) (lf 7453367392674450538516) (lf 117110136316053) (lf 117110136316053)) (lf 101167217803412) (lf 53332220182560) (lf 918820093944234012)) (node (node (lf 15944730714125) (lf 909834883848290372) (lf 15944730714125) (lf 15944730714125)) (lf 5033746499) (lf 131957436039342) (lf 12080463924))) (node (node (node (lf 4630814725) (lf 1026937271326900308) (lf 4630814725) (lf 4630814725)) (lf 15369281669) (lf 58829979639883) (lf 3195205)) (node (node (lf 1695919) (lf 74773770731528) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 14899888326) (lf 8412580072309605793816)) (node (node (lf 10268893331) (lf 828750302701420570) (lf 10268893331) (lf 10268893331)) (lf 1581241) (lf 55531914428452) (lf 131951865233436)) (node (node (lf 6375596059) (lf 130849266532440) (lf 6375596059) (lf 6375596059)) (lf 97926090784102505085681668) (lf 974931) (lf 116561118134336))) (node (node (node (lf 1237127) (lf 14630715482) (lf 1237127) (lf 1237127)) (lf 11208532105) (lf 112713499443340) (lf 3162479)) (node (node (lf 10805715081) (lf 666609717644263436) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 52232909840411) (lf 954846691940007960)) (node (node (lf 48930482233365) (lf 891800693055733792) (lf 48930482233365) (lf 48930482233365)) (lf 102816283967642) (lf 130857387704518) (lf 123156845821996)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 3318163) (lf 8855355999663247949896))) (node (node (node (lf 106507) (lf 15435907174) (lf 106507) (lf 106507)) (lf 58827831894059) (lf 16040845519) (lf 810733703893778460)) (node (node (lf 1220629) (lf 5903633724897170210836) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 1679517) (lf 774704905868115996)) (node (node (lf 1269787) (lf 891809490222497840) (lf 1269787) (lf 1269787)) (lf 4362584112) (lf 60480320979018) (lf 918833288083767348)) (node (lf 123708011454609) (lf 15503843527) (lf 3162391) (lf 8855464086054305038408))))) (node (node (node (node (node (lf 286725) (lf 1035937873511891016) (lf 286725) (lf 286725)) (lf 8265006124671624741008) (lf 57729259987013) (lf 3195163)) (node (node (lf 42334217805837) (lf 16107110512) (lf 42334217805837) (lf 42334217805837)) (lf 837765199746654370) (lf 53331750395921) (lf 1008905281637974068)) (node (node (lf 46732801187861) (lf 828747003763834900) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 15101321435) (lf 837755300651417628)) (node (node (lf 102814874558611) (lf 108864000032838) (lf 102814874558611) (lf 102814874558611)) (lf 106115691389089) (lf 62129856929895) (lf 116560312827956))) (node (node (node (lf 1597587) (lf 126457528238156) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 57729796874249) (lf 3309867)) (node (node (lf 647199) (lf 101164197281800) (lf 647199) (lf 647199)) (lf 1433647) (lf 48933972254741) (lf 868363)) (node (node (lf 6641530511650192507012) (lf 909808493958610964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416508055) (lf 7181492323) (lf 119857237147676)) (node (node (lf 17594132365324) (lf 909835981749305414) (lf 17594132365324) (lf 17594132365324)) (lf 13624729795) (lf 62129856913457) (lf 116560715481146))) (node (node (node (lf 10000375941) (lf 14227947604) (lf 10000375941) (lf 10000375941)) (lf 10847144907794593103878) (lf 119860593516738) (lf 3260743)) (node (node (lf 3288473613) (lf 6124985642184786214924) (lf 3288473613) (lf 3288473613)) (lf 12819226795) (lf 53332287332425) (lf 8265042148516679974936)) (node (node (lf 10671546515) (lf 747685504979615776) (lf 10671546515) (lf 10671546515)) (lf 12416622745) (lf 125909249589412) (lf 837764096744439852)) (node (lf 10805829783) (lf 117111747289283) (lf 1859795) (lf 1008911877701107776))) (node (node (node (lf 79791760533807327459983364) (lf 15033253984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879620745) (lf 7449747535) (lf 3252619)) (node (node (lf 1543675923) (lf 828750301761896460) (lf 1543675923) (lf 1543675923)) (lf 16174686381) (lf 14967070875) (lf 8486511163792654336024)) (node (node (lf 88520954929289) (lf 87967910264864) (lf 88520954929289) (lf 88520954929289)) (lf 11732417495893935505438) (lf 66527500755045) (lf 837768494790950964)) (node (lf 87046201075363972919787536) (lf 12027628456416746422278) (lf 3293449) (lf 8486457146985404858440)))) (node (node (node (node (lf 548875) (lf 1080973869785677896) (lf 548875) (lf 548875)) (lf 2886000675) (lf 44535120453641) (lf 3178785)) (node (node (lf 112711552966797) (lf 5903624711100845686792) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 101553901350691461298454544) (lf 1008916276754251848)) (node (node (lf 99516339626131) (lf 828752501322055700) (lf 99516339626131) (lf 99516339626131)) (lf 3557064724) (lf 1008928926708908190) (lf 105563585773596)) (node (node (lf 981871590655615122) (lf 12348883024) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115624272048) (lf 13503521126143666798638) (lf 8412724202890844700724))) (node (node (node (lf 872488965) (lf 13691191372) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 110514207752328) (lf 3260721)) (node (node (lf 1302673) (lf 882780299661443080) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 48384216432660) (lf 85772107743256)) (node (node (lf 7822230220957683957892) (lf 81370840432660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954128022) (lf 15504007363) (lf 123155772080156)) (node (node (lf 1302559) (lf 108858631127110) (lf 1302559) (lf 1302559)) (lf 15235375299) (lf 62129386946608) (lf 12483231802))) (node (node (node (lf 13221666949) (lf 8412724223781565628506) (lf 13221666949) (lf 13221666949)) (lf 15503515811) (lf 42336231399437) (lf 3244369)) (node (node (lf 5435957257) (lf 7010429357724455305228) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 48933972287513) (lf 109961363914776)) (node (node (lf 18143619768341) (lf 909828290536620064) (lf 18143619768341) (lf 18143619768341)) (lf 34088820293674) (lf 61029942616103) (lf 918828890037256236)) (node (lf 12819095707) (lf 112713432342661) (lf 8121147495) (lf 1080969471739166784))) (node (node (node (lf 110511187370117) (lf 1035953266674679908) (lf 110511187370117) (lf 110511187370117)) (lf 101166882275492) (lf 6375989319) (lf 774702707851493400)) (node (node (lf 12013707411) (lf 882806691430170636) (lf 12013707411) (lf 12013707411)) (lf 16174817457) (lf 1794253) (lf 125354526933016)) (node (node (lf 101715631349897) (lf 1071957877524906022) (lf 101715631349897) (lf 101715631349897)) (lf 12953575599) (lf 66527500755017) (lf 8043681235024925491252)) (node (lf 88521223381137) (lf 12027736546106338197510) (lf 3293453) (lf 981894677983346760)))) (node (node (node (node (lf 1106053) (lf 954875279242330188) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 48933703852101) (lf 3162407)) (node (node (lf 918828892453732493) (lf 8781316786604770230280) (lf 918828892453732493) (lf 918828892453732493)) (lf 26391299309604) (lf 14295916739) (lf 1008922873824018516)) (node (node (lf 99516339658901) (lf 101165002588180) (lf 99516339658901) (lf 99516339658901)) (lf 101167217918100) (lf 53332689952801) (lf 7822338307344378200092)) (node (node (lf 1286173) (lf 891820483728162884) (lf 1286173) (lf 1286173)) (lf 1597507) (lf 131957436235982) (lf 125356405981236))) (node (node (node (lf 1409392645) (lf 8486511196778003169364) (lf 1409392645) (lf 1409392645)) (lf 15369347237) (lf 13490487432) (lf 3277119)) (node (node (lf 1695879) (lf 891787499989942280) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 14967005335) (lf 810731503863889944)) (node (node (lf 1252013892092182534) (lf 720658409657204758) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12953526453) (lf 57731139018789) (lf 85769960898588)) (node (node (lf 6375612447) (lf 111057654382666) (lf 6375612447) (lf 6375612447)) (lf 55530505183301) (lf 16175186096) (lf 8412670166292385923136))) (node (node (node (lf 319495) (lf 126458467762266) (lf 319495) (lf 319495)) (lf 15503515811) (lf 42336164282380) (lf 3318163)) (node (node (lf 9731940489) (lf 666609716033650700) (lf 9731940489) (lf 9731940489)) (lf 11216124826914795126800) (lf 66526963769369) (lf 8265096191712208519192)) (node (node (lf 48930482233367) (lf 855771896036704288) (lf 48930482233367) (lf 48930482233367)) (lf 104466155454634) (lf 131407143526567) (lf 119858310889516)) (node (lf 14966841503) (lf 125907840311429) (lf 8121024600) (lf 8412634141893413404744))) (node (node (node (lf 13490069641) (lf 131956697071716) (lf 13490069641) (lf 13490069641)) (lf 101166882259080) (lf 16040714443) (lf 954846692946640920)) (node (node (lf 14161207443) (lf 891789699013197836) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 1843357) (lf 10201415704)) (node (node (lf 828746454143238280) (lf 1071947978162110502) (lf 828746454143238280) (lf 828746454143238280)) (lf 864796144299262110) (lf 66528037642313) (lf 109963242962996)) (node (lf 106113677861009) (lf 127007486189767) (lf 3260687) (lf 1008916275747618888)))) (node (node (node (node (lf 1204359) (lf 1008918473831350348) (lf 1204359) (lf 1204359)) (lf 8338730055520019054755) (lf 48933166948361) (lf 3309863)) (node (node (lf 253963) (lf 828750301493461000) (lf 253963) (lf 253963)) (lf 96768634470564) (lf 1728659) (lf 123154362990688)) (node (node (lf 99516339626117) (lf 882786896194338836) (lf 99516339626117) (lf 99516339626117)) (lf 12416606375) (lf 15101313184) (lf 8412670146501176623132)) (node (node (lf 18143888187405) (lf 107758045757508) (lf 18143888187405) (lf 18143888187405)) (lf 13356277955) (lf 1080995317645164718) (lf 131953475846196))) (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 981897982156300482) (lf 3227973)) (node (node (lf 927837191354318982) (lf 5534689831825006821388) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 14899888278) (lf 8486367048604578218008)) (node (node (lf 10268893331) (lf 720660608680460314) (lf 10268893331) (lf 10268893331)) (lf 12953526425) (lf 125909316706469) (lf 10469965852)) (node (lf 4228112407) (lf 97926681079912863791333380) (lf 974899) (lf 8412697187890150195264))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 12416589991) (lf 1695823) (lf 3260783)) (node (node (lf 11879456905) (lf 8781316788803793485836) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 51683154083914) (lf 116558433779736)) (node (node (lf 48929945329673) (lf 891800694129475616) (lf 48929945329673) (lf 48929945329673)) (lf 855786745484361882) (lf 130857387704486) (lf 126455380754476)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 3178761) (lf 918844283200045128))) (node (node (node (lf 221195) (lf 1080990362460094566) (lf 221195) (lf 221195)) (lf 90067113590792198824411146) (lf 53331750412361) (lf 954848891969896476)) (node (node (lf 46732801122323) (lf 828744804740546580) (lf 46732801122323) (lf 46732801122323)) (lf 1466531) (lf 1826911) (lf 7527082315773431414812)) (node (node (lf 50031738724379) (lf 1071953475720249392) (lf 50031738724379) (lf 50031738724379)) (lf 4362584096) (lf 60480320978986) (lf 112162266251316)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 3227927) (lf 1026930674257133640))))) (node (node (node (node (node (lf 548869) (lf 126457259802696) (lf 548869) (lf 548869)) (lf 8265006124671490523280) (lf 40136939708425) (lf 3244315)) (node (node (lf 80999653353768227677749252) (lf 5460866824533992112136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 95669055742114) (lf 62128917192777) (lf 12080021511)) (node (node (lf 86321931657363) (lf 6051252713483388846100) (lf 86321931657363) (lf 86321931657363)) (lf 3557179428) (lf 15101321423) (lf 8412580074508629049372)) (node (node (lf 120409073885339) (lf 1071965575314260038) (lf 120409073885339) (lf 120409073885339)) (lf 106115691323553) (lf 62129856929871) (lf 8486484157588052852788))) (node (node (node (lf 1597603) (lf 1080976068272013388) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 57730333745161) (lf 3178801)) (node (node (lf 647215) (lf 101164197412872) (lf 647215) (lf 647215)) (lf 3288719403) (lf 48384216547396) (lf 983051)) (node (node (lf 7822122132367603810436) (lf 909808494495481876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12013854871) (lf 15504023779) (lf 8412724189696705167388)) (node (node (lf 88521223397525) (lf 8191264204709729747014) (lf 88521223397525) (lf 88521223397525)) (lf 14161600707) (lf 62129856716849) (lf 123157785346106))) (node (node (node (lf 11074117765) (lf 1080980466855444564) (lf 11074117765) (lf 11074117765)) (lf 1324114368157466630) (lf 1679437) (lf 3293511)) (node (node (lf 5435957261) (lf 6272559594774731063308) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 66526963769429) (lf 8412616101106624823320)) (node (node (lf 1237139) (lf 765699903489130528) (lf 1237139) (lf 1237139)) (lf 12953526425) (lf 15369535652) (lf 8486403088396713525292)) (node (lf 12819112095) (lf 125907840311491) (lf 1859763) (lf 123158187999296))) (node (node (node (lf 9740205138888510980100) (lf 1080987063925211232) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12416491657) (lf 5302214727) (lf 3187075)) (node (node (lf 1812127763) (lf 720652911562194956) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 122610245001371) (lf 1008889886529028120)) (node (node (lf 101715631349911) (lf 891813892429758502) (lf 101715631349911) (lf 101715631349911)) (lf 1432179320012783646) (lf 57731273498697) (lf 864790092555223092)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 3326217) (lf 954873080219074632)))) (node (node (node (node (lf 286739) (lf 131954818023496) (lf 286739) (lf 286739)) (lf 11208532131) (lf 57730333745223) (lf 3244321)) (node (node (lf 774704907479523460) (lf 828743704423596040) (lf 774704907479523460) (lf 774704907479523460)) (lf 26941055131661) (lf 1728595) (lf 1035937874518523976)) (node (node (lf 117108525670547) (lf 828753600833699860) (lf 117108525670547) (lf 117108525670547)) (lf 99517816152213) (lf 1843297) (lf 8486403079600620503068)) (node (node (lf 981886983952629915) (lf 12348883032) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115624272032) (lf 13503521126143398363182) (lf 1008905280631341108))) (node (node (node (lf 1409359877) (lf 981901275053113428) (lf 1409359877) (lf 1409359877)) (lf 125906229436579) (lf 110514207752328) (lf 3309873)) (node (node (lf 1433745) (lf 882780300735184904) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 14295802005) (lf 8412490000317058220056)) (node (node (lf 7822230220957885309060) (lf 999880487445659668) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167016493206) (lf 15504007331) (lf 125354795368476)) (node (node (lf 2214846491) (lf 108858631192646) (lf 2214846491) (lf 2214846491)) (lf 8338874188302428700867) (lf 1974510) (lf 109964048269376))) (node (node (node (lf 13221798021) (lf 1008926171352268890) (lf 13221798021) (lf 13221798021)) (lf 1433767) (lf 44535388872717) (lf 3293521)) (node (node (lf 3288604689) (lf 7231790286609372577804) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 66526426865689) (lf 8412634115505134338072)) (node (node (lf 13745439023113) (lf 101165807829024) (lf 13745439023113) (lf 13745439023113)) (lf 32438948806682) (lf 57731273252903) (lf 8412670155297269645356)) (node (lf 14966579355) (lf 125908377215173) (lf 66528373178456) (lf 12885884992))) (node (node (node (lf 13490004101) (lf 126459138850916) (lf 13490004101) (lf 13490004101)) (lf 96768164659336) (lf 7449731143) (lf 810731504870522904)) (node (node (lf 14161191059) (lf 909828289194442764) (lf 14161191059) (lf 14161191059)) (lf 16174686353) (lf 1794205) (lf 126454038577176)) (node (node (lf 6789122479188201341064) (lf 882796793409601574) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953575583) (lf 66528037642341) (lf 8265042163909842763828)) (node (lf 106113677893785) (lf 13490512067) (lf 3162383) (lf 119860189937736)))) (node (node (node (node (lf 1204357) (lf 116561923440716) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 57729796874309) (lf 3211559)) (node (node (lf 918828892453707908) (lf 5903633718300100444168) (lf 918828892453707908) (lf 918828892453707908)) (lf 26391299309580) (lf 14295916691) (lf 14228185172)) (node (node (lf 99516071190661) (lf 999900282278887444) (lf 99516071190661) (lf 99516071190661)) (lf 828761849185206420) (lf 53332287299617) (lf 8486421093999130017820)) (node (node (lf 18143888236565) (lf 891820484265033796) (lf 18143888236565) (lf 18143888236565)) (lf 4765294659) (lf 131957436235950) (lf 126455917625396))) (node (node (node (lf 2483134469) (lf 1008922872817385556) (lf 2483134469) (lf 2483134469)) (lf 12148056197) (lf 1663051) (lf 3309887)) (node (node (lf 1433759) (lf 74772696924168) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 14161600663) (lf 98966247473176)) (node (node (lf 1252017190694215686) (lf 101165136805910) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 1515701) (lf 57181383442500) (lf 10469851164)) (node (node (lf 2080595991) (lf 6980042832) (lf 2080595991) (lf 2080595991)) (lf 55531042054213) (lf 1974448) (lf 8486457142587358347328))) (node (node (node (lf 581639) (lf 14630600794) (lf 581639) (lf 581639)) (lf 11879637157) (lf 43985633050636) (lf 3342687)) (node (node (lf 10805715085) (lf 666609716570521612) (lf 10805715085) (lf 10805715085)) (lf 11216124835161333678096) (lf 66526426767385) (lf 8412670144302153367576)) (node (node (lf 48929945346057) (lf 882793493264105504) (lf 48929945346057) (lf 48929945346057)) (lf 104466155454618) (lf 127008828350631) (lf 1008900881645305900)) (node (lf 1318945) (lf 125908377182341) (lf 3187075) (lf 8486421118188385828936))) (node (node (node (lf 13490135177) (lf 15301804132) (lf 13490135177) (lf 13490135177)) (lf 1400875) (lf 14966972615) (lf 1008889888475185176)) (node (node (lf 12013756563) (lf 76971720179724) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 1745101) (lf 131951596797976)) (node (node (lf 828750302635278472) (lf 891806191687614506) (lf 828750302635278472) (lf 828750302635278472)) (lf 1581121) (lf 13282160193960349040712) (lf 8043699249423435006004)) (node (lf 123705863905425) (lf 15503794375) (lf 3293455) (lf 123158724870216)))) (node (node (node (node (lf 1335431) (lf 1008918474770874444) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 57729259970569) (lf 3326247)) (node (node (lf 385035) (lf 720650712538939400) (lf 385035) (lf 385035)) (lf 96768634470540) (lf 14698569923) (lf 15435874311)) (node (node (lf 117108525670533) (lf 882786896731209748) (lf 117108525670533) (lf 117108525670533)) (lf 12416606359) (lf 1859683) (lf 954848890963263516)) (node (node (lf 17594132414484) (lf 107759119499332) (lf 17594132414484) (lf 17594132414484)) (lf 13624713411) (lf 131407076245678) (lf 12080578612))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 113263389532354) (lf 3162439)) (node (node (lf 1187857) (lf 5682263784414951669772) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 14094483606) (lf 864774699392434200)) (node (node (lf 10671562903) (lf 828752502127362080) (lf 10671562903) (lf 10671562903)) (lf 1515673) (lf 15369781444) (lf 8412526040109193527340)) (node (lf 6375596055) (lf 112713432342723) (lf 811091) (lf 981890279936835648))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 11879637129) (lf 5436465227) (lf 3285391)) (node (node (lf 11879587985) (lf 6051225687487578062860) (lf 11879587985) (lf 11879587985)) (lf 16174686383) (lf 51683154083866) (lf 981868289704280088)) (node (node (lf 48930482233353) (lf 909815092638990368) (lf 48930482233353) (lf 48930482233353)) (lf 1564735) (lf 127008761233574) (lf 1080958476085968940)) (node (lf 53330676293657) (lf 8412670170696942895236) (lf 3211529) (lf 112163608428616))) (node (node (node (lf 352267) (lf 131956831289446) (lf 352267) (lf 352267)) (lf 90068884478223274941366282) (lf 53331750395977) (lf 954857688062918700)) (node (node (lf 29139004497941) (lf 675621313871790100) (lf 29139004497941) (lf 29139004497941)) (lf 1466515) (lf 12913153249393756454942) (lf 8412526031313100505116)) (node (node (lf 85231410240267290920763402) (lf 909834889216999492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35738289045536) (lf 60480320782378) (lf 8265096207105371308084)) (node (lf 8264866511433774596240) (lf 1646665) (lf 3277079) (lf 125357748158536))))))
set_option maxRecDepth 524288 in
private def p17846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26cc23089a68aa7154c2e54ac18a62172a1d3c3a9074e172a2f8c64907c90ac603f82b10be12afe50f8244957b0e8c1ed4a71841229c45354aab9556091a55dc2f306252ae602d81d10179059e0b381fc94630abc106807f14612a6e02d8a9a956f0dd455ac2fb06b5273e0ea89ce95670e5c1f24ab1809e0f6a557c3a307bd2ab61228013010d162e154854d0b4a162a4e7c2cd139d2aae52183ea955317fc124434d85e20d32511ca2314d52a9e1ce83da954b009c1ee41e38cbe078a53dc65f14f52a8e166859c9543084c1204a9f8bc2019a543c479073a0ff2538c5dd14cf28ac1214a51859a2a5251ac2a7146a09fa51dc02301e60c541204a2f947204c21d1c3a30742172a31bc063144218da511c5dd146604c250bc5290051285651c813893d3186c4e9813893bf054c31b49d981ce04e22fec0550bf901a602880688c430a9c31040c380aa285a044c0c30111175e02b85d68c1b0154306427d80fe09f2334c4631445199e1558a668a0711c42814663856a2942099c1b102650fa621189d882d7012c0b5406780a2019a031c05100c50196028806482ff01f40bf424380aa090a13fc07f04fd060603e818087cf015c1f4408780ae0f9a03dc07b010d0f9602b83e487db015c1f643eb80ae0faa123c055048d092602a82488273014c09c413580a604d209bc053026d04c602981308cc3120c228428180fe0a0232fc66714e1196e333865a8c7318e433146598c72196232bc6390cad194631c86508cab195433046538cbe194a308c65f0c2118ee334863a8c2719a4309466580aa2a1a31bc0e700a628ba319c04b13d10ff602f83fc80f3016403c46218c4209fa034c517084601a2311ca3b0c45186632a86368c1b0ad40dc834b142a0d9c30c86650c6517f650a827913bd17be06780810bfa145c30685ee953b00941f04a9b838a02f254cc3f7097d2a5e163859e848b015412245f583a60cca054c5f5015117f622f85fc8c2b015430a4a9588f202f2549c2dd01792a4616f80bc951f11ec23c84ba951b037405e4a8b8c7e1772544c33f0655183e30781e4950f0abc50a4a85857602f2541c051015217bc33385dd00ce001450b42e985d202f2540c0df03fd292602e82bd017901a60348a4903c929460dc807d14a129fe023809694fb117c028839b081a0f9a53dc64b091529e616382888bf317e40544a77815217bc33385dd00cd04ce0288153026529d628a89ca94e7178432641e182a60782538c5ef0151285e50b824494d701445354a6f856a18722fdc05100ca177433385fb026529b6028806894d700c40314a698a92167a533c37905ad288e28a848c8c3b014451e86550c3a090c0078005144528f602885e50c0228f231ac65f0c69189632a862494cb0b042cf463d8cca18f2324c6390c9117c61a580a90be205fa4e5c0a9091a272c2f74a63858216ba117c3c3045d09f61a5827c94c30afc1ba4a5f80fe09f20f0c051019206c40f081310c1f28e430745ed8c4a19542f64a5d842e0b0c1444a5b8922133c25445f78bee02a24eec2f10611188631089dd05a52966178834e94af095c1954a5586760cb2529c2590665294607385d8949f11ec2864a4d8cce1882525c6650c31292630785e18cca1782520c15303c1176602985d88bfb034c05445f385e20c1a2ecc0a90be617642fe8138946b188c51d82d493af00fc4eb46278c4e0b5230ac0a90be6176430c82488bd319a431141f383e60e4a2edc055148102260d78199015202242f786670bd1175e30a861d0bae176c2ee86471469291e2f980a8946b28d403346438cca190a522c50d0975290e30e86550c8d29061068244947f0b141444a3d80c6000c0984a3b8cd218a251bca37015128e633285fc946f17f433285f28c5f176c3174a35800e0f9a519c6670bf5289e0298a268c13197c30449df93be0b4a518c055143b28740544a1f943e1852517c1b7026128b6164832e9457199c30a46058cd2181231fc6670c7d28a605485f18c0a19a42f8460d8bae078e30681e2943b28742fb4a2781ce289605485f30bb217f409945ff8bfe197c30d4a238262018c510c5fb143f199c2ee4a1d8486286e2ed861c9433148c2bd4a178c3a02a42ed85f6942b08341214a1381e2064a313c0a90c4e199c2f749e584722792508c2ed0b6d173e2ba85ce941f0bac1c94a0d80e205da505c143065d28262e6856d0b9d281e0be819e940b0bcc18a4a03842600a226fc49109bd28060ee837c93ff01dc21949fd86ae0d64180828693f7172c4fcc023004a14c24fbc21b058e0a1a4fac2c5050927ce161828693e3005c01283da93df0d5c1ad821113db0b1414349eb897212cc07c49e9861e03b409249c9874a27224f3c473074a11124f2c3410625278e074812493c3278445b840b116527864ec88b9081e22c24efc61513bb199c31349db816202e40ff49d98842102445a49d780b2036c0b4807893ab19144e9c65f0bfd274617a8312842b02d40144213842608542e5416581b607140b281fc939f11ec05e43118b8a12f20b5c16b062204ba103c16101d2049a100c207015a08024e6c0b70405272e333864a939311cc21e422f847e08bc01449c7887213724e2c2170509270e2e4833f04a60cba24bc43909c5125624a8497005127062e989bf8b7a0c1a4dec2d10b59121e2408487103d) (ReplayFast.packedGroup 6 0x2f8e2ad8be18b8a12ea5efc105092212aa5d9c2e117652f7617d837306592106399810510812f6e08281030d592f6624e85ca900b11d417285b287d320141f44bd7893a051c2614bd585ca16da53dc0d314f52f4e2bf8585107d0d361af834c97a32b443ca4bcf85c20a8a5e6cad110ed2f2e11e8544979317041844bc78e7204144234bc5843e0c325e1cad110b92f060828308946f014c51b4bbf820a0c325dec57b0f2d2ed62638bb509512eee11a854697732b4441e4bb7898a131c3fe4bb58b7e16025d9c23505452ec60ed86ba975f0a2416385b28d1718a43454bad83ba067a5d5c0af015a0a24011818a97532b0c25e4ba789522e962e183088c4f0aac0698626969f13142638772953f033454f407b855601ea158c1b9056101a60668068947703a451d462180fe1882590c47516412c8e2b28b8a8c8b0334322450188c61402586c0cd1619136e0dd84da961311bc59148038aca200a517c2bf1611039e0738a2e8cd303443344667819e199a281c1c10a052bf62b18afc822b04545a749c5858627125d1c5510bad2e862e4835a973f02bc0588287004e10fa5cec5250b012d361118b4c97370bec1954acb9596091a5ccc5c70abd2e5e0a98a6e972b032c2eb4b938b920cba2ebcacb0bad2e4623d8b8f83aa14325c6c04b02592de61dc8b1890db037c28e456b8ae215ac2ba886c93c3201c2c2880a916b149c2ad4805900a278214dc35b053627ba1f4c80511720fa445d4805916a2de23fdc5630ae215bc40247f98ffa1fec3fc4ac58bfe04da4f9c209056a090a4e5c0d5158924462978028921b085c4f9459784320a221dec03b082e14d41de45958b2a02ec2cb463b9222223c132890c87770aac06983978b52272a01cc415089e00e40638461072e2d8c32086430c7619341dd84c909112e2e2e685d096bf15445af4b17962e12fa5c4c5c906652e1e1688380970b08241214b3f80be016c59f4b7f81960aa432f8a250bba000c031462996fe18a25c1c20d01852e06111830c8bb70abc2ed4b7f916a017c5bc48b5881a104c20889b68c53017c02c89e1116a017c02c89e11176017c02c89e1081222e2309c6130c512df60aa81b103c92dee2de830896f32de42118425135d2de64d5842713592dde293854096eb171425f408980fa02225b9c1b10c392dc61048b64944f06dc5134b6f8922129a565c013000a2b2a2efc3bd0c76177a5b6c10309592dae02f8059086527a602f805b0d1b124c25f468993d2091233dc68d0ce2077c344466f8cf619ba5b4c05d00b60bcc1974b678a4e157a322c5e30c8a10341f2800700c90d960d983649443288409b4b658552030a2ebc5d704892d8e1cb840307c92d861048b5f856e09125aec12b09f2049254fc489153e1932312c03d01aa01e22f6c21507f917ae23c83fc84fb0e7c21e407b86960a3c03d817f0006003c2f6407b8c16182431285eb04fa001403d44db89b606025adc1c105720d9a2f6c2a70bd927660db89d896b3126c1d685ca8f0306f409c46b383b20df2341c475075a10fa33ec67d0d061aa4081871c8d0703fc08286d68cfb1acc37f81010f0119be3358675020a19ba33dc6830cf6040c33e4683820203fc3414b57810a06925aac4930b952d4e2df853a96a3148c29b4b4f867228125a6c56f169714e42dc85d09693071c5854b478a4e14fa57ac5410a7e013c57a457b8b0a14942bd43d3811a0a7a1e1c3c307a600a254ec01715392d16024809696870fdc2af4abf957e019a5a0c07704e92cfe2e284c2967b07e40b9490983f20e4a0ccc909120a06644654b3b81f62cd259cc9070332230a59bc5230a712cd62638ae0966710e42bd4b3189922ca2597c4910992040c2544acd88ce2b32596c5270b952cae132839296531244254421b8b96086c1ad4b2780fe0a9c2fb4b2588d60e6c2a883ec964715441f54b21887e13b422245018a221402584c0df16112c7e06f81c901790a1615d829b04220a1258ec04100f1200e2b9856f10051fee2b4856d0aca1fea58dc3ef00512c66291853a962f17142af4b15889611244674b1385a20dea563cac707c92c4646b815711792c3e06b88d4961b11842068a8b07d526ce2bc89b28bdb0a3c03d85ed14bd16362bc858c96170b1405e40e581ca039c45f4b09838e02f2512c05314492c1e147820d14bd28be0db8a2f0c0e05fa582c04f00512c0e29685ca8c470a9c169862314bd09fe153820b051a09fa1f1c47307c528de0d88a37026d2c061b48aff85f60d5257ec5210a712bee170839295f3045418a412f84620c4a094c12f002e04a257bc5c50a7d0f8e1d283fc87b30f6400d83e295eb0e7c1ed45b185da16c2579c3cf15e3124c2584aef898e174a1d0c5c50a8214fc02783a107b52bb60a1832c95d70bec1ab4ae9828612f2573c4d50ba5086610c821b0b952b9603b843495c70bb41c94ae189522b7e2dd85d295bb077c28d4adb8b7214da50bc52b142d0ba616d82e895b308e41894ad786be0df256ac2e107192b4e0ee81a095a3148c2c044e38922138a567c0550c8e190c50d8a4700160912566c39b08262b2e0438a8b9516019a1b2c2ab06f20d92564c0330196107c0334ac795160192562c03d01212b0e0e580f10315287605880af0b3526ce146820b1469269e03e8055056a06e450e49a5934e118c23689a4934f)) (q (ReplayFast.packedGroup 6 0x1d7e27c881f0ebe213c4318841892e05ec40e48298922125a413c04304dd11462478b2c830713ec0c183b108a21e3c26385d30b76129a40ec76b13de1502228c4f903060ec427d881710621fa441c884508fe10e422841838fe6060a3c7c7f710a21e3c2658b6e8fe708ec2a34183830614fa3c7c82107661fda394c52b0a521ca20c1c1830ed5133626686ca8eff131c26584cf0d89133626484cd0fe91dbe41c84d10fd11cce41c84d50db9060e0c28183030e14ac29482150e661ca23b5c5c70a5621c23b0c5cd0f2d1d7e4278491106d1d5e3ab87730f1e13143c147578eae2d3c268876a8eaf1dbc265877e8d971ba436584c50db519c631486708e6f14942c2857c8e67143459f47298e5200a40c288708e530c0418180288de30c0429585ca8b9f173c2e945b189a62b722bdc2530a4e157221bcc0b0a8502d629f8c270a8d008627780b515c2008421b89e7109215ec41f8527116a157c23a82cb0b3512062e0830688b30da45e88b00887f12942ea40b595c202d42d88844816b120405a83b115c2008421b8459087e1ca455a86f08e531d5c3948c131039116622c80b4890302d41cf845909de110a229c077085d02d605a8ae1004210dc24087f3087e1bc43b0873708a620a2378c75f10821ccc4138085034a076c37844538906021422947f389da2bd2240caf5004202d421b88610eae1ca4276843f103a0214229848108561fca57ac9e715ee12ea577c5270a8502d627784fb016a110a570c4eb17f52b46580836918410a4e149830c956b1984414402180422fec27580209433167c2d949fd8a5e172a4f6c90d06a921c61ad89ed06ad2016210841b081e26523bcc2fb16a91cfe295822b0a81182e5bd85d28b9f173441245c38a5608b42a043ad8ef2021439f4021875a008442243ad980e30a40108c07075a212c21b89e70b8628642c18be28b872c8c41f43ad804220f207ec3b916dd008607e8021180e0eb44f385b11772111423a8c1911062194577887a8b6321c426ec79b0ec2220c57088648043008407ec4f31819008660380fd00422ee422284750b622ee422289e708ea110c60c80b9017610dc26e885b110214942c082770b9d13764f384dd0996131c3fb83cb0855137621b8ab510aa08f62e685d2804303f46038021047a110c0138af486b30ecc2628b6e847b13ec1ac417f84a62e6a07ec3ad047a301c21b89fd17fe03f44028bcc81fb12442d083491836286456885c3056603f426e84e308e206ec0bf860b0caa2c8c2c74c1b90ba131c55ac5d30b72138c2c0817b04ee2ad25ffc85110b6214c3aa8ae1898e2ade11189c093fb30ac3ca480584ee306a2e7c4e302f62adc4fe43ad980e0eb44028440875b0d642e783ac87a7040c57043ad85ca0f4a11ecc0718522ffc11e879b020a21c45c08760847b0654603802106b2110c0138025075a08f46038bff032a0d646194c3583361152619c85710e21e6c4148c3189220414255c3b9095530be1438354966f088c59b4bff980e10dc2d7858308ea111401281950afe09dc17d8bfe981b301c6068440985b040435b4c2b95a209dc3c58c1b9836138a614cbb9181a1112531ca630b6d299653285b6984f171c4f74c2585f60cba611c2ef0b6530864868b9a97a32434610430b97a20c2a2e1c30d0612170c2de84ab0a6a1742610c33b17352a461778a90983f0fdc25d4aef8b9a2bba60ec4a516310a461dc8ad108aa0a445bc4c1b82f62ad260ccb770ac2305e12b85b2982b0bec1b483568533021414c4c13810a1152023c04701212b4e129855e86ff0b94600408383ba0d6c1aa817b06be2b4c1bf8083059e0a7a608c1051749303e1d6853095eb00941d6823d847a2bd2606c4750b5d08f61e1853f0a8e0eb411e80289817087c1834c0984ea272c1514ba5974a12aa256c3b90959301e24c84ed087e12ea602c1dd08fe146a21fc3a508e610fa601c42b008610ca600c235053913860bd84e087570dcc1aa435989da300405c84450756173c4f3835903a2130a1acc0b9088a0eac4f383590396130a600c5cf156a13b44f38bd703192ffe1ad8355039a06322dac2cd0b692ca605780b116512ff60ee81d90dc52fee4f38bf9892612ea5d8cbb10e0d1b1e36387f109ae1b8a363c4d109aa1b1a5fbc0e909791a4631486908b9f13ec2e74bf58b7216025f9c4c70ba902d61d6853e8043008405a4bf1893600a25f7c27715a12f4e0818a5a83cf079c05e4bc384a6158205ac0b508892ef608289dc97730eb45dc4b298512009c22245cf97aa2ca413b84370b9e2124425884517a616045f885b90fd215d42e8473b893a00a22e7c5cf17aa13b45948277086e2ef439d8bc30afe16042c2851f0b7e17045f784cb17e62fc45e0871297e72f043984bc393ce215c39b810514b62ed437a473b93ce216439d810514b62ed437b4bbd84ee10dc44185810e7a147c2df85c1020a2f0a2e7c785086e09dc5ea8b290f3e1e6c3ce8bbd0b0216e45f887750996173a5f8c3cb168d2fbe2538bed876214fa5f5c32d17d3072c078818c97a3170c2544bc3861612ac10f83b10a892ee61cf853e965313b421b8b288de31bc45dac14309812ca613b84f317a22ca45dc8bc3176a2b443974bb5820a2ed45e64b29908a219439b81051106131c594885697a32f443cd4be796f617425f2c1dd0349) (ReplayFast.packedGroup 6 0x1dc0a18174829f2454452814f126d20a611c833710511f8627d87e095f32dd40a3802895ef051c5ba4af5828e12fc45a84bc95c70bbc1364ae1828e0cba529ca5306592b7e3658bd895bb04ec1974abd8b920cb255ac2df0b2616ca54ac3d50fe51f863f0823505ca151c2a082a30b8e012427c8abc81ab035404940c58a520f2429f407b818a01ea3f0c4f90fc129661eb87f2903b0cc412b85410b8e0cb23f0c5b70fc214fc2e38547047e0bb416f825704c62072504c143097d27b65bb852704a6157c11d8aa693cb07541ba47e18b6e0e8416f89ed047614f412b83db073a157c4f287e093db0b7c1d08b770a8214a44f285af0bd612ea4f2c5af08f6167a4e0c285175d269617d8a0a85b70a8415182db051124d613c8a58921707541ab48ff85ea0c521cfc39f00510226225808882b30564485889102a623fa44dc1310012197a0acc8a11136056449a48a1829a053c450493388d226923ccc7990e81244602d8028921b0d7c19648f7859a167a45ac47707f920e641c876290fb17ac2d94865893a03e2431c0311619218636585ca909f0cbc07a85ca908302bc05683748f331d9413c87989073220c13c87ac905315042e3831285f3043401442f785ee0be401446cb85fa1b2a410c0af0162167a3f0c3db073a12ea365c2ff00511b0e36586c309aa1f82365c4cf098e1b12266c05516fd02d626686cb016a20da40ec32b065e07441ba47bf893a0bfc2e5478f8f7e1dbe3c7876e8beb2e442fa850c8f83050c19847bf9022212c26288688f1f132c26387f683db03b407785ca83cf07b40f34787838e0dd23bbc5cd0f951db60a484c28ec31d842e8476b84e62c74136475f8ace21f23abc34115c51ca61f8831281fb0ee407e46a3876210aa11fc4f5004103f61db87dc8043008407e823f10b91376292857c847f0bec27c84dd01fa0084277823f0d461b9e263883c8d471e5441e88530ba62cbc2e686ed0eae21ba11fc115047e131c26a86d6847f20f411f885281fb0bec07e469787f2156a07ec4f901f91a4e2e581858a5a244207ec0fd10ca03f40c286930dcd114629784508d2720e4351875a830f01dc138418589f2061c26e80fd10721e4426781850dd5061e27c818701fa20e411f8790830f03f40c3885081fb13e407e44dd89f21b9a1f8c229046e00a2117c2530a5a0fc42af40fd88b21b9c2778729098e08bc26e86930d2e03f427d877c8d271d54351878a845f1ca408a84c7045e1a4c11fc491047d1a4e34986e0845f1f04360822f16611ca63dd87530e521e1411189c11646135441f86dd0eaf094c26f4729822a1b74349c1df06fa0d7c34946e78dce008443b46e78ec6220c42584ef0dcd1bc61fb842a8dcf216c14884fb1059061e0c3849904351a8e1118b81183a270234bc4c713822dbc29a85d48d270cdc17d89ed17350a4621c82908b9f0fdc5e143af874e2d6424d83a30a5a0eba2d8c4c902062e9a269c1030619086e10d8870886f148c2be435980be2a521a2c223060d0c0e25e84bf08ee1432010c43700420bd40c38302816b134c3f3402189f600841ac83450d4602d21a2c4f900420bd41ac80b5103a05ec34d869310521a5a11fc4a9045f03ec19b8314830b0d1457c40b585ea08fc39480b50a7e15040c2822e86b3008417a89e506b1144e24d85ca86b313ec27c835910720d643c7886886b313e40108359102e1fa43dd847f0b62045436e435980420d6440d87c10fde11fc2d881150dc10d6627c802105ea08fc45a817b0a2613141ac86930e522fb45b745138fbe20a4289423f823a08fc18c451386b2202a271c2d10b5513860818308886f00840c382fb060721c424c86f0830712642e5402180421e2c010879f004213e43c88785098e0bec27c84fb00421ddc3c240b5903a02d418083030785008627d8183004210dc42d448f87ee10ca228c24d0abd10de21b848f09c2213c0bd82fb06b609dc41684910872271c5ce84fd08a1138643184c90de6213c0bd82fb06b6243426fc33f1415123e21b8b6f0762213c0bd80b488a3123c440443789f2212a010c02110a201cc2638adf098e129c1d885d30b7a173442a8527086d01ce27c883080db133c1e9402189f6060c0108451098e137c17d849116de0ec425480fb02061db40bd84e3092e1bd422684490a36050c0eb817100e601b404988f689bf0bec263849116de0ec425481030eda05ec26384df0b9e1b4c27e83f71769123e3b583f70abe12ec4868ba088a30bec228849110822082228c2fb17a61b9c0a1881d067e01dc0ba81a702ed039e2938b4280431d5c22884f905f6211421c86970ebe135436e81430042123c3788ae910e213f42704021887206541a489c7092e13f4289817b01ce0084260835b06ae24cc1f981ed16911d7e21c875f02f62b7c24b475f85f60d6c13b8bf50ba51d5e27c881688a313e441c418389f2060c3ab84fb0ebe0bec3bb84510f111dde3df8b6f02f60ec43b6c76b13de1512228c7770eda0ecc50484a708a21e1a3dfc4e30efa10e43cd475f89f21e120c1c4fb030613e4425875f182a2b440bd833d099a213c40c87ed0dbe0ecc5b6475f89f2212c17d875f10c224343df88b58ed627bc4388019004e0f6c2a147bf85f605ec1a9884f10321efc3f6847f0b622a2436f486185f60d6c0bd885b109f138c41684391105))) (q (q (ReplayFast.packedGroup 6 0x70c45e88bf14d217fa01dc577118a236c16088c901a616a462b820d055e233c4618c2b00760a346318613044915de2bb816d82da235c02188db01b601e421488d500ae23422bbc8db118a23744678b2711ae106c62b8576964f236c2d28c6e8aef230c615857695532aa409b4a5187fe107c1fe839d119d276623c80db00b22d2416388cd017a2a6c15a81c3117a22fc4ec860114362e1463d465d8a9e15344688a5111b9195646e85a708ca034c2a482a501760fdc32e88bd00a606f400788c50586231c32a8b26801f06f40298689148e1764525800e8d13002400586888cbb0fe432e45ff848a17fc4ec4a7b8b4e29ea5d5c8bd06522332594c8d508c2118c62c88d0943f287c0334a21806228840314a7588c629d24e2c15f14d917be1a9805f03aa11dc58580bf0bde232406e8285110e230c0a989c514e223124e2c2e3138909664658259118517be1a9847703aa2c2c2f788d309ce2ca22f7c47703aa2c2c46b805306a605542f78195175531f62a688da98f7315c461400f801e091244dc64d0c9628e444d4c79881a31c45654a8d80b22a3263bc41111ad2c161d18b0498eb232c639c3251179021e0438c718a9e236a634c46511b90eee066806682db05b4465405781b6319402c846100ae31c4006839b11a631cc634847518ea153c46282cb017a06b40e481c711b2233428883bb18dd31d6632846107d531c66388c7391ba311c6374c7198ca11841f28c6981b6319402c84610c8e190c50d864d18e231b44648c6918d531c6321864d18ca118423d88d90a2231ac637c8c918db09a44654c6b81a616a42464c698a2223640e480bd054a0b1c16588c7118a08342a7824498cf311c46d4c658812235a631c28d05a9318619288ca98bf070c4604c5d8642232a5c1c07f1705279e2a8846f0c86292c043801316bd162e2a685db0c3e18e42c5857913ce234a2c5c58b157f119446a4a738a9a2afc5394c5784ce232a4f3c8d5188e23444f38c5d18ae233262ec1c10372236427388be98af235462388d118ae22fc0db81bb18b722f462cc4b911b1315e27388d9037e22f462ac3231195314e46080e10366273c4664abf8002002c55f4c518102117c5414c4f897222f2626c8bd18972c4430e4c4986f22332623c5a7055a152c205846107d6191c32ac6550b1d218e46482ad01a610342ef88c50eff1dfc3e3c25911951dfe46d854b10c6230a207c8d7081e236a36ac5a70f8d197615c846507fa12e42a488d911ae07042c785010ca61972361c6c3115a10344ce46c38802101c45b40b5816a1b0c3bf84d709a21b5251ac313140a012c09348e1899e1354419419991c206623e3c0d314691eee3dd87c7098e1f3a622c7630eb6131c3a948fb82ae05740af88fa948303245204c438f721c2c082876698831c0c36e4c3f8d960cb261ecb151239249661e8925089a235261ec44f0892234a1f0c04f07c130b6026812c974311245d04a73856e2a0a2c6c0cd08461234539806485670acc2c64bdb83d61472272c1cf09ca063a381cbdb185a1c0a61dc417135514962928b329873094c1394c37843e2fb2619cb3501f624e259cc1d9033d24e619b8a048c1703fc305490785ca0902481cb391205238e47189390336241a615c8c30a6a233a614c2530abe171c1954c2784a60b94136826f067e18941514c21821604f40ba4bcb87ae2f2a06cc2a101b2024260ec0db1639306e1c3832a976f0fcc25f42478412091a54fc44b153d20de3958105106d1f8e3f88bb70fc520d60a484bc8db320d426a86d88dcb131c26786e498271c7c0818700981b03ec452c33f1149301e16f824f04e52ffe53285ae886f0b3c21b4b4b84462d2a552c01915492fee022809697eb08d42a04adf95be00a2532c47b14c9242e0e7890a81ab124c504403d807a03525f1c49315d124ee23d8bd891c32f8c49d88e097db0cdc55d4be3833a2382124c2b504911cb62a7872c974711445b680288bbf11bc5d1439980660e6422685df0182019a470c8e5032e238249dc19b12752f66166859a97a7008c0924bd189b206324f1c01713c52d8631786668c47082c146862293c700941ee460f8362183c098414d829a232a32cc03f13c515de2a68b610c3e19642bb472d959e021c386c00d0187004c06146c18e5a1f1c36081db0e191cb65e8872d03b21baa5e8c1df03ba1ab25e6c62504d52f0e0a1817697732db43658a0a975f149c5694ba188be122a5cec07508652b4e1fb8ad2972b013c1204b7f8b2215725bdc1090629123e03b848e96db14b41fc855e824304845024b638b9212f24c9c33b11eb094c136428f932625ec47a89f5051e25da5a7c1e906de0e2a5a1c2390a452cfe24e84be96630cd45024523866a2aea21bc523086e14e21cfc04f073d2c962a8854d13092b1e1548b9494ef014453b493388c22d8a488c2c301791a76233839b07c91a660df81388d2b032c0334685879e14fa33bc38704e5007e34e805f00ba016c00a801f16ea12fc4f485c909321a544888699067e0cdc33b8bd30d0910de21b821f04ee0a722fec4fd126509ee13d85fc9223213c19785131221290e2a88b2514860922322c005048900460a98645081a274c099801100062b1a513c07d144d0a4e1498380965f08d45bb4b23807e01e2586c53f0e7e0f0a532c2c1163d24de53285ae914b) (ReplayFast.packedGroup 6 0x34c46083790c6e188c12d88c288b718dc15c80f1117e01f422d88d908e2117c4438c7d0c6e2dc463d445f85721b1453488da88b70b5c02a8637057202a407888bf00fa021c2fb862f1436116c466845f110e034c46086670b4a236a22fc2b900aa03c445f807d010e291c25c88d118ee279a22dc2c5118e08345af845a857302a405780f1117e021c00e8099037606bc0dc88d9118223344e780d30592237444388c50972234463b85de81eb31942ef8886815302a4061cc55119902a607888bf01e6038c011835f018602a430480f508f611d446c88d309b60d2c15c40f581521824061839b01e222fc1af8c61118a03d4079802308be15242a988d1057206e404380e3004a0d2c5c184898302119c23ec4d9088a234a22fc59f018502a61cd80f1117e06e463088c500aa01f40438b290151116e25c88d0877b118c46a40c381860e6e31588d485730ae446340c391ba03c445f81b918c2231402a807d010e0b5c0548a470ca6190c1cd88d10aa2030c1f6439b81e222fc0dc84b9072b236446b850111a90b5e07980f108e211bc46c89eb11a10ae61ab8288856b155c2e54087810e184c46482ab15350abe1a988be849304e44ea869c83cb0bbc2cc4087854a0074011800f118a0adc15482af11ba23244638087017a0a1c1748a1c810f231415788c7054a008c14482b711ba11d4469847911a20e6c23d88d911aa0abc46382b5119a029c071834906a622fc26d86070c86319404341d383820c8c46641cd8a9a0adc122861f0c7215da0d6c4650572291a04fc6570c92233c04f893311a1027e1ff85170c5601a446c8463036a1224223809f139101a61ff851711b631ac232806911b9038631588d3124a117c244406983ae017c16780e118a601a2070c8db00be03844668075139d03862d485170c560de4333862d0c222df4627406983ae0b3c44380e102be273c624806881cb11e400782c11519027e26c84fe8077236c01d83a511a60e74467839511aa116c492845f11aa105c31580d31182235c28b84890c9a18f41de88c304ca23242d485b70fb500ee23b80d3118222d425c88d7117a00ec462855911ba236c07288d508ca027a072c00f054a0ab4072409f8362014c31585170b46108444d848c807700ec46a847701a62304007809f054a0aa4072ca8d1191027e45a8549097222f40d88011119a18ac5c18a27118e17bc45f403b81a6230425c88bd036222d42a480a7155100465628248801f06b416b88c511aa18ac01d89a7110e034c460800f11b2074c0ea81cf117a233445f80e5056a01f40088a2508fa1672008c00f11b2074c45e89a7110e034c33188c0801f269c443803b07fe2354056800f029601e402188cf082e236a007c8d5134e221c06988c10a2a118c31582d7118a01540d6800f117a07440e588cd117e0ad403e80a90c22027c0f2400f91aa118c4d3888701a6230401d83ff0c56004446882d7118a28f40e688cd056a003c2a483e311a6020451b4a3d934e221c16b88c5147a0aa46374a3d917e2354231862b144d269e01d86c591aa183e21288da80772354315803b08c623643078a3d110d183e46b88d50076118c46c81d5119a074c45e81c91182073c072862b0a2e05542cec09f0c1d00ee46a81ad007623042ce88cd03a207340ea88bd01ca236433188d70262180c32b85008cc7055446b459d8b3a003a04fc37918dd003e16b88c511aa18ac00781ad056a1852007c8d50c560b5c462807d013e22fc0e581cd117a003c466403b91aa18ac2ce82d7118a06b401d81c3038e221c45f88cd00fa0ad4541462b819a0344315459d8a920b5c46280b9016e236c2a6859f11b900462ce801082831004559401191aa004445e81c51182074c46c851511ae1474331840902821b122cec8d508c2004445e81cb117e01f40d682d7118a01540e288c101a2074446682b5148e190c0e988d9017202dc1ff8a750b420fac58485490b3a2372331c011117a074446688d508c2269a008c8d50cc62304068846105ae231402a81ad159623340e688bf00fa2c9c0088a470c8631941f5401185ae231415488c911aa198c460846101a200445394b2785ae31c44624acb91aa198c460846101a20b5c46282b518e2003a331c8d508c20b5c462803b0386071c44388bf119a03343314a7398da221a534c2b714e528f616b88c5035a074c0ea81c9117a23345cb88c08cbb109453442d793b228f416b4637819e032c315c8c101a6221a2ffc2ad0bfd0b5e3e388c30cba015c44380310196018c2ee8a330c56232c19288db117a18dc16b8c5f117d18ae0e381d1039a230431588bc953731744664a6988c629da4d3c8d7147a221c06988c102aa22f446581cb04c209a413388bf118a23244618209019e269a51ec8d71622057c0e288c093bf057c46b49d980ae221a32ec61311910b5e30982d68c57277c45f42d78c56237444380c9119a06b405c80b711920aac1bc8a3d0c5e0b5c2d0859a8c57221c06488cd0c2623242d286670c561f1c2f08a6b1185184e12e88ca8bff169416b458b80be02f458582c9057e231c46288c900fe083432e80cb0b162d922c7c42511a915de15b845d0b1d0896209854f159505b612f8c671191034e01d805784c2232a01dc8d711aa05b42bb88c511b6036c02c805711a211e44ec88c7055e083401d80bd1536)) (q (ReplayFast.packedGroup 6 0xadc0508a85017a231c00882bf0bb6233430d8a2b0c6a194c2ee80c311a211bc03a40c38076221c528803b110e021e53680871621028615b803b110e11741cd807511a211dc23988d511b2234c2d1842518a207340dd81c1041a22fc46688c706a60a1410488c280eb104c2eb40698076221c00782c111aa02f4315845d08f211d446888d314fa191c50d8acd0062230c12b88c500760894443405780520e741d288cf11a6105c5d0403b98de00ec46a405581ca062a01dc05711b616a406988c1007622f407b805511a201a4318865111ae10843348c5880d3034c46086670185015615484610816153c635864d0c86292c556403b855218dc46d80d3118206c401d88d108c2102c396403b81ee235c05080d3118206c4154805511b616a431b8059084229d446c803b00ea04cc23288dd139e01a44668b610c9d04ce1548055072d028606988c103620aa402a863711b6028446b842102aa226c63540f781a6230428b88d681c723242d4863708f211cc46e88d301c6083c10b88c31366231a071c47311a611dc46c847911ba18dc00280f513b2109407140f5837e07045d540e380a20204156845d14f629dc58a802b073a0852070c61311ae108c23b805d00a2003c46484b9117a2c4407085e101ea038c05e40f58c560b2416182cb119a231c46e81bd00fe06b2072c34906c9038e07188cb01ca0c9458840e598e6177419088cd146606f409b40e384b202a601880bf00cd027e15485e11496060204dcc6b11b5026645e81bd18990046443863711920b0415e82bb11ba2314463854d0bb6187c324801111a2104c5844011910e18dc46482bd118a0b0446e854d0576231c2ed861b0ca618d415f88cd0022021e002800f097223645ad85030c1a0d2426c8086802322f4588863711920af446282bf119a0b0446e854d01320042043c193117d014e007805d1222231c2ee865b017a292416588c911ba169423582b2801b31744624005804a0014468809b117e003422e846d08ce236446984e70889003646a839b00a6231400288d1015222f4043800d118206c4079400d800a234402988c518ca007404f88dd001a236453288c901a6221c6388ac6813f235400288d100a623142a8839b015222f4043809f0362230406980f480a7039416188c700fe021c15e88c90c6e02a445e8053059223340de8a471472038c07b88c1144a04cc0a68261110d03de069888701ca0af44648637015222f416488cd037a0b0c463807f010e038c5888a2481cb02a445e808701c60e6c07b88dd01ca17640de8a9a81ef235407b8887000a1dfc46840f7800a05b4468400d826a231400680a9117a06fc04d88bf010e038c1cd85d900fe231c1a98a5c801b0034054809b117e03dc196400d800a234407180a9117a1a643018649026a23140df808704ba04e446483e50c6e00342ec413984c2236c2098886826b0e6c09a40e5813622fc012802300fe020446380e511a504d605488bd037e0014468808701e731c404f40e588ea0a240c48444813f2b3c38683ec813705ec05482ff10c9015e02b88c480cb0d4c4634005815222f404380e3000a117423b847311b2234c46a81bf010218ac2ec400591aa009400283fd0a9202a445e80870c56027c46c88d70076221c07281351622108c464860113a6026c50d85e3118a1914032403b81a600ec0aa88c081cb235c054813513a62c4421185e301c1027e3158025000a0ff42a4849d015222f404380e3037e118c2ec807d0d1222fc46280f70569001605483ff0272274c2f1809f110e0014462809b11922c44070c63714d9026e0078167057a292455f80f2800b027c443813913a6178c3008a1b07fe021c0c080051192026c0b3409f8272180c32883ff01a610a446088d5119e235c28b80e1013e23240b380e518d100161ff8087000a019a0c0c695000b00141214139815222f409c81b11182034c4438135815222f40718b11026904e605488bd01c604e20b3c0a9117a014c04380e302ce0afc15d88cd118e06f403f8a150736291a0b3c0a9117a021c071801d001e02f454680bf01be235444388c102a606c40988a2513a600042f1860f00c9057e30988c481e723742ac81e48153021c071802501e222fc03e80a9057203cc46e82c1059a0b1c16588c9119a231c4628637069601540af88d10972236459088d309b611a4514415f815203cc46e82cb118a0b1c463820d010e057c638824482bf02a407988dd0596231402a80f1117e0b3446682c7118e0d2c16088c90c6e0ae405d807d010e038c0128617149618142448a4681e702a40af88c905760af446388c502ce185c07985490bb503ce054815f11920af446280f1117e0afc46682bb118e0d2c079835d11b615343d5416781e222fc054815f11920afc46682bb118e0d2c15e88c5041a0ae405d808701c600942f48605050206042bc847c82bf059c468845b118a117c443805101e222fc05482c9119a0b0c4638637057202ec057807d010e038c012800f04a20b5c1fe85f7148e0ac409e83ff0c5e17840ca88d714da11c40af837703fa23020b3c45b118a117c443805101e222fc05482c9119a0b0c4638637057202bc03e808701c6003c23785f7056218bc0ca847106ee0de44608167119511c631b85ff11b5117e07888bf0152116c46282c9119a0b0c463834b119a) (ReplayFast.packedGroup 6 0x1a6c018c2f304a60cac1978b6d028e2ae41f88ae28057168417985cd10aa1a6c50e802b00621fbc19b85cd10aa1a6c1fb82530656157c4e78be080631b8426b85d480570bcc0a1833914162bb42ac89cf0981004e1188bec80230bcc291800f866a295c1c6400d804a006c092400b8dca1b62004c1cf0325001e0a7800711fa057444c400782ae054444740058d86106445940038ff2200c3fd880c800300140af88cb0002001c45e803b110e00244608153000602fc00588c314d6177451980a3026d002e00082a904c62322004c00301be0016464800105562334154800c8003000400288c5014a001c45e8003017e00ec6258886800b029400388bd000602fc01d88870f8e230c0028b0f1182054c5104005800a234401d888708c6015a002c46111a9000600088c518ba0012000c00b000a001c45e8003017e00ec4438051001e0ddc00085dd0bc6004430888c10362290432f807d0345000600180bf0076221c031801300020022008c3851195003e0028007117a000c057800f002200240db88bf0026177451583750cca0192009c003000e22f40d888c1161e02fc01d88870c1e29b2004c0091192001c45e803b099a221a008c007117a000c05f803b110e027430e4009800e22f400180bf0076221c06f8b731181001600388bd119a06f400180bf015600ec443800500222314009807f0102002446388d3042e00ac467839f118600c458788c102a6288a018c0090002001c45e80310bba28cc3c040318076221c00180bf0c1e019a015c0130012000400388bd037a000c05f803b110e00ac46480df11aa230420c81530bf500ae009807d117e0204469807f118e002400388bd037a000c01d8887000a003c0158b0f1182054c1bc813103c218040ca861900a900ae00180bf0076221c20c802b0bca179c317865111b616a424582d5088e0a2c5cf402b807602ec4434013800e22f40de8003017e00ec44380510cbe177446a80130176233a009c007117a06f401d8887000602fc055800511960c7400988c30062183c53b4013841e2c12008c007117a23340de8003017e00ec4438a6f001700ec4438b11000f000c01d8887000e037c46089df165200445158003000e235405f803b110e318446282eb05c6199400988c705f6002c15b88dd13ee172c63c84b711a1002e63088c5002228ac33288c70006001c17580131652037c46080bf0076221c0288a710486230c00582630cbe2e6c0d782ae802731844628011145619944638003000e0a1446189f310822332008c5dd0006001c06f88c111aa02fc01d888711ae108c4e2400791ae00ec4438007084e236a003c00711a212e446c88d70076221c4648c61118a027c32688d508c6144404d40079192318446282a9000e177431f8a2b081e31c4122801307cd001e01d8887119231844628003017e02ac002800711b212d446b84110152019c46180330142084c58288ce800f0aa401d8887000611b400881b511822c3c63280750302001c2f8861e8023000c05f80f2800700ac46880c3000611dc04388d88007029c46680c300a600ac468805f0076221c0078003117a06fc46c89cf01322372001c8d500a600ac4688003118a004401d88870972235c46c84230a22027c326809a814f030c01580a711a1030e46a80530022000c46282a90076221c31b80c3119e00cc20c80bb14ee17740058a668187034c46388d500a600ac468805f0022000c46282a90076221c31b8051001e0e740618a470102234c2398b0b017a233416388dd0caa000c4628c7d0d41030e06988c711aa00ac468805f0022003c06180e107fa2c2c05e88cd058e1952070c0110006231415486370076221c02880530056234423988d3010217e432b84770729034e02980110006231431b8a30818700ec4438011000623141ff809e817700cc20c83ba814f06f40e08c5a81430c7c46540998b16236a029c8d5077a23640088003118a0aa431b803b110e014c04c88cd0056234402f8465139e2372029c02b11a212e41de88d8805723540088003118a0aa401d88870c6e10342308c710bad000e00882cf0076221c00182cb11ba2354015886311a100ae01580030596237400888d50592233416188c7054a18dc01d888711b61094050825111860f8c029402b80060b2c46e801111aa169c23282c3118e01fc16488cd054a017431b803b110e0ffc05088c3041e319c46888db0056015e07088d8805700ec4438051000a070432e865f0056192c02b40a180fe0144018828d0416019c2ee85e5149a18bc13f8a5f01420b4c1b185870cbd014e10780110076221c00182c3118e0b2c46e80bb00ba0014469857900a62b24467804f00520e7446884130a960944400400380062352043c0871195000e02e8011059e00ec443800f11b6109405e80e311a2311c46e847b08ea236446980f518ea092434e80030c92179c03a40a1854e318a043c1d3037e22f2008c011119101d620683ba8023236c0af8011001e15342a788dd11a20b041ac40118076221c008805d00be0e6c46288d10826232c13188c3041200c403385dd0c7e28ac12280a707d501a61238031143d004603488dd0076221c0078075018623142b080a1150a02f44638011057e176c466861b145618d432985dd010e00ec2c788868187094c03ac15f00d2237401d8887001e)))) (q (q (q (ReplayFast.packedGroup 6 0xb564e8823700260bec129832f02ea007c0c283a70abd0b4e1798b31059a03a41974053846e014a166c0fd0a450b2e0fd8a0e81d703ac09342c9868e2422123c505048d0b1e1708bcd179d0b163ff80e7101d0b0e5f48332857f0a4c0d2414f8926053a15ec49305610aee05782cb00f209ba15cc0af13990ade15b82b90896112447642b992fe113c47742b791e22624226898085032b5c199420585d6081200ac0150501096600a825884ff005413f427d802a09f2130c01504c1057e00a815e839b00540e641b1802a06c20e1c0150385054e00a815281eb005407a42b3802a2a42072c01501c9029e00a80a6830b00540c242b1802a1a4a070c01501c1015600a8054855f00545dc42ad802a2c12155c01510c10aa600a8a16840b005454941e7802a2e8a03ec01500f9064e00a81e682a3005417b412b802a1b2a07ec01507e102f600a8b1e8167005451740ab802a0ba2049c015017900a600a8028811f005424a408d894a0c2202fc08d0541017621b85aa80b72b6c2e840598fce03f43fe401f802a1ca200ec015023a0be200ac01513d2017c154801f003a0164095401f80be007c10282e1016602ac00e801500b6017404984f50325017627d801e80b7017c102805d00b60e24155401f80be007c02cc34116d1007e00a801d0552049402f801f0cf20cec02d8059000d007e4f481510552081402f82e10cd60abc00a801d024a02ac04786750cde2cd4000801f010a13cc339415193d2081402f8015003a0aa4092805b00b219bc00382ad07120542157c015003a0aa4092820500be0b84340866d055a133c4f4867e855b017c02d8059000e0e240ac42ab870e0cc2102c05d00b209cc19d805e82a323ec0aa815080bf017c02e805b162e081402c805f0c5210cc347415180b6016447d889702a22232102c05f00b210cc3488b6b0b9a174c1548671040a133c278868a840b0aa431480b30156017c02e801f0cf6081426a894512b6153c4b242a9867e017c02e805b172612fa105c2c5036d046e08d8a04833b0bfc10541979206238c0ce819711bd064e2778192835702140004193835600840c942a7854e13dc5bb83dc854f2ddc1ef42558852010c12a8079008610a4125839d04a617b424e88b515d109561ce84290086016405886cb07fa09542ab827e854b101461d4285934226bc20089b6850312fc5ba85c904ff144c56f427d836212c212cc4a104b1098654c849b0e75096624f802884a3071c101424981de2e32106c20d0da9074e0e98310848f126425e42458006263a121c991164a25aa118c84b099221a2113c47504f908960e7818e842f01dc5e1420b82860cfc196415582aa222a0fac375057e16d20f2c70318821c8407f878483c3051c07c41d3916a2dd20e1c6cb0385073611382330051072e4f88c2c838728b461f41bf837e304c08080ff0f0506fe36d86ab020a1ad20dec5c70ab906ee17884e08373087c2f941b78b92165a0dac5c70b92086452e8a790ab906c608581190051021e17f8086835f0aa458340a5868e029203dc1b900f5050623081408057143c015416382c619620d3c33d169d02760d3809c835b072c5094195842227020c6c2ff109d062e23d85f483030adc5214175802e28ea0b6c1511141059e17e89fc82bf012c501415d8b220fd460c4005800a1b0c2088409080622aa002c00502ba107420a88b082bb265421188a8800b00144cb4153823e043c0c2414f8ba216e42de853706120ec407d84b0829b0fdc06a413982320f44258413788f6166a09ac3f717f104ce4f68b46800b00144d5413185c2300208bc881110a161444140f7846a2ddc54b837e81eb2ffc2db40f386d20bec57640f1890214e2073c5710ade2042072c5c705fe0bf41e1853e801b003429889f900320492071c3cb0a8d038625e84bb028e2c6a069c0190046049a061c0d7012902ee2038a8b0d3902a61258a0a814f03bc5f840a583ea2832051c33f049e0db43e040a1952e23dc1aa409f81d6063204ec0eb0386063204dc04501210266360820112a101561298a0b0f82050c4d285c90b8e12f425f884108ee07541fc80bd10c20afc035805504d5000e001856b013215cc2b6886a813315ac43985330ad61d7a043c369182a03c452a407d961a1cfc50b83c30fe501d609f8bdc80cf0b9c2db40658a86171c18c40638a46012c598405385e60ce408b831680a30bcc19c8aec805700ac2e6869b10a2215402886e10286094c4e1833f15d212fc50583310a0e0fe4365806b00aa05dc517826a80a301442e688550b9e014c42987ef0ae6175202bc52d0d2d0156025804102e9014e2e6857b10a900c61798339141500ae2e685bd10a22154015878b0062215c0298c0b16ed014e3c588530b9a215434d825316da014c2b987ef07ee11442af8c0315f1014e59b803b97aa1d52018c8590b9a2154129803100760cfc37085d500a3133c2788830807721642e6885504a600ec2af8c290b8a24ec25d403b8b9a215412980310076214c2dc83f70fde13c441883b70a6d00ee2e6885504a61a6c2938b6716da00ec365823b04e2010c2a1403b8b9a21541fb87ef14161b8426b898e8063173442a856f0aea214c07387ee80570bcc015803110b215bc429833715b100c62e688550d36164c2c88337006100ae19b85cd10aa00ac42c85910b26) (ReplayFast.packedGroup 6 0x85c12b806d0b6504e6005804114220cfc03b807d027609d409c8216833b01045d7800a827f174c1be8776814b07541814071867a0dbc09f83308083002c3f08041014a0674508825100e209b436688070fee1734573425180161cfc05a80c514b2023c57a8028833b002c0208a1104a2031452c812b033909b62b6873110be301441242518016010405283a102862ba450480b9116a091e1ce853e83e314fc5588540831303a4092804b031101b615c882100da167a0f6c047053d0706062853f0b8a14ac13e41898a8e15041eb82a8814b0104005873f152a02940a3817380520aa41e3853e814b2a5439f80b9002a14fc1ce80a4827320741778250820314ac0d840b98a52074a052c5eb0b5d01c63e5856d0f5d01be058806d8172080a020c00b168e2ddc027852700822d1c5bb804f078e04ac0278527045609fa020c041018a015e24982aa80830f6c1d08b6d00ae0fe403884ba807b27e40f6400b801613c400584f504da002c052813917aa01040f584f3020200f403682f3066e01bc1af81e7065904063da87070d76133c08084a9092213a43de406d8cfa04a40008173031201b438e874f010a204a0c4c3ad0dfd05ce35486cf010a1aba01ecb45007a10d2020c00b09ea05cc2b28139008220fc0208565014a002c5ea84f303d61cc43ae86ef104a07640808b5682e7159409c826d00821edc384826d0082159400581eb09e61af43d884cf020212b209cc13902e615b43ff4173808221bc09cc573008215943f2800b027205cc3b8811512721b2407d8a5b031105ce2b980410aca002c27987d7077201b4364833f028607c45d280fb02e504e62b980410aca1f94005870f02721dc400988010e8e13cc3eb8291031313a43f541398ae601042b2800b00da1b240a184f3048e1f5c61887ea813327e43df400b8016217404c85cd001604e457386ec8273002c13680990ada1ffc09c80990ada002c02080a503820bec16287f110660abc37182d50f1a0cdc4e888ff00260bac11b822901f628d413f8a5b0312213216ac06d10650b1600582e9058a238416a42eb802600820c4c2fb0312051c1ad832f13ee305a174c1c1013215b40058041014a0abc3ff41c1813215b4005826d014a0b1447087e303821b8c16ac4c70dad0b1611e809883cf051c51a41c1867e01dc6038192833b04e4140409980160104437400b84da01042b2819d00161bbc42f84d50382079c3cb8337024202620f3c0410aca067400581c10dde217c26a84f90c161cc20e0c85f0dde135441f83d30f2e0cdc59d88fe80171594020885f033a079c2b2826d0082002c37787cb0f5613540ef856504da01043e5869f0d4202942d084f7092620941be851b0a3207041b1836108c6121427e8797036a18540708337049625a2005c19d0aca010400586ef107e0f4c6198796833b079c02080a5033a0abe17d833f15da27fc1f9818b1042308a0cec0a5067e079c03b8c0704da064e03b833f028604e44528bc30f0e01440ce8abd097e0fcc57281931859079e02081e685032f8c06a83a7116909ce547859e84db284405241e78aca15cc40340ad815a02c428641bd82fa125a0dac3d1086a00fc25841a785060a720c5c37106e6024a0c2c12305d1047e2e284b30ab501c62ac8555097e05241938183149d01be1bd82cf0b6d019e43685b6808302941298b6d00de0cec17682d300ce09b461c804102560cbc0da8aa080df02940378071023e0c72038c071034d047e0528185023e01bc05280710632135416a411f823e01bc162411f814a047c0c2c07100de0b54278806d05f1047e129818b0ac206f4052807100de0c1418c82d507a6077c17c811f09720a0208fc2530ac20fec2ae85c516da12f441a81470566061409b8af1023e057c0b1826e836b171425b855e83170294037807104a60c6416a83d303be0be40f381b509d6062a0dac25305f606d42758a4f172207240e7893d128a2554306894683cf0294037807105aa0f4c17c81e70926154c25d41e780de029403882d507a60be427c8b63063e026209bc04f104d01be052825307ee173c09b8b990b2601bc0f38b9d0125079e284850b031501be56985c504a604dc1fb8bd70eda079c159806f05d501c61298143067e137c15787c100e230940de806b0b2609c43c3804b02dd069e1298272826f16441fa856080e30cec1768c391326010412982d7026e069c038818506da2dfc049427385e60cdc139431d8eea15cc3ca431990ba15cc3fb42f98fd215cc41e42d58dda15cc36642c58f5e15cc3e4427385aa0cac197884103a229843b54137867e094c5448c29066206f423c813f0b26024c15980711871029609b82c50ade159443f40a38676050c03b80a3014a2f0c0f482f88273124c19f807701aa13e45f18c2102722f0c1f983ef00520ae405e824b04e50c5e1e08028858b0c5c1624055867e0152162c1370ae60b1218bcad30b8a094c1fb8b9915ee300c158431185f60da45f58c1483832adc28c851b07020df40e084630c4d07ae0a1833f00ee2f0c0fc81f703d60be41278331134a298413942f981260fcc4ff413790ea15a443781370aea0b1217bca3501a6051c00a413787ee094c1178ad30b9e114457b8be1005204dc03782c105d710c4027826e85d3044401442e786d20e3a16bc2ff15b905fe1b4833b02fd)) (q (ReplayFast.packedGroup 6 0x306a00fc11106820e4c00882370452099401483c1003d048616682ad003d03f626786ea817f1d8c39e821d16ae20b2031c3b9108d007e1f7843080230d0400883770242148c598806305e6099412d89d7071600c4197835f06d2189403c81471052004c11480b1017e007c15689f501fa2a8c1d38b590006057c0a0822b12ee25c44d8897b038208320a0c16902821004320823b101617a44bc897512fa23e413d81ae82d325bc4cd81811345057e4dc8973136a06044d641218eae00444eb824d02d20c6a08ac3a7097d00460af84f5022a004417980631662148c1a0875705da09b4194820e822b2d0c03182f302be0d040908aaf0a46045400e80fd074e0722065c0cb006507262ca80b500060014138415f86820bcc0af81c903f60cbc484825309e2010405d41fb871a0e4c0fd890906521daa0e4c1c9070e00420e4c15f068213c45e182f30a46079c12b832e82eb09e4382415f8392018c598852302be0d04414822902ea026405d805102860dbc05384ed060505d627b815f8682057c17983a700c6148c4148013045207242f688b5093a05d425e42078b2a0aaa0afc0630a4608a40af81430029057e414815f06820724001806316620944103426d8cee0caa128cb3102220bcc414815f00260fa42918a7f0452087c1a08251055a09b2155c23b1321057e176815e840f0bcc17b415f8682057c2918b3100c60bcc0a1820e82bf0d041c68393038e276c2918b3100c60bcc1078207028e124c5aa815f075213ac522420f865e083c00a80a7074e0ad443e42a18a5217aa147c3e9154e08f6147823d084e106c21088aa8523249461e891a851f08f4147841d082a22e2147c8af0846267a141c02507bd093660e824c847b08f41418417083222ea141c8b7083e26da139c80d0fba120c3fa4271847626ea137c26f0a9a153c4c3426f92ce152c4b6426d931a260c22788f284a31f6c3eb8afd0fa909364eb831a847b26844ce8425115905a61a18169140907ce0f9894e824f009400d812683ff02bc05b81fe805f00bc016800084772784407422b936226a42bc8976843b1be443481db0e79082e13c8750840711fc41541f38832252a0b4c169165507c625385bf0a6d015e154805683db173408e40e585ca094c07282a283d703ec57941a7804e0b940e681a6807b00f4093412382462ff45d887c28173149c05c41d186a2082a0e0c28b051d02ee1798a34806700cc05d41238e0e1aa40ef872681f3048c15e40db85460a8416c8288814703e41798253066e0cac19781c106da0bb43ab8c3901b6028c55c41c181f20bcc19b825306560cbc0e881c1156a0dd20cec4cb09ae1b7207cc2f304a60cdc50580f9033a072619b825316da0b4a0cec337033a070607e89d0833b0bcc19b825306560cbc0e88a611082067407ec2f3066e094c1978147075e03f20cec33706362c8c13540f9833a2b4c297822f01f20bcc19b8253065e050c0f341a9801617520cec2f304a60cdc19585cf127604d20c9c00b0ba1062616e8383185d05e61268283043905de24c8505183d057617082c8827b0fdc2298451077e0f34014813d04c105461e78bba81d305e40748176828b20f426786ec827f20fc26786ee823b20fc263885e803b047411b822900390476189831b023a054200ec01d02a20c5209dc1ed053903de06b829e81cb189413740a38b220fec2b0407d84b6099c197407584ea0c84137406587ae0f240958b5515ea0aa2020c025093a2bd2005c00b0082028c1e780750472019203ac493079e2bcc2a3853f09e213e42e381c1031203da020c00b008201f403a80e50ad220a43cb413786760b840f940758016010403e80e50ad201d409b84cf107d04de03a80e50ad2002c020807d07a620fa03ac00b008201f4072856900ea1bba072c00b00ea010403e887f047a1bdc267884880eb050c19f800b00ea08ec11580a303d601dc4528177014e005425e8bb707de0724095850d030614f421a40a38016010403e80e480eb050c19f813703d601dc05188a5027209c40bb824f01be064c03a81a90405039607285690aea201a09bc14300161504020807d01710396407856d10fd01f629382530af62b4c5b38b6d07f61efc03e813301ca166a099c23b045600a2072c2c115de04dc15d407d84a62d9c1fd857b067e2f643e0406d893a051c25f40658a860194294852b03090106005804100da16dc03e80e514c604cc24e8147097a141c49b413385de01f45bb815d04a6098c099809280db01b4278804080db002c0208a630b5e01b427983a104e504ce0a2832e80db2d1c09983c70a4e13cc0f840418082002c03e81470082002c03683cf0a8e01f400b873f011e039407bca53014b13ac05284bc80db0104005807d01ee01b209cc077067e09d207bc2e50b6603dc23c847b17ad03e600e893880db01b400580411422067403e80170e7e03940a3849d004203e427780e1097e0c0c1f980b703aa167c199825d0b6503e6072807d028e0cb401280170386127439f89e501c101b6005882900da04e4020800b00fa051c24e84bf07e612f4508819d01ca04a407c81cf056604ec1af8333049e286209dc7bb0d820df209cc041001601f40a3806d1422067407281390a8e0ec42e985bb0b9a129c41f413994a60d7c360813e80db04e4020800b14220674072833f09be) (ReplayFast.packedGroup 6 0x243c48b891908da08242a78aaa800f147427a85b705de0bb40fe81c7038a2f5427984f1025204840698429012a001c12e8b890979048627a84f109e614742db886d0242060c1328433073a0f84508826303fa07140e3881c83072f6c2db886d058200d61ac89fe805b00b401a8892824304842db416d801e1e5c2e6819282b700645e9415984061d0206bc9bf0ba1011e06b80468027013c00940fd9022028c07e405d8b0a01720aac15911f605540b6815b112d055647d8155111903f63f480fd16de1fba07ec7ff01fa1f7a09dc017050504ae17f89fa81ef04ac13f40e3870e022a047c5c51796023a045c0f7027501ae11a80e305c2022c16381f304d602a4035408b9766022c098824b049e06ac14482a905f6060c18841fb81aa0fbc0d841d183a20a7a0f0c2770e6d06ae0988087051105ce17f81e080d701ac0b94095812a1ac2080c1170b2a24c204ac6d1025206fc04a81ab0d5503163428af3018a04020c6c8831072137444041338a4e15ec129855f08f204cc0fd82048267094c293818d0abe23d41238132841b14fc2a0804f04fd04461e383d5025503e608880f884171cd4082884284071d4408286fa83f70dbc0a48330816b02d402c83d9028226720f9c2ff15c1077e5ac844281bb0a7c151821101b901c603b800f04a6077c61c818700e208141fa8451172a10ba0f6c82d0772212a0a0c14110ce080c40641e9843203620d3c1a70051044e0258240820f0f4457840a78286229408381130052029c1f784be81530bf405441e788f616ca0f0c49d03c1047e0a183f715322ed424c8abd1722047a0efc25305ae08bc0e68186829f0a7452e826a815702ac399412f87622bc2069c00f01a613c4032800b021204ba069c00b02120194069810900ca1cba069c83d01a61e5209ac00b17cd026e04d80da8213003c08481350016053c3be4135801e04243be800b026a2f9c0828816826b1c645a886fd0e2a10fc5f34109801e002c08481e700b60ed43ba85d10b7617343cb84eb026a1e2c27e89c70f350426005810900162f9c02d80fb03bd079e005814e83bf03f445281e48213042402d40e183d203820e4c34705c22d020c3c253030d0616111808511d504b616b812c829b14bc0a640a5892602920bcc00f154105361808178825f21742ea85d109a213542e687ff0dda0534437410987721e1207ec3b9076a1fa2032cb7700ca046c07e812e80cb019427c80fd00161dbc2ea40fd89ea019204dc045013501960ef8185001e002c0328af301f62f9c3b04065801e002c07e806515e203ec08481c883bf13c40c241c997ce1dd20cec49304f90616007800b0ba21734398879701a620fa0afc33d03de085a097c1a903da064a032c49300c9049e1eb83c900ad03f65f180d5028622d405c83c90a8903ae1b4833b071903862498143060503761b48a3e81a704145f340bf81ba0a8a055c4c701f9028605080ab0b65026e06c809b015e0a2205dc2c306ad028e0ce87e9099e1b3204fc721099e1ab2029c3a3007b084c560401d83fe0e42007c0a3001d004e02480da801f0074009823f003a2fb411482f5066e2814009800f09da027a00ec00f09f60cdc00e882917da014c1798337062a08dc01e401d89ee003e19b800f17da087c41484f901d602ec00e83ef0d46061205dc0590309003e19b800f05ea274447f812f045208e411b80bb04b209fc4f78531074e02fc07040bb866e003c4e8822911fe0bd4097809e80a3096c198400f866e057c05d82f3001e282c10b8051049e1e1a05dc337127202fc00780d3024e02ea0afc0eb105202fc02c8c370309046e1e78546817f0cdc08d801301d6281407d84f1017d01660af8058830b061443b406380c620aa0c2c53b1632148443c416f954a0e8c29840ef8052029c5fb40eb905203ba070ca0901d5014e114800f00a200c40a1824f04b61e1c0b7809905e6003c02980510286279413f80a700520ea426140bb940a0bcc07080ba824714e409140ef81de0cdc0d481c917da2814114811105e60614156821f00160bcc2788b55074e147c29c842b0d8d072619b811b01df028c0d481c9001603ba0e4c05305e60cdc01881430392092c00a83a7005107261798b7a81df2e2c09f40e1802e03bc0a38af501c20cb40e189e48213175426b84d10dd502de08481c903be1caa04fc871016e027a0e4c6bf02121c2a05bc0b7050e0eaa0e0c8090fba10e43f6401f803e1aaa0d7c2650b6d0606421820b0f4501762b1805c82d306044028169133e10244cc4181850a0a944ce840b132d05a620a84031359036606c829c82bf057c41d83b3076e208a0afc3b5076e20520a0c48704e5048613284348213076c0ec87c4803f1ba40ee86be802307cc44e400f801e00441a08a0502122fb417980770241003e598800f09ea003c279834102be02ec008800f17da0c3c0f3814106da0dbc165809304722a7400f415f89e2003a0a0c38d021b095c198401f87e610aa007cb31142200442918229046e007c086800f06da050411c830f02be14c41f783a30855057e2918229046e0c3c13f414187ee2b4c12985610a5a08542cd400f8a460c3c007412184520484008401f8a460c3c11c8341003e02ec0f3832f04a6026200fc523046e08a40088493003e276c0a0836f01c213ac28641418682148c187838d04ae))) (q (q (ReplayFast.packedGroup 6 0xb1a008c01115e200142a4801309e2124c27b84f91606080406982a7003e012402180e504a60504060896112c6227c4a08943084e01a2002c4f7000a13e40698810800b0104009849316aa05bc27c8005074e0142002c01316aa010424984f9000a01e400d8050802301040098493002200d400c801b008a0a8c06d87790a62017c15a83fb06660b8c0c54035809a004403c803500de0104014810f047a1ffc27b80d301b213ac40481c117dd01be008801316aa013429781d280bf0044346404d8026004407a4033819200ca01ac013092612fc25e839d116a124c5aa82b102a6024a008c0410026124c0a38011009a0e8c1ee80290432017c007806e802313e4249801109ee00d404d4011802613e42788149028e022c55d8163024a01141518a8109ee13ac17380d303be007c4a5889d127e254c472894d00220252045c325064613ac05d4087828e0272020c15114b2004c5aa852909262cb4020805680df024c09240518a6200f401ac01903d1004e03782fd05f600d4009814309f213dc19f8bc3022a026c028826503a1004e27c803505e60bfc17e82fb0026049201acaf109d613e4278808b05fa0bfc01a8029073a0f142498091015a12ea01ac49301160bf417f8029073a12fc18f832701320f0401a8b6d0006091404389850812263201ac2fd05f600d204cc2fd05f60b6c1728195053d022e17e82fb002713dc00d84f9002606745788633013501be278806e810f000c103406f810e13dc17d84f904020ae40378be3036e02f4045408789ee0bec19d84eb09f203840ff81b701c62b52028c26700a101e631280bf00f101d61e08af0802f13c40a382ff09262cfc25e84eb08ee005c02082b5171e0cca00bc493028e02da00ac147093a2a6404c8147002e008c03a8429002901d604980e9002e008c01280f7114a003c17f849d165a051c28f83cb01a612f41e78075076206fc04385050002165408b8101112a24040ab8168810f06fc10081550d6e2e9436d407581be024c0b9849d028e12f40e7801700462cfc0b28429010e0894088807501d213b454e4075840a01d2088c14701df0bfc52a40df812612740a382ff15e62d5454c89f8816f2a64095401f816e007a049c093001e12bc0944093804600940d8809313e204ec06f8b770081037e00b80230221024e04980df01d314f43df40df828e008c00b82610131024e19f82ff028e0cb40f98025002e070c0118b3f01de11dc12a81d501d2024c06f82748223044429e827e82d31b443798b330dbd05961f980148013002426041218242278a0b0c21f00c90336007879c818f0bec0c48ad08183030406680c71111030644f80c111cd013e02781788267040c5d24071867a01c2090c4f70275045627b89ca821b002c06b40fd867e061a054c33f015103ce19e80f281eb126c08a40a589e20292075c2e101d5037607f82be8003000428e85b70a0e142415940bb85f602ea000c0f5000216ba044c26f048500de1688279001616ac14a85d10b5a161c2c485b90b7a2e1c2c08297069e00dc04440c389e613d4069409d801e049204ac535073101ee19d813280cf002c5a5406181ba0e3201cc23500c900d611a80da805f0d7c0bd8aea805b0c1c18685c101f604bc29d402786762bea003cbc90af90006007809500f6018428e84f309ea00d40698047035e13a4278850f14c6019c2db8001000e009c0498479005e092425d402789ea13c45ed812904c62452003c4750d0610f429f80270036241a000c4e909e6000423a8440800300d4003800b0001001e04a807b000e11e40168b47054214fa016c06714c613cc27484f101262f6c07e40018a3a13cc27884f509d2001c01a80d3035e011c03d8061012a16dc2d0850f000204a45c6816b02c202740fc8bdb01da0a6c0fa810c800300044908291125224b4449802d12461f4c3ec843b0072163204ac07b00c2147427984f5006a034c0238007035e13a427885a10a1e072c027822707b600041ce802f0016248c494892d112600b4230844b0b1a133c3e8402f800224bc4958891124e17f40178a9e80f7001c27a84f3006a034c0d784f100f6013c147407b89e613d401a80d3035e08f2030c4f1000e1dd43f484f5020a1c4a01ac00709d213d427884f300c214cc02c807b006a1c6c40c8bdf102900d603d84f109e6001c030853300b200d410f84f5018602545bc820a818702545a984aa812b2c64421407b80c213a427884f30f121dec3c1807b092212aa030c03509ea13cc28e81d700c21e4c380877b00f62d5c11a874080f713cc3bd84f10f06001c3b983b309d21e2424884f50e021e6c21c8c35092d0186278800709ea13cc030807b1096041438d83b30e2101ee5e2803480c300d427484f509e201844178723020a2f12030c4f1006a13d4279851d03ae160c5e281bf03f2310c425810509221c6c1058439092e0e041be857f00f6115201ac007006a151c2a08b77150e2f8201ac4f509e614742db82e50186001c27883d909d2016401a847913920acc5ed8129037e248448f891d052210843ee403582d2151c3b987fd0fba1c443a480590309001e28e800703ee2f6c2db82df0069001e27a851d000e16dc17782ed086a07f40b2825f04d2071c198400789ea13c409484f30242034c1ff85b7059e001c219806104be09a40df89130c76) (ReplayFast.packedGroup 6 0x74013805b09f602ec0568525010103462648ba6819b281c0d2807380de0214039400989ea003c00480bd80aa02460828066801313c427a800f03ca057422c84f109ea003c0f2815d0122017c06682cf00da02f40cd8008817b13d400784f103ca057405e893500b5002605e8009052d033600784f109ea0b240f24035898a00d2065c4d9031d032626c8190803b13bc00e40c589d60072017cbad005e2802051c00f00a9028605082230145030e23f8034813f0c1c02a4005800a0df404f404d867e00da004c009009903060048836817f002443b404580120112021c009008500c6004803080670024019401b8012006a00fc009003d00160048004817b00240ac40bb8012220205bc009031902d600481ec8167002405a40b180122f1a057c0090281018e0048062815b002408b40ab8012310a053c0090f89028e004874c814300243bd409f80121eca04ec0090e55026e00487388133002437d409580121d9a049c0090ec902460048782811f00243a8408d80121d62045c00910cd022600487ce810f00244424081801220b203fc0090f5901f6004886880f30024425407380121e82037c0090e8901b600487a280d30024382406780121cf2032c0090e810186004870080bf002438f405b8012220a02cc0090ec50156004879e80a70b9409c40518152029a027c3b3006901360ac81810f3204140ba820a8097076406e404985262f92023c009108d002e17d800b165901163cf84a3020608c45d340438f3e0bc43d64017802e2eea020c3b7006900fe359802f167100f6111802c8077002402c403980121f3201bc0090df100d6004881080672cbc09881e1110100c63d482230ec9009e018802712162cbc17281e7014100c62e38bf4804f170c17d820d0a5217145dd82e5046a0a8c02481a7028e12f200bc3b11821004e00487b88017023c116814c8013002427880348013004c0c985cd0b7a16e400585d5001220fc0b68031007221ba004c0090016175400b80550145005e117801701860fdc009806d0399005e00585d50f1e123c0554013801617540c985cd002600ec005850f0012064c2e685bd0baa009c019887f0f961a7c09f883f0eba21ec58984e3170e26f40a58bc10b1206cc23280d1002d00ce00580d7043e064c2de8309001216e42ea803300aa01940a28b4d0a6e12943a94033801200ec00585d51092133c02a86f6804f00ec066800b001200cc00787690d0e1e6c58984e3170e26f401b85890366119406883670c32009a019c00f0e8500c6046853680271e3c08e8c45175e004c373803c801300c419e8009001617540c985cd0f1e047c08e40318012002c05585d480130cec00581930b9a1754018813f014605dc00e83f700862b4427a8033013e05f4007812903ca0024482403183f20cf40a184f5167a2f0c01f8041006204b2021c15d0016064c2e685d5027e010c0bf80328087002c0c985cd0baa04fc2dd8137014605dc00e8043099e211439081bd09e6205a021c6f50d5a06f427986d280832f0c12d80c28077000401ac00b0baa00ec032821f006a1344007810d0f2100d601d80350326173400585d50086217c26a8040808700ec032821f175e003c086877480831bbc0628806807700d4001800b0baa064c2e6803d09a2010401d875d002621ba020c7ff00261d2a01ec85d00261d6a01dc3f708a201b424981b5062e1bc201ac00b0baa064c2e6878f0156123c08e40338f4a133c35c402b8426013c08984b0802f005c0f14027802e17da00fc3d9028201644c0401d90b6007c00e8755004e019c429402780561c9401387ef02c22efc41881eb02c20c32015c00b006600ac2e8403390a22fcc039401d803a00e4429401d803a000c418402790b606a442d84cb09a220c42788850803b216c00e800b001e1e2c5a5803a803b003c42d88590ade128c00e805b077213ec40d401f801e1e2a00ec8310e4a1e2c082813510b5006e3bd8701010a1d0200bc6a50d4e005c2dc8192802f020403f8580801306b403680088027004c27b810909f2004e0058b4b001e1e445f9878480230dac00e40058e361ecc0ee881e8007000c0098041000a004400b84930426014c54c81470559005e57884f900962d5400f8493010e2a62006c00b001a2202001c4f90005003643b85671021000e00b8011000a0104009849300362d54109803d00a6303c1d484f1040200d4007800d09ee13ac0018265163a189403e825b015e02c45f485b7056e16640cc80890e2d000e100803300060b94013403392a6229c4c2898b0066260a01ac01b0022124c0098041000a005c02984f116aa00f41d48213181e147c1338201043e098c013812312be228c4ac895d01962522013c5b70005006e00284f70035005e002823309ee010400884f9004e005c04e40278926004c581804107ba2bc200dc02706760b8402380608023004c008828101aa124c15a84de800b001401a801b0023004405481fa806b13dc00284f90286004c2498af10232036407a82190361006e27b800517c6035423b81430082004c2498aa513c60e740d88029116a0ad4024804315120a8c0598170800b13e400280110082004c2578b550036007e007800c8037124c54c83f701f2058c216401189ee0104009849300ea2bc45aa84f907a2005415e8050800b001400882530676)) (q (ReplayFast.packedGroup 5 0x4cc01b82f1000a01f404f800d843e014c61387e1006a00340f880be802f007400b401980860c1a00bcbd500f200041d88017001e015400c8041006a02fc2a3821f01220c2a00cc00f002e01542d88ae5006d005e00787910182277400387a6800b003c02a89dd001e001200ac00513b9004e07381f080232f54005c0030022002c02d80bf0026017405d4013811202d4033800f001602fc05a805500f200145d28bbf007e010410f80448023002c05f80b5013600e40078055000602c4023802f174a022c27980628017028c00884a3004e002a008c0b500ce005c03c400b80f2021c02d80b500ce022417d800b01761cdc13b808309e201f2003c0d301460c14001800508b2016417d80070146004400080868023004403e806702860cfc196835f14020222008c0370022029c025809c8023000c01b801101a2004a008c6c1006e01242d8805e800f116402c82fb0b42028c182805b00222e0405f80070b0615ec0564007861a001c13b828d15fe0d7c1bd80888023000c0f280ab02860cfc4868b12800b02f403c40038006296400280030552049c29f4005800600140118025028e02e407b400580062bcc00280d502160fbc02b400580062bcc0078b5d028e03b40528a530235000e00784f7018a13e42788003092602fc00882fd0426001401680a90032025c0ad801b040205ec0be8197043600c2002c0110046006402d849302ce02ec00184f709f2025c1098219017e031458080c9005a00140508525142202b2008c003092600ac27b800309f202fc06284f1005205ec0168011007a0bec00d8be3002a242c5e8401589f200940ce80150241006e01b86c10342067c07f801a807b13e424984e51751004601e801101922b0c077401181e62c040638011050d00f61b4836f019500a627b800309f200a45a28bfb15e100b627c8003007900a600184f9017e00a4016803d80c200f404c402d800613c406284f7017e00140508059044602143c8804d01f604bc22b8107018500a627c80bf005a00a401e8060805313c406284f7000600b405f80050142088c0428791009a03ec09781730052115c03a80c2809b068c5f2817d012a3054049402d80060162002c4f7000613e405f80c509e200140168064800b013c02682fb06ae30541ad835f04ee0a64002404d81261e9c03988e9009a076c07f80cc809f05f446f85f3003500c6018806e808b03f401b401d803a13d427c800f0102035c027804500a200da06bc4f900f1013e03c878f009e2dba069c0b5047d008605a8020810313ec04040b589ea2f5400e84fb010e01f402d80810872034c05f80810cc2000c05a40d3965e) (ReplayFast.packedGroup 4 0x180a3000a01fc00080eb000d00161788005061200340008009018100160068305000a07944ee4005801e0014047834900160002007c005069200340008bbd0132002e2f98223002202fa002c00100160d1c0078013017e001409e80bb15fa087c0e44005817e002c002807880270004006806a801f00041708347001a003c11a8c08801f143c1788001068e002c2d08309181a007a006c00d016a01fc27d81b9001e003400080b505c2004c1a38077029d004e01b81bb00f1003e006800b0b42000409b8013017e0b84145837701ce02cc007803b07b202bc2d6834703de08845a88957019e18841a6838a80270004005803300b5003627a800d00020084008c07b0016168405680b6801b034c006800f002200dc26985f300d9004600580bf15fa02ec0388000801f002c05f80e701e1003627a80d3017e088c037800b011e000404681bb006e057c002400b810e28440004005806a01040094001803a01e400080a300ce2ef403f40018002002c0034001801e01540078005002a0014000801700f204cc01b89dd01f622943f080bf05e20d1402c4005803a00040038017003201b2000c001002e003c0088079000a003400ccc1100d1003600881330f4e00dc0068018800b003c00b800100f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17846 : (runProg 6 (evenMask 217) (s17846,get4 s17846 0) p17846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h104 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s17846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5698 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,Z807,Z1819,Z3428⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1049,Z2042,(R Z4246 u124 124)⟩,⟨⟨Z453,Z7052,Z453,Z453⟩,(R u121 Z1279 121),(R (R Z2426 u43 43) u63 63),(R Z4950 u124 124)⟩,⟨⟨Z625,(R (R Z7743 u28 28) u104 104),Z625,Z625⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5376⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5737 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z873,Z1835,Z3517⟩,⟨⟨(R u7 Z310 7),(R Z6789 u108 108),(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1127 u94 94) u118 118),(R u121 Z2128 121),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z485,(R Z7150 u116 116),Z485,Z485⟩,(R u91 Z1372 91),(R u57 Z2509 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z7813 u108 108) u116 116),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u65 Z1694 65),Z2878,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5783 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z915,(R (R Z1921 u69 69) u117 117),Z3644⟩,⟨⟨(R u7 Z335 7),Z6886,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u107 Z526 107),(R Z7406 u104 104),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u84 Z1431 84),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5206 u124 124)⟩,⟨(R u7 Z725 7),Z1740,(R u57 Z2946 57),(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5847 u117 117),Z141,Z141⟩,(R u84 Z1004 84),(R u7 Z1984 7),Z3824⟩,⟨⟨(R Z386 u104 104),(R Z6922 u28 28),(R Z386 u104 104),(R Z386 u104 104)⟩,(R u84 Z1219 84),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z573,(R (R Z7479 u104 104) u108 108),Z573,Z573⟩,Z1555,(R (R Z2664 u116 116) u123 123),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨Z779,Z1763,Z3353,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5703 u117 117) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u1 Z814 1),Z1823,Z3446⟩,⟨⟨Z269,Z6716,Z269,Z269⟩,(R (R Z1075 u69 69) u117 117),Z2052,Z4422⟩,⟨⟨Z469,(R Z7072 u28 28),Z469,Z469⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u107 Z2434 107),Z4986⟩,⟨⟨Z644,(R (R Z7754 u28 28) u104 104),Z644,Z644⟩,Z1649,Z2829,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z892 84),Z1848,Z3546⟩,⟨⟨(R u7 Z317 7),Z6856,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1135 7),(R (R (R Z2159 u46 46) u58 58) u170 170),Z4745⟩,⟨⟨Z489,(R Z7161 u116 116),Z489,Z489⟩,(R u91 Z1384 91),(R u121 Z2541 121),(R Z5038 u117 117)⟩,⟨⟨(R u110 Z691 110),(R Z7821 u116 116),(R u110 Z691 110),(R u110 Z691 110)⟩,(R u65 Z1701 65),Z2897,(R Z5575 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5787 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z942 u20 20) u27 27),Z1925,Z3651⟩,⟨⟨(R u7 Z339 7),Z6890,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2255,Z4844⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z7442 u116 116),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,Z1447,Z2613,(R Z5256 u124 124)⟩,⟨(R u71 Z740 71),Z1746,(R u121 Z2963 121),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5852 u63 63) u124 124) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u84 Z1013 84),(R u7 Z1992 7),Z3868⟩,⟨⟨(R u65 Z415 65),(R Z6949 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,(R u126 (R u110 Z2377 110) 126),(R Z4887 u124 124)⟩,⟨⟨Z583,(R (R Z7593 u28 28) u108 108),Z583,Z583⟩,(R u91 Z1580 91),Z2671,(R (R Z5351 u63 63) u127 127)⟩,⟨Z790,(R Z1789 u43 43),Z3372,(R (R Z5671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z843 65),Z1827,Z3472⟩,⟨⟨(R Z295 u69 69),(R Z6744 u108 108),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1082,(R u57 Z2089 57),(R Z4506 u124 124)⟩,⟨⟨Z476,(R Z7118 u28 28),Z476,Z476⟩,Z1328,Z2459,(R Z5000 u124 124)⟩,⟨⟨(R Z650 u69 69),(R (R Z7768 u28 28) u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1656 u94 94) u128 128),Z2857,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5767 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z901 84),(R (R Z1868 u108 108) u116 116),Z3551⟩,⟨⟨(R u71 Z322 71),(R Z6864 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1143 7),(R (R Z2186 u108 108) u122 122),(R Z4782 u124 124)⟩,⟨⟨(R Z514 u27 27),(R Z7169 u108 108),(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R u91 Z1392 91) u123 123),(R Z2556 u117 117),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z7832 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,(R (R (R Z2926 u116 116) u118 118) u128 128),Z5603⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5822 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z950 84),(R (R (R Z1945 u46 46) u54 54) u166 166),Z3696⟩,⟨⟨(R u7 Z343 7),Z6894,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1197,Z2259,(R Z4857 u124 124)⟩,⟨⟨Z550,(R (R Z7449 u28 28) u108 108),Z550,Z550⟩,Z1484,Z2632,(R Z5275 u124 124)⟩,⟨(R u71 Z748 71),Z1753,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5653⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1020 84) u116 116),(R u7 Z1997 7),Z4002⟩,⟨⟨(R u65 Z424 65),(R (R Z6996 u28 28) u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1242 57),(R u126 (R u110 Z2386 110) 126),(R Z4898 u117 117)⟩,⟨⟨(R Z594 u108 108),(R Z7616 u116 116),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u91 Z1590 91),Z2678,Z5358⟩,⟨Z797,Z1794,Z3384,Z5687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5730 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z854 65),Z1831,Z3501⟩,⟨⟨(R u7 Z304 7),(R Z6754 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u121 (R u107 Z2121 107) 121),Z4622⟩,⟨⟨Z481,(R (R Z7135 u28 28) u116 116),Z481,Z481⟩,(R (R Z1339 u94 94) u122 122),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5008 u117 117)⟩,⟨⟨Z654,(R Z7801 u116 116),Z654,Z654⟩,(R u1 Z1666 1),(R Z2874 u117 117),(R (R Z5413 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5773 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z905 84),Z1879,Z3613⟩,⟨⟨(R u71 Z331 71),(R (R Z6876 u104 104) u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),(R u107 Z2233 107),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z7293,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u91 Z1423 91),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5054 u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z7848 u104 104) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1729,(R u57 Z2939 57),(R Z5615 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5836 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z998 84),(R u110 Z1955 110),Z3800⟩,⟨⟨(R u71 Z363 71),Z6898,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1209 84),Z2295,Z4863⟩,⟨⟨Z557,(R Z7466 u116 116),Z557,Z557⟩,(R (R Z1497 u94 94) u125 125),Z2658,(R Z5296 u124 124)⟩,⟨Z770,Z1759,Z3322,(R Z5659 u117 117)⟩⟩,⟨⟨⟨Z189,(R (R Z5864 u117 117) u124 124),Z189,Z189⟩,Z1032,(R u71 Z2022 71),(R Z4042 u124 124)⟩,⟨⟨Z436,(R Z7036 u116 116),Z436,Z436⟩,(R u121 Z1271 121),(R u126 (R u110 Z2393 110) 126),(R (R (R Z4903 u63 63) u124 124) u127 127)⟩,⟨⟨(R Z598 u108 108),(R Z7687 u116 116),(R Z598 u108 108),(R Z598 u108 108)⟩,Z1614,Z2735,Z5367⟩,⟨Z803,(R u107 Z1805 107),Z3390,Z5693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5699,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,Z1820,Z3430⟩,⟨⟨Z247,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),Z247,Z247⟩,Z1054,Z2044,Z4274⟩,⟨⟨Z456,Z7054,Z456,Z456⟩,(R u121 Z1280 121),(R (R Z2427 u43 43) u63 63),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z628,(R (R Z7746 u28 28) u116 116),Z628,Z628⟩,Z1637,Z2825,(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5741 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1836,Z3519⟩,⟨⟨(R u7 Z314 7),(R Z6791 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1128 u94 94) u118 118),Z2136,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z486,(R Z7156 u116 116),Z486,Z486⟩,(R u91 Z1373 91),(R u57 Z2512 57),(R Z5034 u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z7817 u116 116),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u65 Z1695 65),Z2884,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5784 u117 117) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z938 u20 20) u27 27),(R (R Z1922 u69 69) u117 117),Z3645⟩,⟨⟨(R u7 Z336 7),Z6887,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R (R u107 Z2241 107) u123 123),Z4839⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z7418 u104 104),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1432,(R (R Z2610 u116 116) u122 122),(R (R Z5207 u63 63) u127 127)⟩,⟨(R u71 Z733 71),Z1741,(R u57 Z2947 57),Z5632⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5848 u117 117) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1007 84),(R u7 Z1986 7),Z3825⟩,⟨⟨Z387,Z6932,Z387,Z387⟩,(R u84 Z1220 84),(R (R (R Z2320 u46 46) u61 61) u173 173),Z4883⟩,⟨⟨Z574,(R (R Z7481 u104 104) u116 116),Z574,Z574⟩,Z1556,Z2667,(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨Z780,Z1764,Z3355,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u1 Z817 1),Z1824,Z3447⟩,⟨⟨Z292,Z6731,Z292,Z292⟩,Z1076,Z2053,Z4474⟩,⟨⟨Z470,(R Z7078 u108 108),Z470,Z470⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u107 Z2440 107),(R Z4989 u124 124)⟩,⟨⟨(R Z646 u69 69),(R (R Z7757 u28 28) u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1653 u94 94),Z2848,(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5750 u124 124),Z35,Z35⟩,(R u84 Z894 84),(R (R (R Z1865 u104 104) u108 108) u116 116),Z3547⟩,⟨⟨(R u71 Z319 71),(R Z6858 u104 104),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4749 u124 124)⟩,⟨⟨Z490,(R (R Z7163 u104 104) u108 108),Z490,Z490⟩,(R (R u91 Z1389 91) u123 123),(R u121 Z2542 121),(R Z5040 u124 124)⟩,⟨⟨(R Z699 u94 94),(R (R Z7823 u104 104) u108 108),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u65 Z1703 65),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 (R u84 Z945 84) 91),Z1928,Z3689⟩,⟨⟨(R u7 Z340 7),(R Z6891 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),Z2256,(R Z4847 u124 124)⟩,⟨⟨Z546,(R Z7445 u28 28),Z546,Z546⟩,Z1461,Z2619,(R (R Z5257 u63 63) u127 127)⟩,⟨(R u71 Z742 71),Z1750,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5854,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1017 84),(R u7 Z1993 7),Z3974⟩,⟨⟨(R u65 Z418 65),Z6951,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1225 84),(R u126 (R u110 Z2380 110) 126),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z584,(R (R Z7595 u28 28) u116 116),Z584,Z584⟩,Z1581,Z2672,Z5353⟩,⟨Z791,(R Z1790 u43 43),Z3376,Z5682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5711,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z845 65),Z1828,Z3489⟩,⟨⟨(R Z296 u69 69),(R Z6746 u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1088,(R u121 (R u107 Z2112 107) 121),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z477,(R Z7130 u28 28),Z477,Z477⟩,(R (R Z1336 u94 94) u122 122),Z2461,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R Z651 u69 69),(R Z7780 u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1658 u94 94) u128 128),Z2858,(R Z5406 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5768,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z902 84),(R (R (R Z1869 u104 104) u108 108) u116 116),Z3609⟩,⟨⟨(R u71 Z327 71),(R Z6865 u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),(R u107 Z2226 107),Z4793⟩,⟨⟨(R Z515 u43 43),Z7196,(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R u91 Z1393 91) u123 123),Z2560,(R Z5051 u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z7834 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1723,(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5827 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u91 (R u84 Z952 84) 91),(R (R (R Z1948 u46 46) u54 54) u166 166),Z3754⟩,⟨⟨(R u7 Z344 7),Z6895,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1203 u20 20),Z2260,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z551,(R (R Z7451 u28 28) u116 116),Z551,Z551⟩,Z1487,Z2651,(R (R Z5276 u63 63) u127 127)⟩,⟨(R u71 Z749 71),Z1754,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5655⟩⟩,⟨⟨⟨Z185,(R Z5860 u124 124),Z185,Z185⟩,(R (R u84 Z1021 84) u116 116),(R u71 Z2016 71),Z4006⟩,⟨⟨(R u65 Z427 65),(R (R Z6999 u28 28) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u126 (R u110 Z2388 110) 126),(R (R Z4899 u117 117) u124 124)⟩,⟨⟨(R Z595 u108 108),(R (R Z7625 u104 104) u116 116),(R Z595 u108 108),(R Z595 u108 108)⟩,(R u91 Z1591 91),Z2680,(R Z5361 u124 124)⟩,⟨Z800,(R u107 Z1796 107),Z3385,(R Z5689 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5731 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z856 65),Z1832,Z3503⟩,⟨⟨(R u7 Z306 7),(R Z6760 u108 108),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1103,(R u121 (R u107 Z2123 107) 121),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨Z482,Z7146,Z482,Z482⟩,(R (R Z1340 u94 94) u122 122),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z5010 u124 124)⟩,⟨⟨Z657,(R Z7806 u116 116),Z657,Z657⟩,(R u1 Z1672 1),(R (R Z2875 u117 117) u127 127),(R (R (R Z5414 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5777 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z906 84),Z1885,Z3633⟩,⟨⟨(R u71 Z332 71),(R (R Z6879 u108 108) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),(R (R (R u107 Z2236 107) u108 108) u123 123),Z4832⟩,⟨⟨(R u91 Z522 91),(R Z7297 u28 28),(R u91 Z522 91),(R u91 Z522 91)⟩,(R u91 (R u84 Z1425 84) 91),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z7851 u108 108) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1734,(R u57 Z2940 57),(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z999 84),(R (R Z1973 u104 104) u118 118),Z3818⟩,⟨⟨(R u71 Z365 71),(R Z6899 u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2310,(R Z4866 u124 124)⟩,⟨⟨Z559,(R Z7470 u108 108),Z559,Z559⟩,(R (R Z1498 u94 94) u125 125),(R (R Z2660 u116 116) u123 123),(R (R Z5297 u63 63) u127 127)⟩,⟨Z771,Z1760,Z3326,Z5660⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1038,(R u71 Z2023 71),Z4058⟩,⟨⟨Z440,Z7038,Z440,Z440⟩,(R u121 (R u91 Z1274 91) 121),(R u126 (R u110 Z2394 110) 126),(R Z4935 u124 124)⟩,⟨⟨Z599,(R Z7716 u116 116),Z599,Z599⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5371 u124 124)⟩,⟨Z804,(R u107 Z1808 107),Z3422,Z5695⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5700 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z809,Z1821,Z3443⟩,⟨⟨Z267,(R (R (R Z5872 u63 63) u124 124) u127 127),Z267,Z267⟩,(R Z1070 u69 69),Z2045,Z4286⟩,⟨⟨Z459,(R Z7058 u28 28),Z459,Z459⟩,Z1288,(R u107 Z2428 107),(R Z4977 u124 124)⟩,⟨⟨Z631,(R (R Z7752 u28 28) u116 116),Z631,Z631⟩,Z1638,Z2826,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5746 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u20 20),Z1837,Z3524⟩,⟨⟨(R u7 Z315 7),(R (R Z6844 u28 28) u108 108),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,Z2151,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z487,(R Z7158 u104 104),Z487,Z487⟩,(R u91 Z1375 91),(R u57 Z2518 57),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z7818 u104 104),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u65 Z1698 65),Z2885,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z940 u20 20),(R (R Z1923 u69 69) u117 117),Z3647⟩,⟨⟨(R u7 Z337 7),Z6888,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1169 71),Z2253,Z4842⟩,⟨⟨(R u91 Z531 91),(R Z7419 u108 108),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u84 Z1434 84),(R (R Z2611 u118 118) u122 122),(R Z5233 u124 124)⟩,⟨(R u71 Z736 71),Z1743,(R u121 Z2961 121),(R Z5636 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5849 u63 63) u117 117) u127 127),Z163,Z163⟩,(R u84 Z1008 84),(R u7 Z1987 7),Z3854⟩,⟨⟨(R u1 Z389 1),(R Z6936 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1221 84),(R u110 Z2325 110),Z4884⟩,⟨⟨Z577,(R (R Z7484 u108 108) u116 116),Z577,Z577⟩,(R Z1574 u27 27),Z2668,(R Z5338 u124 124)⟩,⟨Z783,(R Z1787 u43 43),Z3357,Z5667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5705 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u1 Z823 1),Z1825,Z3469⟩,⟨⟨Z293,Z6733,Z293,Z293⟩,Z1077,Z2055,Z4486⟩,⟨⟨Z472,(R Z7085 u28 28),Z472,Z472⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2451 u127 127),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z647 u69 69),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1654 u94 94) u128 128),(R Z2849 u63 63),Z5397⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,(R (R Z1866 u104 104) u108 108),Z3548⟩,⟨⟨(R u71 Z320 71),(R Z6859 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z491,(R (R Z7165 u104 104) u116 116),Z491,Z491⟩,(R (R u91 Z1390 91) u123 123),(R u121 Z2547 121),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z705,(R (R Z7825 u104 104) u116 116),Z705,Z705⟩,(R u65 Z1704 65),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z5586 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5817,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z947 84),Z1931,Z3691⟩,⟨⟨(R u7 Z341 7),Z6892,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),Z2257,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z547,(R Z7447 u28 28),Z547,Z547⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2620,(R Z5266 u124 124)⟩,⟨(R u71 Z745 71),Z1751,(R u57 Z3020 57),(R Z5650 u124 124)⟩⟩,⟨⟨⟨Z182,(R Z5855 u124 124),Z182,Z182⟩,(R (R u84 Z1018 84) u116 116),(R u7 Z1995 7),Z3982⟩,⟨⟨(R u65 Z421 65),(R Z6993 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1226 84),(R u126 (R u110 Z2382 110) 126),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z589,(R Z7596 u28 28),Z589,Z589⟩,(R u91 Z1584 91),Z2674,Z5355⟩,⟨Z795,(R Z1791 u43 43),Z3378,(R Z5685 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5715 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),Z1829,Z3498⟩,⟨⟨(R Z297 u69 69),Z6747,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R u121 Z2117 121),Z4562⟩,⟨⟨Z478,(R (R Z7133 u28 28) u108 108),Z478,Z478⟩,(R (R Z1337 u94 94) u122 122),Z2463,Z5002⟩,⟨⟨Z652,(R Z7798 u104 104),Z652,Z652⟩,Z1659,(R (R Z2872 u117 117) u127 127),(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5769,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z903 84),(R (R (R Z1870 u104 104) u108 108) u116 116),Z3610⟩,⟨⟨(R u71 Z329 71),(R Z6867 u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1146 7),(R u107 Z2228 107),(R Z4797 u124 124)⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z7198 u108 108),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,(R u91 Z1421 91),Z2576,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R Z7835 u104 104) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1724,(R (R (R Z2928 u104 104) u118 118) u128 128),Z5611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5831 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 Z958 91),(R (R (R Z1949 u46 46) u54 54) u166 166),Z3756⟩,⟨⟨(R u71 Z361 71),(R Z6896 u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1205 u20 20),Z2261,Z4861⟩,⟨⟨Z553,(R Z7457 u108 108),Z553,Z553⟩,(R (R Z1495 u94 94) u125 125),Z2652,(R (R Z5291 u63 63) u127 127)⟩,⟨(R u71 Z751 71),Z1757,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5657⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5861 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1022 84) u116 116),(R u71 Z2019 71),Z4010⟩,⟨⟨(R u65 Z428 65),(R Z7020 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1268 121),(R u126 (R u110 Z2390 110) 126),(R (R (R Z4900 u63 63) u117 117) u127 127)⟩,⟨⟨(R Z596 u108 108),(R Z7632 u116 116),(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1603 u127 127),Z2683,(R (R Z5362 u63 63) u127 127)⟩,⟨Z801,Z1797,Z3386,(R Z5691 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5734 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z859,Z1833,Z3505⟩,⟨⟨(R u7 Z308 7),(R Z6783 u28 28),(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1124 u94 94) u118 118),(R u121 (R u107 Z2125 107) 121),(R Z4666 u124 124)⟩,⟨⟨Z483,(R Z7147 u104 104),Z483,Z483⟩,(R u91 Z1369 91),(R (R (R Z2505 u104 104) u108 108) u128 128),Z5015⟩,⟨⟨Z663,(R (R Z7808 u104 104) u108 108),Z663,Z663⟩,(R u65 Z1689 65),(R Z2876 u127 127),(R (R Z5416 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5778 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,(R Z1919 u69 69),Z3635⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z6884,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R (R (R u107 Z2238 107) u108 108) u123 123),Z4833⟩,⟨⟨(R u107 Z523 107),(R Z7303 u108 108),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u91 Z1426 91),Z2596,(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨(R u7 Z722 7),Z1735,(R u57 Z2941 57),Z5626⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5842 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1001 84),Z1977,Z3822⟩,⟨⟨(R u71 Z366 71),Z6900,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1213 84),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z561,(R Z7472 u116 116),Z561,Z561⟩,(R Z1499 u125 125),(R (R Z2661 u116 116) u123 123),(R (R Z5306 u63 63) u127 127)⟩,⟨Z774,Z1761,Z3351,(R Z5661 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5866 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1044,Z2035,Z4082⟩,⟨⟨Z450,(R Z7043 u28 28),Z450,Z450⟩,(R u121 (R u91 Z1276 91) 121),Z2401,Z4941⟩,⟨⟨Z609,(R Z7732 u116 116),Z609,Z609⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5372 u63 63) u127 127)⟩,⟨Z805,Z1814,Z3425,(R Z5696 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5701 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z810,Z1822,Z3445⟩,⟨⟨Z268,Z6713,Z268,Z268⟩,(R (R Z1072 u69 69) u117 117),Z2047,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨Z467,Z7068,Z467,Z467⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u107 Z2432 107),Z4985⟩,⟨⟨Z635,(R Z7753 u28 28),Z635,Z635⟩,Z1640,Z2828,Z5392⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5747 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z891 84),Z1838,Z3545⟩,⟨⟨(R u7 Z316 7),(R (R Z6846 u28 28) u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1132 7),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩,⟨⟨Z488,(R Z7159 u108 108),Z488,Z488⟩,(R u91 Z1381 91),(R u121 Z2535 121),Z5036⟩,⟨⟨Z679,Z7820,Z679,Z679⟩,(R u65 Z1700 65),Z2888,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5786 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z941 u20 20) u27 27),Z1924,Z3649⟩,⟨⟨(R u7 Z338 7),Z6889,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),Z2254,Z4843⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z7430 u108 108),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u84 Z1437 84),(R (R (R Z2612 u116 116) u118 118) u122 122),Z5253⟩,⟨(R u71 Z739 71),Z1744,(R u121 Z2962 121),(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5850 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1010 84),(R u7 Z1990 7),Z3866⟩,⟨⟨(R u1 Z398 1),(R Z6941 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1223,Z2336,(R Z4885 u117 117)⟩,⟨⟨Z578,(R Z7590 u28 28),Z578,Z578⟩,(R (R Z1579 u27 27) u63 63),Z2669,(R Z5350 u124 124)⟩,⟨Z785,Z1788,Z3359,(R Z5670 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5706 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),Z1826,Z3471⟩,⟨⟨(R Z294 u69 69),(R Z6738 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1079,Z2083,Z4494⟩,⟨⟨Z473,(R Z7097 u28 28),Z473,Z473⟩,Z1322,Z2454,Z4997⟩,⟨⟨(R Z649 u69 69),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1655 u94 94) u128 128),(R Z2850 u63 63),(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5766 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,(R (R Z1867 u104 104) u116 116),Z3550⟩,⟨⟨(R u71 Z321 71),(R Z6861 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1141 7),(R u110 Z2180 110),Z4778⟩,⟨⟨Z492,(R Z7167 u108 108),Z492,Z492⟩,(R (R u91 Z1391 91) u123 123),(R u121 Z2548 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z7828 u108 108) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1706,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5821 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 (R u84 Z948 84) 91),Z1937,Z3694⟩,⟨⟨(R u7 Z342 7),Z6893,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,Z2258,Z4853⟩,⟨⟨Z548,(R (R Z7448 u28 28) u104 104),Z548,Z548⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2623,Z5271⟩,⟨(R u71 Z746 71),Z1752,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z5652 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5856 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1019 84) u116 116),(R u7 Z1996 7),Z3986⟩,⟨⟨(R u65 Z422 65),(R Z6995 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1227 84),(R u126 (R u110 Z2384 110) 126),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z593,(R Z7610 u116 116),Z593,Z593⟩,(R u91 Z1585 91),Z2677,Z5356⟩,⟨Z796,(R u107 Z1793 107),Z3382,(R (R Z5686 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5716 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1830,Z3500⟩,⟨⟨(R Z298 u69 69),Z6749,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R u121 Z2119 121),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z480,(R Z7134 u28 28),Z480,Z480⟩,(R Z1338 u122 122),Z2472,Z5007⟩,⟨⟨Z653,(R Z7799 u108 108),Z653,Z653⟩,(R u1 Z1663 1),(R (R Z2873 u117 117) u127 127),(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5772 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z904 84),Z1871,Z3611⟩,⟨⟨(R u71 Z330 71),(R (R Z6874 u104 104) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u107 Z2230 107),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z7253 u28 28) u108 108),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,(R u91 (R u84 Z1422 84) 91),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1726,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z5612⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z997 84),(R (R (R Z1950 u46 46) u54 54) u166 166),Z3757⟩,⟨⟨(R u71 Z362 71),(R Z6897 u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1207 u20 20),Z2262,Z4862⟩,⟨⟨Z555,(R Z7463 u104 104),Z555,Z555⟩,(R (R Z1496 u94 94) u125 125),Z2655,(R Z5294 u117 117)⟩,⟨Z758,Z1758,Z3318,Z5658⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1023,(R u71 Z2021 71),Z4022⟩,⟨⟨(R u65 Z430 65),(R (R Z7027 u104 104) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1270 121),(R u126 (R u110 Z2391 110) 126),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R Z597 u108 108),(R Z7671 u116 116),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1606,(R Z2689 u20 20),Z5365⟩,⟨Z802,(R u107 Z1799 107),Z3388,(R (R Z5692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5736 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,Z1834,Z3506⟩,⟨⟨(R u7 Z309 7),(R Z6788 u104 104),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1126 u94 94) u118 118),(R u121 Z2126 121),(R (R Z4705 u63 63) u127 127)⟩,⟨⟨Z484,(R Z7148 u108 108),Z484,Z484⟩,(R u91 Z1370 91),Z2507,(R Z5019 u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z7810 u104 104) u116 116),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u65 Z1692 65),(R (R Z2877 u117 117) u127 127),(R (R (R Z5417 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5782 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R (R Z1920 u69 69) u117 117),Z3642⟩,⟨⟨Z334,Z6885,Z334,Z334⟩,(R u71 Z1163 71),(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z4836 u124 124)⟩,⟨⟨(R u91 Z525 91),(R Z7401 u28 28),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 (R u84 Z1428 84) 91),(R (R (R Z2607 u116 116) u118 118) u122 122),Z5202⟩,⟨(R u7 Z723 7),Z1739,(R u57 Z2945 57),(R Z5630 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5846 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1002 84),(R u7 Z1981 7),Z3823⟩,⟨⟨(R u71 Z368 71),Z6918,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1215 84),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4881 u124 124)⟩,⟨⟨Z564,(R Z7477 u116 116),Z564,Z564⟩,Z1553,(R (R Z2663 u116 116) u123 123),(R Z5307 u117 117)⟩,⟨Z777,Z1762,Z3352,(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5867 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1046,Z2041,Z4214⟩,⟨⟨Z452,(R Z7049 u108 108),Z452,Z452⟩,(R u121 (R u91 Z1277 91) 121),(R Z2423 u43 43),Z4946⟩,⟨⟨Z620,(R Z7742 u28 28),Z620,Z620⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2743 u54 54) u61 61) u181 181),Z5375⟩,⟨Z806,Z1818,Z3427,(R (R Z5697 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17846 ok17846)
