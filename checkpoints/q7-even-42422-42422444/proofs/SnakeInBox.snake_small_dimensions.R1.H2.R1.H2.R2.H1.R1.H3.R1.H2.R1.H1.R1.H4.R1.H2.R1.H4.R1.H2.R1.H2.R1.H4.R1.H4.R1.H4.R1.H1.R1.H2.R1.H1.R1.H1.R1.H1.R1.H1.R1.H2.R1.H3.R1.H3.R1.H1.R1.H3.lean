import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080956278606266408) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 918828888695078956) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 1130491477466808342) (lf 116561924366530) (lf 116561924366530)) (node (lf 16175194319) (lf 8191327234213792120864) (lf 16175194319) (lf 16175194319))) (node (node (lf 221195) (lf 11543543852) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 98963160776756) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097415308) (lf 1130525563401519142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1121531563521933528) (lf 8560262136579375169606) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 1080966172667314234) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 7231799291609604079624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321)) (node (node (lf 33537319477275) (lf 9150666010240467468316) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576115755) (lf 137997837049864) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709823844512) (lf 7305604284502109274124) (lf 123709823844512) (lf 123709823844512)) (lf 3506533))) (node (node (node (lf 1335431) (lf 1008908580441292858) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 94565114265644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094343) (lf 1130491477735243802) (lf 7047094343) (lf 7047094343)) (node (lf 958547) (lf 1071947978161766438) (lf 958547) (lf 958547))) (node (node (lf 112711552835717) (lf 112162400469046) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350187) (lf 837769592289312822) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714439) (lf 134701986218032) (lf 16040714439) (lf 16040714439)) (lf 7449862207)) (node (node (lf 99516339626131) (lf 6862999529118679597084) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 1117004865827848268) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 792708305369038856) (lf 136904298930391) (lf 136904298930391)) (lf 3211569)) (node (node (lf 2214846487) (lf 837761896781660200) (lf 2214846487) (lf 2214846487)) (node (lf 4094124061) (lf 1130488177992351752) (lf 4094124061) (lf 4094124061)) (node (lf 16577798343) (lf 7305631310497920057364) (lf 16577798343) (lf 16577798343)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 1117024658312331376) (lf 2483200005) (lf 2483200005)) (node (lf 3288670247) (lf 8264961099116549947444) (lf 3288670247) (lf 3288670247)) (node (lf 12101532535098593280008) (lf 1130500274231050272) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 2056419) (lf 8781650074967428808752) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 13690945612) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 9150539923744552026166) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 1130512371275055172) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 10256777031044682629126) (lf 7822257242551085383708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 1117009263874359380) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 8191237149027105013768) (lf 15101305045) (lf 15101305045)) (lf 3293511)) (node (node (lf 1318945) (lf 1008898682219397160) (lf 1318945) (lf 1318945)) (node (lf 4228358193) (lf 1103463281961631756) (lf 4228358193) (lf 4228358193)) (node (lf 1908841) (lf 6272640665065582018582) (lf 1908841) (lf 1908841)) (lf 3473789))) (node (node (node (lf 581639) (lf 116559507521576) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 9150503893848021368884) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 1130511269615927332) (lf 44535388921925) (lf 44535388921925)) (node (lf 991351) (lf 999917870841004094) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 14362165334) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1116992771199893558) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 1130531063375659082) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277077)) (node (node (lf 50031738740763) (lf 963856089278496796) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252212498582) (lf 1117015860944044122) (lf 135252212498582) (lf 135252212498582)) (node (lf 123160269275294) (lf 6272559594774731063308) (lf 123160269275294) (lf 123160269275294)) (lf 3359067)) (node (node (lf 3422904355) (lf 8855247897879028072492) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 1130531059214909452) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 720660606935629850) (lf 61030076801067) (lf 61030076801067)) (lf 12214951990)))) (node (node (node (node (lf 155659) (lf 98965375451188) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 954857685043019820) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366468) (lf 1130496975025029142) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129856913457) (lf 7231916400593078714404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269899) (lf 100067638165556) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1008905279691817012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 138000118300714) (lf 6376005711) (lf 6376005711)) (node (lf 136905574121688) (lf 8560289168072744091736) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10134659219) (lf 8264898035527627112476) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 9150666026733141884986) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348821) (lf 7969714090555602108424) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 10478020867438799962132) (lf 7822230227550390878248) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584834534455804051498) (lf 137999716098084) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1859747) (lf 7305631306099873546252) (lf 1859747) (lf 1859747)) (lf 3441003))) (node (node (node (lf 1597579) (lf 112159514902604) (lf 1597579) (lf 1597579)) (node (lf 100616656707747) (lf 1008900881645305900) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047012361) (lf 1130500273828397082) (lf 7047012361) (lf 7047012361)) (node (lf 811059) (lf 999890383050244134) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 123157516910646) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350181) (lf 9150422830154240180278) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965261) (lf 1130534360165761072) (lf 7583965261) (lf 7583965261)) (lf 210014103650366)) (node (node (lf 117108525670533) (lf 810733700873879580) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 963886875604074580) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570708) (lf 7969786148149640167432) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359035)) (node (node (lf 4228112411) (lf 7896161319033439420456) (lf 4228112411) (lf 4228112411)) (node (lf 4094074925) (lf 1130496974085505032) (lf 4094074925) (lf 4094074925)) (node (lf 16040878247) (lf 8781370836397368541204) (lf 16040878247) (lf 16040878247)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 9150404814656219037748) (lf 7046766631) (lf 7046766631)) (node (lf 58829979623499) (lf 1130514567882424352) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 999906875724562494) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 131955086458956) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 963870382929657910) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1130525565414785092) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 118209782145171) (lf 837755299309240348) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 1080981565830021206) (lf 4228309015) (lf 4228309015)) (node (lf 14832803997) (lf 8191246156226359771144) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 88521290514576) (lf 1080956277062664232) (lf 88521290514576) (lf 88521290514576)) (node (lf 4228259873) (lf 1130491476795719692) (lf 4228259873) (lf 4228259873)) (node (lf 8121032805) (lf 7453250300183650320406) (lf 8121032805) (lf 8121032805)) (lf 3383707))) (node (node (node (lf 1630343) (lf 11275108392) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 954862083760619572) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495239061920104516) (lf 1130525563267301412) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974903) (lf 891820483728162884) (lf 974903) (lf 974903))) (node (node (lf 5435957257) (lf 868442) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 918836584605384762) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 138003608223824) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 85232590957989897477251082) (lf 85769021243420) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623157) (lf 131948912394330) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018385) (lf 7305577262904345001996) (lf 53332690018385) (lf 53332690018385)) (lf 3490139)) (node (node (lf 12013838499) (lf 819749696221659180) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1130491477332590612) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 1044919782925123610) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14228217940)))) (node (node (node (node (lf 548883) (lf 837769595577647158) (lf 548883) (lf 548883)) (node (lf 810742502202319010) (lf 8855392013067104190508) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14430036163) (lf 1130512368188047382) (lf 14430036163) (lf 14430036163)) (node (lf 1657386792259289136) (lf 7453250308979743342630) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 24740152582149) (lf 117659824472116) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816082665643) (lf 1080962874132430900) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 138000118448170) (lf 7449731147) (lf 7449731147)) (lf 2056429)) (node (node (lf 10403111059) (lf 6862963500321660567580) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 963882477154910284) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 7231862342004387381256) (lf 66526963769431) (lf 66526963769431)) (lf 3244331)) (node (node (lf 88521223348365) (lf 810740298614734888) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 138001997799494) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604255219359170596) (lf 1044912086343729164) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211631))) (node (node (node (lf 7158066364012550996100) (lf 1008923970718318603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 1116987273641754668) (lf 12282290339) (lf 12282290339)) (node (lf 7047159877) (lf 1130514567479771162) (lf 7047159877) (lf 7047159877)) (node (lf 2056437) (lf 1071950177185021994) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 136351656640566) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 8265060179407863906358) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223377) (lf 7852392510) (lf 6510223377) (lf 6510223377)) (lf 3252619)) (node (node (lf 954848892909928580) (lf 8855247889082935050268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074917) (lf 1080980466318393428) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905995) (lf 891787497708175368) (lf 52232909905995) (lf 52232909905995)) (lf 3522875)) (node (node (lf 6375858207) (lf 8855392010868080934952) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 1130512367248523272) (lf 4228341807) (lf 4228341807)) (node (lf 16040648871) (lf 7453367392674450538516) (lf 16040648871) (lf 16040648871)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 10469851164) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 837768493851426868) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 1103503965234642976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991349) (lf 999907975236206654) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 123159530176596) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 100062269751350) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 1130522267014070342) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3162383)) (node (node (lf 963870385950048390) (lf 918820093004709916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 9150593984532266614870) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 1044909887320621064) (lf 6510338139) (lf 6510338139)) (lf 3490125)) (node (node (lf 123156108132496) (lf 6715425585324827770924) (lf 123156108132496) (lf 123156108132496)) (node (lf 1441185969645944864) (lf 1130500272888872972) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7584161833) (lf 909809593067487254) (lf 7584161833) (lf 7584161833)) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 98967589650476) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289417) (lf 963869282344288308) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793849485) (lf 1130500274633703462) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130743) (lf 972885277557784644) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 15033253984) (lf 9731940489) (lf 9731940489)) (node (lf 7583703081) (lf 9150539925943575281722) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881943) (lf 1130534362850115672) (lf 122610110881943) (lf 122610110881943)) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 1008892085552283676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 434217) (lf 1080987063388242016) (lf 434217) (lf 434217)) (node (lf 1585320401457315920) (lf 8191020978444014092300) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408225)) (node (node (lf 15235080355) (lf 9150404810258172526636) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 137998641905684) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177901) (lf 999887084515213344) (lf 16175177901) (lf 16175177901)) (lf 1106020)))) (node (node (node (node (lf 1204357) (lf 1116992772475125814) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 963864885371519020) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973270597) (lf 1130522263792844822) (lf 5973270597) (lf 5973270597)) (node (lf 132507124990128) (lf 882796790993633318) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000834017446539126980612) (lf 12080463924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 9150666023434607001652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 1130534359763107882) (lf 13893198023) (lf 13893198023)) (lf 137455329968348)) (node (node (lf 14161240211) (lf 774704904525938716) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1117004865827717196) (lf 12282405043) (lf 12282405043)) (node (lf 8120901717) (lf 7231871349203642138632) (lf 8120901717) (lf 8120901717)) (lf 3391789)) (node (node (lf 990878240020267148) (lf 7896026211044618059816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126002723126591642) (lf 138004682154094) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638225063) (lf 693635711844433940) (lf 15638225063) (lf 15638225063)) (lf 3441009))) (node (node (node (lf 2483101701) (lf 136348502523994) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 7527091336166825705524) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973352457) (lf 1130534358689366042) (lf 5973352457) (lf 5973352457)) (node (lf 2056439) (lf 882802289357127728) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 12483117114) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 7896161326730020814902) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 138003205521470) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 954862087519248516) (lf 819740900128636956) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93091568025196665124454420) (lf 116555346903124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558297154224275482) (lf 1071931485487349768) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162439)) (node (node (lf 10671579287) (lf 9150548923247225389096) (lf 10671579287) (lf 10671579287)) (node (lf 4228341815) (lf 1130522262853320712) (lf 4228341815) (lf 4228341815)) (node (lf 1071984269831225510) (lf 8781532965983954173972) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3375485))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (node (lf 7046832169) (lf 8265060178308352278580) (lf 7046832169) (lf 7046832169)) (node (lf 113263389532298) (lf 1130494776941264932) (lf 113263389532298) (lf 113263389532298)) (node (lf 2040053) (lf 118753162035262) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 136353669906516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1008906378800791606) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 138002265931850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 50029859676187) (lf 954848889621086236) (lf 50029859676187) (lf 50029859676187)) (node (lf 100617260679318) (lf 1117010363385987158) (lf 100617260679318) (lf 100617260679318)) (node (lf 105784551419033653416149022) (lf 5682263784414951669772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424597)) (node (node (lf 2885984291) (lf 810742496966901804) (lf 2885984291) (lf 2885984291)) (node (lf 6644392003) (lf 1130514566540247052) (lf 6644392003) (lf 6644392003)) (node (lf 16712016041) (lf 7453367393773962166294) (lf 16712016041) (lf 16712016041)) (lf 11275395112))) (node (node (node (lf 92368171745412) (lf 116559775957036) (lf 92368171745412) (lf 92368171745412)) (node (lf 1044928033423917192) (lf 8855401024664405458996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990904631520952460) (lf 1130514568285077542) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 8560262135479863541828) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 16107044964) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 102261695660090) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976533143) (lf 1130534363923857512) (lf 122609976533143) (lf 122609976533143)) (lf 3490077)) (node (node (lf 837756402512576650) (lf 1080949679992897564) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 131948912394340) (lf 1531963) (lf 1531963)) (node (lf 123709958095064) (lf 7453160222693544607756) (lf 123709958095064) (lf 123709958095064)) (lf 3375461)) (node (node (lf 29140078370853) (lf 837764095402262572) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 137998642053140) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211051) (lf 8191237162221244547104) (lf 7584211051) (lf 7584211051)) (lf 16644137080))))) (node (node (node (node (node (lf 155653) (lf 810742500255236140) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 918828889097732140) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 1130493676490096662) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436039342) (lf 8560262115688654241824) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 352267) (lf 11543593004) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 1080962874132348980) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 1130531060959739942) (lf 1695823) (lf 1695823)) (node (lf 136905708437736) (lf 8560289158177139441734) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1812127763) (lf 6346436651858344083484) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1116994970223149114) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002144061472918) (lf 7305586267904576503816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277089)) (node (node (lf 15944730714125) (lf 6641602578033813061672) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115739) (lf 137998105485324) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 693631313797922828) (lf 1859683) (lf 1859683)) (lf 3539301))) (node (node (node (lf 1597575) (lf 102261695397895) (lf 1597575) (lf 1597575)) (node (lf 10846928731713944436742) (lf 1080958476085837868) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436399625) (lf 1130493676758532122) (lf 5436399625) (lf 5436399625)) (node (lf 974947) (lf 7305793449980110340134) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 837769592960401462) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 138000521101360) (lf 16040845519) (lf 16040845519)) (lf 210014640652382)) (node (node (lf 117108525670547) (lf 7527082315773431414812) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 9150666036628746534988) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 7231916385199915925512) (lf 136904298930389) (lf 136904298930389)) (lf 3244337)) (node (node (lf 4228128799) (lf 7822338313941447966760) (lf 4228128799) (lf 4228128799)) (node (lf 499765) (lf 1130491476527284232) (lf 499765) (lf 499765)) (node (lf 16577798311) (lf 720657309608706068) (lf 16577798311) (lf 16577798311)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 819754094939258932) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 137999447212064) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 891820483057057854) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 123158993305676) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 963870381855916086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1130514570298343492) (lf 14430134467) (lf 14430134467)) (lf 3227913)) (node (node (lf 10256777044238822162438) (lf 7896044218846057807900) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566636692) (lf 9150666041026793046100) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305037) (lf 8560172030501967134728) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 6509830173) (lf 1008898682622050344) (lf 6509830173) (lf 6509830173)) (node (lf 4228358177) (lf 1130484879725854732) (lf 4228358177) (lf 4228358177)) (node (lf 66528037642341) (lf 7453232285785140805654) (lf 66528037642341) (lf 66528037642341)) (lf 3506557))) (node (node (node (lf 1122439) (lf 117659019165736) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 7896161325630509187124) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921869) (lf 1130512369127571492) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 1044953867785797694) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 136353804124246) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1080963973644107830) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1130534361910591562) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 50031738707987) (lf 9150548916650155622428) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986125593821334) (lf 7114358874) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926440472734) (lf 6493920523659648335884) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391835)) (node (node (lf 6644129827) (lf 9150395803058917769260) (lf 6644129827) (lf 6644129827)) (node (lf 13624729795) (lf 1130534357749841932) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 7231844337501482516506) (lf 61030076604459) (lf 61030076604459)) (lf 12483387450)))) (node (node (node (node (lf 286731) (lf 1116991671687872519) (lf 286731) (lf 286731)) (node (lf 95119098552453) (lf 8265096202707324796972) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 1130500273559961622) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 792723699739787300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1400971) (lf 102266661453876) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8855446060660679245876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1130511270018580522) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 8781650096957661364312) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 756690506016423964) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 9150539935839179931724) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973401685) (lf 8560009900915381501960) (lf 5973401685) (lf 5973401685)) (lf 3260711)) (node (node (lf 88521223397525) (lf 7896017203845363302440) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584834534455804051482) (lf 138000118751274) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 57731139264581) (lf 720652911562194956) (lf 57731139264581) (lf 57731139264581)) (lf 3457387))) (node (node (node (lf 1335443) (lf 1008918476045942860) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 8855446056262632734764) (lf 11342766243) (lf 11342766243)) (node (lf 5973352517) (lf 137999044558874) (lf 5973352517) (lf 5973352517)) (node (lf 679987) (lf 909820588183765034) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 12214632502) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068316686594672508964) (lf 7822338321638029361206) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436448785) (lf 138001863180350) (lf 5436448785) (lf 5436448785)) (lf 3187075)) (node (node (lf 117110136348821) (lf 8264952078723155656732) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 8855401042256591503444) (lf 1482805) (lf 1482805)) (node (lf 136354006221012) (lf 8191147077034557440008) (lf 136354006221012) (lf 136354006221012)) (lf 3391803)) (node (node (lf 6375596059) (lf 954855486019764264) (lf 6375596059) (lf 6375596059)) (node (lf 4094074909) (lf 1130500272620437512) (lf 4094074909) (lf 4094074909)) (node (lf 15235342503) (lf 7231862348601457147924) (lf 15235342503) (lf 15235342503)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7822257255745224917044) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 134700912476192) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 1044942872669356094) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 136353133035596) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 8855401025763917086774) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 1130534361507938372) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244301)) (node (node (lf 118209782210711) (lf 837755299711893532) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691307031) (lf 1117010363385856086) (lf 3691307031) (lf 3691307031)) (node (lf 14832738461) (lf 8560181037701221892104) (lf 14832738461) (lf 14832738461)) (lf 3293515)) (node (node (lf 1008894837821505680) (lf 1116985074618499112) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 499761) (lf 1130493675819008012) (lf 499761) (lf 499761)) (node (lf 66527500738601) (lf 792716001950433302) (lf 66527500738601) (lf 66527500738601)) (lf 3408255))) (node (node (node (lf 1122313) (lf 11275157544) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 954862084163272756) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495237412451287052) (lf 1130531060825522212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986667575) (lf 7969885260326791331908) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 16107044954) (lf 3288604689) (lf 3288604689)) (node (lf 3288719401) (lf 9150503897146556252218) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 138004279394384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 1080949679992815644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450601) (lf 136347495776346) (lf 450601) (lf 450601)) (node (lf 53332690018337) (lf 7453151215494289850380) (lf 53332690018337) (lf 53332690018337)) (lf 3211615)) (node (node (lf 15235063971) (lf 8264961094718503436332) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1130494775867523092) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 7969786161343779700768) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1138778)))) (node (node (node (node (lf 548899) (lf 918834388870463542) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 9150539918246993887276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14430101703) (lf 1130514567211335702) (lf 14430101703) (lf 14430101703)) (node (lf 132507192074417) (lf 7231916401692590342182) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 42334217805837) (lf 12080332852) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 1116991671688265780) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1130522265135022122) (lf 6375989319) (lf 6375989319)) (lf 2056413)) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9150548943038434689100) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 8191093033839028895752) (lf 8120901719) (lf 8120901719)) (lf 3260715)) (node (node (lf 720662262378037388) (lf 810740299017388072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 137451504287914) (lf 138002266234954) (lf 137451504287914) (lf 137451504287914)) (node (lf 13134604253569890156580) (lf 693635710636474388) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3285391))) (node (node (node (lf 1089541) (lf 123154631229530) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1080958476085968940) (lf 12282355879) (lf 12282355879)) (node (lf 5973254153) (lf 137999044706330) (lf 5973254153) (lf 5973254153)) (node (lf 2007267) (lf 972874282441359408) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 116560715481146) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 918834386253217846) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 16442327102) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260675)) (node (node (lf 954862087519248530) (lf 9150395794262824747036) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074901) (lf 1117009263874228308) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 74772159905800) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 10805829787) (lf 9150539916047970631720) (lf 10805829787) (lf 10805829787)) (node (lf 516155) (lf 1130514566271811592) (lf 516155) (lf 516155)) (node (lf 16577519783) (lf 882786896194338836) (lf 16577519783) (lf 16577519783)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 7046766629) (lf 9150422829054728552500) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385855918090) (lf 1130525562998865952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958565) (lf 1071965570347876414) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 14227898452) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 100062672404534) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 1130525565549002822) (lf 119311307530389) (lf 119311307530389)) (lf 3211535)) (node (node (lf 963870386419851398) (lf 9150503880653881835548) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65425170161703) (lf 1080981565830103126) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510338135) (lf 8560262102494514708488) (lf 6510338135) (lf 6510338135)) (lf 3178833)) (node (node (lf 123156108116112) (lf 7527082324569524437036) (lf 123156108116112) (lf 123156108116112)) (node (lf 1597507) (lf 137998105034764) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 972859988790198294) (lf 8121032745) (lf 8121032745)) (lf 3539327))) (node (node (node (lf 756683911430455428) (lf 100067101294636) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 8265105214304626065460) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871693) (lf 137999849865254) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023639) (lf 999906875724660804) (lf 2023639) (lf 2023639))) (node (node (lf 10805715085) (lf 131956428636256) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 963872580879171642) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1130531064717836382) (lf 119311441649815) (lf 119311441649815)) (lf 3375389)) (node (node (lf 711654513434574986) (lf 8855446047466539712540) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 991285) (lf 1117015860944076896) (lf 991285) (lf 991285)) (node (lf 1585320401457315872) (lf 8559955859918876213260) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440993)) (node (node (lf 12013887651) (lf 7527109346167288709164) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 1130511268542185492) (lf 5704884293) (lf 5704884293)) (node (lf 15906480301) (lf 1044923081460006944) (lf 15906480301) (lf 15906480301)) (lf 1138788)))) (node (node (node (node (lf 1335429) (lf 918836587893719098) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9150548925446248644652) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 1130525562327777302) (lf 7047012421) (lf 7047012421)) (node (lf 132507124957360) (lf 891803990382592038) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 95118293082253) (lf 131953475846196) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199679471754) (lf 7527109351664846848054) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 138000520953904) (lf 14966972619) (lf 14966972619)) (lf 7986864223)) (node (node (lf 1220629) (lf 774704904928591900) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 9150593979034708475980) (lf 12550840499) (lf 12550840499)) (node (lf 8120967257) (lf 7305658325498614562824) (lf 8120967257) (lf 8120967257)) (lf 3457325)) (node (node (lf 990879889489035404) (lf 819747497198403624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 499771) (lf 1130480481410842632) (lf 499771) (lf 499771)) (node (lf 16577847529) (lf 6051252713483388846100) (lf 16577847529) (lf 16577847529)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 136348770959450) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 7822239241346715402292) (lf 2751782949) (lf 2751782949)) (node (lf 7047094281) (lf 1130493677161185312) (lf 7047094281) (lf 7047094281)) (node (lf 2023651) (lf 8191237171017337569328) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 136351925076026) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 954863182601158710) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 138003608223806) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 1237015) (lf 819740901202378780) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1080980466318475348) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 7305793433487435923464) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211591)) (node (node (lf 14966579355) (lf 92365688356904) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 1130525561388253192) (lf 4228341807) (lf 4228341807)) (node (lf 1108013066850189478) (lf 909808493958610964) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3391869))) (node (node (node (lf 73735) (lf 100066832859176) (lf 73735) (lf 73735)) (node (lf 57727649128457) (lf 918833286741590068) (lf 57727649128457) (lf 57727649128457)) (node (lf 112163810721930) (lf 1130496975964553252) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007253) (lf 122052099571774) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 14362034262) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 8855446061760190873654) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1130522267282505802) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178773)) (node (node (lf 32437539397651) (lf 954848890023739420) (lf 32437539397651) (lf 32437539397651)) (node (lf 135252212596902) (lf 9150666042126304673878) (lf 135252212596902) (lf 135252212596902)) (node (lf 123710025162911) (lf 5903624713299868942348) (lf 123710025162911) (lf 123710025162911)) (lf 3473749)) (node (node (lf 2886000675) (lf 8264952087519248678956) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 137998105182220) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803241) (lf 882787995705966614) (lf 136905372803241) (lf 136905372803241)) (lf 11275427880))) (node (node (node (lf 92368641532038) (lf 117659287601196) (lf 92368641532038) (lf 92368641532038)) (node (lf 1044931881915957384) (lf 9150548929844295155764) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062962225558880396) (lf 134701315129382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121032793) (lf 972886377069412422) (lf 8121032793) (lf 8121032793))) (node (node (lf 11879587985) (lf 16643981412) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 1080966172667232314) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 5460866824533992112136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522845)) (node (node (lf 1286173) (lf 1116978477548732444) (lf 1286173) (lf 1286173)) (node (lf 34638710399019) (lf 136347495776356) (lf 34638710399019) (lf 34638710399019)) (node (lf 1013431976714764448) (lf 675616915288408076) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391845)) (node (node (lf 55528357437477) (lf 837764095804915756) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021381) (lf 1130525562193559572) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449960527) (lf 8560172043696106668064) (lf 7449960527) (lf 7449960527)) (lf 810740301231980584))))) (node (node (node (node (node (lf 286725) (lf 94567328989228) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 9150503889449974857772) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163408068740) (lf 1103473178237517846) (lf 112163408068740) (lf 112163408068740)) (node (lf 1974385) (lf 6494001601647080685604) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 131952938975276) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1116991671688183860) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1130534359494672422) (lf 5436465227) (lf 5436465227)) (node (lf 136905708437720) (lf 999917870841004112) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3422773267) (lf 6641584557038233780252) (lf 3422773267) (lf 3422773267)) (node (lf 8855234388183685070992) (lf 1080966172667363386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 675614716265152520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 33537051025429) (lf 774711501595705384) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576050203) (lf 137998776573974) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 720652910354235404) (lf 7181475939) (lf 7181475939)) (lf 3359083))) (node (node (node (lf 1204363) (lf 102263910383674) (lf 1204363) (lf 1204363)) (node (lf 10846928735012546469894) (lf 1116987273641672748) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7047159879) (lf 1130494776270176282) (lf 7047159879) (lf 7047159879)) (node (lf 974931) (lf 882796791798988838) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 117659958689846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898341) (lf 837769593363054646) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998051014) (lf 1130525564072607792) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 210014640652350)) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 963886874530332756) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 7305703361494888349704) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3424565)) (node (node (lf 6375612447) (lf 918826689000734760) (lf 6375612447) (lf 6375612447)) (node (lf 499757) (lf 1130493675550572552) (lf 499757) (lf 499757)) (node (lf 15637995687) (lf 8191075026037589147668) (lf 15637995687) (lf 15637995687)) (lf 3506547))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 819754095341912116) (lf 57727649128487) (lf 57727649128487)) (node (lf 50032947060803) (lf 1130511269347491872) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056371) (lf 107757508788286) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 13691027532) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 8265105215404137693238) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 138001863278660) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 10256777044239291965446) (lf 837755298638151708) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 117654455795798) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 891787498379329544) (lf 15101304989) (lf 15101304989)) (lf 3408201)) (node (node (lf 10625756950164884652048) (lf 9150593959243499175976) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 516145) (lf 1130485979237498892) (lf 516145) (lf 516145)) (node (lf 7584161893) (lf 7969741119849947774998) (lf 7584161893) (lf 7584161893)) (lf 3539325))) (node (node (node (lf 1237127) (lf 11275026472) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 954862083089530932) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 1130514568150859812) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1071975465952673854) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 15033172058) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1116992771199942710) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 138003205521488) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 1008892084881145884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450613) (lf 131948912345178) (lf 450613) (lf 450613)) (node (lf 122609909481630) (lf 666609714825691148) (lf 122609909481630) (lf 122609909481630)) (lf 3440987)) (node (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1130485979774369812) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 7305631313796454940698) (lf 58830516477995) (lf 58830516477995)) (lf 13691347020)))) (node (node (node (node (lf 548875) (lf 1116991671687872523) (lf 548875) (lf 548875)) (node (lf 99517145063557) (lf 954857685714108460) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664488512300269574) (lf 137998776123414) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657386792662138960) (lf 8191147092427720228900) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1663115) (lf 112162266251316) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 9150593965840568942644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1130512369530224682) (lf 5302214727) (lf 5302214727)) (lf 958525)) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 963882476483821644) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 6125057697579801018376) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 88521223397517) (lf 810740297943646248) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834534455803985946) (lf 138000521404464) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 57731139018789) (lf 738667308863750156) (lf 57731139018789) (lf 57731139018789)) (lf 3506539))) (node (node (node (lf 1597587) (lf 1117004867103031372) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 9150593961442522431532) (lf 11745435815) (lf 11745435815)) (node (lf 7047094341) (lf 1130511268944838682) (lf 7047094341) (lf 7047094341)) (node (lf 13651122103079349665842) (lf 972870983906476074) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980775231620) (lf 12214681654) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068316684945203691532) (lf 7896125297933001785398) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192781) (lf 138001997414462) (lf 62128917192781) (lf 62128917192781)) (lf 3195139)) (node (node (lf 117110136283269) (lf 810733701544968220) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074931) (lf 9150548947436481200212) (lf 4094074931) (lf 4094074931)) (node (lf 136354476007638) (lf 8781442887394336833544) (lf 136354476007638) (lf 136354476007638)) (lf 3473723)) (node (node (lf 4228112407) (lf 954855486690852904) (lf 4228112407) (lf 4228112407)) (node (lf 4094009373) (lf 137997836599304) (lf 4094009373) (lf 4094009373)) (node (lf 16577847495) (lf 7305649324896429572116) (lf 16577847495) (lf 16577847495)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (node (lf 3288670245) (lf 837768492777685044) (lf 3288670245) (lf 3288670245)) (node (lf 58829979607107) (lf 137999447359520) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 108857020432446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 117661971955796) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 9150548930943806783542) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 1130514570432561222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260685)) (node (node (lf 819742003734659206) (lf 8855274910680699322396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307680295) (lf 1008923971389489238) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 972852292208951304) (lf 1826911) (lf 1826911)) (lf 3391821)) (node (node (lf 123156108132508) (lf 1116985074618548264) (lf 123156108132508) (lf 123156108132508)) (node (lf 499745) (lf 1130494775330652172) (lf 499745) (lf 499745)) (node (lf 7047258153) (lf 7231916392896497319958) (lf 7047258153) (lf 7047258153)) (lf 3441023))) (node (node (node (lf 2751602697) (lf 131952670539816) (lf 2751602697) (lf 2751602697)) (node (lf 128104984289445) (lf 8855392017465150701620) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495239061920055308) (lf 1130534359360454692) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2040055) (lf 8191246189211708604484) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 16643981402) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 954865382295502906) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748119) (lf 138004682096720) (lf 119311441748119) (lf 119311441748119)) (lf 3195163)) (node (node (lf 102815008792731) (lf 1116978477548650524) (lf 102815008792731) (lf 102815008792731)) (node (lf 991287) (lf 1117024657037197402) (lf 991287) (lf 991287)) (node (lf 53332689952801) (lf 666609716033650700) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 11476983971) (lf 819749696892747820) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1130496974890811412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 87966299439136) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 15033491552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886997046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810740302977712260) (lf 963864884297777196) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583311200390) (lf 134700241387542) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507124990184) (lf 792724799251415078) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 80999653353768227677749252) (lf 123157382692916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 1080962874132480052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1130525563669954602) (lf 7449731143) (lf 7449731143)) (lf 2007261)) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 112157300310092) (lf 3691405347) (lf 3691405347)) (node (lf 6510288981) (lf 6494001586253917896712) (lf 6510288981) (lf 6510288981)) (lf 3309867)) (node (node (lf 990879889489084564) (lf 6863008542915004121128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 137451504287898) (lf 16845283408) (lf 137451504287898) (lf 137451504287898)) (node (lf 13134604255219358924836) (lf 7231817312605183361044) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3375473))) (node (node (node (lf 872488965) (lf 7114276871) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1116987273641803820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7046995977) (lf 1130525562596212762) (lf 7046995977) (lf 7046995977)) (node (lf 2007251) (lf 7305793455477668479024) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 117660227125306) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 918834386655871030) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 16844980286) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 6863008536317934354460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557072917) (lf 1008922871877861460) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 972852292208803848) (lf 50033349713947) (lf 50033349713947)) (lf 3473729)) (node (node (lf 10805829783) (lf 963862685274521640) (lf 10805829783) (lf 10805829783)) (node (lf 4228309039) (lf 134699301863432) (lf 4228309039) (lf 4228309039)) (node (lf 1108016365787955398) (lf 7969876226739257507860) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 7822338320538517733428) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 1130531060557086752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958549) (lf 972888576092618814) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 14227947604) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1080963973643976758) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237781) (lf 1130531063107223622) (lf 121510599237781) (lf 121510599237781)) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 954848888949997596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65425170161687) (lf 1117010363385938006) (lf 65425170161687) (lf 65425170161687)) (node (lf 6376087639) (lf 8560289124092278980616) (lf 6376087639) (lf 6376087639)) (lf 3375445)) (node (node (lf 1335331) (lf 7822230229749414133804) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1130511268005314572) (lf 5033746499) (lf 5033746499)) (node (lf 16712081641) (lf 1071939182068744214) (lf 16712081641) (lf 16712081641)) (lf 102263909990407))) (node (node (node (lf 79174032212100) (lf 102266124582956) (lf 79174032212100) (lf 79174032212100)) (node (lf 1044931881915957412) (lf 963869283015376948) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886822541) (lf 1130511269750145062) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023607) (lf 1044942872669454404) (lf 2023607) (lf 2023607))) (node (node (lf 11879456909) (lf 136354475212896) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 8265105217603160948794) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 1103512765488545886) (lf 135804250415255) (lf 135804250415255)) (lf 3391773)) (node (node (lf 837756402579759242) (lf 9150593952646429409308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120606761) (lf 1117015860944126048) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401054597152) (lf 8781316788803793485836) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490145)) (node (node (lf 15235113123) (lf 7822257251347178405932) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 1130512368053829652) (lf 6778626117) (lf 6778626117)) (node (lf 131957301805228) (lf 882793493264105504) (lf 131957301805228) (lf 131957301805228)) (lf 16107233392)))) (node (node (node (node (lf 1597573) (lf 102263910252602) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 1008900880974168108) (lf 30239321546787) (lf 30239321546787)) (node (lf 4765294601) (lf 1130531059885998102) (lf 4765294601) (lf 4765294601)) (node (lf 132506990739632) (lf 909818389160509478) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1130512369932877872) (lf 16040714443) (lf 16040714443)) (lf 7986864191)) (node (node (lf 46732801187861) (lf 9150359765465805717532) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 1117004865827799116) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 747672310303211528) (lf 123709622509781) (lf 123709622509781)) (lf 3522861)) (node (node (lf 1302559) (lf 819747497869492264) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 1130484879457419272) (lf 4094124085) (lf 4094124085)) (node (lf 16040927431) (lf 720657308400746516) (lf 16040927431) (lf 16040927431)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1117015862219309152) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 7896026217641687826484) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159817) (lf 1130494776672829472) (lf 7047159817) (lf 7047159817)) (node (lf 2023635) (lf 8781532981377116962864) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 116561923440716) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 8265096208204882935862) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 138004279394366) (lf 14430150867) (lf 14430150867)) (lf 3383707)) (node (node (lf 47832446984211) (lf 8855256896282189807644) (lf 47832446984211) (lf 47832446984211)) (node (lf 134152566751396) (lf 1117009263874310228) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558295504352788506) (lf 882780299124572168) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227975)) (node (node (lf 14966579351) (lf 92366091010088) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 1130531058946473992) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365787725990) (lf 999880487445594132) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3416479))) (node (node (node (lf 188423) (lf 102265856147496) (lf 188423) (lf 188423)) (node (lf 7046766601) (lf 918833287144243252) (lf 7046766601) (lf 7046766601)) (node (lf 113263322349706) (lf 1130500274499485732) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007221) (lf 127550328799294) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 123159664394326) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 100062672486454) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 999910175803162698) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195157)) (node (node (lf 50029725442067) (lf 8855392004271011168284) (lf 50029725442067) (lf 50029725442067)) (node (lf 135252212596886) (lf 123152416637018) (lf 135252212596886) (lf 135252212596886)) (node (lf 123160269340878) (lf 6051198665889813790732) (lf 123160269340878) (lf 123160269340878)) (lf 3490133)) (node (node (lf 3422871587) (lf 810742497637990444) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1130522263121756172) (lf 13624713411) (lf 13624713411)) (node (lf 136355549880488) (lf 891795194960723990) (lf 136355549880488) (lf 136355549880488)) (lf 12080734260))) (node (node (node (lf 92368641532036) (lf 11543461932) (lf 92368641532036) (lf 92368641532036)) (node (lf 1044931881915941000) (lf 1008905279020679220) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062970472097464460) (lf 137999850012710) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13872496543863466164312) (lf 999907975236288582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 16107044970) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1116994970223067194) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 7969624018563054534664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178785)) (node (node (lf 18143888236565) (lf 1080949679992946716) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399003) (lf 1117024657037197412) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709958095008) (lf 693631312589963276) (lf 123709958095008) (lf 123709958095008)) (lf 3424613)) (node (node (lf 55528894308389) (lf 7896125292435443646508) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 1130534358286712852) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960495) (lf 8560181050895361425440) (lf 7449960495) (lf 7449960495)) (lf 92368305684520))))) (node (node (node (node (node (lf 548869) (lf 1116987274916986924) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 7896161321232462676012) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561454579844) (lf 1130494776001740822) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856913489) (lf 792723698531827748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155211) (lf 136350985551916) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 1008905279289163828) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1130500274902138922) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521933528) (lf 1044953867785797712) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5570256915) (lf 6862945485923151052828) (lf 5570256915) (lf 5570256915)) (node (lf 1080961229026328720) (lf 1116994970223198266) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 7969687068957837836296) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 18143888187405) (lf 774711501998358568) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 137999045009434) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859779) (lf 7231844329804901122060) (lf 1859779) (lf 1859779)) (lf 3391851))) (node (node (node (lf 1335435) (lf 1116994971498381370) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1008900881242652716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973270537) (lf 1130496975293464602) (lf 5973270537) (lf 5973270537)) (node (lf 811091) (lf 891803991053746214) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 12214550582) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8855274924974350483510) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1130531061630828592) (lf 6510223437) (lf 6510223437)) (lf 210014640521278)) (node (node (lf 99516339626117) (lf 7896017197248293535772) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 8265105231896812109908) (lf 12550824099) (lf 12550824099)) (node (lf 123159866687700) (lf 792708306576998408) (lf 123159866687700) (lf 123159866687700)) (lf 3408183)) (node (node (lf 2080595991) (lf 918826690074476584) (lf 2080595991) (lf 2080595991)) (node (lf 499741) (lf 1130494775062216712) (lf 499741) (lf 499741)) (node (lf 16040878279) (lf 8560009907512451268628) (lf 16040878279) (lf 16040878279)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 8855256909476329340980) (lf 2751782921) (lf 2751782921)) (node (lf 58829040083011) (lf 1130512368859136032) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859795) (lf 972885277557686334) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 13691076684) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 963870382527004726) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1130522266879852612) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 84023517546408279781031942) (lf 8264979100320919928860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 117654858448982) (lf 4228309031) (lf 4228309031)) (node (lf 14832804045) (lf 7969885227341442498568) (lf 14832804045) (lf 14832804045)) (lf 3490121)) (node (node (lf 123705863954589) (lf 92366091092008) (lf 123705863954589) (lf 123705863954589)) (node (lf 516129) (lf 1130488178260787212) (lf 516129) (lf 516129)) (node (lf 62129454227497) (lf 8781397859094644441110) (lf 62129454227497) (lf 62129454227497)) (lf 3359103))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 8265096207105371308084) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 137999715794980) (lf 44535388872717) (lf 44535388872717)) (node (lf 974935) (lf 1071984262045827134) (lf 974935) (lf 974935))) (node (node (lf 3288473609) (lf 819290) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9150666024534118629430) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 134705073340496) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 85768618590236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691421737) (lf 136347495727194) (lf 3691421737) (lf 3691421737)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (lf 3473755)) (node (node (lf 11476967587) (lf 7822239236948668891180) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1130488178797658132) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 720660608143589402) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 837769590141796359) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 954857686116761644) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165251) (lf 1130511268676403222) (lf 13893165251) (lf 13893165251)) (node (lf 1657386792662138928) (lf 765703200279183398) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1155085) (lf 116560312827956) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 98963160858676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1130514568553513002) (lf 6375989323) (lf 6375989323)) (lf 25502318652)) (node (node (lf 14161191059) (lf 6715389547731715719196) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8265105227498765598796) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 6493992579054663139336) (lf 6510288983) (lf 6510288983)) (lf 3195179)) (node (node (lf 86322065875085) (lf 8264952085320225423400) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584825526706189451290) (lf 16845283390) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 13134604255219359170628) (lf 792710504392294412) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539307))) (node (node (node (lf 1597603) (lf 1117009265149542484) (lf 1597603) (lf 1597603)) (node (lf 12282306727) (lf 94565114347564) (lf 12282306727) (lf 12282306727)) (node (lf 5436383241) (lf 1130512368456482842) (lf 5436383241) (lf 5436383241)) (node (lf 2023669) (lf 1044928579018145834) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 131953610063926) (lf 139275) (lf 139275)) (node (lf 11068316686594672459788) (lf 918834385582129206) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7584096337) (lf 138002265882686) (lf 7584096337) (lf 7584096337)) (lf 3227907)) (node (node (lf 810733704834072708) (lf 810733701947621404) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187605) (lf 116555346821204) (lf 3557187605) (lf 3557187605)) (node (lf 136354476007636) (lf 882780298319216648) (lf 136354476007636) (lf 136354476007636)) (lf 3506491)) (node (node (lf 6375596055) (lf 954855487093506088) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 1130511267736879112) (lf 4228341815) (lf 4228341815)) (node (lf 16577847463) (lf 882786895388983316) (lf 16577847463) (lf 16577847463)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 10469802012) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 837768493448773684) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 1103500666699710496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007157) (lf 972886377069330494) (lf 2007157) (lf 2007157))) (node (node (lf 1433735) (lf 14227816532) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1008906378532306998) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 138001997496390) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293453)) (node (node (lf 963857191810515078) (lf 9150422815860589019164) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307680279) (lf 8855446079352376918102) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034775) (lf 999873890375827464) (lf 53332690034775) (lf 53332690034775)) (lf 3457357)) (node (node (lf 1008894837821505680) (lf 9150666016837537234984) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 401441) (lf 1130496974353940492) (lf 401441) (lf 401441)) (node (lf 8121098345) (lf 891795194289569814) (lf 8121098345) (lf 8121098345)) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 136350717116456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447385737) (lf 9150539922645040398388) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849541) (lf 1130496976098770982) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130775) (lf 8560181070686570725444) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 15033204832) (lf 5436219409) (lf 5436219409)) (node (lf 7583703085) (lf 954865382698156090) (lf 7583703085) (lf 7583703085)) (node (lf 122610110881991) (lf 1103503968992739416) (lf 122610110881991) (lf 122610110881991)) (lf 3244315)) (node (node (lf 102814874558611) (lf 1008892085149630492) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623145) (lf 123152416669792) (lf 8120623145) (lf 8120623145)) (node (lf 53332287299617) (lf 7969660049559096819724) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 12013854883) (lf 819749697295401004) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1130500273425743892) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 972865486348337184) (lf 16175177933) (lf 16175177933)) (lf 15033524320)))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 8265105209906579554348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436399685) (lf 137998776270870) (lf 5436399685) (lf 5436399685)) (node (lf 1085498367919587504) (lf 7969786164642314584102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000833945388945089052676) (lf 12080414772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199746654346) (lf 1116991671688314932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 1130531061228175402) (lf 7449862223) (lf 7449862223)) (lf 1941725)) (node (node (lf 12013756563) (lf 7895981168451274506268) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 1080976068271882316) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 747672309095251976) (lf 66526963769429) (lf 66526963769429)) (lf 3375405)) (node (node (lf 990879889489084556) (lf 7527091329569755938856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451504222362) (lf 138003608412254) (lf 137451504222362) (lf 137451504222362)) (node (lf 16040927459) (lf 7305604288900155785236) (lf 16040927459) (lf 16040927459)) (lf 3408241))) (node (node (node (lf 1409359877) (lf 9329000538) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 9150666019036560490540) (lf 1384489) (lf 1384489)) (node (lf 7047159889) (lf 1130531060154433562) (lf 7047159889) (lf 7047159889)) (node (lf 2007219) (lf 7453367408067613327408) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 12482986042) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 9150503894947532996662) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 118755108257854) (lf 5839167571) (lf 5839167571)) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 7527091322972686172188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 9150593983432754987092) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558297154224275530) (lf 999873890375680008) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3547567)) (node (node (lf 14966595743) (lf 963862686348263464) (lf 14966595743) (lf 14966595743)) (node (lf 516151) (lf 137997836746760) (lf 516151) (lf 516151)) (node (lf 1108016365787955366) (lf 8191237155624174780436) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 94569274638376) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 918833286070501428) (lf 3288670217) (lf 3288670217)) (node (lf 113813212455107) (lf 1130534359092019232) (lf 113813212455107) (lf 113813212455107)) (node (lf 958517) (lf 1044946171204288574) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 131955623329876) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1116992771199811638) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1130534361642156102) (lf 119311307415701) (lf 119311307415701)) (lf 3260687)) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 1080981565830152278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087583) (lf 5534689831825006821388) (lf 6376087583) (lf 6376087583)) (lf 3391829)) (node (node (lf 2617548835) (lf 7896017206044386557996) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 1130512367516958732) (lf 5570650179) (lf 5570650179)) (node (lf 16175145129) (lf 7305793441184017317910) (lf 16175145129) (lf 16175145129)) (lf 10470121500))) (node (node (node (lf 756683911430455428) (lf 112161729380396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 963869283418030132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062970472097464516) (lf 1130512369261789222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577650871) (lf 8191327254005001420868) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 868452) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849705) (lf 1008908577555562554) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 1130534363252768862) (lf 118211661586583) (lf 118211661586583)) (lf 3440925)) (node (node (lf 837755303000948874) (lf 85769021325340) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 991273) (lf 9150666047623862812768) (lf 991273) (lf 991273)) (node (lf 123710025179297) (lf 7231799293808627335180) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 1351717) (lf 837764094731173932) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 1130514567077117972) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 7969876233336327274528) (lf 1957999) (lf 1957999)) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 1008908577555300359) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 94564711612460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352519) (lf 1130534358420930582) (lf 5973352519) (lf 5973352519)) (node (lf 974965) (lf 972868784883220518) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 102266795671606) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 7896044233139708969014) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1130514568956166192) (lf 14966972615) (lf 14966972615)) (lf 7986733119)) (node (node (lf 10182836931262867980292) (lf 6715425576528734748700) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 1080976068272013388) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 7969741112153366380552) (lf 136903762043093) (lf 136903762043093)) (lf 3178801)) (node (node (lf 2214846491) (lf 837761895707918376) (lf 2214846491) (lf 2214846491)) (node (lf 4094124077) (lf 1130485978969063432) (lf 4094124077) (lf 4094124077)) (node (lf 16040927399) (lf 7231844334202947633172) (lf 16040927399) (lf 16040927399)) (lf 3506545))) (node (node (node (lf 2483134469) (lf 136348770959466) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 819754094268170292) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593296452) (lf 1130496975696117792) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 2023603) (lf 891809488611885104) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 117661435084876) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 954863183674900534) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 138004682096702) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 10256632915856606773254) (lf 7527109337371195686940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566751380) (lf 1080980466318524500) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765570287405265141786) (lf 7969876220142187741192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260743)) (node (node (lf 999887088878043286) (lf 1116985074618417192) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 516157) (lf 1130534357481406472) (lf 516157) (lf 516157)) (node (lf 1108016365385072806) (lf 6272586621870053474326) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3441021))) (node (node (node (lf 319495) (lf 112161460944936) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 8855355988668131672116) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 137999715647524) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 130849266335806) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 14362116182) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1080963973644058678) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1130525565817438282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227925)) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 1080987063388209242) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269340830) (lf 6124985642184786214924) (lf 123160269340830) (lf 123160269340830)) (lf 3424599)) (node (node (lf 6644097059) (lf 810742498040643628) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1130525561656688652) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 909809593470238742) (lf 61030076801099) (lf 61030076801099)) (lf 12214919222))) (node (node (node (lf 106507) (lf 123156845821996) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 98962758123572) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1103503965637296166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775456473) (lf 1044943972181082182) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 16643981418) (lf 1543675923) (lf 1543675923)) (node (lf 132503030800529) (lf 102261695742010) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571222) (lf 675614715057192968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211553)) (node (node (lf 18143888236557) (lf 1116978477548781596) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 1117024657037197418) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709958062240) (lf 7231817308207136849932) (lf 123709958062240) (lf 123709958062240)) (lf 3457381)) (node (node (lf 55528894341157) (lf 918828888023990316) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 1130488178931875862) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503521126143666798638) (lf 972865486348484640) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 92368037298216))))))
set_option maxRecDepth 524288 in
private def p33536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22627ffc6450c6207dc19e8089053a18e4345802b02160a645f88c89066a0a7c64d836d04ce3ff63418a969ff70ecc6154ff985320a5c01580d31e0d01061d980408e0b08bc1ad438d868e309218bc1b31e8d01061cf838b071a0c5c189831105021c1402046db808e03c475c4041853a30ac5d68ff717a6086460680f11f46063462181a11fe22fc402e813f0dc61b9c3da87930db61c2c7fa8f21008231cc1308c5e9fef0a9c1518c5f04d6326a382cc2b1fee310c0d98f4717a603743824ff781ca1c1210cc1b904311c167f9805b053a01bc35f86c10f6a1edc38286dd1e4231cc7fa8bd3054e0a8c62f825f19353fd6044868b1fe22fc408f817b02ea05dc060801901493fc6044868b1fe13fce044868b006a00dc5e98bf11fe3042c0c781768e530c4c1dc838a832303cc0c846bd8d7a1ca27f7cc270bc630c27f6c04b1e1d157e2af8ba09fd71a442518fe98c3a180a7f3c25919e53f9602580749fc7190431c86030bae16ea7f0c2c9059631ba7efcf97046e08946374fdd884632427edcc97085232327ecc0491e1d3f5e249848f1f893f561278c589fa703c47d14f178182031c78b4fd19fa23f4c5e1817d178d3f4e0c3817f17cd3f465f48c2103062f2276cc04b1db13f3e6478ed719193f360ed82269f971e9c3844fc9827e30227a2c05f04863d127e3c491092a3f1663c8ed718ed3f0e02e80bb1ebe051a7e0c4e309d215946404fbf8f921ca27dec3dd09013eee76b8cce9f7303ac0738ba29e3b3c741794eab884631f20e5cfa103951e86316868f1d561e827dbc7c70d4d3ed63288f030f8f1a3c75587c68ef33a743bc4fb3999e3ea46744fb197ae3ea45ef4f2b8c5a3cac3bc4faf83d616423dfc7bf0d1d3eb602880a49f4b011c7d24fab8f6e1c3a7aecf5d0e113ea624f8f80833f067c0bf80bb012e3e9e36887b50d8d3e9607880749f47021c02380a49f4301947cfc0751f3b1a4c023804903313e6e248849519993e6636a80ba9f2f017c0308c769f2b126c2b24f9383aa0a6a7c8c1db04413e3e1ea840c9f1b019403a4f8b843e040c7accf590e153e261ea8f8789d210327c2c02b05353e0e7a38c409f0313e42b24f7f892212547becc9f1dae32727bdc5e307aa14cc22a4219811208627bcc0491d753dde76b8cd29eeb118c4644f7380ba3d6a7b8cc2f1dae30c27b6c0f71ed93dbe0378003027d3db602580768d631ac47b5c6e5027d3da67af80ba9eb73d6c05d4f678f4e1b927b2c3cf18a53d8e2fc886c9ec3019c03b4f5f8dca3d763d386d49eb71b5c7accecf027d3d5e2148ca69eab178c6094f538102020c6134191810e064478b4f518f6a1b8a7a7c05d0072039478dc06f01763c6c35f4f4d8bf602ea378c7930de131866308ba5083a318a7a5c237046a0d1409f4f2d9e5a1c127a4c1a7027d3d1e0c68f389e8b00dc0374f438f6a1c127a0c06300e53cfe3db86ec9e7b079c14d4f239e461b6279dc04700ed3ce63458f37811205d278ccf1902fe021c5f146ab8d561afc0374f3582120532799c6e70f261c2a798c13f00de3cbe3718f2d8f6a1afa795c7c90f413ca60768cec9e4f011c03a4ec3811a3b0a792c05d027d3c8e10f86b58d6a1c3278fc7cb0f0f1ef43c342198d163c7a108c21100360862790c1db043d3c7e08881789e3b02ec38f8f1b8f6a1b4278cc17b02fa05fc5fe8be31e2f013c0524f158926123c789ccd71dae338a788c1e504693c3e03180788f37183c35cc6b90f353c3602680769d3f19843528e9f0cf93c2e07880769e1303dc0394f078d161a16044817883e3196c28f868483df07bc0f8864c8d771aec3d94f058cb61a62781c6610d4d3c0633e86510d6e1eaa77ec65d1df91af635e87b98f721a3a77fc5db06013bf618c833e9df719c47764ef98ae61eee3b886b78d6e1eec3474eef9dde15ca340c6590d013bde0f480309de7196425e851f1de53bd633486a69de704ac26d4ef18ae23bbe3ab87bd0ee13bb632c86848f471e8c31646f78dee1d663d787589dd719642ea866d0d053ba63b487770e5d3b9e3aa87618f921d82772c7610f921ea2340c5d50d013b8e31687650f5e1e8a770c68b072a0e5c19382948e4b1ebc3924edf85c60a5276ec6a30c1a1f1c3e487949db7195428584b70995100e00c802d08053b66031826f00f13b5e046849907c6117276ac65d06793b4e7698d4d0842351a769ced11aa210946a243998d160e62768c437083e352a767c7930dcd3b3618d833c9d97032c06880309d93194c2ca81eb8d1e1df43d787be83d307a40f5864c9d8f01a424c84149d8b02345dd8ec389361172760c0f7036a072275fc6150c3a0b8425180d89d7b150c23e44b3890a12ca0e5c0f7036a072a75dc0f71d73018c03a4eb7821204c20e9c543090107360e980c103993ad62f986988d1319643444eb38bba19b4342450380c603e4135807689fb140c31e84fc8abf2ecc2998bba8abb157c06a855c9d63152c34c4eaf889214dc756c68f0ec23aae3e487b89d5311242f54ea78f561dee3de877a9d4b0aac347871b0f3a1f0231ac6430c6a17cc751c5430d313a86224853c9d3f1ea474ec7c90f8d3a6e08c8172929b0e6c1d3894c9d330e945084e97897e13040184e9585de1842749c313075e0e6c1c44e918a9e12ec29b4e8f85de0aaa33ec6510cf93a3625484af1635) (ReplayFast.packedGroup 6 0x3cf483487930e064202380c0b3033a1c0416b8f3180b63dbc3b7870d043e003c0028f309eb302cc0dd819d01a6031c02d868b1f7a1c0416b8f5920f23dbc3b7870d1e42087c83fcf9319293dbe02d86c50dd23dba7accfbd0e020b5c05981b3033a034c02d80e501ba2f247f8905b17d230fc07f8f591e4141e67de870105ae02cc02d90790f261c2c112507b892e3c5283ccfbd0e0202cc83c870320f53d767ae8224a0f706cc06a80d30d42315c30190830876313283ccfbd0e0202cc10c86450c72086c1b190808e0302cc0d981bb033a031c02d868b1fe6310c65d80e500de1afc36187b50f4e1b8c380813f028a03f42a9907a9f7b055c8068237047a092c7de80d3018208dc18481b3047a092c80c80b30432191431c821b06c606ec02d907920d21e4c840908520fe1a848158c68a10b06cc0dd90830e0633dc3098cf2a10731543098c56a1031a2c1d98aa0a0ff08dc11e824b02ae403406980d5037603041849079018e1a4c34885e30d42111c66f507d98923b5c62347038e061b9c0ce80c700b61a2c09f814501fa153c83dc17702f6071283cd07b2092325483c8c96a0f731a463586a10c2631b283cc6130d42326280cc0e5043b03a462640b382ae403410e8351016608dc121823d0496326c7decc5f197a412464480d50182034c06386930d220c248158613197e178c657844788b23ef422e421d836608646008c0d043a0f24835421d843240645e280350376306c8398c0d05ae06cc60080e5033a016c069907501761b4c3db86ad0da21ed435f86c702ae403406080c70d1601bc11b821d088e05dc0bd809520ef0a741804447843206cc60080d5018e00b407e810b08ba00545f28c13088e061c04b5019843206ec60d9073181a0b5c0d98c0101ca067402d80d320ea02ec36887b50d7e3fc45f2803700de08dc11e8c0320323eb283ac08300fe302482d8bc4a0e7123c2498c131dae3042059c1b301a6031c02d868b06a23fcc62180e500de1afc36087b50f6e1b4437186c920de02cc16582d1193632247fa905b05360a745e9802b012a05ec0bb506f8366310c07281bb1976067402d906f17e203fc0a084e9195a3b5c657808520e3123c05d506f8366310c07281bb1976067402d8ff117a601fc05d906d891e12242498fbb195d41ae64d83511815406610c9019180541a616881db20c1419e0d0868b011205e407e82d120cb076c09f90638dce1e4c830c70b044d417e08181a701060e141a88165208a3d9c3774f3d8d163174643808b1e791d0e3a18c38a093079c824505d80ca06f4278814e8e870e1464c47338e661d0a82dc0870d160acc14b505989063f1c64282e120af184c30150559f4e02ea829c7b720a31b4c05d431781ca037461e83171799413e643904d870a326a825c08b204d4126345808b05620a62802c6410c724012823c38502c94116081813ea0870e1414450418976153c29c503f80ce3c4281ec083051140ee30086910c2905d604486930d160b7c18080c101ea05d4783810b033540e6348868b058a0b0c81bc2dd0535409e3459026a06b1f2c395c7bd0e5540368148219201a0102819c6450c720d6a818c423185d40a6615868b205140be38a86cf8ede1b3a816cc23205703d415c83009f5b021c07a82b91f5940a61d988b8a04f07b4171829aa04b235408e8850a0471074616502198361a8460f501f85be08d280ec019008e066c0bb50098d2618c43219008a03717dc2df46bb8d761d72788c2df1e21406634980d3018206cc18082b90335405e3e587638f7a1d8a020c04106d622b23d6c7af0f59400636c80ba8eaf30ac10c8c0c8e431ef43ab404190d601047fd87212001402e2d88cac8e43402c3909007a00e310a80ac45d195d404e34886032023175c30e5007879e326a390d0072016086464d868b036605e40ba8f470056042c0bd8bd317e201fc070803d012a1b243db872120220a6c16382e505e632fc3058cb4a02318c432286390d220b041ae833f13de0d944ef500f85363222805c21920154036322863906b9402e322863906ba400e34583b32005402628e84daa00f1a44045808705822012800cffb1ffb30a41e28c2a9ff740047fd821920020ecc322863906ba303445686310c8a18e41a5836506da31cc12f8267067a3ff2800c6310c8a18e4345900104320d7455283b7181a0d2c1b28c7314a2097c19e50058b6e16ec2508602a00340046155003876e2a92800c6310c8a18e434583b7154a0d6c12f8267067a1a0c5288fff86e62c1a020c0410db91f4e34886188dbb1a2c45c42818cce154c35340418dba0ecc6158219181a017414e8ff519120a047ff8c731e421c343b786e90c8a18e41b18ad300823c1c0ce81bb197615540a2404187661b746158219181a017414e8ff519120a047ff8c731e421c343b786e900821cc439b87d301fa04fc0a181af0cce1a9a7ffc29d1fea322410c86450c720d747ff8c9b05462f4c1e7831718853ffe318864504be317c19e8a4503fe2b7236ec3b31ff61b7410c834b18193fe66578491197d3fd6044868b1ff11b7610c8c0d00ba022414e868b18e63ffc62f826103ca097c5d6829919363fcc64480e7054601bc5e986c11fe21edc5f886dd01fe0d947fa4fff81120a7431886450d1607dc19e8fff1e0e034c14b8c89054e2f4c7f88bf1066a)) (q (ReplayFast.packedGroup 6 0x76c80746ff83821b3609d806b037e32d421184390d9a32b42778cb88d9b03540668423085e32b465583db0829111e65682eb884632d2141c6ef0dda1e9c3db86e50dfe05040e2c1c509c6159c2ae422381660d2463940b381ca04ec035819d00b602cc1118c250102411437186e70f6a1e4c36386bf0dae0a0c05d82eb18b200e4128806e85d7039406080c700b60bac0378033006a2f347d680a518e20ad47f042eb80d6309404080e50182034c11b82eb18e23eb41808bcd053a0c5e01a870085071914320863906c631cc84083c92006112c6388c7920b23b5c2dd422381ca01ac0ce80d50182034c06386930d220a0c1d88317185240341118c232092309c1688f31046e092c1848c370c2630e42238fee844703940ce805b047a075c7b7876f0e1a088a18bc19d07620a0c072805b208a1b8c37387b50f261afc385831717a21b3401a823d00dd0ec6072824305963cc218bc05b033a411437387930e161b8c3da86bf0d8e0a0c07283b1062e039406080d300b608dc11e824b06020c2414e870320c20b641da8613192e412463547038102034c063868b03aa001414d8bcf0e0305fc04a43b59932412463643b180b6067482286e70f2641a2141c19d01a6016c14190450dc61b9c3da87930d7e1c2c1d88237048608f4366905b20560ed462d46cd81a63cf41dac1db05a2089a059c1c100d61a4c0cb80b30506020434981c100d6065c02d819d0506411437187b50d7e1b9c3c9870b076208f412182370dca1e9c377810302f6034c0b283b5209a3cf21dac0d320b640ac62d905f18bd0ec6072805b062f01bc002822285070394035819d01a60a0c79882cb05a230a482d8c26850701ac0698237048608f48168c28816701ac0bd80e50276067402d8c250102040c82286e70dca1e4c3d386d70dde05940b380b318f23b5c7558c76816702040ce86450c720d8c63990030762112c05d406b81aa034c06386450c721a2c10c81bb036602cc38083b500d60d8c18b8c73190230f45f58c7518de3fd414d829d005600bc0bb845d02f631e404283c9210231c4381905b0f262f34366809480d71c040d981bb0432412c84580ff1fd201aa07fc6930c72190c0418085187e323c7e78ed709d214142be8c910ada20c2035d08b20960ed438081b3037608640ce805b00d6322461f80e5050602ec36a80ff0f4e000c7b54283a09630fc34986390d16190c16d8c990b6215f46488505191a15b427483bb15e903fe38081b3209630fc0728c8921160ed40ce80c101a6031c02d868b0da21b543da87a70d8e1afc372806f027e08dc07e83c902ee321c0bd830101fe0a7404a406ba1220ed4380819d00b601ac0018ff3027e0b4c7b4406ba122422c1da8701033a0354063805b0d1601ac0bb802d01fa117409f86e70f261b5c39f80bb05a60b546578cbf0b623e24656406b836601ac1418fb905062fa40bd908b076a1c040d9819d00b602ec36886d501fe1ed43d3908f0dfa1b9415181451fe231025f4c2d30592326a141c17b21161c040ab900d036606ec10c819d00b61a4c31c868b0c860a0c84880ff01760b4c16a8287188632fc2d8857d196a1414656856d09d22bd207fc3b50e0206cc0ce805b0da21b543da87a70dfa1b9409f814501fe2fa47f8c55303892fa65e48ff117d142460d99018850705ec0ab900d0366067402d80dd211e0a7414180bb0da21ed435f806f046e05d2847c0dd21160ed4380819d00b6025436586c90f4e1edc37286d3028a02ec274908d85a60b5465685b1197d422e0d981bb197642261e38c52a10f337c76b8cc988ba334c1ee841d19910ed638081bb076a0d2465d5085891a124466985b119ed1ce62f18cde876b02cc0d9819d01aa034c063805b0d161ce418b8c73187a3f5c5f58c7518de3fd414d829d005600bc0bb845d02f631e404283b50f6e1b2404a8bcd20b641d61e48c70876b1b4c1da80ba98eb02cc7eb870118e60c5c0ab900d033a016c04182d301761b543d3873d18ea31e42f18c851f1231dc2ce906f990610ec63e4beb806a00dc5e68ff117d531d605980d5018e3b5c22e8c7707ba107463a47398e723fa624b848909263c547c9c5b1199d1ce682587010366016c7c987390e7a1cfc3da87a70f261afc36a86e71fd200e483a8c43191241bc07282d500de32fc12a859f197941e616d8c98a0eb0d243804fe98e023fa41a48c5e9fd31c048258fbd068a055c80680d501a6033434881e5046a097c131907920ea178c7f48f58a0f3035406986410c721a4476b8fe90b6941d61a48cae9f271c0402d8f9306923e1a630c0d5018e01ac6328ed708ba0f746304f8781aa031c6578ed708ba32b41e98f869f27412c3808157201a3e4c2f18fbd869232227c9c70100b63e247ac85b1069232b27acc349197d303e2d8859f18c6095466a47018166055c8068219180e412c6048c0f1826178c3808c1e981f03540638ed708ba30441ee841d181d1c062d8859f183a10a460840b3836606ec10c819d01a6016c05987011802303460d80e505ae41cc7ac907501761b543d387091f2608f460190491f9a30227c9c0d3018e1a2c790821f1f2630227acc2190e0230340d98c010792302a380c1b300d63d643808fb981ca3ee462047019eb202cc10c86450c72086c1b181b30376034c02d8701048608f464d8ca51882) (ReplayFast.packedGroup 6 0x7840b2907f875a1e8283ac2d3070a0044009816b089a0a3a7abc06b0166412c7a99059190e0b4c0ce805b01763d5c36a87a70dca01ac82c8c290166067402d859f19521a8465281bd1816040c1a4813ea0df1a84652505981660354069869120b224264848602a01f1244807505980b601ac05983cf20960c5c1e29058a01f403c24b906e86ab0d541a787a0a0df12540db8f3ca0db3b5c66f5059a0963d4c0ce8f8b188630ac5c78cbf191232ec0da906d181a02ec08186d30f6e1bb43a48f870bc614cc22a83d702ce05ac1ec83a7202b1a6c1c387a09f0f067483680bb0daa1e9c39e8f869fb713a47e1428b8166412c644806b1ea60354063805b0072076400a828b07a6178c80a4f9b9f36335c2468ce28e4732ec0de8c0c8d87016c01c824f00de1b0c3d3872305e60f2414f8c889eef1b4405d4f718b62167c8258fda983b16c42cf8cbd085232b2484c59f0c390c5e5f482cd1911087678e83c919120a7c62f40b3983a06d40598c3d18e641d4059831720ae41ba059c909062e30740da905900d6016c059821d186a314c04080e51eee3dc483e83c9194941f6320863920ae16ec6748ed7090a337a7bbc21d062e4164121824b194a415c6794f71833a02ec36a87a70e12034c063868b1fc23e4483f421d921203540698c1d036a01ac0ce80c700b61a2c7bb821d1842039463a8f15053600bc0ea845d1fc202146184f159ea6309c0ed8fe098eb123c2498f70843b3ddc4848c1d036a067402d80811e2a31d410e8fe1091e124c83e4c7581a6031c34581d503b631d278ac0811eee2424069819d018e016c32086390d16039478a85c10b76102c76b908f03aa00140ed829b1f9e123c78d508f9fc21224843c48f19b13c5607280811eee02cc4848317033a016c78a81d71fc21224843905719d53c5605983c91e29421e24983c920d3329c2ce8c9c9eef02cc121823d04963c5603583171fd230740da85f701aa034c3018f151eed3fa66149057186d3dde8418c409e2b0c5c60e81b520b23c54653859d193a108c6514f158d26190431c868b20ae16ec635857d19d63b5c824856d19c2325c2998c59870a2bda059c909062e30740da90590166067402d875718861c0465d808101ca41b47f082430496326c82b8cbc9213035406983170c0630740da9059016601ac06386930d16316416b82cb05a21d5c6218cbb1912326c14b905720b60bec65e819717a615f465a824b1211316606a80d3062e180c60e81b520b201ac06386930d16309461e8c7319020b4c1668c6f18e20a5c82b905b20920bec6418197179a31642be8c7d04aa24260bf856d12110c5e18b883190620b6416d8c729063321416b8cbe862f41a460e81b520b201ac0ce80d3018e016c3458317190a30e462b8cbf19ee3c5404080bb0da21ed435f883119320a6c0f3873f18d920c60358c390102067402d8f1501761b4c3db870f0dda035406080c7070a076c144829d1e3205a42998ce31dae117466b83dd088f10746654317a0d241640358317190232ec61a8447192a0e144188491092a3cf67bb8cde9063111c64a81db00d630d4040819d01aa031c02d80bb0da61edc387828f0bc6421a223c06b186a02040ce80d501a6031c02d868b053600bc0ea81e708ba31a466f823d09223f8218bd069062e111c7f4883101a6424c8478243047a3cf2849c6a10e01423e24b819d00b602047f04fe980d61a846154447862e125c035819d0106111c6128c2903b6090c7f44317892e41a403580d5018e0c5c8068c25211e3fbc76b845d185e42461ee9022a11f01ac0ce80d3018e016c345829b20b641240ea8bc7184601fc840c23d1fc10c5e60e81b5062e1a846214317892e41a40ce805b010202ec22386d10f6a1b1c350808101a6031c3458c89052e416c14e831717a5111e8348497033a016c04080bb0da61edc3a490811dae1a84223508b884632b2840c081092e1a2c3508b8f195e14cc2f18af908aa0dfe1bf838720c31a6c830502d8d1640b462150738bc62be2834cc1d036a4062816cc49070a178c2998af8983b02cc0358bff20b2306c063868b01a63074604829b180e079c601823d20e640b4040819d00b642047f082d7181930760599059183641cc603902d00d62ffc040819d00b60b448348c1f183a0884386876f0db202ec840c0e9182d3076121824b1816415c60e50698166416460d86a1181941861eb83d90f41417e1238220a0af03540699056a0b302cc0de8c0d036e0f1c600504d890a02ea816c0d3018e1a2c0ea81db05363022807c491092a41f27f8c5e319113fa616c805b01ce3f8605d86d50f4e1c241104c75853630fa059c06b18ea02cc6154f8b836e310a059c0b3048e04ec63a80b30c8a18e41b1834b0e02067402d8f8b01aa034c06386930d221a2c16582d105b2326c6448cbf05360a5c82d8603005e2f4c17d845d196a11f46578463132d31d6059813b0c8a18e41b18c748d9f0254367870c9f731a2c1d989949ed7076c1c28f69853a0a2263ac35107661a2c44f40b3816604ec03580d501a6031c32286390d16190c6128c3d036e0d8c6398c8115ea14cc63c8ed708ba31dc282802f09d20a6c6378385076e2a7a57ac3b7210120c63508c728e7f016c11e8703807201ba111c10301020a0c0b240b38166088c1a886fe8e03034c063868b03aa))) (q (q (ReplayFast.packedGroup 6 0x400c37f4b99868a2e6465f8f13200617941aa4fbd97ca2f147d690b09ed305ec623817d02fe2fd45eb8fad1e2e3da46314ce580d602cc8258f53033a016c05d86d50f4e1b946048fbd2089303e0bd815b171a01ac059904b1ea606742d88c4718223234656817f05a62f5c7d68c0f1e9e318a66ac0b302b63e1c825828b00d63d4c0ce805b0e060e1416980bb19ca1b4c3db86ed0e1e2fcc0b2800f051e33546698cf71dae1ce266ac15b19a93e1e7bd907b19a642148364f7b8b62334c2448cce99cb05ec059904b02b60a2c38182d3070a01ac7a9819d00b602ec36987b70e1e2fcc6728cd319ee314c76b817d02fe337c5fd8bdf0bc63c5c14e828c99cb1c0c66ac5330d423c4a5f9c15b01661c8e2cf85b119aa10ec6674703995a32ec76b84e78a6632ba145cfcf0a6632520adc70309ce4164059904b0d161c8c0ad828b15f2322465f8bf318c3178c657428b8e46056c63084e7033a016c1458ce51f16088c6064ce58e4633927abc10318110a2e391815d05151c8e63084e720b2102c059904b0c72190c0e081b71eae322465f8bf3181a14142748caf0bc614cc5a3415b82b6139c84b905900d602cc8258f53033a016c3918f7b18c2139c03580b320963d4c0ce86d30f6e1bb40b3810318191c8e0ad84e7212e416403580b320963d4c0ce805b02c61c8c7bdc0bb05ab322416a8cbe8e47139c0ce86d10daa1ed43d386fd0dca33942a68f8b038b1c8c0e290ae99cb318403581be98c3139c84b905900d602cc8258f53033a016c09d8723191232fc16a80bb0da61edc3a48bf31ef632ba5f9c4e701aa031c22e841d07ba32aa0adc4e720b2102c03580b320963d4c02d86390c86057c0ad828b038206d40db8f57181a14146448cbf09d20b545a385e31f0d2f562748140851705ec273909720b22e3403580b320963d4c0ce805b191232fc62182d502fa05fc05d8bf117a61b4c7d68f170f6e317c14e86ad0e1e0a2a273d09720b22e3403580b320963d4c0ce80cd00b641e405d86d30f6e1bb4387870309ce06d40db8c6117aa33940b28c3b001e0404081828917ca0a745f9819118060a9c5e24ce58166412c1c28fdc98c33d4c630816b02064082630c743070a42625eac17b00d602cc8258f53212e067402d905920f202ec38184e7036e06d436987b70e1e1bb45c6815f18762f546729091205a429c14e8c60a14f035406080c70d261a4405280ab003a014c22e8476a1233eb4816d0a70d422f8a672c08f0306429c3508bfc97ab03340ce80b300d6412c7a98b8d212e416483c805b01761c0c27381b5036e30ec20e86d30f6e1c3c06a80c70d261a445f98ce5205a42b4630829d1e2e2f54855847c98c301ac059904b1ea60a2414681d918da178c6304ce5819a034c0598b8d20b2412c38184e7036a2fcc0608691011e0b0c180830704ce185261dd09919312fce322863904be0d747884703a0b201ac06a80c72146424422e44e7a166139c03580b320963d4c84b819d00b6416483c80bb0da61edc38786ed0da21ed435f8b8d0182034c3498385083a0594007810305120a74214842708461c0c6758ce5182e331418281bd0baa15f45f9810117f12fce26b852e89cf01ac059904b1ea6425c0ce805b20b241e405d86d30f6e1c3c37680c1018e05ec2738c3b1fa242a41c2841d02d6003c080828917e60a7402980a4a15330fc0be8bec9877139c0bd806b0166412c7a99097033a016c82c907901761b4c3db870f0dda2e3406080c721660e14854816b1876003c8168289053a02942118bdaa16702cc622d04b1fb9139e3498c450afa06f427390b902ba01ac059904b1ea6425c0ce805b20b241e405d86d50f4e1b940be90b517ca12ec85b44e78d2631142be81bd0166412c0358f5320b241e484b819d00b602ec36987b70e1e057c5c686d50f4e42a461d815d02f61b9485890b309ce42dc85cc423189942de03580b320963d4c84b819d00b6416483c80bb0daa1e9c3728181208a0d14211900319da32445ca85e106a93116059904b00d63d4c82c9079212e067402d80bb0da61edc387815f171a1b543d390a9187605740bd86e5188a06f42ae84e3216642d40a08c00a16b05f48578be4a16701ac059904b1ea6067485790b198122f146018f171ed307647b450af80b6050261dc17f187e30ec0ec82a7051131165c6905900d642a40bd81bf188a05f40bf90af17fa1a845fd50af8c621914084902d067a04ba856c0d50182031c22c80a717b214cc5ef502d80ae013c20e8bd4988b02cc825905901aa031c62b8c3f18a610748168c4521570f7422e50a98166102c06080d3019a1a4c32286410c72079412f82350b6a0c242ea835d037a052c2be852d084e108c672470380b608dc12f82670e0631aa853cc1b17f62f7c081818302c942960f181e10f41428e059904b00d642868068fef1871427e2f18454a13b01ac059904b184e067402d81bd181241141d78222a13706dc84cc6a1192941e61699078a12f416424a848719d942562148ceaa127138c847c103028141660598f7f8b3e10a42118cea9eaf3e2c65d4b8da0b2326c0599059171a3dfc654859f0b62329c2148c9c971b02cc8259059190e0b4c0358c29070a2e347a9819d00b61a2c05d86d30f6e1bb43878f57193a3b5c64f85b11952178c57c828f051a1a7429a800f03c6) (ReplayFast.packedGroup 6 0x204035805b0d221a2c0459027052e0a6c640829d0042079c06c8c6905fa08f4652861d058a0b2c78e85d7013605644834f19813e33a4250842319a53c5e07380dd17a12086121822081670a843d0409f813e0b9c17082c701ae032429981ab010202cc4108c619dae11741ee8c61084633162178cc098c3139c667482180b6336464f8c7901d212241c3c1db02c3090c7f040b3813e0b9429980b2813f027c0b08387011a11741ee87030d87108c273c41d19890e1e04f84e6843b15b44104161813e14cc24e8cae813f01ac349869102c209fc169821d011a3b5c24e845908ba180c0178023003a0f7430280d90902036c079809f01ea404c30e859f042631846318c470d86327210ec16105a6087429981ab0102016c5cc8cd901d2122405d86d50f4e1c242118ccd0b6231e41a88fcc843b01940d5808100d6016c349869102c209fc1698387011a3b5c24e845908ba0364301802f003a0f7406d8605090203cc04f80f50c3a404c2cf821318c2333c63b8c47193a1224121821c98c306ac040805b0926108c6338c7d189a328c11e821c870f14cc0d5808100b63364074848901761b543d38709084633342d8859d18f233841258f9082c314cc0d5808102c22e4c059c0b31f9d05863458c8f0116409c14d81d503ce0e1a0adc16118c2056c175870298c332ec040868b070a3254045902705ca2e4c14d8c8119be07540f382d718d208f4674805b01d212147f04bf39e4602ea0adc53302c20204345838502b60a2c045902705ca0a6c0ea81e7070e2e4e34588b981160b9414d802f093a11721c3c05b19b231e463280e909120b5c840415b870a02ce299868b0156023424e845d005e108c64882e5053502ae2118cd880d701ac05580e9186602ac07480b30d16056c0db83871f7622e47c98b9317e632ec66f8cf7070a41ca5f9cb93117202ac07483871f761a2c5f98af91e2e1a846304f17816602ac07483871f2633b2672c4e302812fce05580e917260e1465a4b93816602ac07483871f26412c64c815b2136322245cc0ab01d20e1c7dd815b036e02cc3818f930e22303c1c3815b036e02cc05580e91f261c44825828b0e060e1434585e311711b3667b84e9183d0e1e82c815b036e02ac0748cb506ab33b43508ce88447303c671415ba03202ae059806b02b602ac6178ed70b62428a055c15b00d602cc8258f53033a016c0558223036a06dc0e28f8701761b4c3db86ed0e1e1d241aa85b1070e059c5c98f56870f0d5476b8cd505063da4081816b07420e141c38b8f197632bc830909e8507307c1418cbe86ab30446468cad0507040c1c2816a844702ac0ad806b0166412c7a9819d00b61a2c78c81bd038a2fcc36682831dae0d545c986ed0f6e1b4c05d86af1ff20e1457c82230bf6315a5c9c16702d2040c1c28c0c86ab02cc0ad81c500d6412c7a9819d00b60d545c980ba8d9b2fcc78c81bd0156056c03580b320963d4c0ce805b0d1633943668f171dae1abc7fc8103070a2be40b585fb0dde1e9c3728f5920893c5e66b8f9b171b122c7dd46cd99ca2fcc059815b1e3207140de80ab171a01ac8258f53033a030402d80bb0da61edc376870f0e923c5c7aa8ed71ed2040c0b583850d993da66068c1320ea427a7aaccad070a3da2672cbf30166056c78c81c5037a412c1aa8ce49e33056c05981c517e602cc5c6815b1f0e02ac035904b1ea6067402d80bb0da61edc3a4870f0dda3d4c0ce8f1902d2059c0088cd5070a32b465f8ed7213e32ba78cc19d0182031c0bd8cd51e2e3c646568c431dae05f40bf8caf17e22f4c2f1804f08a6117c0534f198d160e147b48af91dae1ce635087389e2f315c65f8f19070a0a740b5800f0511335661d8c888157056c03580b320963d4c0ce805b015606d40db8703038a0a2c7c3838501761b4c3db86ed0e1e2fcc0b18ed70e222e6466a810302c933565cb8c0f8d42337a5cbc3850bc614cc29a828d051e2e5c34e83ad21492e6660d853318251c4667b85331e25058e66b86a119a502ae0ad80b3033a33540de80ab038a058c37e82831dae16c47fc83850d5e088c38846af983e1244609422380b6088a141c1bd02b601ac059904b1ea6067402d8c4718221abc08182828dfb412c64685b106a90716846904b191232342d8907882c702ac66a81bd02b601ac059904b1ea6067402d80bb0da61edc376870f0d5e3b5c2d88b9302c605940078103051e3d5460f416399aa02ac5c986d50f4e1b9436887b50dfa15340ce8163070a07146214b938daa1e9c37280b32096322484e8c3e8d5f30446468cad0206411a055ccd5037a02ac5f986af0e23403c62b46af8166412c0ad8355017205740af817b171a01ac7a9819d01aa033402d817d02fe2e4c24584911f76304c5fb8bd9199a3eb478b8c65053a00e40ec82890e221e9c35786e5002a42bc1e984e308292e4e78986ff890a33b22f0c7a70d5d0d567e78491193102ae66a81bd0166412c60780ab05ab41e416a40ab99aa06f4607815f02f6056c5c6806b0166412c7a9819d0182031c02d80bb0da61b543db87a70dda1c3c3a486e519ca3da476b835518ae3e2c62490750bc61144146845f01260a740558bc886ab05740af817b037a056c5c6806b0166412c7a9819d00b606040be817f1f7a42bc82284bb068a2e6437f85e10bc632bc5c983548dff)) (q (ReplayFast.packedGroup 6 0x50437387930e2624242d88ce309163362484cc1309060b4c03586450c721a2c63c836303b60d4414788111e6217ec1218ce30782327a36ec03502c20e1422586dc8783190431c82e10c060d4c1e041e3891a02aa0b0c03505a606a404d808100d6016c05d86d30daa1edc3d386ed0e1e1d2437281e3121207846668fa9093e0584609490983c600d416980810352016c05d86d50f4e1b9404d806b05e615942718b850e460774484815b199a3ea46094b8580d60bcc2b284e300b6423c5c24909813601ac179856509c600d416980810352016c05d86d50f4e1b9436987b70e1e0e140ee81db051e11240ad8b8512122e225c6cfb3182d2e2602d8fe10486092c834490985c224225c2ccd71f52307a0adc1a90102056a484c2f300b602ec36887b50ea601ac32286390d1624240ac8cd700d23ea41a98363183e0d44408415980b6180c309815919d5242603582f30ac2159c2b284b30c0a10e43018cf109de335a179c49f0946335a0f1c03505a602040d4805b01761b4c3db86ed0e1e1d2417980ab03c30e1416981a901021a2c29a90750bc611441478825051a117c00781d903c6078414e869d02ca05ec1d680930f422e0c5c4805101592086173890885e70bcc055444785c2180c1e0c6130b750bce01a82d3010206a402d80bb0daa1e9c39e86d30f6e1c3c376809b20ea108c0efc06b00b6033c2b284e30819033e2518cec806b06a404d8081006a110c046849b08ba0f740ef80cf17260bcc5c68f1285e73b5c24a844683bf01ac24d856509c6023422e83dd07a6008c0178ed700b61a2c067902717260a6c41882dd01761b543d3873d088e05741798c7682bb016c20640cf88863f747e74035999200d4245849119b100d666482db0352026c040806b00b602ec36a87a70dca00d48258c45191a3ea424f8161181100d666482db010206a402d80bb0daa1e9c372809b00d6411401a815d03ba033c6668fa9093e40b460940cf813606a416d808100b602ec36a87a70dca077429a80ce83bb01ac02d8c771f52127c6038161a1261592067c2db00b602ec36a87a70e121b940358161019e035c2b284e305e63ea438f824307823f8411281dd06a22e140ef471f80b641ac0a28c0a85e7022c36a87a70e121b443da871f05b601ac02d868b193a090c179829d053200ac0ea821f068a0d440a68c1085e70b6c179860b199d0586045806b0d261a443458297053600840ea81e7058a058424f85650ac2036427780f30b01058636a87a70e120b6c02d88211939057604582db010206a402d80bb0daa1e9c384873d00d61a2c0ae8c79193e090c110822503aa004c1a283510536103460980cf09c6054a0aec0811d560f54045805b01761b543d3873d00d61a2c211840d09c6159406b829b194607540b040358116020402d80bb013601ac34582dd2092111414b829b053a00840ea803506a6057466643538d26127c2b2856101b213bc07d858082bb1b4c3db86ad0da21ed4363808100b6318c5eb803906a500d6040805b01761b4c3db86ad0da21ed4363803500722f2c63c8bcd07aa05725e5c05b210100d636987b70d5a1b443da86c70102016c6328bcb07aa00d40aec15d0129411616d8081035201ac6378fdd191a3ea424f902d1811332604d8f8719c61bfc64c808b204e321441881a9010201ac6648cd71f52127c60f902d8aca040c1a884e31f850ed636a87a70e1232640459027190a20c4035805b0d160ed416e823d03ae0a6c10f802100560d141a8814d183d3e1e7b8806b094606a47ac8ff91f0e403c7d48fad18de321c6049021848640661a88f30a01f403c6669013890a333a807c48d090e33627fcc2cd05ae31c27c3c06b1eb206a4040805b01761b543d3873d0e123e1c7c78fbd8946159427181a901023ea47d68c6f02b630227d6c69105ca180c2ce861c9f1f016c3458c77191a327404582e50536090c0ea82209f0f01ac251856509c6016c7c780aa9eb3128c2b284e30ac206a404086930c8218e417086030c2616ec0348fa909de160407d80d90116323c6378c9118120b5c242815b82060d447e1409b82b6026c5cbced719a6108c674409b82b6026c0748ce8888b0b7482d409b82b6337c65d809b02b633dc248808100b606a416d80bb0da61edc376870f088a412c64a85e3070a2e5c147800f02c9111604d815b19ee124404081a900b60b6c05d86d30f6e1c3c6408445192a178c1c281db051d11160ad8c81013633dc24880810352016c16d80bb088a32941218f590c1633a22efc5df0f413d6604582db0d163c6678e829d053207547f0444581161b4c3db86ad0da21ed4363815b0102016c34582dd20b60a5c14d8bdf053a075401a835386a60254222815d82ba00520adc09b02b63d543508f189eaf1a846764f55996a3b5c8454f2387ba03d42404f199dae335c664c42319d9241e32085be888f111c66b4353806a02620efc0bb0daa1e9c3848fe1044a077c1a987a082b7026c2998ce30d4232ba04fc34718f1026e04f809b011a3b5c24e8cc88137027c66f808100b633a4074848501360b1c17082e705ca32946408cbb192a090c0ed81a91fc1026e04f8cdf19d2121478c809b192a056c0d48cba82b7027c66f848501d2020402d842319a616c42ce8c8119e60b440ed815984963f8204dc6030c0a027c67480e902b6) (q (ReplayFast.packedGroup 6 0x118c414483787aa427a357c68b15ee154c57940a78846029c0d48287093e32b2053c423000e412c35782d5006a020402d868b01761b4c3db8749014e2e3c6448cad197e3b5c24f8caf19760dfe2f1905b06fe2be2053c00720961abc16a808100b602ec21180350d221a2c05386a1106e0e1457c85e30bf22bec30a85a519a6126c6664837992a127c64646af800e412c01a808100b61a2c251849d09420a1c2118cad172232346698ccd07a70e141698af90176179434f86d30f6e1bb4387816902d6003c083810520fe0a22143c1a9035632ea0b1c693038215b42be816283bb310c1698c3e82c71a2c57b8b5d050e0eec644415d9eba02ea0aac2d11e41001e0038155196905660458ff1106d0556003803500d6191431c8155090605641e9815d199e3b5c7d483630d5e33b47e383510bf62b4a0aec49519d905660ac907b19ee1254248906d02c5056624184471dae421c67441558352001c01a808100d6016c0aa815907a620c405d86d50f4e1cf43728ced02ba07740aa800702b206a4040805b00d600d41e9883101761b543d3873d19da05742b284e30a9a056c5c641598c8218e424f84a30b7d05560d48081000e05541aa806b088e0b84301806918d631f464882d703b605620aac00702aa0d52229c5e50d3e041c082907e82ab03440d48007010201ac02d86450c7212742508cd919d231f466783d505ae02ec36a87a70e7a3e242068c170027138c0aa4007800e004c2418487091612147ee8f128027001c009808100d6016c22985651fba138c41884231341114e24f908a82c31cec3db8748800f004c01a806b000e120c243848b090a0f4c78940078352004c01a808100d6016c34980070aca158427183d3106202ec36986d50f6e1e9c376870f0e921b942118161170a07740348ed71f5213bc0ad8f690b02411407d83d981160b7406c416180d61594271842318ee056c60884f102c10f5e046845887a71a2c22382e100d23b5c1a98f59076b0e1440e40078026127c2518831000e108c63b4007810206a402d80bb0da61edc3a4870f0da21ed4363849b093e035c06580350d16108c1798ccd1982114c22785e3000e2f5a009c0350102016c21183d70506004c65d8cad035601a476b8caf1fba20c465f80bb0da61b543db87a70e921b9482d83d3002210e420a8cb909c613cc0a08c0c850712242428f3c80270f5c21183d91062058c82c8ed7010206a402d80bb0da61edc3a480350872004c1da90610352020401a86d30f6e1bb41c2816b01fa01a4035828319e213cc0a743b58da61edc3a480350102417c1da4013810206a402d80bb0daa1e9c384801317c30d1c11343d980d6111c170860300d23b5c3098c6b07b23dac0d48035010201ac02d868b05ae02ec36987b70e9210ec6708c97089e118c1c28be1103a03d406c43d987b23dae21d8c8298d71a2c045829705fa03621ecc0130352020402d82d701763f84369824b047a1edc6708c6b0dda1c3c83a9049192d0f5e21180350102016c06580d709063dac65d8b8f195a06ac76b84a1195e20c465f80bb0da21b4c3da87b70d8e1bb43a4905b000e00441eb83d902d6059c1d09081202a3222840c68b088a0a5c5e9829d08c6026282dd09f089e3224231844517a53dae2418423006a020402d81a91ed620c405d86d30f6e1d240b18ed7014e416c82f9061a13e303a82fc6a119be3254227844508c62f7a82dc42300b600d47b58483010206a441880bb20b21b543d387090026417a053c6d30f6e1c3c37681a901023c4c1da9075014d416664086a11909029e36987b70e921bb40d48483018a032c01a80811e260ed4227838508be1184231816919962f8c0bd8053014d3dae0d4848301ae032c040868b093a12846668c7705ae02ec36886d30f6a1edc36386ed0e1e1d24660844f000e41d45ebcc8d088a0a5c5eb829d0131330616b80c50196020422f846108c633045eb844500a632347b580a898b31a4c2be80350d1633dc62b83b50ada3162823cbd3088a3222816c6450c7205561ad815281370344322863901360d6c0aa409b8352035c06580810d1600ac07e8109053605ac0b38385215100d601a809b196926866568fa9181a040c0d382eb81763d7c0a0409b85d6026c03589a10aca00d465684ef087232e27eec2e10c06184c21d8cbc9f77180c309909482bb05741e983d501563346046845c82bb1254035856509c605724d0c0350136127c65682eb85d600d604d806b006a036c07380dd01d2328c631838517b6021c4d08cc719923eec6684eab86a2178c5524cd1998e153432286390d16333c66c8fb3171a31f4034836306a20f0455285e319d9331e24f8cce934300d406e80e917b6021c0738ca301b601ac4d08cc71993019c16f80d89343026c24d89a0998f102c3208639088e16fa631cbdb088a3242223c6410c72111a4d0c03501d20374073809b0946033c66c8ca317b6111464883850bc6318407380e919461a2c03684291342099c67541e18dda1c3c3a481e098c3102c4844bcb8d22122c4108f129213190431c85be89cf023424d845d07ba139a36ec427083a331a01ac09b006a126c0468c6083c7023422e83dd0046116434882df01b203d40e941618872334201ac035070a06a404d808100d6016c0b084830aca138c0f186dd199a01a47d48c130206) (ReplayFast.packedGroup 6 0x16746358b95192120865c782e1000e032c24e84a30942208457d87430e3e0b5c5c24b8f81ba03a46314b85810a120c003805b01761b543d3873d084630cc1e982191f12305a57dc00700d61a2c617873b19192086003806b0d16309439d8c6e8e87001c035868b1862323c39dcf8502f11c7e0d681b11836086461a44e7991e412463241e384ce16d201acf3f0e75001e00380e901ba039c01a868b194632d46318385116d077e65a86450c721a2c63e835b068e2a82059cc9f091e3292003c00703bd029e8198af4800f078c05384830166001c01a806b0c8a18e43458cb50dfa0e1463e84e7199e3b5c66c848f171a3ecc1a883631541139e05380b3091a124c66c84e719d1077e05380b319da12542488ccf1dae3362053c0b3196a078c0ef80b3000e00d41c2868b15f21a4430c80a719d9078e0f1871f20960f1464441df8166077c040805b03c6001c38f904b062e02ec36987b70e1e1bb47b88c1d0166001c01a80810d160e1440e816b02d2003c080817b05120a74151829f17f22f6c63386fd00aa0314052471f816600d43228639196a0d6c57a41e38166001c65140b3800e00d403586450c721a2c0598483090e122c24282831e262f2c38f8ed71f5232bc63c81e31f0d1c7e243848509063334046845d07ba33120f1c363182607161c28351154102ce0038691016618642118035010201ac02d868b038a1d0c410904b05aa078c0d480bb0daa1e9c372871f0c161a8457d89a1070a2e3c2b2471f8166208482582d50102016c01a8423000e1a4430c81c503c606a405d86d30f6e1d2438786ed02ae1a2c38f48218e8602cc0358909104206a40d38bd7050d20860598831038a001c3488619084600d4040805b0d16208465f8c7303c6182c121808b1e31208605981c5000e1a4430c80350d16208430583b315f520860598831121201a43a18c85087210bc6788ccb07b6105427184f302b6307a3a1c1c5000e1a440598619084600d4410904b05aa078c0d4874283c732fc6568c890c163b5c0f147438102016c05d86d30f6e1d2438786ed2096001c34880b30c32108c01a81570d162e1424f8742970b1a2c66b8c8d0c160e1457d48218166242424f8287006a02cc00386910c3207144848ed71062035c065808100b61a2c4108cbf18e632bc305824316d23c742f1829d052e3222410c0b31212127c06b80cb0d16208414d81d520b2020402d80bb0daa1e9c38480350486087c1a28af49043020402d80bb0da61edc3a4870f0dda001c34880b30c32108c01a81570d161d0e4d086a10e3f3c4c64c874320ea2bec254844e838b001c34880b30c32108c01a808100b6326c64e8ca9038a06a416d808b204e02ec63886d50f4e1b94410906f00d6159427c84e30e3d2086003849f20dd02ce2118007006a020402d868b10422e1482586fd062e128c24e84a1050e2e446668cd3195a323405d83850da62be43db85e50d3e1bb4387816b001e041c08280b305112e16211882100d62e145cb81a9034e0a1c6568bd79f0230325cbc42310422e140038081172e32b46398fad05961c8c6444b978846208400380350102016c34882cd01761b4c3db86ed172e18745eb838502d6003c2ce8b8918ed2f5e0038691172e1874040805b0846208416680bb0daa1e9c3848b8517ae16746464bd79f5a3e3a5cbc08100b6108c41082cd01761b4c3db87490dda001c01a868b172e0e140b58afb0022003c2548b89089e3f125cbc42310422e1430182e50102016c05d86d50f4e1c240038f8f0b3a2e5621d8c96970b001c040805b094612841438c77195a0b5c12180bb0daa1e9c3848c7700b63e447c74821800e020464d8c9d035212847d685b1190e31c47fc872383b62e2237ec6911041078e65785e316d10716345904f19522be4053c5f915f5001e035800700ce412c16f80a70906071439186fd1f2641ec5c28cbf0922078a5c2d07b006a01ac34589a1070a333c40e83528e470714241848d0926078e6748cd903c615820e2c483090e122c24282831e2615842d881e31999029e05381c503bf06a465a41c583be029c003904b006a020402d837f1f26071405d86d50f4e1b9465a8f5717090dfe663837f0e4632d435089a08e4733b41bfc4a1199d077e053800705be412c01a808100d6016c1bf8fbb05aa02ec36986d50f6e1e9c3a4873d196a1c8c5cb856103c6311405583d5106e077a391c00705be029c1bf8fbb1ead0dfe05380072096020402d837f07a60b5405d86d30f6e1d2405383d3000e412c01a8081188a2e5c24d80cf106e33621e9c4a319d10dfe0538007209600d402d837f196a029c7ab437f81021a2c24e8cd9196a2e541e98c90814f01ac053837f0352069c1438c0d0aca13e4845437f814e001c16f8067006a0204035805b0846071405d86d50f4e1b941bf8723170a32fc65d8cad1dae0d4c0ac8cae970b0b7c8258067006a01ac34589a10aca15845c281e3171e0e1457c881d0bc60d4c6664b8f89c6016c64684f9211e30224d0c68b19a6325467b8ed7070a41cc66f437f8102016c0038423038a02ec36987b70e92412c01a868b17ae26845c78c89197e32b476b837f195d2f5e3918006972f00d40408cf7192a2e5c41b8cde9343029c00382df2096019c01a815700d61a2c4d080fb01b220743508742934315343508c589053))))) (q (q (q (ReplayFast.packedGroup 6 0x3c82252c68b011201ac0bc810b190e2fb47a28c6e870f1a2c044806b02f2042c0168019003e00ac10c840b1fc6036414d80db070e15942b09009080e1b0a1c3cff90816001c31c86430e3e14141c38c9f18f2304c66f824309d20d444cc438780b602142468423192231f41c38ca288b3001c2118c328507050c003806b00b61a2c06580d101ae120c25184a1172e1c7c141821902f200ac07e810b05360c5c22c8c9d199a30445fa8085006e02ec36886d50f6a1e9c35f86e51e8a01bc09f8c77046e0d1411a44599efe116218bcbe9062e321a22cc68b01ae032c0358143050605e4015829b021603f410c800709461c7c5cb848300b63fe43a1808301761b443da86bf08460bf65cb8c7d17f23d146514283800e12848188c328287001c8068283028632fc17e85e31eaa32ba17ec1430e760b746444143850601ac3498691094a050c82582df10421ac4046845908ba3c8c6644143894a001c035868b0e72050c0468ed708ba30bc016817882871ce41418831094a001c806806b00b61a2c57d8089043205e441080fd05ba0bf42b284e317222e542f18c791826076c1a8906302852e5610c8c8f181206b406e4b9180b6307c64c8c85035a0d440ed906317950bf616e80070e3e0bf462280dd8d160224035817901fa0864003900d00b6021424885e318de30241a8813f0dce1e4c36b80bb01ca037461f8f47179d0bf6003871f0d160224035817901fa086402d8c9919ee2f2c041907b0dce1e4c36b82fd01752bee003806b185e30e4358806901160b743a0c35315f51ce6252800700d62e44252806b0e721594271856108160a0c4188007201a18e432187410432208428082dd0aee2e5421180ab0bc632425cac06b0432016c60f8c99190a315c1a890668e83102c7cd800700b6309461886b107aa41242068c230e82075c11e876f0e1a088239cc4a5000e01ac39c8b91811a117401683dd1e0e408a39cc283081620c42528007201a01ac7cd8b9110420b7461d80830e721a2c044806b02f203f410c80070e3e307c3668c8506a23f0c17ec0e501ba0bf25c8c00718722bee3508c3490431a4c34588208d63001c85044a5894a1ac4067c0d70196001c806806b0d16033c24d8c3319b205e42f1802b05363242358c28306aa129624180d101960a0c003806b00b6190431c868b01d2108c57d871f17ae412c83c8b91043205e401580fd094a110c76b8fcf182216d404182670176407c36a83450d6112968258007201a12942d28b95183a178c622c6a11e79307621d8cf897af001c2118afb0e3e0a0c4188bd695f7035c06880cb000e403403582f306a6126c57d85e319992f5e074848301ae032c035805b0d162e4410c8179005603f414d8bd708863b5c7e78c771822020c1a88f5a97af120c003900d00b61d0c04180bb0daa1e9c3728bcb0bc631e417f8c129797016c60f82ff19091d0e24180d70196016c3a18c6f181202141a880bb1ebe3f225c8c0e90906035c0658007201a016c3458c2f18723b5c7f78c312092111414b808518462f1c14e80bb0072118c7d3809887830d7480f43bd835a307c60983bb8bc6302217fc351027d0bf662b8f4717c50a0e003806b0d261a2c17083c105c2001c03586930d160eec5c883bb077a0b84003806b15e6108c17e8447179601a41a9828285fb0b84301800700d616c46648c2f01f60bfc17e817497970b841dd86030c260ef45cb800700d6016c3228639088e01a41a98c6b0e3e2bd41b18219184a30dc16b824b1e292bce34986910112021c0468bc708fa20a461843bb877a2e5c003806b0c721a2c32180cb0906127425184a10e3e2f2c2118c3307a6336410c8179010a305c28280fd09d22bcc1dd8bd69797001c251871f0942120c06880cb172e0b84035805b0d162bec617808305a608640bc80bb182203f436886d50f6a1e9c35f86e5027e2f2c1a88c7697af0ee47e14b8585ae31ba1dec2e1000e01ac349868b077a0f066158cb501123ce40bc801f02160f04250908a877b2e5c170800700d61a4c3458b85077a2e46619882181123ce40bc801f02160f065c880d8877b2e5c5c2800700d61a4c3458423077a16c461780891e7205e4664810b17210ef61708b97170a180c309882105a609fc003900d00b61a4c348868b088e3b5c1e08089010e30946188c3708fa1214224824b10360ef478a43c1972e2e142238ed700d2108c17086030c2620841698083000e01ac02d83c101b21c7c14180fb01761b443da875317ae10ec6704bd78c2618145cb85f7000e403422484b3087633cc2b69082972f001c03580e501ba03a46268bdb1e8e30ca5c2c00709461c7c250848301a2032c41082d3010601ac02d868b01761b4436a87b50f4e1afc3728b851796108c61983d3043205e45cb8c169797001c035805b0d1630bc10c8179182200ac07e810b17ea00dc037813f046e0d1480f4b9781fa2f525c2c82101060b4c00384a30e3e120c02d80bb0da61edc35684a1093a032c5cb8423170a33625cbc083000e4034035805b0d1630bc63b8ccd02f2076c22680fd0216005401b8bf4971f0d447ed482185c2001c03586930d1620848258c91184e022479c817902162e3c6648b9181ea03ec0cd4b8f800e309c04484a108462bea39dc00700d61a2c6158c8901121cea410c2e100d62084223860300d2) (ReplayFast.packedGroup 6 0xc04309829d01360e1406eccb5195a108465e40ab890612847cb80bb0daa1e9c38480ab1f9a3092055c48309423e5c05d86d50f4e1c2436987b70e1e1bb425186450c720d6c05582371e4231cc63c8c81019f14cc57a40ab89423e5c25180c505c20c0414e809b070a3f34639409b8512003c0ed816b18f214cc64040978dae1e4c3b686d30f6e1bb42418c89191e309c6488c95187e14cc2b6855909c6026a035c7930dc100de2518446800f001c035805b0d16050c01b8c2b0eae022410c81790d5a00ac01680fd012e32bc76b845d195a035c241849d09361cec14d82d51976020c0d7813f0175025e00380370eae30ac345808900d605e407e801f0056050c3568ff3201a021404b8c732096322418b85e3197e0b9c05980ab035e32ec25186fc8157016c05580ba8167123480540ab80b61b4436a87b50f4e1afc3728f4b00dd025e0428007006e1d5c615868b011201ac0bc810b17e23ce40bd81430d5a3fcc64d8f450d821edc36480ab0342310c65a8f4717a6118c04b40ab828600dc64d80070eae30ac345808900d605e40858bf10d5a3d1435f87b50dc61b44165808501fa016c05d81410906123c2718565197500de0a1800700d600dc76b80ab20960c5c06780b31dae0234221800700d61a2c06e8f13185e05e4016845d0936311206ec08d00d6016c34580dd08b205e4356802d01fa1174241849b027e02ec041807f181232545e78f4701fd04fe02d86d50f4e1b942118c1717aa33a206ec21908b1033e24e86fc815700dc76b800700d602ac059c71f09361594668873907ba086427886dd185d02ae0a18ff9006e3b5c221800701563df46178c7701ce086441040ab806e02ac046806b0d1611640bc802d08ba108c24d835481573b5c003806b093a334401683dd1e0e30b420e8c2e806f001c80680b3019e412c3588219077a02cc067904b0d621a2c044806b02f2042c07e802d0056050c3568219000e403483c80ab00b603747898ccd18262fdc647803701063d34033805b0da21b543da87a70d7e1b940378141027e08dc271834504b5037605980cf20961ac4345808900d605e408580fd005a00ac0a186ad0432001c80682fd20f202ac02d808501ba0ad405d40dd800e403482583bb00ce016c36886d50f6a1e9c35f86e501ba178c6468bed1f9200dc1a2806f028208dc271825b846a035c20a40dd8da21ed435f805b17fa335c01b806f04b6169467c40cf815602cc0a1806b0d261a4441880cf043203740d681a31816307c6098c011e8e186460b847d178a182c7ba40dd828602cc0558831019e1ab410c80dd0e863df206ec0b31062050c05580cf0432191431c836301ba0a0c15ac4910dfd0a0e7fa829d010a1a2c044806b02f203f479c817b0d5a086402d80bb0da21b543da87a70d8e1afc372828305fe2fac04a8bcd00de0ad47ea42ff810a016c05d86d50f4e1c2436887b50d8e0a74003900d04862bd47f08225089200140eb83510132300c15a8bc48507016c60582ff18e10376345808900d605e407e821901ba2e42067c00700d630e43588c29186230bc61280850922033c0d6871f1f522ffa067c24301ce001c02d80bb0da21ed435f80cf17fe0d440ae40cf8486039c00380cf02123d145f340cf80d2022c003805b0e7e01bc61180330076079c01883db185902ae0598143000e4034141904b0d62086435683bd0d6241e42058f9b070e02ac345808900d605e407e821920f2001c806805b010a0eec05d86d50f4e1b940678ce50ac90e1e358868b011201ac0bc80fd0432102c7cd8007201a016c1c3808501761b543d386e5077614c42f186cd028114c602d8bd519290eee1dd8c1e870f016c6478c1319be020c27482ea85fb327c64385e319510a0e0598c60819f108c06740b382860a0c37e83870506050c003806b0a62086405981ad03621c7c39c856509de306421c8b8c8167050c14183870a62022410c806b0d5a1a2c0bc810b13320b9407e8ff900b602cc2b284e30d5631bc6038c790106050437186e70f6a1e4c35f86d705fa02ea355c28300d602cc2b284e302860e1c298808904321ab434581790216266417280fd1ff2016c35582430e463e4404181db0e1a2e243b786c50dd20bf46098351028d0bf60a1848505f91aae0a1906b181641a41258f308167050c14183870a620864356899905ca3fe402d80b318e231bc63b8beb1902020c7eb859d0176320c368825b0d5502ce0a18283070e14c410c86ad13320b947fc80b304861c8c57d901918252bee0ed808300b62e247c8848f0e1a306c3b783511edd02ce0a18c9f010a02ca4cccff90d22180c30e85c10b3a41a463b8739104340846084723a0323022059cc8701661c8a298cff9000e01ac6148c31185e309407382430a62159427c8bff035a4062298c007185e3eb461381db010a30a4073871f186a31d45c444a58a621e821c3c28302861bf4141840b08b2086439c81430d5a191431c8ff906c60e1c17284a5193e1d0e63c902118251ce6003806b0c72190c0d681a30e3e30042b285610d8715dc28046ad80d603940738f831e2d12961ea848d010a3fe4345808900d605e407e821900b602ec36886d30daa1ed43db87a70d7e1ab43728709094a1b0c6038fc102811b0e345808900d605e408580fd0432016c0ed8015006e2fbc5f2824306a2)) (q (ReplayFast.packedGroup 6 0x25e0d481a7050e3034048cfa9006d004e0558f53000e191431c801306c6025c85081c5050602445d68caf18e632fc60680f90bc60d2c1be437f800e2eb420580690e0601dc02480471f3a3f444b4437d8206017c0038bad081601a43458aa515a6057c381893b093e15947ce84e3028e1b9c3c9870b1e420dee11b8076812302ac0488c791826338c02f81db02060d443508cdf044e127c2b2870d09c60bfe3b786e9028d0246322863906c602ac2058385039603e404883470445077e17989a10d42077a179c53317320d446404091870a1a2c407881115422a9422585330776178c2268103190a33dc17981db0aca138c0ad81470dce1b943c987a70d661c4c3778015051205940198091053a05ec0528be28507025c48442238692301a10ec27100ed072e003868b174e2e7c7558bbe838b025c8508013015632246478c6f1812326424889092132127c2b284e302b6001c5d480f900c6190431c8c9101c62f3c0acc047028301dc07fc2710b6d027e1c1837d0a6a1a742ef40978c8a18e40098363000e1a4c34882e1012e40a46158c31174230946138bff1866018c07c8351013e128406c808701fe2bca04fcc2517fe0d4481485e5170e18e43458643006e30bc2828c3509d22a7c561869f06f60e04252409785c2191431c801306c61a4c3488097028201a420584a10b3a05641a98565010e13bc23e809f196a32f421b8cb8813f1a2c1c28811103a209440d8449013d056617086450c720d8c3498691020e03e406c808708fa05646578703196a20a45e941598d160e14408881d104a206c5cc844906a231e20a0c6450c720d8c0558f530c8600dc2828107028232bc6398cad19763034274853306962b0a0a0c6430c7200dc28284470d160e140a081c51732056463c8ccd19be0d442748a9e838b1a2c45b41598d261a443458b990a6632041a88aa508922a6c082847c8283190c31c850509063e5c349857d02b22e640a0810318f2333466f8317171d05663458aa10d5e32041a88c1a8283120c2998b991902314c1e9810306a203b47ad41078c8a18e41b180070d162e9c5cf8bad0abe071204bc2e10c8a18e41b180070d261a445d48c89191e31bc604806301f20d4404b84a101b2021c40b881501ff11f42248812812f302431c8643006e32342828c9509d214cc561401381fe004c850809701f2026c07f80132142041c4848fa90816025c07c80650156072c6578c430e0632fc0ac85e301b23e840a0896902fe2f4a0e5cfa9081642847a981cb188a0e147d480f900ca1a2c24885e310462be4412853303c2036462987b70da602ec06f814117bd072e1c28fa9081603e4032868b18ae1c4440e80d91f4205044a2813f82fe2f8a083c0c5002603fc3498097027e041c484849f09e615e40e541df868e321209fc639002619047a980ff028604fa0b4c35b029904fe484840b027e1a4c2be8483015605a465d8c8119ee314c67489a100be03b482981e082d314cc1bf8169188632fc2b685e316b905a634583850d422bdc2b68c56827f088c6574097800e190431c868b175a2ecc5df83850bc62be40a1855e802703fc032800705c2025c07d8013088e03647d4801702d204fc5d0416981f63e3209fc0070d16157c1da8bac8027025c03280070c8a190431c84a100262e841ad814d003204fc78440138946025c07f86450c721a2c0b48013197632041c2835b068e227a0b4c0fb000e2ecc04dcfa11d81004e2508f970906025c07d80ff01563d4c299809b0f6e1b4c3b580bb0026041c27182830ab1041e032902c802714cc2418065000e191431c8bb70962004c2ac409b8a66128425184830e92087404d8cb5195a0f54227846317a604160238eba8137120c251821d0e921c3c376853301f61a2c1c2907503be026c57c816b02d2113c14e869f0bca041c082817b075a118c7d18b830f41087638786ed0a66001c5d38bad1702076c1c2828f013605ac2298168812f0b8403280ab000e1a4c348821d205230c45d08c33184203e40768097088e03647d4808715e615f461a847d089215b4415421d81fe02ac7a982ff088e3ea42ce821d1902337c6298ce919e6017c0ed848506ab09240768fe0843b1a4c7d4857d08160b8403280070d160d542af87030a6603e41c28cd91892087406c43558d263ea42be82e100ca001c1aa8385175a32d462180f90ada20cc06c435585c20194003868b103a2bdc35780d909e603e45dc8569176d0bfe07f80ab0946025c15a831705fe314c07683d2862f33640768c4885ff0e143458533116d0ad665a80ed1885096e0038ba301da2eda07fc0ff04b50a0e2b381ca84b7190431c8cd502873ea42df4141808e03e40328fa100ee0bd47d1407d809a09c403e40ff800e2ea407c806505c203fc06c801700e903fe6478c91090a31bc02f8c89000e2ea40558f530c8218e425184a101fe02ec0718bcf008e3c2c09fc2710b7503fe6478c8d07aa309c64a8533090a001c5d48f530da61b543db87a70e921c24227846108c6322c5e7804d1e1604fc7ef40ab81560b4c1688c7281572e14644409789423e5c25184831ea602ec04b80ab01fe0e3461540ff890612847cb80bb0daa1e9c38484a301fe08dc09f8f9118e504fe1a28af5013e14cc1a38c8081ff120c2508f9701761b4c3db870f0dda128c06282e10612) (ReplayFast.packedGroup 6 0x1edc376870f05120a74151829f17362e940438051007e06440798b9d014a04040bd8164807f001c01bc3c91745004e3458013018e034c0ce8037185630c4612808500be0b5c04f90a11872412422282970922308c5e3829d007e03fc04b80e3186503fe2318c32813f309416b805f186202140ce80d3018e0ba43458fe91866121404f9049088a0a6c6118bc703aa08fc0a1409f986230cc24282e91fd230940038ba1033a0304066809f01c63c9c5e3409f85ae017c1248f14806f004c06980c7000e190431c868b006e2eb404f80ff028232220a1c0e31fc103fe01b809f197e004c6398caf000e2eb40e5840b0182033432286410c72178c07f8363181a050c0db8f8b02b21a4c5e9819702fe0d2c49d4169996a32bc349869117a611f40cb846302fe25420a1cc0d0e060d2c56940ff800e2eb406086410c7206d40de80ff06fd027e01b8007175a004c06a80c101a60334063868b0c06027c14b829b05f604fe00d8076813f02ac01b801320ae32f465a8c73195e001c5d680c1019a027c7938bd2813f1214380805f0102067407182491fc102667868caa806f004c06980c7000e191432086390d1600dc4188099176631e404f836318260d4409f8c8f0283071414d413f98f2017c6718081033a1a2c1c281db154a1a842fd8cdf044e06dc386876f062e400204fc0370132338c0a18012813300dc418801301a6031c34986450c8218e4345813f06c602640db809f2092111414d8197038a02040038ba7173e2efc5d18ba51736017c1a88491007e05fc06f893b033e112449c409f802602640db86450c7204fc1b18037018203340a08f270c8a18e41b18693032e027c1c281690bc6400a0b4c68b190a315c5f18c1f06a205fc49a409f8d1632645c58c6f179e302461f835102fe24e449a809f127502663228639027e0d8c01b81cb0816004c06980c70c821a2c0b4829b013207161be85b682d330ec1c281df02d104fe01b81cb0816004c06080d3018e1a2c0da81bd01323e840e2801b008e0a6c09f41c58182033403a413f8d1630ec1c281c513421a844a2813f18ad071634585330e22314c5ef85e302fe252a0b4c68b154a2a842f18710806f072c009819d01aa034c06386450c72415c301803718f2338402f82d702d20d8c609810306a241943458c8f09ce0a5c11f82fb1f7106fe1a8810305ae017c345838503b62a84113855505fe1c320b4ccd901aa033421684371986336c1ed84f3082900de00986930c8a18e4348803706c606fc824844508fa2bd40e281b7032e05a41118351075e0d520b4caf50506057c0b441c58a66415c040819d18d207145ef82f320fa32046748cf3047e017416b80e302b906fe3228639006e0d8c00980d301aa180c040819d0182033400380ab037e06dc145837b070a0e0c6038ba718fa30f402e8103008e121407680bb0da61edc376816502f6429c17d8076870706dc1a381db00be067406080cd0d261a443458283154a2a84113847708961c34029876f0db202ec03a825a86f706dc040819d018203340038ba9192230fc6378c09008e1214076805f06a20dec0ae428b8d261a44345847d032e0a2c1c2828306aa0d4463e8c3d07062f321aac68b1802305c1c18bc48517324461f8c6f179e3024231817f06a224da0dfc6450c7200dc1b181cb0816004c00381bf05162bd4082855e85171a4c34881c508fa0a2c1c2834905050a2e6488c6f179e0a2c2318351155d00de00980d501a6180c06080cd018e1a2c0da81bd06aa4124222829705360bec00d80770102001c5d38b9b17762edc5d1825b174a017c16b848f08c600da1aac013037a06d40e5840b010202ac819838d019e32040ed805f037a06d482b819d20fa314c674835519e50e36349857d0d16324461f828b192a15b456783b915ed0e1e3458bdf18a633a41c1c17f08c624fa1c0c6930afa001c345855f17762edc5d1856d15ed0a0e3458aa51542112454d41cb8c72004c06a8447120d050e0de8c0e8283001c5d48385039500de01f819e80271a2c009808b05ba0a6c0108037028230ac61c87410505050601b868b0026022c16e829b0042006c003814302822eb20a1c081006e1a2c009808b05ba0a6c010801b052e0a742229049035205040a1437d81f2008400d821c828303e432086390281050e0038bb3000e2efc2488ba700be050a141c037121105a634583b3126902660038bbf01231a845dd40378d16004c04582dd0536111434986450c721a44321847d0122128c2508037186a30bc6158c31184a30cc5e3816908c60d8c5ff850506a213a455640378026024425084a30d221a4c222847d0d16022c16e829b04fe18e43218037195e32d48238cbb195a05a42318533181a14142748b0c81231a2c04582dd053600846358602806f0204048801301160b74345829b088a00dc8078169013231e46098ccd19b22f6466f82d706a2040c27480e31f85026601b86390c8a0d8c7cb8081088a1a2c04582dd0536075414b829d2092071408180cf19d2334c6348bdf07aa00fc23180e3013200542f086ca838b1a44349847d0d162e6460b8bc508c62ba41dc8aae82d300ac01086450c7205a20a1c007174e2edc5d28b9b05ae00fc23180e3012f415404c40138c8218e40098091214206a40d3828702863032048c097185606b438f809117fd))) (q (q (ReplayFast.packedGroup 6 0x26c01f8007176603e4009800519c6412c64781a905aa3d4c34880dd19b20c5c30a848b017602c406f403f80ba0184609803f1999037e07c826505be1b4c3db870f20ee410a058d04b191e001c5d9806703b2319402581c481370014009904b1ea6026c07780df070a02c482582d50d16037430281630bc62be40f087b70f2217fa0b1cf2918ad037e07c82652096019c61f80df1e762f3a077c01320963d4c002809b03520b5434880ef070a037430a81630b4a059e3458f9b0176018441185e319ad058e1c280f904ca0b7c03386d30f6e1c3c180829d051a410c0ec81c50096178c63640efa0961a4464880ef191a03742d2861481df03e4132904b00ce105c0b340dd81f2099416f8308813706a482582d5000e1a2c5df8ba90922178c1c28af9104607843db86d304b602ea002c02100260b7c25185b10c06184c06e801305be008425186030c2616c40028cd9199a1084670400580260b7c01084a30c06184c2d885f720963d4c04d826501f20c040cf83850396001407781df189903be07c826500ce3cec0b14005870a0b4c14e80ef035202ec36987b70dda1c3c1469043001e00140ec816b0892025c0ee81bf03bf311c210908283bb319c15c8bda839716c4251868b00ba01843ea8c11037a33220dfc38505a603bc0d4860501761b4436987b50f6e1d4c376870f051a410c007816b02ca11240e184b2833f412c0df8c9082cf3c34645416381da037c5ed40ef891a404a04dc007176e2ec404cc42117790086009904b1ea6019c003828700422eb46578c89188632ec13280f9091e14cc04c8cbf05aa178c41a837f195a20dc3a487b70da602ec06f8f3b17a5026665d848f000e2eb407c82651886412c03385b1196a0ad4656816300c20f5405d86d30f6e1d24227846101310086009904b0042323c1c28007176603e41328cdf1892019c349868b0afa33642b680730092011c7ce8fd1128d008601090890d420f1c62b4021850e004c16f904b1ea618c431c868b004203e42d8809b01de059c132830106120a7430986830396067c0768c3f18a60e142998afd06ee267a0e5c3c71899067e05d86d30f6e1c3c376819f19e61084669419f8a66067c0dfcc8d0842325a0cfc3852086003c0b5416785a6077464a8c910a66058a077c48d1ef5026e349857d0d1601846468cd3199e311c1c2856d103d00860038ba9070a0e02009c02100263ff201fc1bd1f5100860098021195e067c04d81b7000e00fc5d6409b993631cc65d8533048232ec1438007175a03dc165805f010232d407786d30daa1edc3d386ed0e12026c60681030696059c10f817b0e02072204dc0f70135067e0108013200d050e33487a0807f03dc0318f9f03910086010801302860f1434886190c8a18e43458c7106b60d1c80183b3007d05661d9828282870f1465440a78a6a1e8204fc007012100fe2fc8aa6806f0bf480140218026008401f819080431a44009809f01160b9434582970536079c162803701e60084322863901aa06d43018363039606dc003855f15e900fe3488013013e022c172868b052e0a6c0f382c5006e03cc01080d909460f1405340378026041c009809f01160b94345829b03ce008400d8037018203543018143007e071413a80768287008400d800700ea2eaa01bc69101160b9434582970536079c16281d50042001c0a184a301b203c401b4143819e00fc07880d909423e5c111808103523fe40ac86d50f4e1c245f040cf8d261a2c6208ca50a6615f4651856d07662bda04fc1a90026191431c809f019e31e46478107036a06dc1b18c13037e337a083cc9f07923122067c09f018203343228639028606d40db8363033e033c7938106819f06dc0678c94833f004c0cf4143813e0304066801302863c9c08241438c8a18e404f80cd01820354069860303be06f40a14223879230f20efc0130d2204140a081cb808e18740e2c5d700ed027e009809f03230f1464f40ef81de122405d415b8dae02ea053c0a71949050634986910582065c07f83850282056c29983c918a5056e34589f707920a8c5e441418d1631045e88ca502fe14cc4a24105800e00de01b8baa813f004c04f815b18de0e140a0810518e231bc63e86930d221a2c160847d179a118c15189f282b7004c04f814103220414251856509c615842bb854d1ff21a4c348868b058211f40e2838502b6328c5ed82a313f627dc22489f282b712140e58bd117ba03bc0ad8bc5083e3ec20e5c38501ee018c345846313e60a8c1538fe518b907167fc8c87179e324464980e1090a3ef420f8c8c8323017c7fc81a9033e07141c281db014e33a424280f70102329407780bb0da61edc376870f05120a747d1819102f62fec0808164838b029c64a419f8d261a4434582c108fa067c1c281cb038a328c67482a30a6627da0e5cbdf014f14cc05341c58d16118c4f98ae9054614cc652419f8c8a18e43458bcf192a3244299846315d20ee41ad8aae8283004c04f80631f4a05020acc1591946313467480eb20e1056624280bb01de03b4620414180261a4c32286390d2211f40cb8141094615842b2858109e2050e1b1828a82831a4416086930d1615f407f8385070e14cc4a28ae915ee27dc04981c3179103fe64383c9187d027e7fc81a90102001c5d38bb717522eac02f80ef090a0e140ed80bb0da6) (ReplayFast.packedGroup 6 0xa2e3ce878a85131e743a742878f3a1dfa141c7c90f0909ae3e2868e84b71f0c34742498f821a3a11ac7a50c590056359801482ab017c0aa40f1820601747a4404781e2011c7a042238a923bca0f8c66f03e108660458ede815b021c05640a9810e02a20f1c65d06810786033823483bf023422d41dd81160a6a0eac08b0529072e0458298837f1a2c1ca41a38cb6136a0a6c0650299054e032815280f7018c03d40a5810e02920a8c06502a1053e032814e833f196c27041918cb613720bcc65b09b105de32d84de82eb197419f41738cba0d0a0b8c6590d0505a632c868682cf1a2c1cb41638d160e4a0acc0891d3505060448172827f02240b84107811205da082c069082903fe336868081df197476640e187c63b1a06fc04d1d7503760038bba819f001c5dc40bb800e2eda059c007176102c60038bae8157001c5d4409f800e2e8a04dc007173d02660038ba08123001c5d64079800e2ef203bc1b500ca3cd203ac79d0e3501ce0258eba808306dc2b2403d86963cc2010c3470692370a009c553142900160098005032232ba002c00502ae191431c821906ba01040098089000e1a2c042807303663d1c79c817902f6062c00f80750eae2eb464d8bd317e2017407b80e1007a00848258c890bc60a8c65f809505ce16c405986cb01b232b43d384a30e7a3e2465d4021800a01cc0d98f4700ea2f4c79c818b17e200f40ab875700ba004c64d8007175a1a2c0448179005605ec04286390c8231cc1a58241004201dc6448ff5053640e4172826f0b6d01de16580e11e420a8c367402180ea004c64d8241000a055c3ab834b00e606cc7a386450c7208641ae80410042266c224899680eb001410c801300e606cc7a386450c720d7403b86930d220d2403a4077878a302a03ac47d02b101ce009900700260f141e38c4080431a4c348847c802700140ab801300e63fec132802080e7004c03380050432022432286390d1601cc0d9817900560f02039c0132096019c002821902ae191431c869106ba05d40208f11203e0b0c010801b01ea01da010c0132096001c5d98ba90132178c5df4013800a08640ab8089000e18c432286390d160d8c00981b31e8e3ce40bc818b005601e403980210eae2eb46398bd317e232241358ff7067e317c81c834b0121008610c8157008206cc7a380890d1605e40108019003e03ec03a4091866a274203cc68b206d01ce34580050112004c0d981790032007c07d82190c8a18e41b1800700f201cc5d640798d1602240d981790032007c07d8f4702ae010410c80770043001c3498691174e2ecc5cf8351114e112423e88a08027001410c802102ae001c0098757175a32bc6398c43034201e411b8271069602447fa82dd05f64012048c08518e602ac6448f210e1a1dbc36c8cb5056a413203cc00701222eb2009c0050432191431c8363002603e403c8eb8812301e407c8f4080f3012404486930d16407201bc04b0a05008602e805f180d004e0ab804104320224003868b174e2ecc5d18b9f05ae068c1a88013177e178c5d482dd053600ac78381bb0121004e042805f000e1a2c1708bb704b6121405d86d50f4e1c2411381d503b60a6c5d44005800a004c82590a10b6230bc2cf8c33084230da002c0132096001c31886450c721a440028037175a32bc64480791936026c13482610d06317c15f833d053e027c2998cbb01be32fc2f18020813f27641b98a24813700dc009800500f2326c8258c89195e001c5d680670c8a18e434880ef06ba026c65f85e3013e317c15f829f049a261a04fc00701622eb204dc007175a03dc03382e7027e08d203cc007019e2eb201bc013209618c431c869100f2027c1c2803701ba09a413086830322026c30e80df078a1a2c65382fd1952328c3038b0481bf0b9c7f5409b8c8a18c419e8385078a3294299809a806f027c1c28079000a004c82580670c8a18e406e80ef06ba037c01b40ef9d823e7478440df85ce191431c835d15ea167c7f581910d1614cc06f8ca51fce265206ec079000e0f145d5409f8026412c03c83c5190d01e6009800501ba412c16a8079013e033e13280fb00ce01ea04fc38505be06a48258f5300ce001c32086390d162ecc5df8491013e178c0db8af9104a07841a987b717621b4c1ea816703c6001c5db8bbf0bc6124407d82df06020a7414687150ede1d2c255845080f3001407d80132096019c0038ba904ca3cec009904b179e001c5d48c8f000a1a4c31886450d22033c62d833d00f201247ce804d17da322c23f8183066a119449140dd8026001404c80dd008e01e206fc34917310376132859f01f60b7c82580670c8a18e434880cf05860c1403c801b002e407c1ae903b036a0362067c2650163019c7b6409b8d162bf41b98a4c813316c40038bb1176e167c04c407984ca03ec7b04021997e412c6448c9b000e2eb4348826904c2185c65e8c5f057e182414f8a32800b00840029006804300140108106807f079410940218026412c002803f004208bc01bc3c5006d00fe0098005020a412c07f8385007e019c03c403f8d261a443458049008e3e740268fd108fe25144a58449127d00860098005020a412c37e80c509460504067804700ce01dc1178af50a663d92002c021195e004c8258c89000a32fc2f18007175a03e41328c4300ce3cec0b440218042)) (q (ReplayFast.packedGroup 6 0x18c3fa8e83087635223fac423084235523f6c7ed095e1fd23f3c4b70701158e06880cd0cde158a353c6a70f91051e1138f33028d1a9e4d0850701a2033403380630bb217543ec87e703e2158c6a782471c51103620686a69343267c3ef87ed0a0e0edc77a840d881a1f424cfc67102e11fc62a581308fcf1fd43f687f10fce266e40b8682933307744cbc321037d26560eb82d9044125460268f0e927307bc0f04533814a3ac4054416b8a6605aa49bc0f3031a0292484c4c307d61932483c2d1044d22de32e8eb4906f092414585e6906b0a2c3b34833829e0d8a418c897109e0474469482b8d161a62414c4bd0cee1932412c4bf0809208e1fb88218b0a0dea40fc5450af920761fa85c906f51c362a8870d0c4e18942f38f1f0d451c362a8870d101d206e330867c902f14542e2881587ee1b32263c627098e0eba409c67709f51b762fc85850dba179a408c31f024a078a407c5510a6d20262f980a305811ff61d281fb05da0aba3ccc3410f311fee6ea83471b8d1f566ea834b1c411f263368eec8f6b195418987b48f8b17540b847c389521832231c4631af611846bb446388c611946ed47c18cda05c23dec4a70ae11b4629086d08f1f150c3c747b79d3a1a923dac3b90ed11ebe1fc837a8f4f08d43d2c29907011e8e2a5847c8f1f17bc3c7479d823606623cdc5410a3a1aba3c9c2a7053e363a151cd8d0546381a3c8c79103f207fc3fe47918ff607ec404478f811a021c23e478b8b0a0d523c2c4490a6d1dfe25c83868efb1f5c3ee811d0fd11dde14284491c5637241a88e108eeb161414284490bd913460438025002e022426881928b2f165c326476f84921ae4306476d850a0e3c2f4872d85161cb23b5c79b04911da61cf81f48e93082416147478e8e1d223afc4b90ebb154475747478e8e36740c18d848e931d246f0475785320e1a3a9c5510a711d4601280c702991d3e0c3817d1b051d3625c86170f7d1d2e36983808e93364c0c38d7c8e8f05f40bf8d648e873cbc79243d5935a0fd44d141f5850a123a0f9c1f303ea19321c1ce910a22153c3b187710ae5058624683d5072e05841c145778aee158a0d8c2d703623e623a0c7410ad215bc6fc47419cee15b46fb473d81f606dc06c473b805a1c5474b81308e730fdc76445918a8a147425e85908e6f16141d7473188c611846b347238c1e1ae43d8471fa02e14e238ec05502691c6e08b868485d70174175471980b200c238bc1d9054e40f238ac5870cea1932389c0c50186180a388c5e90e1f09fc0b1470d85361f443b3828b0bf2179c185c6230d450c0e18580c306051c2e14285f91c611c2619081628e07152c051819a8e030e9c4a046ff8692371237dc4b70a120e1a376c4b70dd91be625b85090aa63bbc1c346f5856a1f42376c50905020e1c3ac87cc8dd3172c33e46e78c7e05d2372c5410d3104fe2a081788273042c09f41338272006409946e38bf21a9218bc3170ee11b86145868e8dbf18f477646dd86f61b661a08788881307dc76a44018802007420446d784921ae430846d58f1e0bcc1bf46d38532096a368c66f1dd91b3e18d83988d9b1c843bd837b0c4e0e0229fc5550a7d1b2e18d81e28d93028c24046c7863605d22f5c7b9050617aa362c6770a091b0633b835c8d670924358c28b0bd91abe25e81a28d5b0a0c38b46ab8cba1a6234ec5070af11a3e2fc85ea8d0f06fc31b86988d071dc42b846818aa214ea318c4b90c5b1d9430bc759070d0b5616a826a8c1708242664607825205da302c2830f7117fe28b838107de12022fdc12b03c517963dc83111f7e0e3a2f0c2890ecd177e18d81628b4f0c441c7459583ce075229ac12b02e5008629a8021069638722c9c5850bd9164609581a28b1f12e429e455f87ae33441ee81d28ab306c40d78dca8a6b00846e845318be611fa281c3491e4913c608b831b027d01f607c807c89cf020402f82d703522fca270c5a70b5a193226fc5471e0913762a4869889b70f9c1f2864c89b3150c23b44d1826a15240cb44cf83ae1cfc796821e899b0c6476a44cb837a0532259c0171d7112c60988139021a3b52255c0f91d7112962238406891f1af41c4445d87b6041222dcf330449116624f810488ab0c441c4445387b613bc0824451805e10120f4c1e9042501ae32c8698802b01ac00a4095a05e0252227c1eb075d1136015811302ea085a225c3db080d111e1f083df0c990aee15d8698888b01bc79780f0882b1f1c351440d856a15c21b0c04b1d710d6633b835a812f0d6431f836080ff01fc04b43d380be3f820aec05f02b90f060d08f4e877b123c7c443bb8b823b4a0e2c06303890876034821c876306841d843b588723b42037c05b00dd0ebe329859282cb02040b2421f80be087a0b5c08102d5025603f8094872f0184206422780be089a110c05f0441089602f8224828f01740a3414580ba05121cac4ad08d10ce632b833887271954268438d8caa133a1c3c65509990a3e041828e8707021422a43818caa132a1bfc3a51d1d0df6329859486f7194c2c743558ca616421a9c7af0f450d0e3d7875e86831ebc3be433f8f7a1d3219ec7bd0e310c5e3de86f4860b1e9c36f42ff8f6a3dda17ec7370e610bce39b871c85ab1cdc37d42b58eee1dd214dc7770ed10a663bb875c852f1ddc3a842958eee1d1a146c7770df1) (q (ReplayFast.packedGroup 6 0x197e66883eb05f63b5c1498291037e266431f81e10baa16ea264c4c919a2007414990110429184e1b28abe8ad318fc0df44c9808a307c16243919dca203a18bc38312550ac61b88373139907165fe892a80ff2dc45df807f176a2a4c1bb899080ff0e9c499837712090116668802d07ba0fac1f4868b1dae09fc221829d02ae0e440a0819d0366071415982b105f6157c61389250cae09fc22f84810d2a193403f804517ba2fb2022c07f0cbe195c016801d026e09fc1d18bb5008a27041ba8b72808b0e8c02285691549011626483a30b82184c022896712f6163c772867c80ff00b400e813717e60e8c03f87410ad22ffa03fc3a30c261d045ff8045823a13240e183170dee356c6d08da51b5236746cd80e3008a018424982db00fd15a6264811d03861bdc5e78d9b1b4e16342b44925805a007409b83dd07d60fa42218b7109021a54326865f1326290c4948925125624cc4968c291209264e5358a811512264c5478a971853163c264891f9dca1ba21b7c933120a0dbc48f4c2799a20fac1f48659184719b43264c218b0a17b43c486f38682208a0e2c1c50de52fe608e862c97b315441fb8db68de70e4434586f294870e9c1c18bb50cee29fc5438a430aa2070c1db8df087070e9c5da8a7f150e2a4c53a81c30705263e1bb898e969b2f745ec46f399a20f741f583e909021a5430c8c210c390716668802d028206cc0dc80c1003a04dc1ee83e90d163b5c2218471184615f40e28b4c8ad31bcc3b083b18b1e0dcc5b341c58afa09fc30c861d0d32196431781c50b3e14141d885250ad22fe25a6c01d0c32187434c86590c5e07142cf8505076214942b48b4d166930962c286b18d621d9a611c27f0c3218742be86990c9e196431785050a4a07142cf83b10ad224ac5448bfd97fa2a1a610c59b0c991a1e3458686983f1a2c2388686983b18dc0df4c1b893a186260cc371138d2efe5df8a968db31b642f64c03976a300c2f54c1787ee3b6a60ac5071dd9123e4a58311091d304e54a8a8f0d6e170c5f14c118bf23a7a607cbb50c0a2df2606c5c317dd302e5da8605167530265da860516a5301e1b28ae4980717e45484c01850229da2f2c6570bca2bba5b8c6510caa29ba370cbb504921b845b84bf987462fe25ffc37316e92ff62c283a70d652fe65fc8bfb86e62dca5fcc6571769251e1ce83ab128d2b661b48ad897ef142c46e4b4d92e22dbc5a6811d07ee142c6da47bb83861eea5fac37316792fce1b98b4097e30e741d5894a97df1adc1c7c7ab10350bf6135824905fa0a2c1c74bed976a26b64d6837516792fae36c835497d30d045f24be787462ed25f2c3f70e6d2f8e3d5867c97c31c843c383810c4e17b25efc3a712592f761d18bdb874e24925e6cb39179a2cfa5ecca6914d62f5e3298bb497ab17144114bd3895e18425e8c3a7125d1bde08e8bcf0dee0e4a5e7c1c303112f362e28bcb895e1b5a18bc11d038615d418b818883db07b417181dc9283236428888cc8adf16142f6878906820fdc1d7456d873a0eac4a045698ada15a42b78c50949729a44928a4b14d6194c2c283a10d652f2644e8bc786da22225dac5850d652a961b9897a8e830dcc4bf43b1982a31ec6258cb319420ec45da456b8d1e24c2264c5070ad615a42b78741099236922b5caa51ce615ac6fa438f8bda18a42c2838f149d2f1628b850914f524861d3839b124115b6627856d19dd2efe1bb8992954f29441d0892e8c0b18143474aa5899236f42b58da28f27145c44e45338d1614ca226c109089900f6123803c85471e4c151476d873e1db20d8c05f03611c365528aa6835717e4386416b835605aa414c65b105115de0db85768a0706b4281453f897614fa1dec061077909b602c826c8d93152c3644bbd836a053a5ddc3b71de9087607c821c800f001c7624bb98d16041c0168f3701aa2ede6688004976317c42f78bb7018a2ec25dbc5ef07ad2ece0288216976302a400e81de975f126c1eb4453893e114a5d6c63f02c52eae190835a86630cc41aa4ba98f2e17e43074ba78bb21f025d2c5c102e12e8e1fa837a974300ac00c8214973f19242dd4b9d863606fa5cdc25f207d241e0ed89069733015409b470187361c025cbc37311152e561fc873695430eac1d689e2946715040d143bb94660eea1daca331aa20ed46a94a33954228ca5c8c5d10b9e272a5c7c37d171b1e643074b8b9e66051210fc1d705ae087a489c91312320fe448a426d84da0ac45c4c1e704252e1e3268447170b16240184b838a2e3c0210cc1ed04312e0607b807a81f703ec0e481d106020c24526c54514992c160268eb895fb01ec78780c5003a041257dc3a3061e1e8257bc54702ed2bd620b8d4e95e712e41c047bb8f7615d2574c5490d5d2b0e20b8d0487630d441d846bb850a3a4a21fc6bb0cf90a5614a843e954f2a9c735843d1cdd2a9e21984351d012a9620e8429084e39e2550c427084610a474343d383b60f4a267c23d099d2a7e6a584191a8529362f88698946728cc21c843b1d0128ce73d843d1cfd27de323863b0a0127ce32e8eb0852b0a543d945bd85ae40622dcc5bd0c7616e24d1c5470d5d1fd63fa8de5030636223fac18702fa36023f6cf511e491b262f986c88fb307fc1be46a786d61f622b1c6a70fda05c42b187f48fdb1a9c2ea87ec9343199c7db47f580d2) (ReplayFast.packedGroup 6 0x9fc22184548adf1484237c66f09f5115622a865715de1ce457f445582be169c397829b0b1e1792146c04505fa09fc57c86570f723efc1d984548313195c45c81ed1dae09fc2218189176a0a342dc85d70baa26b2146c189088609fc32b8bb511ce22e40f68ed7051a16e42eb85d512160dd44bd428d888609fc32b8bb509fa11bc1b98b02831309fc22188e90ade2bbc4ad815f0b4e1cbc146829b0d022cd42a1857d038240940c4456f91d209fc2378741088613f47ff446f8baa11ba27ec15f0b1e3ba42d3446f917218521ddc2990f010bf6022827f0886292c32a87b90ec20eec5da82fd149e29fc0af892c87772944540892f02be163a19bc1dd005e3342158ca65056229aa198c4b90a2e0ed41998764865b173c33e41c5876e29120c2c4b90f121e343ac829b138504ce1b68a46808b04cc02282911dae110c27e827f038a150c14982910d1618d434c864f0c6e18bc3198185065a0eec19b8c0b0756257c4ac868f0b0a170c3c4834106610cde317864f066e11bc302851912ce12e4521868e88df0eac08e846f0d66185c3df43378c5e193c60783ab12da25ec25c868f0bf21e2467a87590aaa258c27d8507070e0cdc2b743bb84fe0eec32f8c0b0756257232fc27f0cbe25e44b586610b0a12e42f687890f1a0d4c14d830f0b1e24f40ab89988cbf0eac08e8bb508de2d9425c838705321ecc40d86318b8216d227ec49d0c0511be283850d09f630221ddc9810756303a196c8d50c6a0cb423783bb12ee170c27e856b8cbe206a27ec5070a1a13ec4b043bb8c6a0eac27e83bb0f7113f64e085070a1a13ec5a3446f96d625fc25c83ab023a1efc3dc87590ec20e1c29b85070aaa13ec5ac432d96d213f45bf84b9065a0e1c3aa83bb8ec218c2196c5070a1a13ec5ab4185838a18d41968c0317b618d41dd8185126615ac2fc866105161f3c1df86a4830b18d40c2846f0d1e1e3414d863192ae163a237ca7f139a141c28684fb14e1061654284b90d1e1e243c687590536163c29b81850aaa0e1c1b78a7a87772a0c4988a91097216142f687890f1a1d6414d858f0a6e06142aa838714f20dbe28384fa865b2a5c5478a95150224bc53586610b8612e41968c130cfa1eac390876313850cb6283850d09f629da0e2c46f0cae0dbc0e2865707761b841d5897512de25cc4b2868f0cc2161425c8789065a0d4a1ddc3bb0c6225f428b81ab12cd290e3c483338eb20ccc1c34967939a259a4bec1ab12d918c632b83ab023a303c35987bf0a2e185e3138616877718c41dd89788c63195c1d5811d181e2ed428b863116c90dbe32b836f167e2cd45a08b2f12b62ce41d585c30f722fbc3b085070a22203c5948369096a204c55f436f91e225f4521896912fe0dbc4bb4a438cae0eac08e899d0a2e1d344e0cc0d16c5267637b8b6a92fb2da427e8b7f0c5b0ed425c85170c5911be4be846f112a26744e08517139a06ac53f49cd8b0a170c2f687890f5a206a4e1c58f030a0e1a4e0c1ab150926765418a91132730941da497d952e2a3c54a8a81151229ac1b7c6610a2e170c1b7495782ae06fa4aac5150c6318c41da473987ee047425c86d307191bde75683b4826701140994687861a06fa284c7970c190566257860c82671a2c32c86990a8609fc221813302b21f02237ca65056329b40d58a6682b317040ac8657038a195c23786e107560ac2237c65708de06ac30283ab1842259a237c3bb16ca25e41da84b90a2a2fe20e2cc0b075607144ab43bb8cae16145da85ed07561e341dd896a82b317040ac8a871842299a0acc15908de06ac6108a7e88df308454841338f82110c34586590d32150c23886f708de17042ec813316de25c44e181fd07561a1a099c13303ee2e845cc8509204a267439c8993165d1ce64be83ab0e7104ce16282e9138204cc284897d075625524e0c65712b60eac5e6499d96c6264e25785511b7925f64b489770aa212bc1fb8e7292ab195c5e549258a0e3bea37bca8f15122a545358a810972203c3b2876706821ae43e085c10dee0ba416281f7120b0fdc1be46f78b822f4a362c66d0b691a1e5b78739166914265bc8b3f16d22f6427ec97d023a2cfa19bc65710620cdc5da44c982e21a243378526856330844b741c592aa06ac4ae415994ca06ac536404584fe110c022849d02b2150c30c861505f617540e282b10cae0e8c5da837307230dc44e5436f8cfa12e41c841c58b820bec5df8b71169a07142648a7f06de2a4a264c585176a17b41d3878d12520eee14d83b58972203a1b7c4b9101e145c772881a856713143264159893a03540628159039f07242be41598c320acc240868b00d63b5c13f84430d0e05641b781ce87070eec1da436f8cae0fbc1d18bb517ea2fec19481bf02ae04441b785070a12145c27e8b5486df0e8c37b8967062f12e4492858e839f0bec345806b056105660e782b309020bec345806b04fe0fbc5a6899116e20ca40df815702b204441b78317178a0e0a1b7c6c50a0a290c1b74383870624a4499892d120a13242c7499195022a2454b84b90a2e203c492cee707011a1e0a086868db3161436c837a8d8b13140a486c4923f0dcc5b5465f87ee1b343d544c98cc2247a03fc059080d011602284c905f6197c03f865705260a4413f844313322494158407f84fe110c03f492587462ed41b283711339)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d643b08289071a163c0c1846a830b17f40bd85eb08e206141d5811d0caa1a2c22189630a8615e428382fd0c6219543a68b6692c70eac08e8655088618c44b14aa187d625624b1c6551dae110c418897319a20fac3df87b90eb20a0c4ac85f70bce189c4a3838692bf28941da8a2c906319545b986f716cd1bce32a86f30f7d204e0ff890a8bfb0dcc0c245eb87ae077c06b802f005a17ac0ea80d502f61c5a2f5c1df07d600b41eb849d01aa06141d5817b1dae110c38b827f06e6306c17d8959075b2f5c1c8418582f6110c2fe83ad08e217ac2c288131542061457748138caa110c318c7bf106e0d042fb89628bd717f41d6817b08e2257c2fe8631075b05ec1eb81df005a035432a844310262f7c0ef802d07ae035476b84430e2e09fc2f54185875a27643c681850536141c4188a758a8615e2302c605073127363d08157061a0e624afc3ad13b918c632a84430c6117f632a85fd074e2732418c9d9076a276a409c81304fe1c5a409c3a717ad1c5e0a081668bfb195422185fd074e18c63df87b90eb21d840bd8a7f09720ed454385430af2141c41883868bfb05ec5ef81df07d60fa41eb849d1dae296c1b7c65514fe12e4757855514ea19cc1b7863088df09fc2c940938756024a100c3ab023a204c23740e392be1e0204ac3f90caa20dc1248bb50bfa0a1c1448b9508d611a4100871701c6025259fc3210e1219c410c835a9677154c3514b358ce20d6a580c1ff0d592bfe1908af98cea0d7a577c5e70bee175430a474b8caa1d2a55bc655154f09241438be4954b28e438446ad8b0a1cdc1aa83ef0b82120430a861d011e17dc17485e70d5a0aba4c3ca35149e261a536cb7b149e3062528c3691159258e4b18822949f19c44c94a4b8caa14644a24a438cea1f1251cc219175527363df834112db17244114093812625b24e1c365156927061b28adc92cb1614143828b104225942f349ad86822e941aa405180a202b20a1c30f028524b6491892d13330e94153c3f90caa096c3df8bb5052e0d0423582a7172925b632a83f912d911be32a8a03145e28d41fc825b05320e4c1c68507096a12dc2378a18902704741d58655140628bc1fc825b06d20a644f78393071a141c28684b5102628624b9c0c512e5264e2ed817093032e94485467b8cf60e1a4bec5070d1125e61a08b948bd717ac3598bb50bee160c4ac8a9292ef19d45d5496f93be0eb44b7497381ae127460d8eff0c2925be32a89df151e29741fc809312db096c14b846a927724ec537456d86e615b24b5c585103918c63188bee92cf2eb427d49658bee258e2e0861492c30dec753881a92bf0a641c9438f8cea14bc27d42938d9a0e3a148c293052226624aec365156d256e1b68a3892b3175436249478a0e03fa369c6d3072525162e48bee8db3248c49683f90db1250e34583210e2924f62a98ef892770d9456048b986e2271232fc36515ad11c602288b908e20b0416182fb02c6059c193865f042922e602288b8926b3b942c7453b82ae14ea499ca651476299c5378551076e3ed2498c15702cd1c0e1db8702921716147d748b98d16214634c863702c520de2c288368f9f070c47747418ce616fa39cc08d1d2e05e40d183dd024600c2397c5550a6d1c7633387038aaa3eda374c1c310a11b861d18bd08d3f154c5a2465f803200740a080d519a1181e2a383ff0c0d0cde06a814c808b01142a580a306660cdc32f868503321c7409a82c500361a3616e81dc8cbf00ac01681dd01ae334219bc0d301aa0cda327c7630d0518d61bb89888c2f0db456f40d186da2b72011c02301a117fe26180308bcb0e4c1c08335098d0cce022833304fe17fc30b83730a961a2c0358657088617945f38b3c8bcb1a2c22185e50b26152c03588fa8c2f0e8c32b827f08862ed447345ff808a152c345806b066623a45f980a30a96110c25c85ff0abe115c364857907de141c1c084070eaa015c3b081990c0b055c2c745ff8a961a2c03580a3088617fc0c48bfe8bff152c345806b11fd07062b983870382046c38143338d1609fc22183331132181430b86350bca29a453685ff14dd18d62f685850d1e2a4230bca7f150a2a0c2ffc5c30bfd18162a5806a8bcb12e4051854b08861e243c687590536163c0ab8199023617941c645ff8dba17961f786c88b4f19a41db86a48adf29bc2b6c36d1475123e1b68a3e86673b5c13f844311320ccc2478a690b0a17b43c483410d9218541f785c11041123e2a5868b00d6110c24786c90c2a15e41f785c10a0e2f843d5881b18422a4a247c54b0d1601ac0518443091e13f40c4889489fb2a4c4c98a8c891f152c345806b088629fc5428a7d0b0a145c33085ed0f121eb4374881b06da26342e08455947e08bc2dc4333893a33441ee86c8851b188c33e40d181a233420c4c4b90a960ed43b287590bfd011676b827f088601140c4828d124215b41d5839d128a0ccc2c28948866712e41ce83ab0d1a17b43c4878d053614dc1da8555128e250c31a856f129e19841a98333061e141c409893485fb150c035428d97e22a9a0c4c04504fe110c17e8189051a115432b8bb50c0a2cec4bc84fd1601115632b827f08862ed43028b64851b011417e88b903da3b5c13f8443051a11544ad84b912960c4432b848f07721ee449d87610a6e155434f89610f4219dc2c185be88ab) (ReplayFast.packedGroup 6 0x256402185ef0d2e024c2f881df005e007410b83dd005a2ec476b8443012a226447b811d026e40940b283a912a90596100891a823b15e428388f70caa0eb409a819902ae0c5c2c783f90536280c1d4825a812b047402186970be22ec42f783d701ae077c01781d5003a00b406a844302ca19541bc871702f604d40cc8157012a0ea42fe825b0536163c46040958caa02541b7858e812b02544ff4165823a010c34b85f1176217bc1eb80d703be00bc0ea801d005a035432a844311020ea412d829b0e2e04d40cc81570761047622180430be217bc1eb81df01ae00bc0ea86971762035444b8585003a00b432a8717066612e40b281350cc206640b18157061a3b8c2c74093808617bc1eb81df07d6127476b8959012502562fe80948127010c2f785f10886024c08e818503120cbc5ba4185951e26441fc8a5c8127110c02185f10bde0f5c0ef802f01ae07541c8865501261c240c28375097208d44af83b507520a9c58d4375963217f451241858b0a19543308185097211ac35983a9054e1e841878ab0830b18b41d482a706d22aba080c5b50b7e175c0f0409386ea1b32021c0430b161a2c08086308087010c2c586590126110c08085cb053a06122e5c65512e225a449785cb123504062c586590201162e02188ff0aaf0dcc44c43ad923e2a02197cb6f0cf628a208ec65514422a045b18b6b16ba0ea40ff86610a2e047412d8249075a0a64143832f0bca131c2c587a08a670fdc3a543ad94422a045b58b5d075219845c141898caa062451a83a913390cc61fc874a860314541fb838080873bac021429d8d163ac20c2ced70309040676b882b020206161eb81df093a2a82080c54b08e1010e0c280930086040418085430afa15e41488507093a18542e0865506e60a7425c833108aa23ea198ca3107ee0c161d1874a8603110c1eb81df01ae00bc0ea83730d160c042a288508603254c48e899912f50a76512845516cd040602181850202150c2be829101ae031424e8c1b0c2a175c180429199a2157c00e80f30a6624dc60e410180860614049844307ae077c062849d005a007430a80a90b820ccc080816593c62a4c4cc8a60820304042a28579026a141c0cc881b02ae24d2080c92d1219010e0498043008a110c1eb8c1b05f60a741bc837302020e8c32a825b0dee0eb2080c33116cd010e0c28093008a110c1eb81df01aa127401686150b8204042a285790a0e010c5498a8514c212e41484043808617aa080c71704fe1b62021c4b906f2206c3d587210ec60e1c1c085370b1e0404021855702ca1bbc182811e8bd729fc49485850a8a1a742f54045808a11c436480a307ba01fc16146f784fe0a6c498858e8b2712e43a542358b0a1d9c14d828b04b6164c1d4827f0e1227c4187866904691b3651883a910611ace1b489ea8cf70ea4525462d86d227a2314c3f90d990dd632a83750312289c1d487b90ec2163c0ab899715b10dd61b4837515a226ec302c22f12ed11ae25c85850cc219541da87650ece0d4c145830d0e1e164a22ac3a910250a461fc89650eb60e020c2c1851dae110c148846b08a9172e1d486f6831319540c4446b897219541d183731062161441b8bd70f7209fc3b085370b1e1a6c4e644559dae110c1d1865506e6289441881ff106e242c23585f70b820d942dc822f15ad0a4622a86550522278c54683a50ded0a4625c86550cc20a4454389db0b0a0e9435987b90f4209fc3b0830d0c09115632a8a7f14fa2a144ec8517074a2fbc41b85c10b960db42fb8455131917f61d482a687230ccc25c8655072217f41da82910536278c30dc3a504b517f64ed899914b10a4632a83b50aa20a6c3e8829104b50e464ee8a5b150e0e943ae433394fe295c4cc89d8838311c40228808830b024c0c281c106e60e444ba833310120bec45c4391888611c402280a310120b0c17d81f7072211ac1da8be90ec911ae1b889be83830a741bc844306e607045b980951635070614e865503820cc41da836f85360e8c12d4331812a2c620e0c65516ce2c741d1875e812b0e8c04a418986621bda0c2c443030a11c40c48a85151a12e41da85510eca1d8c3ac87710f2607020c4c44308e20114051880905f60dbc0c4898e86df0ddc4c641859dae110c1eb81df093a0fa41f5836f152629845428a8d097213f40c2827f0a0e259c5e2436f912a145c1b785850bfa11ac2f5ca5707f225842e085cb0bd517f628b86550f722fbc3b085c10b960ed42f5c61b05f626321b7ca5b14fe0dbc235c3b50aa20a6c3e88291877e3c0a0c2c3f907021d6c143828905162e54235859303ee023c13f82c2823b19542fe81ff0f7e1c941a08759067218a4315867b06a9024e0bd81850dc20a4434585eb012625cc668802f005a007410b813712e633441ee8679023a3b5c22186310c5a1d344aac65503fe1efc6d68dab0e4a1d6419c862b08320e1a3a6c11d14422554514463192e60bf41eb462d94da2702049c11d0caa110c1b98a3516f62dac04984b90f7e2674590875916ea0e1c2a1869c8bfb28843168a288bd705ec370865508862a04547896f0f721d841da8a8905fa292c54b429182f611c40ef802d07ae035424e8717030a1b8400e813702820f7422185eb023a306c17d82911832270c1fc8db91b6e1a846d745eb8caa2a0452e8a8f09720fe43df87b90492)) (q (ReplayFast.packedGroup 6 0x7440cb8bb3157514ee2a8855311b507160df831b09a20c842ae868b0a960eb4404853b02ce3b8416e82e5038a0edc4e88abd148d14ee0df831b0ca61f1c404868b0a960eb444d85f90d521f2c3c3853b15292af62fc82ef1c812aee36d827315430d941b8885a952b16142f447c798021e943e341eb83d62082549c2f30f0507ee0fd885895130fdc5794a878f32184253fc3f70b25266e257899a94db12bc2e288170a11299e1fb85c509720252275c36511450d0e1a184ea943f0e9450f49ad871a0eec410496f935a1efa494c92912dd297e224846894b3147c07f4a55896e02524bcc9790f7d28e632988c107f2208414389c1049111be0fb80ee862f11241fc8af3062e1d6c0ab828b08de0e62514c4470809243653f8a7114ae243449bc3f9126d289e54787a507f2164a48ec3a3123927a6329890a93a70eec1be43818caa0fe45ca8781050e0a641248381096e17aa4e6c11b0a0e0e1a39ac6b90e6927061d2887c8f3f1e7c2b849bb84fe177a4bbc29912ed26760ab8752933326343df499189720c6c28b898d0eca1d4c4c7c157173926363ac89769307110c1f7847692fb19841d28ef912f70f1c7db497788be0e1a3b5c2ef0ed525d608d8efc928f1d8429c464f8a1e23322f5c3a51429117e08d817485630ac45448a6714fa0dbc1f986550f72164c3b082830a0e17ac07f8a8a8563224c144c45f051229ac224880f094e0ac431089470c9d0a2628a828892e70fcc25385151de22bca494c7650eb22bca3cfc2b50f3d014e0798053033106165978185157d1c461b889aa8d3f2af434f84b9159d0c563cb87950f0e3a7435186230e21047e2fc86690d45005618a8015023d247e33d891c901f295448f89d48d070da4453428989720fcc253828915e6112439089290d05193e2a8864f101d25c625c84490a2a0a261f984a7070211a4144875a92df12e429c40f3832a066407980a892d312e475049678c4a1d2a3a9c4b90ea525961d183a513c5258e54087a50b25256647a851511b125561b8886e928b1b645e4458b818e162a4a0c2ef0dad24de25b874a926724cc28a8940926724dc28c8932926f2c9c2898b36926b02240df49338a162d42497c99702da24b60a7809692531544540491f874a1e4a48ec3a513a524361d289d891730e944eb48518b7616d4116860290630c6c409c12b02e920262a9855114e11e961d289de8f3b297c5418a950eba1e4e22485688ebf0e944c1474d8e9a22523aec3a513c11d36288889089a302f406381d109a11ce60b781be8e5f144c46e4725944a410450d4717864e0ca401846f78112021c0cc46ef83a2065a19bced707ae0cdc28246d986e60d9445846cd895e3a5229ec7b90ec2410429e88e1089222fa359c195033203cc0e8469f959e2ac434ac7b90ec23a82347c369115119ee22481aa8c6b17043e046318c4a17a429c862d84fe24c22fec365159d17ae2fc84491d52179c13f862702ce055c75045cb897a147c0bc458f8b7616dc25081048b17034c770456f86ca2aea2b4c7b90ec209241458681101e055c31385ed0a7709fc0b344718d1e11c413f89310a7514fe25d872e8a770edc567853f158911c62fc85e70c461a9219cc7090cee28e2156c5c112f901d632b87bf04921c9403a8339055a023c3ce446b8bb21a22212c5c102d10f563458031064e2e1a1dac67515490d0e1a187648763053428243af9ce639f420e8d4e875b17bc03543918be220aa0e7c3a903fe073a1c7c5510d3d008e775802286670edc1404235876e2b5a0c2c5511775040633a85890c9903d602780a581ea0292021c5550aa22d42011c23503be0f741f483d701ae010c32d868b011a061411a81df07d60fa400e802f07ae127406b80231dae010c32d83330a921ce44a1810106eb19cc296433383be0fac1f4802d005e0f5c24e80d501ae3b5c199436f874a276a0c2c5410afa06140bb818b0d3217c477043338282250c2b48100865f3a9c33e42918c5601120c2c0d50a82061211ac0430403196c2f785471055075621b8431084a39a20e7c7bf008b1c941a08339008a0eba0e0c6730c9906263288944830b03140e7404587de046c0bb4043831217bc021804514d6070432c829d08e225cc66883e907d606120e0c043008a2d04021804506e629aa0c4c043008a077c1f583e914d60dcc5a08185830a184a022ceeb0089061632c868b064219c432641658976281a022c1890382010c0b283a303aa06142a185ef0cae010c2218249008a0a1c5808a12830b195c76b844307ae077c24e83eb176a09fc0c28bad0b6907561b98164808b17bc02241c18086059432b8ed708860e8c1b98b33166e154412d87b905363a74748880f17762cb425a838f158106260218bf502c9061632b8249050e17042eb890b104207f41ea4165808629a40218a6f02ca06242f785430afa07040c28290838317bc021849d0c2a175c31a41898b0a010c0b28a6f1dae0f5c0ef8a55093a0fa41f5856f0cea250c2da86950b8215e428383f512c105960218a6714ca15445378b71088629a40b2818513aa0e945da893304b609fc190829b0a760e620c2c0430be2070417d863482cb010c53285510d16077c52a83e90ade0c8438a84a719cd04de1b28ad2823b0fdc04ac8230f4a1e02049c4b71695010e76b80430bde0f5c0ef849d07d6) (ReplayFast.packedGroup 6 0x23140c2865511a506163c988f682b30e8c50f83a513ba2804517822312e22832053c01300ea157405388e702b20e3c0c281ab0cae2a3c224867b19ba008c54841ab8d6e1e4c3e58bbb15b106165888a5b0cce195c7db83b7167e2aca0acc01300ea1574473831b071e23140ac8655030a204c59c41858cb21a2c2248cdd03be0fa41f58c2282b3004c03a80a711ce14f446240a7861601d600986790ca601d41bf8159014e06ac35b82490f960a1c2a88bbb04d61e4c47e8899030a27bc4c383f503fa17341be41858aa219bc4b981850a92147c2e5816907de17043ec4185830a293c1fa89af0b9a1f62135c65304d60bcc1448b1f14ba280c4e18321149e058c4d3827f05510a2643b86530aa2092414386b70ee219bc22f828903fe115439b85c102d2141c21685708513194c2b1880e835724741d1879d14b20a22053c653035615441e187930d6e09ac3e582f31776029c53b8ac916ae0c840b18a4f04fe26dc50c82a983fe0aaa053c6530f721d8435b87cb0aa2199c1548e9120821a8c10c80a702ae17dc59f8583037e2b8c31f85d50b6d0f0e2a883a30f4a22e43ce84491d220a6c3b180ff0fa21dc42838281078615ca155c2ed055506ae329891d0d6e1f2c2a88bbb035616142b480a7155a27f43388653123a1adc3e58bbb0356187c158cba508a9029e3dc87610cce410415880a68c3f3bac3ce42b182ae1a1a0acc87d002601d41bf861f0ca60e94124828702b22a045b481ff06ca2b4c1fa8a4f06fa17344de4159802601d41bf8159074a187c158845f8cde194c2a4851f0b9605a41f7845e8563194c1d28249050e233c5ca81ff0561187e58a89ff14ae2c5c329845506ca17345578a4f1349117e2e081ea86ff01d4329801306360dfc22f82230aa2187c3108793074a221443c80ff0a0e0c5a310c97311a9187e43b88bd074a158e25c85150a650a9e22482a688bf194c22f853d074a3bac442453d8aa21adc3c987cb17762cfc456445f917e21dc25d83a5131e14f21bfc8e90026194c0ac822311820c6c1bf83a50492233c143840917290dfe0ac8013044619bc50481710b8228e218ac11b03ee078a0acc6530a76056459f88a682b30edc33489c11f6d01d6009807502b20c5444185510ca60e9435b826b0f960bcc5dd845f03fe0dfc13f8b0102c5117e2a883a50d6e1dc41778a5d095a15c415686d6884b17043444315968a0e8c48f42a9926241020d5cb3f1569056600980750ca606ac4ec8a21074605620d5c65305de0e940d58b15095a171436b41ab8ca60e940acc6b70f2e17e40ac40758ca6004c0d5822315be0aa403a888285530c6c32983a5168a1efc3ac88c711aa12e41fc845f071906ae00982a9062a220c0d5844910ed0c5618d8957157d0aa643e853b157901d62a8831b1595004e345854b075a01d447c861f00ea239c0098a8f0cae0e8c58d401380ea187c00984d11102152c47385f90aa2158c33783a50552234c28f85cb0d5e04a41fe8717062a1094366461f80ea004c11188e711a623dc2fc82a906170e9444042a98aa2195435b862d0f960c2a03ac54b0d160eb415488fd0a961a2c1d68013055223ac30f84d10aa2158c31088850b0a154432983a50c361adc2b4862d05361f2c2f187531776055c0df830d064201d452346218cde1a2c2a583ad0cb226ec46b461f8a961a2c1d682a9110a1a2c2a583ad0026088c18d82a911d6194c30d829b133a235a154c6530026187c15485510ac62cdc310880513be0e8c35b87b90f961d845dd89ef06422bbc4ce8a0e8c432cdc15485510ac6187c00985f9168a0e8c4018a6d0c412d1632986b70f721f2c3b082830c6118862fc854b074618844ea4b378552187c32983a50d6e1ee43e58761050618c458dc5510d6e1f2c5dd87b90ec2158c00984d115de23543a98157037e2c0619088ac95df19bc2a58659137712f428f85cb0d5e048c09483fd07a918c62a885850bf218c435142a990fa004c15488e9074a194c124828717a90aa6474866f0a96233c28f85cb07de05a42e082a90d99187e4dd88830026088c56f85511376187c18d8acb141d26ee32983a504d60bcc4dd4adf95be282430f8a2095bf194c1d288cf04920a1c5ea88e8933b26740df462d8f721d8414187530c5a17a2310c51f0b961abc09483fd0e2e1882154c79910410a862c2860f05420aa45f58a94959717e4310c31502b317140ac461f8bf229b20e2c44305de0e94329826b05e60abc0478249050e1cdc1f78478802707140ab868b0a960eb4565838f00262d945a9904105361f445dd8b3f15bd004e56581c502ae0e3c4738013157e187c310853905361f445dd86a30bf22b6659f8adc95a317145c74acf811e0fbc221847895770ea455d4acb838a055c345854b075a2b2c4428013802621f443d866720820a6c3e88bbb0d4617e459f89ee9597194c0e281570d16152c1d683a50d6e1ee43e58761157e2b3c5dd88eb20822cfc5654acf8aa2154c5a44abf874a1ee43b086b70f9614ec5dd8abd208214e431286a30bf22cfc5644abd874a1adc3e588db11d2199c2fc86a2937726ec237837e95773ab48204a3d8ca607aa009c55100251f1e3338669147901d60ff8074838b07140df83210a960c6c44b84d1064e1f1a0e2c1bf06360c842a584d1064e07143e3c1671dc2086416e80c301a6))) (q (q (ReplayFast.packedGroup 6 0x1d943ac8a8886632d0459083a506610fee4f3853f140d0e3e29c829b0c350da65a5893716310c3e4868a6482cb12e40b24201897212ec59640458a92068a00ac8351d41004e00988ef0026011400a832106360c3a022c0450672187c022c045002a004c18740459026080419c801500260114187c8ab06d2225a100c7390402004c00a8045071e1944473889706d227b456383a9061d0116009801511ce2644469401587f6004e02280150c42004c1908a508027005400988fe8c43011400a84718636226219bcbaf066d005600a80450642004c36c832106362f1a0e7c5f9095e171476e40158026221c0098653008a0c3418d8585002a192c44e8549039d0a262aa830e808b188419c8471008a1a3c144462188e20a24022868f0c3f1c2410c8739125d17b632384bf0b1d11c602284708ae319cc32685698b0e2e122b1c73902c606fc10c816d1065123e2fc82ef067a1a8a187c4bb04b60a6c187422b8b1208ac2dd4289808a23c4144804511290a2624780450ca63b540fb85c90512242a29bc9770c35145e1fe8176891f0114009848f151913f60178212891f204c00a43f18c5614e20bdc36d10e501160bd837300890ed62fc83f0861f255c29c429f84fe1e1c54a42018e120864497417b808a146c0bd887104020114329855112f90a462e4881b0f561dec4b64201808a05ec44983b50d0501160bd8013002a187c0228339097a15243298551053e06fc0ab820103fe0ea43df825b05360a4429c4201946a27c42c2870f0aa2123c51b8201140a11243588680853f06fc0ab870f152e16145248551091e0a7c54c878d04020a6c53084490d0104f636c889c808b0ed430f80150a92004c0bd8653037e055c27e813d16b22b3450d8585061e19a40ff83a90f7e01143d044fd8aa229ec820876702c60a2c13f829f952e29242c285ed091e112414f8a98827b12ec09e429f84022982148c627052105ee4098015053e05ea1a9c3a514350d3e1d28a24869b08141068030853f264414f8a21074a292a14fc5170cc2172414f4343837e062c0ba417b802a0ed41a14015802623ec0098015145a15a454681ff07522dd455b8562802b15a400985630ca600544f18a350b0a0d3431b832113e2289425c817b0eca1e243e6895f0c62112451b846914090d360098a25097206fc0ab87530eca05ec1da89f082f70c3c3348352802b158c2b48015064218dc1868013069a05ec47f434d8026194c54b8a490b0a19a454284b90aa20d4c3b287890f9a14dc3188449153211a453040158ac615a40098653002a2a5c5b583a90f721d844ce4015876a00540bdc1ff0ca60ea455340158b0a004c329817b14922a1433484b90aa206fc0ab8753002a15c43b2829b06a61f440b1834d069e047c351827f04322a642fb84fd089229842348633180a31fc27c87408ad311c4310831b0e7215a2310c01311fe004c2b1831b0cba187c2a880ef03ee06fc0ab87530eca0a6c1a087d1172a22c408f88cb08d2240230fc01311d917f61fc80e3172917862fc85cb8b8e0a0a2c1c4c30e2915c62a88753202e3bd22b4c70904322a9433b892e891f17e408f8f1f0bd10fee00988fa87e3170c141431586e6123a152c4b913190a861fc853d062a0e4a14fc46f09590a0e32982a10d6e1ee448587970506183c14f8a9485430a843cb877b0f0e1e2c1528a9486870db4451426b88ee110c356413d8ca604f42c28a3515762daa09ec13d07521c942b489f0827b1efc12d826b0536410456b40158ca629ec542880d10162a5c5248bc5096e153c82085850cd624a41a1876507e20fec09e875906a6005437d456984d61d922b1c01311b114fe3358afa8a7b194c4bc44ad8cfa3a9c3c54471802623d2234c5ef05390eee1dd8b9486870d0c29c445f87761cda1bfc5e108d10aae3db879480270aac00988ee85570aac00988f08557004c155837f0556004c18d866f0ca60a2476a81f713010dfe43f837f112a07fc33785850ca625ba1bfc3a911290dbe28f8168838b194c0e28836855b171c1788b8d0f150aae59f80130ca60ab41b782ab08be0dfc3dc83650ec22ac456284490a7d117e53e8a4114e60edc38e42ab80260ab42a58b3f05550dbe1d1836e85571a2c1d682aa867b16143e5877b067a1e1c39b82af159e179a155c5850ca60aac4ed8a1d142e0f0c4f542ab8ca60e94155861b0f720a6c74e828308e217e40e285a703fe29021e1c66709762bea1bfc5fd14f90ab618d88130636194c009887f074a0ab43388ed503ee242c2e083c2855b004c1bf86530c360e9414d88e5131e1ee474e869f055a25a45dd8555161d0ab61568b2686ff0c6c409868b0a960eb40098b3f173a0dfc0ab8a1d141627ac50b8a2b0bf2169c25c85550e3d0f0e293816886ff004c2a5868b075a152c1d2831b0ca6186c12487b905360a2c74e837f1daa07dc0e2847086ff2b6c5af8b4f055b15545dd42ab95b60d9454542a984d61efa144c3a510fd011625a804484d70c3c3358352835714544cd41858aa2224a0acc5f90b8e1a8c3bc878a814f152c1d6407595060ea45114013802601d4053815911ce06142a888c503562a3c51786570d6e1dc43cb87cb17762b74190816304fe09ac5bc8a4f138e07e41768ea484d712b42b882ad1d2906ae33d87930caa195c5348a59152106160ac88e70446) (ReplayFast.packedGroup 6 0x28a2153c0230cb6004c18a8469043204dc329833d061e259409e818b146606fc0ab82a6867b0c5c00943318a8a1a6218ac31511fe0c54480862b110d0c5e2a285808317062c0df431584320a44187c0130046151410c81bf0b02062c158c6df14650a9e19082b1096a23b434a88ca84330a9c19087390046004c28e821885632dac1448b58854f008c0098523026e04f214fceed02790a4631f8eec831316142f3414384f60d8413a41379062008a099c661095901d625b89b48047008c03a831b0642050c0c4807506420c6c31b830d004604cc23483730b0a194c4ad83f9026e27644e884b90cca1e9a09bc3a5054e0c52099c18900ea0c8418d802306e604cc09b89e082670dcc18781328313008c03a831b064215b203ac02303122354148807506e62a045138a5c80eb01d4011818911aa0a44234862f154a050a148c8830ca60e9414f88e88313008c14880750046062401181c586e6223a0c4c879074a197423485850ca60924143881d1179050e1b68373148901d6011807502860ac41d281888287008c03a8137038a050a09bc5c318220f1409b430f874a170c37942b186e627820a1c37313bd01d6011814300e90a961a68ed4853f12e44cc4143828622140a18653074a1efc15288ea838b170c32983a517dd050e2e1856a80eb01d446a41378bf21c8c40d40758ca601d450885c317de0efc6084075876a235a011c02300ea04dc31b846906420c6c3298965127607146038585056212e414f814313e10ac6512830f163107164b281c4853f07fc15783f912b904de01180750c6e004c2a2868b026e0bca0e2ca61152e278c1538a84826f004c190831b0a8a259449d813714fe197a09bc965152e2a644f18a850972071203ac0130da204dc00985450d1601ac2fa8075064218fc0b885db154101d618d813700ea297453b8a6b0f4a24da03ac13706360c8418686530b0a01d414f84b90f8e0fdc3d34075826e18fc190831b00ea0a7a150c017026a1bda09bc0130da204da14dc5f917aa1de42d342358b8a184209bc23506420c6c1508471026e12e414d42a18c2629aa11ac63708d20c8418d830d046a0a8418b82b085430a841b288a6862f0e8c53f42b189720fdc1d6875d0b250a862c2865314e22a0c51f84b70cd63cac5ea423586420c6c0b240758b0a194c03a86530562298c51d87c7074a1c0a0b2c4eb111d01d60b283fb13a9008e03a809511fe01d40118095054208d2187c1ff0a790a8615083170c422812179c5f50d310a86329834f144a2c643df853d0eb207fc1508a84846b01d404a88d8804701d404a8022831f1dec284402391b2008c51a862116d5008e46c818f002617bc34589f3004608d44b28a7e855f117c5794235811e25945128a8503fe0fdc39b878305e61ff415789bf05d240420c7c8d9046a23640c7896514fe0c3a0e2c5f903890c3e46c8a8516da07fc17785f9060b0fdc568418f831e08d65128a67146d063e3298235031e12e429b418f8cee197439c893500261514345883916da17e42e589bf02ea3b540df834d031e24242238478846b004c2a283a514fe0e9411a8ad716da19a419e429b87ee0c144b140958da2004a03ac075012a0a6c18782010ca60d4c18b833114690d4e502863116250c3e1a783688537194c5968a13074a0a245994095812a06fc0ab829b11aa0fdc57987550ec20c3c3108a18861f12ec2aa853885372d1c510862d165d025600985450d1601ac2fa8095053e0a6c1878317123a29fa187ca6306ca2ae4527837113510a6e0df81570976155429f8b3f0aaa12ec329829a853f0a7c5928a15161a29c40ff8380853f004c2a2868b00d617d414f84b707ee0c14187429f94ca15bc5278710812b06fc0ab8b3f012a0a7c46683170c4227f214fc6530aaa12ec29f84bb0aaa0a6e29c829b0fa22eec1c789e6812b194c04a8b25142a17ac586861b05320a8204ac8cf096e14cc4ff8409070101d603a809482db05b42c5426b928e1ee204ec5f91201025647f893500261a2c04a85ef13e6008c34585ef13e6259404e829f040215141a98a7b165a286c0ff826a86a7259414f865305110a7e0478545069e289441c8a8503fe06fc0b6818d0afa15942518ebf0c321704174878b15260aba135c5ef0ca61d2c12483ef050e09aa04ac6530026151404a839904020a7c51b863116b50a7e2fc83530cce0a7a1a9ca1b06a607121ccca2516da17e41cc8a8503fe058c13f86d515290e665a58667144a0d3c39c80130a8a0cf411a8219837e058c0b6821912590cf62fc82ef0d4a102419e41c5838a1d2c2c68282812b004c2a28b2d14262d0c33383a51666155424781f703fe3b5453740238bde3af4011849b0abd01d603a80950ca618cc25c81bf02ae18841cc8a188c67283c3188b288733155429f40958cda01d41cc84b907ee2e9404a4631874a0a22310c3a514fd0eb61fb85c501290e6634580130a8a0eb432986211d320a24595429f8aaa18c435181570f960a7c1cc4621837e055c2fc86310c42281a318c6670aaa12ec38f86a280eb1a2c0098545075a19b459f807511d10aa6062856480eb21f42c286530c6218cc56a8b49096e195c03a82a91505195e0ba8171023617041fb89ac8c6717e45d282828c632cc42f08ba7135518b625b8533874a14ca315c5f90c431714141453f8a72)) (q (ReplayFast.packedGroup 6 0x11846dd84651ad9118623384611ad51e9e1d387ba8f4b219c0e188428f4703e458247a1885a39ea3cec4bd03811bde09586f68f27032405e82790f2609ea37bc5490ded1e6625b850d070d1d26043808b0e9118d631a85c90fe51e560a7835c8f270824183478d8be63ac23c4c63f0c9216d236cc7f50db11b9e31f8b9e8d9f1b9c0b844b3817a12ca2c6cd5d0b1a359a1dec08b01121b3a01ac3bd006a05aa31ac6350ff11e1611782fb0bae09d23c1c5f100d5198e2e486630ecf0cbc4104765890211f41f784430db91d8610482be8ebb17141aa475586e6225a3a9c5c910d11d06023803705811cf628c888e8e77146c468461591f6171448046138c261852145c2e90515137632d84dc8e7313bc070445187d2334200dc01b08a1184e25186128e6f094412b872f950e0df2149c3f30b920a4a392c697032d1c8e5db83dd00091c7e4b68519065d1c763cd85410a3a1c4602b81788e1f12ec3c247098a9205da381c85506da2122112c2d7044908ae339822b0d1e00c213fc2e503b9059e13f8157070a059c57846fb8bb61a22377c52302d1061e0c3818302fa361a0c3cd7f030e378a36cc6d91ad11b966ca817f1b3d1b666d0817f1b2d1b5636a89cb0b8a273a36ac5d10b9a2df2356c0390d591ace32d86e48d6300a420246ad849e01ba354cbb9013107ae47d890111fe194c2e281ea8d4b006401684048d47383c2f18e208cd70d2c335469f901222520cac6b3036a06520dcc11103711a66108803f063201540ba469582120542347c587082216ea2e1c5c30d0f194c78086231f5d1a0e0958efc89ff192c31f84fe8a77197429d465f8bf2063c3c5435589520fd4306879906f50cb62e183f70a320df4753832c852b0a5433e428b8b0a0a1c145865f06a91a060f281e08cf70db43ef466b8692386a32fca9503ee09fc15f46579dfa0852327c3a7179d0ac605182b08c6704245de447b805e1cea23cc47b0d2e11e210fc347043d18c632a839b0da518be17d820904f918b632986b68c57082476a4621863e05d230fc1f706f90f461d282ef07a1186e10480ee8c270b8439e4573838615ca303c5511de917ae06980d50c0514de04480870a6d179e043808d08fd172e0a489f68b5f0dcc3ee458f8cea08bc2c7436986d238cc1e78dee8b17146c3f7456f8b5e19322b6c3b3113d158e33a85ba87f706cc342404380860fec5b0453f89860fb229ec0890d0a0334018434f869e0d0e1b983428a73066c0cb81210a7114ee18c8714856719cc1594539811200c229bc0bd018e1bba284c08d0a1106e60dc814e8a67079c0e54531837204440a6450987ba00c227dc17709eb192c0ba42a981820aa2100cd271c72107471f40938402024c59944ed8cea102432644eb87b611a2188c3b306221da225ac51b0e5d123e33b82b288e304840184469863a0c7c0184409864610220c6c0670319117e27a845589da1932212c2a112b11026192803087f7154c5a543c38a923a5c018812303450e6605187a2871f144c4524381912615544484369878a0f1c6f543658a7623942aa88dc86a71454327434f92aa22721a1c37710b10cf6458836b10dd0ce61b6837710b50ca61db83b315510c9e1cd83b3071240d435443179542216218ac54500d50436086810f0c990ac62a585308317129c0c542898aa225ca0c6c065012d052e2ad814b0a09062e1f985151ce105ee2fc8edc812b008c28380130a8a0254190818b0bde16040bd8578831702540c58289056206342ab42b18046141c04a82891df623fa144c023012a062c19c8289031a0c5c289837313ad0a260118507012a0ce4190865305620c5477d8288862f0ed41b9851314f10c5604a862b1202249401142b1831602540c6c3211025062e011818b038e06320c5c023031a062c150418d8046063404a428992ca0e641448a1a831b141c77d8339054d025601185070026151404a85ef08d216042bc863702f706fc0c6847d0abe115c7614095812a05ec418830e8543146443c417b854205ec04a42a1812a008c0c581c78a3223520c5c5190c56235a0b6c5130a3223320b2c025054104f628c8513140d025604a813d0046141c0098165182a151431e863f0346062c2c0416582ca0254011888300261b442c28653062a275450389e7078628220b2c0130a8a008c28381650da205b40e3801282db192c19383290c0e05e41fe8ecb0af205b42b241c7862e062c158416580261b4404a802302ca071c0b285070ca60a6c21284548537142c44841c78a16238204ac0231062071c04a88d9067a28d451b829b13e10cf601181c7012a23fc01181c7012a18ac48041c78a0e071a153c2a711b10c56285887a854f142c471429f86360d0a0e3c0130a8a160418d80130a8a071c0c581e3053e035c2b28578853f16542ef42199bb634042118dd6826f140426584fa8047008c10c813706e60c845e3402380460dcc10c4023854e086409b8023053e22642c280130b92151418a84bd02f20fbc4b04315802617242a2881b0f561dec41083ef02f218f42b1430f86e62f1a153c0130046147430f829f843219e409b8944843304dc10c82a70c7e0c8414f42a78046196c009831508d208642a2868b054e1e6c25e812902f20c3c33b8a28861f04dc34580230cb60c540098469054e1e6c0948545043212f40bc813d0cde) (q (ReplayFast.packedGroup 6 0x354251849d1ae235ac0b5838501f503560d881550222356406a8d5f022a044c012802b17862f0427085971ad235cc0d980fb035306a401a802d07a612340deccd11ad506ce00682450496358c1658cfa80bf06c40aa81111ab206a406a8d5f00be020408a8113006a2f0c5e0815b1ada121c2708d68836305540d840fb81f6358201bc03719f506c66ba81111ab206a406a8d5f00be044c01a802d005603ec6b081db070a06c414785e31ad63b0c36141b1810200d47d582cf20a103ee0df81dc81ab00345e18bc101aa359411783c5078e358c07d8d5a82ab03946b640d5822a044c5e18bc101aa35a40a3c5ab0b66193206acbc117860454089802b02aa078406a80df85a633ea06ac40b01be03546ad83cf1ac5018621d8d6c806b00d441c8d74806b00d425084a3093a35b46b48d711ad6108c0304035828e0b1c012802b001a00d40ee8d610592358c165822119f506760f78d72806b009400f8147005a00645e18bc10e2e00d40aac5a90add00d60168379028e03f40068115023213146ab8cd11ab235ac2d88d69006a0b420a3cd5f028b0b5c6b2406180c233ea026c1ad00ba039435f800905fe0b5c1668d5f1ac6013467d85b1106501362cf804c8097108c21d804a800706b402e80e50002000c7928f67084635a42d88d7509160b6c7cc410380be076c04180e5048e0d1c27381551ab23f2c0d8821f1ae206b46ab811120ba03c621c8d6e81ab09c413285b8819b03540788d73003a087406640f181aa0f6c401406d80da160206ac49f020a13bc6b780d51abe16946b984371ad9035624f810509f2355c2718d6d0206039406a8d730b3a05146ba40d581be356c06a849f020a138c27c8d57034203c46b241039ada037c6ad849f020a13e46ab81a109c602e42458d750b3a35cc06a834b08b503c61a88b8b0449035611f82451aba00dc6b1400d801a33ec008c0df002100366b680e5020635a40068d5f01aa10e4217843b1ade359c6b9845d08a6167427184f31ae235d46ab80f1028b0b64076c1471ac9039607480ed01c9040e6b687f51ada030440240f1892e124c6ba859d1ad103ae0f981dc80db1a5c30e400d801a3d446b2806d078e356a036c1b5101601b2073c0eb01ce03966ad80df19f502be1e28d64801b1afc0578cfb001a0994066cd6301be1f62057c00d015e35cc13382631ac6357407386ac815f003406a84351ace10f42148d6f1ad216c422e8d7509e602bc6ab406d836a06cc0788d56801b00340da80119ab60f1c6b2400d8022355c67d800d00da35bc21e8427009711446b9400d9ab635940db8d71001a012c35a406d801a01b40258d7480db33ec066806d007209546ae406d801a123c072819d00da01bc004874280db016c006819d01ca20e478d400d846e003411b8011818201ea006c2531ae6167c6ba800d1aae06f4081400d84a635cc2cf8d750b4a35a424a8cfb00da00346b881b7002101b667d80d303c2079441a4011888a356a006cd6909d235d40ce8345028a1bac399839700da003400888391ee5094e12e8cfa8097167c6b985b11ad203041298d731e822544025858d10d1195e2cf8d728a0715040bb40cd892a125c2488d691ae21ce46b540af9aca02bc06f826510ee356a057cd65046e33ec0668001001202bc03783c18d7e3d4428140cd9aca03346ad81b70d8503366b282db046e03346b9826307823572247c3491ac90f0667d80cd078235cc24a84518b4a35a2222c23719f620d412ac0cd1ae633ec0f288830b4a35a420e8d6700b2195a066c0cd1aea33ec2d881ef885235a2066ccfb01ca03346ac81bb02071b0c6b240cd9aca20e40668d69092a040a066c0811072035467d8bc3178203340f28d5d04aa16cc1e081ef092211446b540cd9aca20e467d8103092235ac0668d5d007209541a48444819b0f8c06a80cd0c6a33ec5e18bc1110610d46b380590a1210242d5848f0209220e6b28b9b10ef0f246b14103820602040ce83491ee520e616d8d6484a710a467d404d81f209947a08d73009a012c2c68d5d04ca094c434483783c200ac0a8483584a23572419c4231ad1204e2178d66901f09a4406c4211ae5202e1a48d569007200c6b346b58d4235d206fc0df1ace1ad44018d72901316946af46b597021ad46b247fd8ffa35b222dc45b0289200e2168d6c8e3316c46ba46b584e20f146b142d18aca35c20a3c1ad00ba0d440058f991f86003e7e5800f044d002e004800b028d0b3e24a84911ad23b5c6b5423d887233ea110c5b1059d07660ec82d1047a0882169c4231ad90b3e6b4859f085235ca01ec03d1abd0b2e03180f901b1087e04182d31f310696223871880fb2e9c2964061810a10846b984171ace01f46b182cb0ffa356c076848700c2069480086b5043d0b2e16582cf1006357a10fc4171ace10846b9804d1e1e3b6411b82691aba357c10f8d64900b105c5828d669007167c6ba47fd8846105c67d80df1acd1fd62118cfa81e303c46ac43d381060f4a3eec34b02b908e611c8d5d1ada10846b984231db233ea3ecc3cf1ab51b0e3508d708b371b0c28245978b36165a3e8c7d11a7e108c73847d1882e10746a647cd92b21cee28c873a8f8f3b5477e87bb80aa04c21cfc8bb116207d61cf831303e91d862f882fb0ec11ede1db83b315451cc64658373111911963988db288c3) (ReplayFast.packedGroup 6 0x193a140c64b097e13041a685fa84ff225428a888e836317240d8426d802e1ac2135c8f904cf12bc3d34265972e22ea101c203041600c212ac4bd027d094e4368371113506760ce8bba849f099c0f682bc84971ba4478424591e6070c429424390d20dc444b423f8c9218fc322864b03e607b413f85b6806b153c2538034847b173c14a42398cce2cea113c65b0f39089637b84d080b719cc02d42218a8e145a10fc5ef09b10876339868e83df12f438e41e58c7219042dd8ed700090786014847a8033006422641db8b5e1fe20a5c677029505b60b682a683b30ce419e4101864604020bbc3db07ca05da0ebc0551ded06f62a18580807300e43e88427083e106469e4039807206f4219842b1a8906f673484391a7500e601c8e6a836715042918578824704a40918568836319443df8f010682188c40e41af8a361ef43b887730ef61eb4146881c835b154c20641a98ca61b5a0d3c66f06dd06862f884dc831f063c009419d8dea15ca0c7c5f3053905ae0af826a82bb128c301403b807610120adc5f3105505563288bee828b14641494039807239ea08fc5f9031e208208cc2ab0c19045e309861c822b0d4c5fb88d08227151c0bc41118a02042409b410380ae135c2018134806f1a2c1908037132d03f61488ed481f714541fb85e481e30ecc14040ed8f961cac3b183f10715039e1d2839b1221039603484ea81bf195436940db88c6376206ac4db0209033609381210ad102fe02b84a4817317644cf40b7823e1de441040b5885e354a057c10f0bfd020e2f4872d0711004600885c9065d020601781ca805700ac00c821280df17bc7514061897a12fc2c7405f87fe2bda02ec3191daa1b0410781490061016e2c384110b6901362f982c4809715042c0403d85de0f4439a860e807700b400e812e80731f442178d46806f1964338899f1df62cd41ae859908aa06e201ac44906fe1c3a019c06700b9007e1f7861e802317241be400f874a18b2006c20f025a078a005c5f307310026324863b06b5000e1db856c800300d46ab848f1aca00346b6800b1abe002401a8d57002233ec00080b9016a036c16d80031aea01bc35f804d0fd9002e0a280008013004467d80cd0002004467d8d6505b6007c6ba4001800202dc01a8d57001a036c0088cfb1ada00f407d8d6909161c62000c0351aae003406d801119f6016c6b281ad0002358c01b8d5f06a216f412584cf1ae6003c6ae40018096004467d8001049e090c0408d5d03ca357a000c00d01b6004467d80351aae35940d680010b7a357a000c04b006a355c6b281ad002233ec02d800d01b6000417f86bf0012359c01d8033007235740f2800d018602fc05e801119f6002c0f0803107b6098c0ce403b806a355c6b281ad002233ec02d800d01b6000478d4009802233ec01d80608003012c6b280351aae020c00080091ac2017c6ae81e701020f040304081801a030c0088cfb046e090c0f08d5e80c3003406d801100de33ea02fcd65002233ec00480351aae06b400680db0692017a025c04b006e357a02fcf251e5e1ab202ec1e50349003e02e8f99001e3dca02ecd6d002233ec04180811ac1012e01a821b012d00d66b6803500ba35a40088cfb09e603c2006cd65078a003201bc01119f6012c6b6400d806e35cc02f8809002233ec1238d6d1ac6017c034801119f600340308d5d015e358406f80d51ad6023406c82e11aea3594245810281ab01846ae80af1ac235b40088cfb090a035206fcd6d002233ec24180d582063592057cd6d1ac600dc6b9801119f60206136881280c335b46b1805f00d2004467d800d00c21afc7a181d9132a35846ba84a107b101860088cfb01ca1cfa02fcd6900bb004406f40378022018467d4035801600340a7401f84ba195a005c00b1ad203ec00f80811abe017c6ab803502aa03b200fc155001635a402f8d57003e06843fe8d5a803f017c6ab80811abe0d2c27180d50102357c0058d6900be355c02e8035003e3e640ae8fcb0472089c6b181d71aba35b42118036803f02bc6b8801f004a00340428d6b0936044206ac0af1ae2003406b85648103020416f8d631aca0354040805f1aae035c0578d71001635a407384e309ca15dc6b740e781020b7c6b180e700be355c6b281ad05c635840418114810335b407e8cfb0102356408c800b1ad200b400c801f004a00ac5e18bc1101e07842768599101903f600582d31ad102be0aa8d65001635a407e805f1aae02bc0d784e9006a3f0c35a802d010a044c6b54115806a03f41754113893a3342088c2a901b102066b2800b1ad2020407dc4871ad9020602f81551aae069c040805d006a03f40ad8ecf015e3c92005c00b015e3592066c2471abd002e005849f1ae2017c6ab8483035e35b407280fd006a12646b580851ee5002e6b6802d020a002c6b884ef1ade033411e400b81ca00b408284c509c6017c6ab803501fa2f0c5e081af09123f0c040800b1ab2357c08b8146815f202c02fc05f015e35d41738d5f05ca35841708d6301ce359406b81111ab204540898bc3178213842cb8d691ae609140d440af80be02bc6b182dd05be35946b08d5f01f61c1c1a3890681f704446ac805f015e358c6b282dd1ac20e1416f8d5f03b6035c01a802d1f560a3c2f181bc81ab0f246ad405f9aca04446ac811301fa00ac0d8805f0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x8b61d3839b1295023e33080830c36253410485010c5608b4324863f093219f43d886b90f560cfc1fa87c309520a5423685f70816023c2df824f0f1108b61d3839b127d039611682f504e5020e041820901de0392027c04f0092093c13940e5810603941c780a083bb19cc3248355073102862f98209052218ac18e804d0962028416281dd05850136197804d03bb0bd40ee438f810603940e3c5f30c56191426f40e581ca126432887bf0682071c0aa40e5810618ac148860b025a0e3c072856d0c560c7c18e863f0c16141c2c584ed082215a2072c5410a3a0c7c31f86450c9605e4276826d01c90e3e041860b09320db41c7815484ef17c417d82770db60b12041c46301050446140822109e5020e04183b90221071e24c81c7092614642c28ba311790ee62eb83b882230444204438587ee2aaa147c679051d0446088849906da22b41c288aa8717197425e879b03de04941e841118716020c088856d0ca2144c47088a5000621ec0fa88b48223197433984bd0f3614740888ed70822001403782548773058c17b8494876b1624262438b8ada0db428d88a8803f007c032408388c61344231808286ab10442df41c1863219d4117835f0cba05242c1834c810707041c580830ada0c6c1de84990cf2141c0b685130a82237c47085850bf20d5445f84c11daa05d409f81bd040a04941f840838cc212647808513116a229443d88df11c20c4c1dc82850bf21614041438b838212d42b641c1876a19441c581c10813126432887b91f7e055428c82a1038e228c35d88b2871719cc2c8851d097a1e6c0f7813f024a0444208841307161c8c07287d70fc21f8c20487ea81cb197407283d0871719741de838a83830ef40e043b5876a15b624c8154876b146c43f88f1076a23ba2b4c45b069a05ca2a7c41109d914ee18e845b00be0e62147c36d051d14e632887bf06821adc3d5867d0c46199429c88a30f5e228229cc6651155145e22b88508983192c260850d897e0a92284c3a30ebd04f61d2813c8a030e6c1d38948876308b40aec5eb02ba0ec211cc5f904710e861d0840889f318f43238850857f0e8c4904277857e09da27ac3a7074a240a09cc13902e913ce275820d040a139a276c64b063e04da275ced502e6049c1cc44e787320b8c0ba44e5874a0e6c4f24163863603bc2ca816289bb3b540ba802b0f7513662f984de89a30db445742d785ae1d845c980048337196c0cd44cf8732131622d817489571e6c12a8411022112662e4849889430e6c1d289f8893311a424bc36d11551256061822d0285124e28c88d2891f0f4c2db448d8c02104c2dc410d821a04c2245c38902f112261bb8842890f0e941d3891886a31a2c1a84485805e00741094483897a141223dc319099a1a641ad41e1803a07821b1c31906c606e45ce445b825a116a091c5490c8e048c0d140e7874e039a234c46906ee1d4a12ac1ef04a906f638881a2822f18d42e085ef14ea045c0de447183de147412ac40504a911be32384f70ac511a62348463845e19d423144698b921d52233c39706b5118e18c835a88bb17242e788f888b70494018416b897615540b541c18d8e0c6c76a8205041a197434580af03820f44066812508a1070605781c088ab0d34229c4c307a1114618d8ed5041a11360df86c70893042c098444587120b92076c3a10772181c2a8815f01d910a62f7861c884f147412a441b8256075c519440d8bde27ca145c5f9051510260af86bd0e51100e2a188b683e707cc0e5401582be12ec00a41a18342004a17cc0590711005600a8774833712f41e840d985f203620ccc19b03310fee18482bc859f15240958069059e28cc02c882487e30ff401843e982ee1b9a1ecc279095609d21eac2790f4609d20cac5310329075e09584f480c3191c030406380c6075a140c0630501080e03182028247018c091411780c6045a02ec06300b902be03180ae87a7018c2b443d180c615c2066c0630199069603181a48793018c276422b80c608aa1e2c0630a110f0e03185388783018c1e1439980c611a21cbc06308110d36031834c8717018c1ea41e180c6078206cc06301b100c603180308713018c74b438588de27a21bfc15b01290de612b8d1886df17cc03543538c522f8a1a8c65d00dd0d1677d89cd1df90cf62c2876c865f17cc05182c285171ae4145860e85ff07dc08d86ca854b018c152419b87f6066a175c5ef03a50b961fe811285c7018c0938470829f04240a742e1883a389216ec5070f91063628d85c2823314bc01c4069825617ec32581a280cf192c519404d81460132032c12b09ea1c22031c06700ca025c031867b0fed018e0c687c10fbe018c2ed86a680c71f7c1db80690cd21f042e0836b00c61764211880105c217dc08c406980d2019c03282dc85c3019c03287ff0bf21f5216ec66b1b9d018e033806500c6345c1a58cfe85b7090468742d78be21aaa16ac5410af10b4e13185be85a30fd400842cf8a92067a0c1ce671cae178c717417d82fa060c0bf8da282fb00040be8d8a857f07b415f42cd8daa17245c885d313910b2e20d87a0859339e474084171d0d09861308fec858f194c32a8b3c85570fa429d40db88c6036c6bc84671bbd0a9e2fc8e64836f16040db8578853b0e8c1d3892285270dcc44d4291841205ca147c8a311621434452428d85aa) (ReplayFast.packedGroup 6 0x14b4172828486c3036c72d41c781a603041834141828206fa0d4c531037d039e0e380ad0006039c0e6810706c21d1c429884f01b60bbc2e281a889fb1d1c38144e58aba0d9473044df8006106a262c52f0f9a036c72c43b1829a1584241401591fe215447188ed117623ec4658015110d08ae057822b0ce60ec402d4481946e2dfc5848ae70f6a2d0a1b0c873108a21d443f80ed10f90af61b08eb9009205ca075c0eb0579070629781c0870713ac103820f09cd0b160168673058902d61c180b488cb197422985dc88c3197c46a445388a613ca03bc0770b35095628e8427088e09521afc3870d810cde3498691000a1c8c240427d8bba0cda139c27d0b4a09ca0afc15f15c9043618c865d021a0e1c1af410b8262042c0df443d863210ee1c3835c887319cc1e985be88671734437443180ee18840a64337859a01e20e0c1c10f9a033a0c9c71b0325077e19b802d03bd10b647c83f711ad0b7e16f893884db39642178e46816b09b405a843d086210dc69e441b88360d261a4841d085e393220dce451a5e108c72142b38566114c01842f9885e108c71a42f588c211946d8426d816a09b4219842b1aa109b66a184391ce901ce03984c480d31bdc09582f480370e84200826d003604ac03482f9034502d621d841b085a02d220dcd4d086a3a1a1d0c5490a9610021a5c06f043e038405d43499a62105c699405780ae02341ee84ce850b157406d83651d09036e26f88f30952230a010c47901b622c4010834b0691057e5bd897f160e0e845b540db81b6254c5758a0516320a140af8dbe84330d2c10c841b09c913b62aa88ec89cb2b0c68143a18ca60e8226fc4a7095e232225ac4b50549062e7468b231686062c5bb44d19a822bd46a44385870a2aca196c853109e2154424884d0cca0cb2262cf7902e510ee73c8e71087634fa1a4c6a306921fec2f18dc08983130412082471a51130668f82571c2d0d1e260834b068e374a260c6ff1c3d11565a083f316410b861708454895723fc47e88d511ee1984196448189020f5a02cc0590802101c20184fc894300b400e8130893312c40b94383880e0f6c1c140d581aa16ea249c67506b5035626d8ecb01a9121e295816d019d11b612b8251048e381222acd1d1a32105c68d42e185c210bc2118e2285c30b8471344259a46105c692441b885e10746ee405780ae01640b9438b895e0e2a209c70d153d02962fa80a508f102ee05d80b1082e02ca205c4d705eb0ff417a42a591ea143c471424f849e0a92204cfd91fda05ca1b6c65d077a0c6c36383b506d90fc632483ec876b19242c383b487932bb41428a0c81c70fdc071882287730a14509438f894e2c8a1c5c79f0c210e1e76a817500aa3ada1afc5ab06bd0dfe1fb89d3182d0db6269864c811f023c0b943638caa092414383f706f6189c3a543558a8629d410f81b71f2906263bd87871042260c0c4432f8e2a0f4c1e442c1810e02f4064830905810c3e3bd872106170dec313838c827313c409c42f5849e05d216bc3a3074a21c2163c3a7074624aa00fc01f0a69020e0418338858b1044297813685870b0c34682c480171b241e2800a854319cc25e851d09550a5632e8330851f17c417d854105ae1862140c7cf109d093e325853a83431a2c0d0423f8a960dfa113c637047d06be2e481ae80d3152403442218dee0a020ebc651058d071e25f822083230c643e3413d84ba1cda04ac5130cc5020e041830e811f015c2584083810619e40478095038e04f4283819101ce07041d28424838304ac57441918a0e1cec18d83bd0d1612f411385870b12116c365819113461a941a6413d838e025404184990382004c09e81d7051e093c2668efd094207dc08d878b095a1e043128756849f020c04a81c70382004c2728665010602540e381c10026126409e81d7051e1c7c25041d78d0604ac0eb84e50e1219941f787670941070604a808f0106039c0e0824e838f02540478083038e0a842c882948543071c04a808f0106039c34583bd06360e2c14ac3a50541071e04a808f010612640e380e7027a1644147829503ee12843c584ad0f0218943328299070e25d42724295810602540e3808f01ce16441478499099a1394332867d0f562054250428f874a0e6c4fa41c7811e197434583bd063607040e3816f81de08340df816f08a907061de868b038213320e3c083012a071c04783bd0d160c6c1c5849901de07dc24384ad0c4a199408e88a2812b020c30d860b07360db444f408f8106023c04a8294808b04ac0eb8044812b02540478013051d0256041808f012a0a56231836d09c904f61d2839b13f502560478083012a141c09e841b04ef0e941d38844812b020c0478277052a02541854295811e0a3e041828f049d09de0478083051e09dc14a83a50046220214ac0830932071c24383a5074e245c4898a5512290a3e33a822f06c509de4188083011e093e1d283a706da243a0e3c3a5074e246a047c2090c36093c04740d1874e0e6c425408f8c36182c047828f0142198404184990cfa1ea474e80d1038e09dc1a9839b06da2a6a13bc39b06da2a72068c4990cc2231c46a835301a1071e0e38616811f023c1048534838f1edc371408f8cc2186c04184990a0208b4047871f0e01023e30d8209049e071c047424f8bae09da047c0830c36023c289839b1169)) (q (ReplayFast.packedGroup 6 0x28c40368b3c81bf092406f874b050e131a073cba70142001400a80450a9627cc04187130bd60ca40738475002a01142a5853703a213cc0cb802d0d09039e00a80650a6e13cc2c3853f0a5224cc27240a1808a005405080e7014e18e44c940e7802a011404684f301060f740328329014217bc29787cd197227ca050c015011a13cc041802d093a180c38985eb05ce03ac07385d90cda0282073c32901ce27ca075c68508e6074439240e78c8a0794048826f1da9036637d89930c7e05d40958530808b011400a80d901ce100409586ce81cf019426440d98bb20112039c06507da01c427986351c95014e00d80d8808b005402980450f9a10040394053802a00842798053041214d429740e5958218c45544053805a005429783750a5a04ac03285490442014c0ca8505094606ec1d840db893a0f5a06cc03904de0362039c03901b201cc138836881b3036c0ea80d91cea107c73740db85920b2c73884211cd5036621584191cfd035610c82e081a334dc72884231cb5029629289330aba010c730407d8f6e0ca405280d10b920fdc1c9875b05320a1c3d9867d0c460dea038c07100fa2cf2028c08306520142068c3290a3202961d983b7153902862c38ed70a2d01465818ae116f60c4c028408f9c8e38b422a8071079201f61f983f7163901c61fa83f7161501b63da8b7a80a32c0c3b48a30809f01f4509401980320542025cb4316ee1bb45ad403d838623d200ac03d002a0af436d807301f20304038804f00961264137806d011e1a2424c813903ee000c050404b807a0054039804b009f005415e8071009e12641048015057a0304038804f093209bc06286db066e01cc01e8ba7011e04e424c81f70a0e197400180a100de125c028808311fe046c46c85fd11950286196806b1be636440bf8de8811f0c6c226406b88ba1852027c015057a00f4039851d0a820aa42be4015802a0c6c36380ef041a013c085406787a60fb2027c0150d8e049418d862b0282034c0b14015807a005400b8025017a031c06581c9009e04c42a080670a461b442b2857a80cf0054010c0830ff1005601e80150042019c31582090c9618fc18f808f01fa01ac001826d02da13fc2ad8137093e039406c827280d701ac265857e8113395471685e31cc901f65a0876915e1008600a8067174e18ac322853b007a100c28380d100fa008447d407d80fa172430a407d81a200841b188d880d706d4218405180a213f2033cba7002a075c041832911fe0e7c443402188ba14e200ac0150412008407e803d002a0a3c010862b0c9615040bc80d107de020c0f54021807a148c28e808301a223ec42a88bb11c6194c0b588ec802b00f4010801500ce05d200ac021007a1504092812d011205e403e840507ba0014150801500d61bec2fa40898c96143203ec3fd049d008601e85410a3a148c01084fb08160052010c4d7007a148c28e80210cba00f41a5801581060052010c03d0a3a135c26981250a4601f4102833b069a072c04186950cba137c1f183e7000a041c326815f0b5a051c2d0827b01ea008203ec03d0a46147426b812d1daa0e6404184df07c609cc07a80a51d7a005201ec03d077a1f843f787e30fae03b43f5404f810e022400187470fad00f601e8291041201f4258862b0c8a192c18d863f01d614ec050808f039a10d42e0804f05d2000c06880db1bda32c436b824480fb00f431586450412192c18d863f01d614ec18e829108b601f4776864b050a02b631f854e80fb00f4148862b063a116c32282090c960c6c31f80eb09ae01f428f855d06ca000c72d8e49085e34da03ec62b0636039a01ec03d08a200f403e8083000611ac3e68887117622c447f8cb703e901f62a1803d810600f4056831b0d8e06fc08d815700fa1bec13b885511ea23ec329828c815b00f405686fb010622ec458831301a902b601e80ad02ea0c3431f899301ab020c0018887117623ec47f86530ed102b6089820d007a135c26a80d51fa602b42f784771dae137a0e3c66d13250356089833b040a0834267802d071219740e382bd04de09840628337076a0dd410e80d4838f135c19d865d09be0f8c1f3800506ea1932089c03d010605cc76a8811025a18fc1cc89930a5a044c15e86db01f203040a683290c7e264c1cc830d03ba10442fb84830a9a221c45d82a3064d044e76a863f132605cc26b80e78a5a020c1948411083500f601e831b0d8e058c09280d3028101f6345837506d900f603e846b007901f607382bd00fa081410684cf04c209bc3898375005a123a073c07d040a083426780e7040a08341c48003038e00f4337811307fa0d82089c11306c315741b040e780fa081410684cf005a039c20783758cda0dd2207c07d067608141068389010619741da864d01222e9c194407d9daa18fc03e81c79dda00f6001808311fe221c42a890111ea18542fc81c3007901f676a831d102215a40b9812d038e0af4389807d03bb0774134805a838f3b5418e88110ad205cc26b81c701ea103a0e3c17309ae071c207c27309bd071e09681c709aa135c26f83e3081e1044052847f0ac2000c1b0c36506c109b61368d348a872e9c29744358006036c7228e5d086a34ca29dc5d70c5d03ae32e82bd0db603e406180ea8a63149c297866f132514062ed84c8898b1b1c00184c4892f125c47d4285896a) (ReplayFast.packedGroup 6 0xd8a009c463002501b62918efa80d70804034c2f90849019e130835a80cb0c641af40218a82008416a405b8ca6113a000c1870dca0002029c3a70736253a027c017009d0146096844508b5013e01484070bcd006e092812d0cba00c4223801a80430aa4010404d88d20552025c3a50ed5011604e88fe807b00f442a402383461abc31e85ec804306dc0e48580803704b424540198a461b7c09f4015876e0ecc54d40138cba005400985450032006c1c881630a8a0c6c077835105ee030c14f81a91062020c20082bd092a176c13188b10b0215f429584ef01a9006e00a80130cba0064011801b00de1e3c31c8645000a13cc4c9817507ba04ac29583548037006c1048013002a006401185450a66083410280830bae2e9c194802102561bdc267817702ea03cc3c4830d02ae17dc45d88ff11f60cf44434023802a004c32e801901061b4419480230bde01bc3c78005012213cc22b86db0abd008e00986d10036005400c808306521644106840100e2008c0ba8121195619742eb8e4b0c6a114a011c20d0412151418f833b01e601340cc401b802a004c32e801901063b5429a864b0c8a18fc526806f132607cc194801b00431004295816d011d006e00a801300323b5432285350c7e264c0eb865d01060ca40378a4d061a192c0ef8051009e3b54325863f1326192429a808308020fdc2eb80731c96104431a84f28033005400d8ba700320c6c418862b010605b401188fa80332e9c00a8045003205d4095801b00b5006600a804502ea04ac00d862b1daa00645d3826302da14ac0104045808a2e9c00a805309e6032c06480830c06012a029c01b008a004c5d380150a8a0194029817700b5014e0328173008a2e9c00d87890dce09840294065808a0054095801b174e016e0b6852b000601ac7314045803600542ec804509e6005c05e80cb0dee0af4082852b080e00e2022c5d9063e006c00a8151008a0f6c2d2859d00ca05b4295834701060ca457282a715cd011600d85d90c9218fc022817304de0b4c029c5eb002a020c194817303ee0a4418f801d0052004c2a2868501e604441a4816d0956236447d82af11d9013605480c10d09011600d85d90b82192431f8015025605b429580450b7e09a404183291c9e34d4211841d11fe125c08f8900808b176400d8015025614ac0b6831f02a2167c010c347010622c200dc0150cba006c34583bd063605ba00dc013002a1b442a2801b0c563b540ba8205041a0484010804d09e63b2c29e8087017a03240cb830700a6050c2d8804480a719cc27c8076809b00a4208822a8043005400d817502423b5410682050c5619cc00986d10a8a09bc0108029010e032406583c3009a1674022c0830089013603b86470c060b4a010c46501060ca4048401b802a004c339801b0da20084279806d017a0af43c985b10106012a010c6730c96006c18f805b08220874173815c8037004c368801500360084279401b80ce004c36880150b22170418f831d0c920c3432586730052007420880ad087207741698507043605cc08d801b009a020c19480530a0a153445888ff120223ec1a480b680a7020c194813b099601a429f83ef00a6034434d832903ae014402780e5102a1c9c1ab406987ba106a00dc11b0da2100400d40678ce6004c00a859d00da0074014831f0c8a192c339859100d201f42cd85050ab627cc342872508ea11cc033407d863e17ac0a6406d863a192c2a284f3002e021c3a8859b078501a620080db01cd006e03e841a8027005400d831b0c56004a025c635011a022c41f832903050116045883f100e209c42083290e15006e00a801b09e614dc041854b044a2e9c41f883b105a20f44b8882e803701a400d80450c56089c3b04045802a006c06c804500d2020c194802f0396012c1ee83db07c2016c2da8375054a022447f404b805e072c04180650a020ca4036805b12661494723804b1c5901a62eb801a80970fdc02540539ca6397c2118d3880972d041dc8af080370114029805b003600540418ba70652012c05083db056201944998525090201b42e28e62809716e43c48ed502ea097c152852d023604ac7198e651cc6182402540538036005402280830bb20ca402980a107b61044158806512661494040806d0112391c1fb8b4080a70054022801b01061764194865d00a601a41ee83df000a1e340408481014a24cc29280891cb212bc5ba40a58bb20b12029c0650bb200740168029014a106c13484388037006c1ed801500ca10440418ba712661494194818b1cb1006e00a80ed000a006c32e80f48037006c022801500ca161c075805281eb0e84200812b05220bca073c64b07e1006e00a80450bb2161c07384010036098c29a40ed808a0fac075801507ba0fac02280e680370074016802901ce10e4296801a81d7176436240e780ca039c029c0530b69039e03280530b7e09a408c40538c7e19cc76a852500a5011600a804501ce152c29b84f307b601940418411174e0ca405240e7802a011405080e709e6022c3a885b10a6e1a5c3a48083174e20fc41d882d100e209c3bb881881cf005402283db00ca039c0e380830652104405240e7974e039c00a804507b601942d883e5003a0284002865d07b2131419d84e081cf167402240a1811a0f8c2794045802a01140508005081a039a036cb0315c2))) (q (q (ReplayFast.packedGroup 6 0xb5c23480a902a90026010808b0036002c009803b00160084266801308d2002477e8055017a3d0433081f701d60124095850701690126005801b004219d4089802908e100ee2f9878f0581008600580210076012426682071dfa015408f81188093002c01d8021099a3bf402a83190cba0024234867901ca14ac0b680791aa619d405084a5021a1c3201dc0210016004c0758377028a2182010c00b099a081c77e8055063219740048469024a0e240728079065d006e00584cd03ee004c330803b0be603ac027800b002600ec2f986970d22133410381f71dfa015418c865d00921a0c26783890042141c03e8677003500ee00584cd1dfa015401d8025010e0234028847d0a8e1fc2028c03b00161334009866103ee03ac027c58b05a100ee0058661099a07dc77e831900261974004846900761a0c024854b009e19dc4f9815b00f202b43a0404f8cf2046c499804e8093002c33084cd03ee004c234804901d500ee0058661099a081c0fb8efd001211a401d8051094201740e68679126614a4256824b1c0501460e68679099a081c0fb8efd00aa0c6432e8469099e01441fe8507095a092c62a8dfb01ca14b4685867709b610746fe403b8016198426681f7002611a4075803b00931cec095403b8016004c266820703ee3bf402a83190cba002423484cf024a0e24010850700fa19dc072807909b6069420940218cc211a42568687128608b2005c0090cf20d3c0ed8021001608bc008820b0f0a0f5413c82930db603f42f981d28017008433c81db069e002423480d10a3608bc01d8293095e0044105827904ea012417486110f2e205c0e2806100be002a008c22f043a0f641cb81070405002e00885490cf20d3c00480610cb60344234822f0a36008433b803b052612bc0ed873107ea33ac7438e7502021a941ea81030015004633c834f00120184117801100ae09e41ec804900bd015e234800901a219e41a7822f0a36008401d8293043a076c0fb8203014a052457f40218cf20d3c0048469045e032c01081c50a560fdc73c83d5041601fc22585870ac500862348009019619e41a7822f00ae0184010806587aa09e41ec80490a05015e33c834f001211a406880c3045e00ec149852d095e3a1a01dc679069e0bec13a80218aae07dc099400b8cb6080c1f481a48013044418c80090042043c2f8800b005202343c786c1000a11c414a8386801700ec00481110042043c2668207041e19840fb8efd08d2015c03285450242139c066841100161004075853f02562ebc34e40578be2133410384270d66015c0024021822219e432e8009021e17c407280210d06121c1984021822219e42668efd004214ac0b680f88043044433a8113021e00242f88661099a081c10781f7063200ec26786b306b6167c01083fd0fa60ae4175402181d60b44283802082270c6401280c70f29025e33a843c809f12b421f811306ee26ba004c0970cee044418c8ed503ee3bf433c810f0be200ec234866100121f3429780e5025603e406780eb0a96013c050412b895a0d4c46a411986323b541038efd09420172004c3191daa07dc23486830912039408c88290b32002208cc1cd0d52027c125818113d1025e33c803b0222025c08c852912660c6476a81f71dfa198433a80f901ca033c05082d101d5047e090800a812f0c6477e80c7029e025c2d1835c8233044418c8ed51dfa015410384cf0d06197401d867900fa078429680e5019d01f61bb807c82271dfc3cc83771369044601d8342821f00ec33c85dc81f30c6432e8675070e064457c810f0b320984067864c812b009c00b82148077175c117803b01f2004c234829301fa044404a81c4822319e40ed86770a3a07bc06d8466820f052457c40fd802619e4234873109520fd4083403b8bae004c01d85f301a2146c234829310361ec41458556814b0afc0c6403b802619e406887310bae004c23480f909c60a4c1fa81af094e146c330881b0aa2047c11e87ab02c20292008c03b03ee19e406880110e6103e62eb8013019611a407c81110be6206c3d5854b052603f42ab4111802619e439885d700260fd423482930952041e08f8556820b0d6c32581bc81f3004c11780f881fb17e40c440f98cea032c234835b06420afc0aa40f3864608a41ad40ed81b60f0204ac5190ad5004633083f50a36004201dc0ed0eaa020c01d8095099a0a7204ac083099a00ec1d183a701e6025449340f380761b84079896b058e1e04253851b056a03d61e68574812b00ec1fa80950dc103ce01d8083057e19dc190868b028a2f7432d8254807703b401d40eb86ee217a05bc3f7016d00ee33c87310106133401d80eb01a100ee01d80ed899a020a073c3f9071900ee33c834f01ce00ec04140e786e6039c04140eb8a3606c2073c46901cd00ee2a0846902aa141c01d863d0c961c12073c73d02a900ee0d181bd007605e2072c0130811036e25f82e481b3199c0d640d5804e021c0b28697058503461b988948197144c1b9889081870dcc3a640b78ca21adc3d589670cf902b60f6835a8153146c44a40a5867e0e52050c1210632197410382e3034a0aac158409d811614dc34b82c0811f0ddc43440898116021c05e80c907f50206009865d03d101d625c8074801b003476a8207099d01f6433851110c501de1b588a680e704b40cd406f8b8a) (ReplayFast.packedGroup 6 0x215201ec00f0012005c0128efd099a081c01b85291266046c10781f7007a047c46580450bfa236201ec4cd039a03e401e8e02806f1a0c01b404596822d640278b74808727144d9804f1371008e00b8319001e00440118043099a3bf402a80450632197426686770706130c2c189430d2202b43a0827c808b00fc1ac4043801e00441668026807704940394023801e00441668022806f133418c849304c2197422d855d008603740f04023802e0c640078009004e1a0c29489330926157402180230b3e011474540298cea002a013c017004a13341078efd0632003c32e8009004e1a2c0f0800d0215009e26681f700a600ea012c0250cea004400b831906b600fc02a8efd002d0096266801780220d3c007c00f018e0094338801100520c6400b86d10f29005e01b8025002e009c26682131dfa04c44cf85d5013900de0f88671022500a60078011002e00a4338806f006e3bb40b88523080e1fa41fb85d5012a02f400b8f410192022418480a50f22018201bceeb001e023402880170052101c0438479002200dc0128135012a01fc06a877d009901be00780110fb5019603e8898801f19c40b885d50ce2003c0b885c11dda148c283806500de3bf408d84cd03ee01d404583f7072501d646a88d70bf20ab2037c01104a6003c368806500de01d43388eed02e2170428383ad06c60e8c44c40a987ee02c203ac4b9096e236a037c00f0ce23bb42918371111d019600786711dda05c400885c10a461b4403284cd03ee01d403789b080eb01d41a2808b8eb60a1c482406f802226bc3c589e90ef60f2c5d44065801e19c477685230a0e0044129806510c212e41d6886a80cb21941b88892809f1bb41e386f8809307f41bf400f948619640278efd001e0124338817111a2046c00885c11d66141c07188f08093290c027800f009219c40b88659099a3bf400881f702361704759850700de019407188fc80cb1704032406f91ae12bc23040499486013c00884cd03ee0122027ca43001e00440458253009e1734037837104fd01be1b880b4809f094c04580a900de013c4c4406f874601bc43040b580ca223a02ec3f7102e0172032c3f7102e12bc02ec745027a1102027c04f00dd003e0288683039a003c0728659063200343388efd099a07dc0f0809f02e2092c2e083cd13d1014633887c50ce23054008808b04a601440f885cd0022094c045837100b901463388c15002207c432980510746262c25783bf01b10176178869f0715002e18c800a801f290c007400b899a3bf4093800a801f019405a80b7001e23cc46882f1060a17e4478400f8ca6003c44288d7085a0e9402e400f8b8e0bc4257872f0c220fdc3cb800f10f102de05a801110ce218443688570a2a17141d28362816b004403280b5016e030c479887f0bc223c2061c011016e1a0c13b86530b9a030c31687970d9a27a447e40c384ee22141788bca816f219c34184f50ca621b442b85c5095e250205ac6710f8a01fa052c37110e101fe0088065014a01fc129837105ae223c13f806e80ff022c284807f01531454430407f8ca601fc43040a580ca07c400882530606022c10880a505e212bc70540a58022022c28480a50a1e218a052c0110116194c028c05110c5022e4338371112901960fb84cd00c901fe1fb80de809321b4433804910d50196008802080c7383412b8d1280c3382412b8d1080bf017c23682db1a19017e126823b04a23452010c02110ae07f44384011801200445d387f8809b0bd43f240118022004c05c839b0c0a0992024c5c5009900ee4f488fe804715740218e88802302e4008401b8776039a008c00911fe004400d88d9004623b400983f70ca61bcc2c9825b0a0e10dc14b811714be1cc2011c009002624041fb85c500fe227200dc0110076008c3cd84bd0cee196c117801b0bae123410e8065176e018a011c0090076004447f842707de07bc3cd851d0a82002400989010bf2161425e865b003604bc2e2875d0dba1cc42218023000a040201dc67501e608bc004801311c6004432988ff0076175c476855509763abc398842900c2019417d821700aa017a01dc6670ca624042fc84ed0829008e06d83c107fe04a40cf40118c0a008c01d80090026004447f86531176227418888868023175c3c2820b002100ee004890111ea194c00485c5095e1dbc2fc88fe8047181401180090026194c3df87b906821d6474e803b11ea03ec46c4023809214b425a85d70012194c01185490aba010c0e68e01078e2684471402380c219d4079822f004604140bc801b06b600c41ed86e68093002448084b5009201bc46c40498026002448085c50a5a12d433a80f3045e194c0458105071205e40d1801b009204ba00dc3250212006a024c0ed02460f0402483db20361dba045c5470a9201240e686d7079e37fa02bc3f700ad01fe3298ec90f7e0cd41a08759061501f625b850b023901e6254872e80bb145406f40578ca6096c3df829906820c0431385c506f50146333855312f624f2027c4af102e14543b880f4809b12bc32f40499d1a0e3c5bb403b951a29ec0788a52804307fc0fd401b845e2be2005c03f06b5002600580130632002476a8efd00aa00fc249400b801211a416b800b038a146405b400b80120b5c00584690036109c1f78a3d0aad006e00482d701960132005c00906e6)) (q (ReplayFast.packedGroup 6 0x21b4019c36b115d00ae1208378802700c40158033002601ac2d28e15048e0092019cd2700571b4400980690b3a00ac6878d2d090a116469586a11a4100ae21780e91c12167471e80e11c6e1244042800900261694242802b1c2611640a882d9048e38ec6e685590fb9009e2e283f500f1009601b803910da21a42e2803910da009c434802510d63d8c019828310ad009e01c886d004a009c435803d10ce00d429182ce806b00d443486530f7e0d045ea8860807b00d4434803910da009c012803f10c6088c01e403f806a21a401c886d10d618b43e58238807b015c4304025804a00e67758026804b00e4430803510d221b4012805710cd0096434803910c200d4329802510de096c14c8c170da2218a01cc02510de210c775886910da194c0f888630072219c01dc5230f9100e62878266804f009c4374035807200d41cd885d074e210c00d883110c21a2c1d288570cba21a42e2886d014e293442f886710ca25c4435403990d200d41cd885d074e210c00d883110c20fdc34583a510ae197401c87cb007607dc1be837f0f02218c14c803d1dfa216c2d383b710ca21ac7b18607149a219a01ec86907ee046c1c986d10a2a219a01dc869006a0e6c42e83a7108620c443083f70d96046c43589ad0972219201cc77b061e0bfc1be4035806a0eac1ce884310ba00ec00d886710d2196411f885f10d600e40d0803c807300e4434403d90ca0a24430403b806a0eac4218545073a217434583a910ae21a400d836f0f06217c435803990da16147b1875c806f002418b402580120ce2007c00f004900d601c834f004300dc0f88035113600ec01084af1129008601a889b0076224433380370a82148c0d98581095222340208897006a226c01c88590a9a00dc24d889902b2001426c80208077225c44c8035113600e442c85c71122199c1c0817a807300d444d8039112a00ec448869f0cce225c0e788988077006c2ec81a7006d00e600d80370cda17643774037806e2244447829b112e0fdc01c878105321f9a01cc0351136225c4478bd5113100de00d888f112e00dc01a889b030a06aa01ac039112e2234013889d01fe00ec4478a590a46224444a83f5113200d4449403b912e009c44e80ff111a00ec2908891174e21642e68064807722541448892806f1b4444a4021804200da019c54b0be600ca018c7c1003500be0178013112100a60048030803700a400d40398bde0024444801b06d621644c9863905fa006c004888906d621644c9866f11221bec28386390cb2225434f8333033a1f2c423872b031e1e3444588710d762262018caa1006100de440889703f221a2019c0a30ec900be00488a506d6218a014c013005100b600e8033005a00bc0028ed7078a02ea019c0471e82031419b403191120dac42c40118aaa0042014c00903b1009e0048082804738641238d2e803700244a2401783ce085c0098b88801f0bc417688848017004c7ec804700f61b2c0f180c101ee064a004c00b00121fca005c00f003613340058677063205d402a80130012019c00b81f1012e008c10383830822047c20080ba8047002c33b800f002611ea00dc00b001e0c6432e85830cee004c00480170da2290c011801b007601544698655004e081c1c18031056604342e58507109e09ac47740278012003c009800b0632006c01d88d30caa008c02a801714861b4433b865d00560c0c040803f07a62be422f846f09ee170421c8fd90bee009c260851511dd009e4c2804b1391002e0078319004e3bf424984cd0cea004c005820700aa0e0c06686830012005c014899f0b4a00cc321811f08020fb41ae8baf0c66207a019c6750012003c00980170052009c00585451dfa133418c865d062a0aec1ae81b90c661c92014c00f004e133418c8efd09260984090867500261a0c00480170cba04542938169019e169401985270071009e007801b012e003c18c84930462002400980170cba116c03681e105020734072809e804b21b4177885680471334007401b9dfa003a00bc08f11f5000600086d9082e05f46f3817d0e9e3662008c3af09a2108c2178e6c801f0044007800911f500460048754801f002405c8242801b018c128824d1a550026004800f0ff2008c00b8319001e197400880090cea006c0068683099a3bf409080290706130c2c1841112861a440a580ad0d0a1d040558099000a02441ee80a902cd006e33a8017001e0044004800d0d06133477e8127001607dc103811b012623fc08f801b11b1003633a8017063210ec00b8025099a083c0fb83191dfa124c13082310466003c00480230cba0044006838903c2250c13e805311fe161401388cb006e0fd4058403787de016a013c3fd043e0bac22b902b0dfa1f4a012c0170632004401284dc8037006c4654025802e0c640088efd099a124c096803e8047008c0078009002210ca011c03d002e0c6401b8023004a17c4266820f0cba081c77e80af0cee003c008802702420b8c1e88943015a1d040e0403d802e0c6401b8025099a083c32e82071dfa02bc0fb800f00220024341800d007607344a18f0f00a6027c3d2824b0b9a27a201bc675002e00942668207041e3bf408d8319001e197400880090926098401b85291266010c067803d04ba096469482b919fa011409080a1034a01c469f4045839a11246848d0702fe) (q (ReplayFast.packedGroup 4 0x1c01d8058800f007c0038019001222ac42483a70062170401486f31159001e000800301de1b1c02a832b003e1b440178005062a005c2ef4001803e1b4411b8009008e01ec5c084b312a23c3c7ec8fed15fa030400e800b006e0004424400380120cac00f86d1005e1f242918029001a00140038403080200440018022800f0034003805f046e3bac18140078656007c368802f000a08dc3e4852300b2004c0fb8eeb001d001611b8005005a00f42aa8006802700243e48eeb006607dc0068237003e148c014805908060044011802b0f6e009c00a401187e60e12007c2370606003c009400d8656007c368802f046e1f2429180310cfe197400480390b4a00d401f800d0c9602fc76a868101a6035c2b28011007900fe002802d0166026c2748006801b08dc00f87c900121b44018867f006a1664195802f0cba24e416f864d01a6035c19d803d0aca155400640358062148c2d2800902ea19140b9805909bd007e00d801f046e0024775803480530024451401f80360b7402184af0ba208dc004802911560bc4329803f046a228c3cb877b04ce007c4244043801222a2020c367001222a43e4836700121b440188523114a17044518049115500fe25785d10a2a017201ec00900ed00e60a980d3106d00de0f184eb09e1005e15b8016806b) (ReplayFast.packedGroup 1 0x362e9c012836b003e159c000801b00820082000c01b0656007c11b86d1005e0004002800301de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33536 : (runProg 6 (evenMask 217) (s33536,get4 s33536 0) p33536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4178,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R Z5262 u114 114),Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),Z6176,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2857 115),Z7483,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R (R Z5393 u109 109) u117 117),Z1025,Z1025⟩,⟨(R Z1976 u104 104),Z6440,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z3118 u128 128),Z7828,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4901 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R Z5574 u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,Z6756,Z2239,Z2239⟩,Z3471⟩,⟨⟨Z655,Z5054,Z655,Z655⟩,⟨Z1458,Z5874,Z1458,Z1458⟩,⟨(R (R Z2506 u104 104) u128 128),Z6925,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4396,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u51 51),(R (R Z5288 u109 109) u117 117),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u36 Z1824 36),Z6236,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u57 Z2936 57),(R Z7604 u95 95),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z292,(R (R Z4802 u12 12) u76 76),Z292,Z292⟩,⟨Z1078,(R Z5423 u109 109),Z1078,Z1078⟩,⟨(R u71 Z2022 71),(R Z6514 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z3231 63)⟩,⟨⟨Z472,Z4938,Z472,Z472⟩,⟨(R u121 Z1274 121),(R Z5748 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,(R Z6830 u95 95),Z2274,Z2274⟩,Z3546⟩,⟨⟨(R u7 Z710 7),(R Z5111 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1510 62),Z5968,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u115 Z2647 115),Z7075,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z975 28),Z5320,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1844 36),Z6308,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u121 Z2958 121),Z7731,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),Z5471,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z6604,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨(R Z515 u12 12),Z4969,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5784 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),Z6860,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3649⟩,⟨⟨Z758,(R Z5172 u114 114),Z758,Z758⟩,⟨(R u32 Z1608 32),Z6030,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2666,Z7215,Z2666,Z2666⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4758 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z5371,Z999,Z999⟩,⟨Z1925,Z6372,Z1925,Z1925⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7791 u95 95),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5497 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z6668,Z2188,Z2188⟩,Z3417⟩,⟨⟨Z615,(R Z5025 u117 117),Z615,Z615⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5821 u109 109),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6889,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3733⟩,⟨⟨(R u1 Z828 1),Z5205,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z6096,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,(R Z7298 u95 95),Z2732,Z2732⟩,(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4292 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z901,(R Z5269 u109 109),Z901,Z901⟩,⟨(R (R Z1764 u100 100) u114 114),Z6188,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2885,Z7514,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4784 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5399 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z6460 u95 95),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7849,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4914,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5584,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2243,Z6789,Z2243,Z2243⟩,Z3501⟩,⟨⟨(R Z675 u46 46),Z5078,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1469 u61 61),Z5898,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6939,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4524 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z945,(R Z5294 u117 117),Z945,Z945⟩,⟨(R u36 Z1828 36),Z6252,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u57 Z2946 57),(R Z7624 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R (R Z4806 u12 12) u76 76),Z296,Z296⟩,⟨Z1087,Z5429,Z1087,Z1087⟩,⟨(R u36 Z2042 36),Z6532,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z484,(R Z4944 u109 109),Z484,Z484⟩,⟨(R u121 Z1280 121),(R Z5757 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u76 76),Z6835,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),Z5148,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1518 62),Z5984,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u115 Z2652 115),Z7081,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4736 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z979 28),Z5325,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1879,Z6328,Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z7773 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4856 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5477 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6620,Z2151,Z2151⟩,Z3373⟩,⟨⟨Z535,(R Z4973 u114 114),Z535,Z535⟩,⟨(R u28 Z1347 28),(R Z5793 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2393 126),Z6866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5180 u114 114),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u32 Z1614 32),Z6044,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u36 Z2680 36),Z7232,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,(R Z5376 u114 114),Z1006,Z1006⟩,⟨(R (R Z1945 u46 46) u54 54),Z6392,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7798 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5534 u109 109),Z1182,Z1182⟩,⟨Z2207,(R Z6680 u104 104),Z2207,Z2207⟩,Z3428⟩,⟨⟨Z623,(R (R Z5032 u109 109) u117 117),Z623,Z623⟩,⟨(R u28 Z1398 28),(R (R Z5832 u109 109) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2459,Z6894,Z2459,Z2459⟩,Z3739⟩,⟨⟨(R u65 Z845 65),(R Z5214 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7368 u95 95),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4316,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u114 114),Z5274,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u115 Z1805 115),Z6208,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7572,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z259,(R (R Z4790 u12 12) u76 76),Z259,Z259⟩,⟨Z1051,(R Z5405 u114 114),Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z6476 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z424 65),Z4923,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5719 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6798,Z2248,Z2248⟩,Z3521⟩,⟨⟨Z689,(R Z5082 u114 114),Z689,Z689⟩,⟨Z1490,Z5926,Z1490,Z1490⟩,⟨(R Z2582 u54 54),(R Z7007 u95 95),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u115 Z958 115),(R Z5301 u114 114),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u36 Z1832 36),Z6272,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u121 Z2950 121),(R Z7659 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4811 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5457,Z1103,Z1103⟩,⟨(R u36 Z2048 36),(R (R Z6581 u95 95) u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3322⟩,⟨⟨(R Z488 u76 76),Z4949,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1299 28),(R Z5765 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2306,(R Z6849 u95 95),Z2306,Z2306⟩,Z3596⟩,⟨⟨(R u7 Z725 7),Z5154,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1555 32),Z6004,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u115 Z2658 115),Z7146,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z984 28),(R Z5336 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,Z6338,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7779 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4861 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5482 u109 109) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z6640,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3382⟩,⟨⟨(R Z543 u76 76),(R Z5008 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1358,Z5800,Z1358,Z1358⟩,⟨(R u63 Z2404 63),(R Z6876 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3677⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5193,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6060,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u36 Z2685 36),(R Z7259 u95 95),(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3885⟩⟩,⟨⟨⟨Z179,(R (R Z4768 u12 12) u76 76),Z179,Z179⟩,⟨Z1015,(R Z5382 u109 109),Z1015,Z1015⟩,⟨Z1959,Z6408,Z1959,Z1959⟩,⟨(R u121 Z3048 121),(R Z7808 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1200 32),Z5549,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2222,Z6700,Z2222,Z2222⟩,Z3446⟩,⟨⟨Z646,(R Z5038 u117 117),Z646,Z646⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5840 u114 114),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6898,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u65 Z853 65),Z5220,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,(R Z6136 u95 95),Z1720,Z1720⟩,⟨(R u126 Z2813 126),(R Z7458 u95 95),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R Z5281 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1820 36),Z6220,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7597 u95 95),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z270,(R (R (R Z4795 u12 12) u76 76) u117 117),Z270,Z270⟩,⟨(R Z1074 u117 117),Z5415,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),Z6492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4931 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5730 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2256 36),Z6810,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3528⟩,⟨⟨(R Z703 u94 94),Z5093,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1498 u94 94),Z5950,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u115 Z2643 115),(R Z7063 u104 104),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4642 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5316,Z971,Z971⟩,⟨(R u36 Z1836 36),Z6292,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2954 121),(R Z7707 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5464,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z6588 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨(R Z492 u76 76),(R Z4958 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1313,(R (R Z5775 u114 114) u117 117),Z1313,Z1313⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6855 u95 95),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R u71 Z742 71),Z5163,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1566 63),Z6016,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u115 Z2662 115),Z7151,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4752 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z988 28),Z5366,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6352,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7787 u95 95) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4866 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5488 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,(R Z6656 u104 104),Z2183,Z2183⟩,Z3388⟩,⟨⟨Z603,(R Z5015 u114 114),Z603,Z603⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5812 u117 117),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2423,Z6885,Z2423,Z2423⟩,Z3710⟩,⟨⟨(R u1 Z817 1),(R Z5200 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),Z6080,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u115 Z2701 115),Z7266,(R u115 Z2701 115),(R u115 Z2701 115)⟩,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4774 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1020 u92 92),Z5387,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1972 u104 104),Z6428,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3071,Z7813,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1220,(R (R Z5562 u109 109) u117 117),Z1220,Z1220⟩,⟨Z2233,Z6712,Z2233,Z2233⟩,Z3456⟩,⟨⟨(R Z651 u109 109),(R Z5044 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1447,(R (R Z5857 u114 114) u117 117),Z1447,Z1447⟩,⟨(R (R Z2501 u104 104) u128 128),Z6911,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3775⟩,⟨⟨Z875,(R Z5229 u114 114),Z875,Z875⟩,⟨Z1729,(R Z6152 u104 104),Z1729,Z1729⟩,⟨(R u63 Z2827 63),Z7465,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4192,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z891,(R Z5264 u117 117),Z891,Z891⟩,⟨(R Z1760 u100 100),Z6180,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7484,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5394 u109 109),Z1027,Z1027⟩,⟨Z1977,Z6444,Z1977,Z1977⟩,⟨(R (R Z3119 u92 92) u128 128),Z7830,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4904,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),(R Z5575 u114 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2240,Z6757,Z2240,Z2240⟩,Z3472⟩,⟨⟨Z657,Z5057,Z657,Z657⟩,⟨Z1459,Z5878,Z1459,Z1459⟩,⟨Z2507,(R Z6927 u104 104),Z2507,Z2507⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4405 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u51 51),(R Z5289 u109 109),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u36 Z1825 36),Z6240,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2939 57),Z7605,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,(R (R Z4803 u12 12) u76 76),Z293,Z293⟩,⟨Z1079,(R Z5425 u114 114),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z6516 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z473,Z4941,Z473,Z473⟩,⟨(R u121 Z1276 121),Z5750,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6831,Z2280,Z2280⟩,Z3547⟩,⟨⟨(R u7 Z713 7),Z5138,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5972,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u115 Z2648 115),(R Z7077 u104 104),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4733 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5321 u114 114),Z976,Z976⟩,⟨Z1871,(R Z6316 u95 95),Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z7769 u95 95),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4852 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),(R Z5473 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6608,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3353⟩,⟨⟨(R Z517 u12 12),Z4970,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5786,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2388 126),Z6861,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3651⟩,⟨⟨(R u32 Z774 32),(R Z5174 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1609 32),Z6032,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2677,Z7221,Z2677,Z2677⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4759 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z5373,Z1000,Z1000⟩,⟨Z1928,Z6376,Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R Z7792 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4874 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5503 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,Z3422⟩,⟨⟨Z618,Z5027,Z618,Z618⟩,⟨(R Z1393 u95 95),(R (R (R Z5824 u109 109) u114 114) u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2452 u127 127),Z6890,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3735⟩,⟨⟨(R u1 Z830 1),Z5206,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1698 65),Z6100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7299,Z2735,Z2735⟩,(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4305,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z902,Z5270,Z902,Z902⟩,⟨Z1765,Z6192,Z1765,Z1765⟩,⟨Z2888,(R Z7517 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4785 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5400,Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6464,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7850,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4915 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z5715,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u36 Z2244 36),Z6791,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3503⟩,⟨⟨Z679,Z5079,Z679,Z679⟩,⟨(R Z1470 u61 61),Z5906,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2563,(R Z6941 u104 104),Z2563,Z2563⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z947 115),Z5295,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u36 Z1829 36),(R Z6260 u95 95),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u57 Z2947 57),(R Z7654 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R (R (R Z4807 u12 12) u76 76) u114 114),Z297,Z297⟩,⟨(R Z1098 u54 54),Z5454,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u36 Z2043 36),(R Z6572 u95 95),(R u36 Z2043 36),(R u36 Z2043 36)⟩,Z3318⟩,⟨⟨Z485,Z4945,Z485,Z485⟩,⟨Z1288,Z5758,Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u100 100),Z6836,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5149 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1519 62),Z5988,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u115 Z2655 115),Z7087,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4737 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z5330,Z980,Z980⟩,⟨Z1885,(R Z6330 u104 104),Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z7774 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4857 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5478,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z6628,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3375⟩,⟨⟨Z538,(R Z4975 u117 117),Z538,Z538⟩,⟨(R u28 Z1349 28),(R Z5794 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2394 126),Z6867,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3668⟩,⟨⟨(R Z806 u76 76),(R Z5181 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6048,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2681,(R Z7239 u95 95),Z2681,Z2681⟩,Z3882⟩⟩,⟨⟨⟨Z141,(R (R (R Z4764 u12 12) u76 76) u117 117),Z141,Z141⟩,⟨Z1008,(R Z5378 u117 117),Z1008,Z1008⟩,⟨(R (R Z1949 u46 46) u54 54),Z6396,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z7799,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1187 32),Z5540,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2212,(R Z6684 u104 104),Z2212,Z2212⟩,Z3430⟩,⟨⟨Z625,(R Z5033 u109 109),Z625,Z625⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5833 u109 109) u117 117),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2461,Z6895,Z2461,Z2461⟩,Z3752⟩,⟨⟨(R u65 Z847 65),Z5215,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6120,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7440,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u114 114),Z5275,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u115 Z1808 115),Z6212,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2911,Z7580,Z2911,Z2911⟩⟩,⟨⟨Z267,(R (R (R Z4791 u12 12) u76 76) u109 109),Z267,Z267⟩,⟨Z1054,(R Z5406 u114 114),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6480,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5723,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2250 36),Z6803,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3522⟩,⟨⟨(R Z699 u94 94),(R Z5084 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5930,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2585 u54 54),(R Z7059 u95 95),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R Z4624 u109 109),Z35,Z35⟩,⟨(R u115 Z961 115),(R Z5307 u117 117),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u36 Z1833 36),(R Z6276 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2951 121),(R Z7701 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4816 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R Z5458 u114 114),Z1105,Z1105⟩,⟨Z2054,(R (R Z6582 u95 95) u104 104),Z2054,Z2054⟩,Z3323⟩,⟨⟨(R Z489 u76 76),Z4950,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1300 28),(R Z5766 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,(R (R Z6851 u95 95) u104 104),Z2310,Z2310⟩,Z3613⟩,⟨⟨(R u71 Z733 71),Z5155,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6008,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u115 Z2659 115),(R Z7147 u104 104),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4748 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z985 28),Z5338,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1895,Z6340,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7781 u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z6644,Z2166,Z2166⟩,Z3384⟩,⟨⟨(R Z544 u76 76),Z5010,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1359,(R Z5804 u114 114),Z1359,Z1359⟩,⟨(R u63 Z2407 63),Z6879,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3689⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5197,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1659,(R Z6068 u95 95),Z1659,Z1659⟩,⟨(R u36 Z2686 36),(R Z7261 u95 95),(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3886⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4769 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1017 u92 92),Z5383,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1960,(R Z6416 u95 95),Z1960,Z1960⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z7809 u104 104),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4886 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,(R Z5551 u109 109),Z1205,Z1205⟩,⟨Z2224,Z6704,Z2224,Z2224⟩,Z3451⟩,⟨⟨(R Z647 u109 109),Z5039,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5841 u114 114),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6899,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R u65 Z854 65),Z5224,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1723 36),Z6140,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2818 126),(R Z7459 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5283,Z917,Z917⟩,⟨(R u36 Z1821 36),Z6224,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7598 u95 95),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z287,(R (R Z4796 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1075 u117 117),Z5420,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6500 u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z3228 63)⟩,⟨⟨Z440,(R Z4933 u117 117),Z440,Z440⟩,⟨(R u121 Z1268 121),Z5736,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2259 36),Z6811,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3531⟩,⟨⟨(R Z704 u94 94),(R Z5094 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5956,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u115 Z2644 115),Z7068,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4644 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),Z5317,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1837 36),Z6296,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u121 Z2955 121),Z7709,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4824 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z5465 u109 109),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z6592 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨Z493,(R Z4962 u117 117),Z493,Z493⟩,⟨Z1322,(R Z5776 u114 114),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6856,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u71 Z746 71),(R (R Z5166 u109 109) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1568 63),Z6020,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u115 Z2663 115),(R Z7158 u104 104),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4753 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z5367 u114 114),Z989,Z989⟩,⟨(R (R Z1922 u109 109) u117 117),Z6356,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7788 u95 95) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R (R (R Z4868 u12 12) u76 76) u109 109),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5491,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,Z6660,Z2185,Z2185⟩,Z3412⟩,⟨⟨Z605,(R Z5017 u117 117),Z605,Z605⟩,⟨(R (R Z1389 u92 92) u95 95),Z5814,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2434,Z6886,Z2434,Z2434⟩,Z3712⟩,⟨⟨(R u1 Z823 1),Z5201,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z6084 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2710,(R Z7267 u104 104),Z2710,Z2710⟩,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4775 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1021 u92 92),Z5388,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1973 u104 104),(R Z6430 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u28 Z3091 28),(R Z7823 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1221,(R Z5563 u109 109),Z1221,Z1221⟩,⟨Z2236,Z6713,Z2236,Z2236⟩,Z3458⟩,⟨⟨Z652,(R Z5045 u114 114),Z652,Z652⟩,⟨Z1449,(R (R Z5858 u114 114) u117 117),Z1449,Z1449⟩,⟨(R Z2503 u128 128),(R Z6912 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3776⟩,⟨⟨Z877,(R Z5231 u117 117),Z877,Z877⟩,⟨Z1732,Z6160,Z1732,Z1732⟩,⟨(R u63 Z2839 63),Z7466,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,Z5266,Z892,Z892⟩,⟨(R (R Z1761 u100 100) u114 114),Z6182,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2878,Z7490,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4781 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5395 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z6448,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7843 u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4905,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1231,(R Z5581 u117 117),Z1231,Z1231⟩,⟨Z2241,(R Z6759 u104 104),Z2241,Z2241⟩,Z3498⟩,⟨⟨Z658,(R Z5067 u114 114),Z658,Z658⟩,⟨Z1461,Z5886,Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z6937 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4408 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u51 51),(R Z5290 u109 109),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u36 Z1826 36),Z6244,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u57 Z2940 57),(R Z7607 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,(R (R Z4804 u12 12) u76 76),Z294,Z294⟩,⟨Z1081,(R Z5427 u117 117),Z1081,Z1081⟩,⟨(R Z2024 u104 104),Z6524,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨(R u121 Z1277 121),(R Z5753 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u100 100),Z6832,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3566⟩,⟨⟨(R u7 Z714 7),(R Z5140 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5976,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u115 Z2649 115),Z7079,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4734 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R Z5323 u117 117),Z977,Z977⟩,⟨Z1876,Z6320,Z1876,Z1876⟩,⟨(R u121 Z2960 121),(R (R Z7771 u95 95) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),Z5474,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),(R Z6612 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357⟩,⟨⟨(R Z518 u12 12),(R Z4971 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R (R Z5790 u109 109) u114 114),Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R Z6864 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3653⟩,⟨⟨(R Z780 u12 12),Z5176,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6036,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u36 Z2678 36),Z7223,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,(R Z5374 u109 109),Z1002,Z1002⟩,⟨Z1931,Z6380,Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z7793 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5504 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z6676 u104 104),Z2198,Z2198⟩,Z3425⟩,⟨⟨Z620,(R Z5029 u109 109),Z620,Z620⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5825 u109 109) u114 114),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6892 u95 95),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3737⟩,⟨⟨(R u65 Z840 65),Z5208,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6104,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z7300,Z2738,Z2738⟩,(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4307,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z904,(R Z5271 u114 114),Z904,Z904⟩,⟨(R Z1791 u51 51),(R Z6200 u95 95),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7519,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4788 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z5401,Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z6468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5717 u109 109),Z1235,Z1235⟩,⟨Z2245,Z6793,Z2245,Z2245⟩,Z3505⟩,⟨⟨Z680,(R Z5080 u109 109),Z680,Z680⟩,⟨(R Z1471 u61 61),Z5910,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2576,(R Z6950 u95 95),Z2576,Z2576⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z950 115),Z5296,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u36 Z1830 36),Z6264,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7656 u95 95),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z298,(R (R (R Z4809 u12 12) u76 76) u117 117),Z298,Z298⟩,⟨(R Z1101 u54 54),Z5455,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2044,(R Z6576 u95 95),Z2044,Z2044⟩,Z3319⟩,⟨⟨Z486,(R Z4946 u114 114),Z486,Z486⟩,⟨(R u28 Z1289 28),Z5759,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6838,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3594⟩,⟨⟨(R u7 Z722 7),(R Z5151 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1520 62),(R Z5996 u95 95),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u115 Z2656 115),Z7088,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4741 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z981 28),(R Z5332 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1888,(R Z6332 u104 104),Z1888,Z1888⟩,⟨(R u121 Z2964 121),(R (R Z7777 u95 95) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4859 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5479,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z6632,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3376⟩,⟨⟨(R Z540 u76 76),Z4976,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1352,(R Z5798 u117 117),Z1352,Z1352⟩,⟨Z2401,(R Z6874 u104 104),Z2401,Z2401⟩,Z3672⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5188 u117 117),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6052,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u36 Z2682 36),Z7240,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3883⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4765 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1009,Z5379,Z1009,Z1009⟩,⟨(R (R Z1950 u46 46) u54 54),Z6400,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7800,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1193 32),(R Z5545 u114 114),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2219,(R Z6688 u104 104),Z2219,Z2219⟩,Z3443⟩,⟨⟨Z628,(R Z5034 u109 109),Z628,Z628⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5835 u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2463,(R Z6896 u104 104),Z2463,Z2463⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R Z5216 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6124,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7456 u95 95) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u114 114),(R Z5277 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u100 100),(R Z6214 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7583 u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4792 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1072 u117 117),(R Z5412 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),Z6484,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R (R Z5728 u109 109) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2253 36),Z6807,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3524⟩,⟨⟨(R Z701 u94 94),Z5088,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5934 u104 104),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2586 u54 54),Z7060,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4633 u109 109) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R Z5308 u117 117),Z964,Z964⟩,⟨(R u36 Z1834 36),Z6284,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u121 Z2952 121),Z7705,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4817 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5460 u117 117),Z1108,Z1108⟩,⟨Z2083,(R (R Z6584 u95 95) u104 104),Z2083,Z2083⟩,Z3326⟩,⟨⟨(R Z490 u76 76),Z4952,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1302 28),(R Z5770 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,(R Z6852 u95 95),Z2313,Z2313⟩,Z3617⟩,⟨⟨(R u71 Z736 71),(R Z5157 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1558 32),(R Z6010 u104 104),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u115 Z2660 115),Z7148,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4749 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,Z5363,Z986,Z986⟩,⟨Z1897,Z6344,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7783 u95 95),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5485 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2175,Z6648,Z2175,Z2175⟩,Z3385⟩,⟨⟨Z545,(R Z5013 u109 109),Z545,Z545⟩,⟨Z1360,(R Z5805 u114 114),Z1360,Z1360⟩,⟨(R u63 Z2413 63),Z6881,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3707⟩,⟨⟨Z811,Z5198,Z811,Z811⟩,⟨(R u1 Z1672 1),Z6072,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2697 115),(R Z7264 u95 95),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3918⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4770 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1018 u92 92),(R Z5384 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1969,Z6420,Z1969,Z1969⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7810 u104 104),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4887 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1209,Z5552,Z1209,Z1209⟩,⟨Z2225,Z6706,Z2225,Z2225⟩,Z3452⟩,⟨⟨(R Z649 u109 109),Z5040,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1409 28),(R Z5848 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6900,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u65 Z856 65),Z5225,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1724 36),Z6144,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z7463 u104 104),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z5285 u109 109),Z919,Z919⟩,⟨(R u36 Z1822 36),Z6228,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7599 u95 95),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z288,(R (R Z4797 u12 12) u76 76),Z288,Z288⟩,⟨Z1076,Z5421,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6508,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z3229 63)⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5741 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,(R Z6813 u104 104),Z2269,Z2269⟩,Z3534⟩,⟨⟨Z705,(R Z5096 u114 114),Z705,Z705⟩,⟨(R u62 Z1507 62),Z5960,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u115 Z2645 115),(R Z7073 u95 95),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5318,Z973,Z973⟩,⟨(R u36 Z1838 36),Z6300,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u121 Z2956 121),Z7711,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4849 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),Z5466,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z6596 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3341⟩,⟨⟨Z509,Z4963,Z509,Z509⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5777 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6858 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R (R Z5168 u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1569 63),Z6024,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u115 Z2664 115),(R Z7164 u104 104),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4754 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z990 28),(R Z5369 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6360,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7789 u95 95) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4869 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5495 u114 114) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z6661,Z2186,Z2186⟩,Z3413⟩,⟨⟨Z606,Z5018,Z606,Z606⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5819 u109 109) u117 117),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6887,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R u1 Z825 1),(R Z5202 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z6088,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7273 u104 104),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4776 u12 12) u76 76) u109 109),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),(R Z5390 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1974 u104 104),(R Z6432 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3092 u64 64),(R Z7824 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4898 u12 12) u76 76) u117 117),Z387,Z387⟩,⟨Z1224,(R Z5564 u109 109),Z1224,Z1224⟩,⟨Z2237,Z6727,Z2237,Z2237⟩,Z3469⟩,⟨⟨Z653,(R Z5051 u117 117),Z653,Z653⟩,⟨Z1450,(R Z5860 u114 114),Z1450,Z1450⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6923 u95 95),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3778⟩,⟨⟨Z879,Z5259,Z879,Z879⟩,⟨Z1743,Z6168,Z1743,Z1743⟩,⟨(R u63 Z2840 63),Z7472,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4168 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4248,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z5268,Z895,Z895⟩,⟨(R (R Z1762 u100 100) u114 114),Z6184,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2884,(R Z7513 u95 95),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4782 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R Z5397 u114 114),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6452,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3121 u92 92),(R Z7844 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z405 1),Z4907,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1232 u96 96),(R Z5582 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2242,Z6775,Z2242,Z2242⟩,Z3500⟩,⟨⟨Z663,(R Z5069 u117 117),Z663,Z663⟩,⟨Z1464,Z5890,Z1464,Z1464⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6938,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u51 51),(R Z5292 u114 114),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u36 Z1827 36),Z6248,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2945 57),(R Z7613 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R (R (R Z4805 u12 12) u76 76) u109 109),Z295,Z295⟩,⟨Z1082,Z5428,Z1082,Z1082⟩,⟨(R u36 Z2041 36),Z6528,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z483,Z4943,Z483,Z483⟩,⟨(R u121 Z1279 121),Z5754,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6834 u104 104),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3574⟩,⟨⟨(R u7 Z716 7),(R Z5144 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5980,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u115 Z2651 115),Z7080,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4735 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z5324,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1877,Z6324,Z1877,Z1877⟩,⟨(R u121 Z2961 121),(R Z7772 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5475 u114 114),Z1129,Z1129⟩,⟨Z2145,Z6616,Z2145,Z2145⟩,Z3372⟩,⟨⟨Z519,Z4972,Z519,Z519⟩,⟨(R u28 Z1346 28),(R (R Z5792 u109 109) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2391 126),Z6865,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3658⟩,⟨⟨Z788,(R (R Z5179 u114 114) u117 117),Z788,Z788⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6040,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2679,Z7226,Z2679,Z2679⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4761 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z5375,Z1003,Z1003⟩,⟨Z1937,(R Z6384 u104 104),Z1937,Z1937⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7796 u95 95),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,(R Z6678 u104 104),Z2204,Z2204⟩,Z3427⟩,⟨⟨Z621,(R (R Z5030 u109 109) u114 114),Z621,Z621⟩,⟨(R u28 Z1396 28),(R (R Z5826 u109 109) u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,Z3738⟩,⟨⟨(R u65 Z843 65),Z5212,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6108,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7302 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4313,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R Z5273 u117 117),Z907,Z907⟩,⟨(R u115 Z1803 115),Z6204,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7569 u95 95),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4789 u12 12) u76 76),Z247,Z247⟩,⟨Z1049,(R (R Z5404 u114 114) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4922,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5718,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2247 36),Z6795,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3519⟩,⟨⟨Z683,Z5081,Z683,Z683⟩,⟨(R Z1472 u61 61),(R Z5918 u95 95),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2581 u54 54),(R Z6983 u95 95),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4584,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z952 115),(R (R Z5299 u114 114) u117 117),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u36 Z1831 36),Z6268,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2949 121),(R Z7658 u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4810 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u54 54),(R Z5456 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u36 Z2047 36),(R Z6580 u95 95),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3321⟩,⟨⟨(R Z487 u76 76),(R Z4948 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1291 28),(R (R Z5764 u109 109) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6848 u95 95),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R Z5153 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1554 32),Z6000,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u115 Z2657 115),(R Z7137 u95 95),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R Z5334 u114 114),Z982,Z982⟩,⟨Z1893,Z6334,Z1893,Z1893⟩,⟨Z2965,(R Z7778 u95 95),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5481 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),(R Z6636 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3378⟩,⟨⟨(R Z541 u76 76),Z4977,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1353,Z5799,Z1353,Z1353⟩,⟨Z2402,(R Z6875 u104 104),Z2402,Z2402⟩,Z3675⟩,⟨⟨(R Z808 u96 96),Z5190,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6056,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u36 Z2683 36),(R Z7258 u95 95),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3884⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4766 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1012,Z5380,Z1012,Z1012⟩,⟨Z1955,Z6404,Z1955,Z1955⟩,⟨(R u121 Z3047 121),Z7801,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1197 32),(R Z5547 u117 117),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2220,Z6690,Z2220,Z2220⟩,Z3445⟩,⟨⟨Z631,(R Z5036 u114 114),Z631,Z631⟩,⟨(R u28 Z1403 28),(R (R Z5839 u114 114) u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2472,Z6897,Z2472,Z2472⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R Z5218 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨(R u126 Z2812 126),(R Z7457 u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),Z5278,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1819 36),(R Z6216 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2926 u128 128),Z7584,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z269,(R (R (R Z4793 u12 12) u76 76) u114 114),Z269,Z269⟩,⟨(R Z1073 u117 117),(R Z5413 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),Z6488,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),Z4928,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R Z5729 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,(R Z6809 u95 95),Z2254,Z2254⟩,Z3527⟩,⟨⟨(R Z702 u94 94),Z5091,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5942,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u115 Z2640 115),Z7061,(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4636 u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5310,Z970,Z970⟩,⟨(R u36 Z1835 36),Z6288,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u121 Z2953 121),Z7706,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,Z5462,Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R Z6585 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3331⟩,⟨⟨Z491,Z4955,Z491,Z491⟩,⟨Z1305,Z5772,Z1305,Z1305⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6853 u95 95),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R u71 Z740 71),(R Z5161 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z6012 u104 104),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u115 Z2661 115),Z7149,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4751 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),(R Z5365 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1898,Z6348,Z1898,Z1898⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7785 u95 95),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4865 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5486 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6652,Z2177,Z2177⟩,Z3386⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1367,(R Z5811 u117 117),Z1367,Z1367⟩,⟨(R u63 Z2417 63),Z6884,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3708⟩,⟨⟨(R u1 Z814 1),Z5199,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),Z6076,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u115 Z2699 115),Z7265,(R u115 Z2699 115),(R u115 Z2699 115)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4773 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1019,(R Z5386 u117 117),Z1019,Z1019⟩,⟨(R Z1971 u104 104),Z6424,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3060 121),Z7812,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1215,(R Z5559 u109 109),Z1215,Z1215⟩,⟨Z2230,Z6708,Z2230,Z2230⟩,Z3454⟩,⟨⟨(R Z650 u109 109),(R (R Z5043 u114 114) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5850,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2487,Z6909,Z2487,Z2487⟩,Z3763⟩,⟨⟨Z864,(R Z5227 u109 109),Z864,Z864⟩,⟨(R u36 Z1726 36),Z6148,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2825,Z7464,Z2825,Z2825⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4393,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R Z5286 u109 109) u114 114),Z938,Z938⟩,⟨(R u36 Z1823 36),Z6232,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u57 Z2933 57),(R Z7601 u95 95),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z289,(R (R Z4799 u12 12) u76 76),Z289,Z289⟩,⟨Z1077,Z5422,Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6512,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z3230 63)⟩,⟨⟨(R Z461 u12 12),Z4937,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5747 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z6814,Z2271,Z2271⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R Z5107 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1509 62),Z5964,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u115 Z2646 115),Z7074,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4716 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5319 u109 109),Z974,Z974⟩,⟨(R u36 Z1839 36),Z6304,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u121 Z2957 121),(R Z7713 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4850 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R Z5469 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6600 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R Z514 u12 12),Z4968,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5783 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),Z6859,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3647⟩,⟨⟨(R Z754 u95 95),(R Z5170 u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6028,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u115 Z2665 115),Z7176,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4757 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,Z5370,Z997,Z997⟩,⟨Z1924,(R Z6368 u95 95),Z1924,Z1924⟩,⟨Z3018,(R (R Z7790 u95 95) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5496 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,Z6664,Z2187,Z2187⟩,Z3415⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨(R Z1391 u92 92),(R Z5820 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6888,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3719⟩,⟨⟨(R u1 Z827 1),(R Z5204 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),Z6092,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R Z7278 u104 104),Z2731,Z2731⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4777 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5391 u109 109) u114 114),Z1023,Z1023⟩,⟨Z1975,Z6438,Z1975,Z1975⟩,⟨Z3105,(R Z7825 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1227,(R (R Z5573 u114 114) u117 117),Z1227,Z1227⟩,⟨Z2238,(R Z6755 u95 95),Z2238,Z2238⟩,Z3470⟩,⟨⟨Z654,(R Z5052 u117 117),Z654,Z654⟩,⟨Z1455,(R Z5869 u117 117),Z1455,Z1455⟩,⟨(R (R Z2505 u104 104) u128 128),Z6924,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3780⟩,⟨⟨Z882,(R Z5260 u109 109),Z882,Z882⟩,⟨Z1756,Z6172,Z1756,Z1756⟩,⟨(R Z2848 u51 51),(R Z7479 u104 104),(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R Z4174 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33536 ok33536)
