import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s25868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080969472745799744) (lf 90117) (lf 90117)) (node (lf 15637815461) (lf 981890277923356730) (lf 15637815461) (lf 15637815461)) (node (lf 14966989007) (lf 8191237149027105013768) (lf 14966989007) (lf 14966989007)) (lf 16577781943)) (node (node (lf 1155085) (lf 8043591149838238384156) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 1008918473428697164) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215052822) (lf 8191246158425383026700) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211569)) (node (node (lf 10403111059) (lf 864785692227010604) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 1103500665357533196) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 972874282441244704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309935)) (node (node (lf 990878240020267148) (lf 1116991671688151092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436399625) (lf 1103496271069052996) (lf 5436399625) (lf 5436399625)) (node (lf 16175177901) (lf 1044953873557159998) (lf 16175177901) (lf 16175177901)) (lf 864790093561856052))) (node (node (node (lf 1597575) (lf 1035944471588290644) (lf 1597575) (lf 1597575)) (node (lf 3288703019) (lf 126450683002938) (lf 3288703019) (lf 3288703019)) (node (lf 6510223377) (lf 666609712812425228) (lf 6510223377) (lf 6510223377)) (lf 210014640652350)) (node (node (lf 253969) (lf 1008892084880883740) (lf 253969) (lf 253969)) (node (lf 134152566751396) (lf 1117009263874310228) (lf 134152566751396) (lf 134152566751396)) (node (lf 136354476007636) (lf 891795194289324054) (lf 136354476007636) (lf 136354476007636)) (lf 3293511)) (node (node (lf 14295474325) (lf 7084369478396991160372) (lf 14295474325) (lf 14295474325)) (node (lf 4362477601) (lf 134705744887830) (lf 4362477601) (lf 4362477601)) (node (lf 195719848542276) (lf 7674728330355460833316) (lf 195719848542276) (lf 195719848542276)) (lf 3424633)) (node (node (lf 12819095703) (lf 918834384642457654) (lf 12819095703) (lf 12819095703)) (node (lf 13758980291) (lf 1103503968992739416) (lf 13758980291) (lf 13758980291)) (node (lf 1080995317645164718) (lf 1044957172628963398) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116991672695062580))) (node (node (node (lf 4630814725) (lf 1035947767908483083) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 954868679890862144) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 7453160222693544607756) (lf 5839151123) (lf 5839151123)) (lf 3162383)) (node (node (lf 1302663) (lf 1116978477548617756) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 1117015860944076896) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 7969849206241004863510) (lf 14832853205) (lf 14832853205)) (lf 3342673)) (node (node (lf 10134659209) (lf 98962757861428) (lf 10134659209) (lf 10134659209)) (node (lf 15235342531) (lf 1103492970386636836) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 8191246172719034187814) (lf 128108608413863) (lf 128108608413863)) (lf 810733698323546123)) (node (node (lf 15235063971) (lf 8265060179407863906358) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920055308) (lf 1044912088490803208) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1085497268139327664) (lf 112155286781963))) (node (node (node (lf 1237127) (lf 1117019159478976523) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 8855419045659984740416) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 8191102043237306908684) (lf 121510330671253) (lf 121510330671253)) (lf 3178785)) (node (node (lf 5436088337) (lf 9150395803058917769260) (lf 5436088337) (lf 5436088337)) (node (lf 483373) (lf 1103490769484300296) (lf 483373) (lf 483373)) (node (lf 6510338127) (lf 8191327228716233981974) (lf 6510338127) (lf 6510338127)) (lf 3318163)) (node (node (lf 120407060603027) (lf 8265060178308352278580) (lf 120407060603027) (lf 120407060603027)) (node (lf 116561924366468) (lf 1103496269324222506) (lf 116561924366468) (lf 116561924366468)) (node (lf 16712016103) (lf 7969930285327948841008) (lf 16712016103) (lf 16712016103)) (lf 94561892663307)) (node (node (lf 10847144907794593103878) (lf 981884781036519478) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 127552475889672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2040053) (lf 954868683179196480)))) (node (node (node (node (lf 286731) (lf 1116998270033264704) (lf 286731) (lf 286731)) (node (lf 127555161342116) (lf 1080969471201902650) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040714443) (lf 8191246156226359771144) (lf 16040714443) (lf 16040714443)) (lf 136905775456473)) (node (node (lf 81000834017453136398098442) (lf 8855247889082935050268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 9150666036628746534988) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8781559983183671934988) (lf 66526426882133) (lf 66526426882133)) (lf 3178809)) (node (node (lf 14161240211) (lf 9150449846254446313516) (lf 14161240211) (lf 14161240211)) (node (lf 105565935485086) (lf 1103490770289606676) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709958095064) (lf 972881979022753824) (lf 123709958095064) (lf 123709958095064)) (lf 3441009)) (node (node (lf 2214846487) (lf 9150566944242804670516) (lf 2214846487) (lf 2214846487)) (node (lf 5973254153) (lf 1103512763743715396) (lf 5973254153) (lf 5973254153)) (node (lf 7584211023) (lf 1044943978355015748) (lf 7584211023) (lf 7584211023)) (lf 954862082686615563))) (node (node (node (lf 1335443) (lf 1117009263874179083) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1117012562409111610) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 6493920523659648335884) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 385035) (lf 1116978477548388380) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1117012562409111638) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 7305658333195195957270) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490121)) (node (node (lf 99516339626117) (lf 8043600170231632674868) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953567408) (lf 134701985955872) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 7010555472807673069606) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 53330676293661) (lf 100062269489206) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698504387) (lf 1103512765488545886) (lf 14698504387) (lf 14698504387)) (node (lf 202317723713584) (lf 1044953874765119568) (lf 202317723713584) (lf 202317723713584)) (lf 864791193073483830))) (node (node (node (lf 10000375941) (lf 1035951068658057312) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 8486457142587358347328) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 6272586616372495335436) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 1695903) (lf 8855473069064303984668) (lf 1695903) (lf 1695903)) (node (lf 1107989974220062870) (lf 1117024657037197412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 7305793441184017317910) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 10067542152) (lf 7527136372163099492404) (lf 10067542152) (lf 10067542152)) (node (lf 5704884293) (lf 134705745002532) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941383) (lf 8191327237512327004198) (lf 135805726941383) (lf 135805726941383)) (lf 864776894657298443)) (node (node (lf 8338730055520019054755) (lf 8265096208204882935862) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 6272568599774962565128) (lf 114912724082829) (lf 114912724082829)) (lf 1666396739890462770) (lf 5771837451))) (node (node (node (lf 1188959098322862084) (lf 7822194192156302082076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11215908654132681342992) (lf 8855446067257749012544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 7453250294686092181516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173)) (node (node (lf 14026940557) (lf 8043600165833586163756) (lf 14026940557) (lf 14026940557)) (node (lf 532509) (lf 1103503963624030216) (lf 532509) (lf 532509)) (node (lf 123160269373646) (lf 7010510430214329516058) (lf 123160269373646) (lf 123160269373646)) (lf 3490145)) (node (node (lf 981870491076804746) (lf 9150503893848021368884) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6912925767) (lf 1103489672657010736) (lf 6912925767) (lf 6912925767)) (node (lf 16040878251) (lf 7305793463174249873470) (lf 16040878251) (lf 16040878251)) (lf 954857688062918700)) (node (node (lf 12282290339) (lf 1008906378800791606) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (lf 991351) (lf 981890280943468608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035940071326973963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 116554004594746) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 7969930263337716285448) (lf 1712209) (lf 1712209)) (lf 1121531563521933528)) (node (node (lf 95118293049477) (lf 7527091322972686172188) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1080980466318360660) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 7969930269934786052116) (lf 6510288981) (lf 6510288981)) (lf 3309881)) (node (node (lf 10182836931262867980292) (lf 1035922479141011500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532543) (lf 1103472078725873686) (lf 532543) (lf 532543)) (node (lf 1859683) (lf 936856480001851424) (lf 1859683) (lf 1859683)) (lf 3359091)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 1477229061658427400) (lf 1103503967784779846) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 13503521126143398363182) (lf 8191327254005001420868) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008905279020367883))) (node (node (node (lf 872488965) (lf 123151745466379) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 1117015860944044090) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360118928) (lf 7453151215494289850380) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211529)) (node (node (lf 1187979) (lf 8265006121918684200988) (lf 1187979) (lf 1187979)) (node (lf 4228309015) (lf 131948912345174) (lf 4228309015) (lf 4228309015)) (node (lf 122610245066907) (lf 1044926383081701398) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 1237015) (lf 8855256909476329340980) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 134704670638112) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 8191210143922015158310) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3383707)) (node (node (lf 10625756967207516225552) (lf 7822284278442500816950) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535388921869) (lf 5682227753418909384712) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074417) (lf 1044957173836922968) (lf 132507192074417) (lf 132507192074417)) (lf 1008906381149601846))) (node (node (node (lf 13221798021) (lf 1117015860944044043) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 1008911876090413120) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 8781343810401557757964) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211543)) (node (node (lf 1140957193) (lf 7527082324569524437036) (lf 1140957193) (lf 1140957193)) (node (lf 8120705077) (lf 1103466580228128776) (lf 8120705077) (lf 8120705077)) (node (lf 14832738461) (lf 1044942875756363798) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 14496743560) (lf 8265006135112823734324) (lf 14496743560) (lf 14496743560)) (node (lf 55531042021381) (lf 1103489671985922086) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394310) (lf 8191291210914331230250) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1035913685262712860)) (node (node (lf 11611185315) (lf 9150539923744552026166) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323589) (lf 7674521149379438624776) (lf 130306155323589) (lf 130306155323589)) (lf 2007219) (lf 9328951354))) (node (node (node (lf 106507) (lf 8486276978811053899804) (lf 106507) (lf 106507)) (node (lf 12953460911) (lf 1116998268758032448) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 7305766414088694906892) (lf 52232775720983) (lf 52232775720983)) (lf 3260711)) (node (node (lf 936845489248239752) (lf 864785690750566444) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 134699569905676) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 7969849208440028119066) (lf 123160269275294) (lf 123160269275294)) (lf 3424613)) (node (node (lf 18143888187405) (lf 8486457135990288580660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 1103503966308384816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248810) (lf 7674737351848366751806) (lf 130857723248810) (lf 130857723248810)) (lf 1035922479140667403)) (node (node (lf 8486322024707295297670) (lf 1035927976699265078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (lf 974951) (lf 1008911876090232843)))) (node (node (node (node (lf 1335429) (lf 116554004594699) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 1080980466318344250) (lf 11611234467) (lf 11611234467)) (node (lf 7583965261) (lf 1044953869933281288) (lf 7583965261) (lf 7583965261)) (lf 1941725)) (node (node (lf 6346382602072256233604) (lf 918820090991296540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 434213) (lf 1008922871475208276) (lf 434213) (lf 434213)) (node (lf 136904298930389) (lf 693636808134836246) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 14295408787) (lf 1035922479141126188) (lf 14295408787) (lf 14295408787)) (node (lf 4362592289) (lf 1103489670912180246) (lf 4362592289) (lf 4362592289)) (node (lf 15504007331) (lf 127556636950560) (lf 15504007331) (lf 15504007331)) (lf 3506547)) (node (node (lf 6375858207) (lf 8855473082258443518004) (lf 6375858207) (lf 6375858207)) (node (lf 12175202411205714526218) (lf 134705745313866) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192058063) (lf 1044949476047454278) (lf 132507192058063) (lf 132507192058063)) (lf 1035926879402246196))) (node (node (node (lf 1409392645) (lf 131950455947350) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 918839882871832640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1044916486805815308) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 1695889) (lf 8265096193911231774748) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 8855446081551400173658) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 7305703369191469744150) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457357)) (node (node (lf 84023517546408279781031942) (lf 954862082686664756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 7674728331454972461094) (lf 135805726957799) (lf 135805726957799)) (lf 3506559)) (node (node (lf 2886000675) (lf 864791190724673590) (lf 2886000675) (lf 2886000675)) (node (lf 12248998395249496195084) (lf 7231754255613330292744) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 132506789224625) (lf 1116992772206690358))) (node (node (node (lf 188423) (lf 136348770959460) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 1116998268757917760) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 891789696731185164) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326231)) (node (node (lf 2214731785) (lf 8264952087519248678956) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 1103475376321282056) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 1044943975268007958) (lf 6510338139) (lf 6510338139)) (lf 3391835)) (node (node (lf 50031738740763) (lf 9150449850652492824628) (lf 50031738740763) (lf 50031738740763)) (node (lf 954875284410613892) (lf 134705745018918) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 7969849220534656024624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116978478823964700)) (node (node (lf 11611185285) (lf 1035927976699150390) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 747672307484590088) (lf 130305886822541) (lf 130305886822541)) (lf 1859795) (lf 131948912001035))) (node (node (node (lf 1155211) (lf 7084360458003596869660) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 8855392030659290234956) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1044939576550342668) (lf 52232641372183) (lf 52232641372183)) (lf 3195179)) (node (node (lf 1812127763) (lf 1008900880973905964) (lf 1812127763) (lf 1812127763)) (node (lf 4228341815) (lf 1103486371706159116) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 936838887815544864) (lf 53332690018337) (lf 53332690018337)) (lf 3408231)) (node (node (lf 121506572181645) (lf 1008905279020646452) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436399685) (lf 1103490773108179006) (lf 5436399685) (lf 5436399685)) (node (lf 1974509) (lf 7969930293024530235454) (lf 1974509) (lf 1974509)) (lf 819754091852234763)) (node (node (lf 11879637129) (lf 9150666024534118629430) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 8191210127429340741640) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 1035933474257108999))))) (node (node (node (node (node (lf 155653) (lf 1080969471201902603) (lf 155653) (lf 155653)) (node (lf 15637717129) (lf 1008911876090232890) (lf 15637717129) (lf 15637717129)) (node (lf 16040730831) (lf 1044942874816839688) (lf 16040730831) (lf 16040730831)) (lf 136356019617974)) (node (node (lf 80999653353768227677749252) (lf 8264952078723155656732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 9150593979034708475980) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1044943974596919308) (lf 1777753) (lf 1777753)) (lf 3244337)) (node (node (lf 12013723795) (lf 8265006130714777223212) (lf 12013723795) (lf 12013723795)) (node (lf 864796144030826654) (lf 134705744805900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401054597152) (lf 882809985133166624) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342703)) (node (node (lf 120956816359564) (lf 8265123228703135580212) (lf 120956816359564) (lf 120956816359564)) (node (lf 5973270537) (lf 1103500669115629636) (lf 5973270537) (lf 5973270537)) (node (lf 15906480301) (lf 1044957172092092478) (lf 15906480301) (lf 15906480301)) (lf 864790088797028363))) (node (node (node (lf 1204363) (lf 1035944469373550603) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 131948912230458) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 6051198665889813790732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 210014640521278)) (node (node (lf 385041) (lf 85768618328092) (lf 385041) (lf 385041)) (node (lf 134152566751380) (lf 9150666041026793046100) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 999881586956828694) (lf 1794139) (lf 1794139)) (lf 3342663)) (node (node (lf 12147925125) (lf 7527091336166825705524) (lf 12147925125) (lf 12147925125)) (node (lf 12953567408) (lf 1103489671180615706) (lf 12953567408) (lf 12953567408)) (node (lf 195719848542244) (lf 7969885242734605287460) (lf 195719848542244) (lf 195719848542244)) (lf 3449251)) (node (node (lf 14966579351) (lf 954863182198292534) (lf 14966579351) (lf 14966579351)) (node (lf 14698520779) (lf 134705745428568) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 1044949476315889738) (lf 1974385) (lf 1974385)) (lf 1116991671687872523))) (node (node (node (lf 9463472261) (lf 1117012562409111563) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 8043735284817523802176) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 8191029985643268849676) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 1433735) (lf 1008892085149630492) (lf 1433735) (lf 1433735)) (node (lf 855784546461073558) (lf 9150666047623862812768) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853197) (lf 8191210135125922136086) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 14563860629) (lf 1035926877187293236) (lf 14563860629) (lf 14563860629)) (node (lf 14161633475) (lf 1103496268921569316) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 7969930279830390702118) (lf 131407143526599) (lf 131407143526599)) (lf 810733704162213916)) (node (node (lf 11476983971) (lf 9150503894947532996662) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 5682272789415183171592) (lf 114912724082885) (lf 114912724082885)) (lf 974947) (lf 116557292929082))) (node (node (node (lf 1368199) (lf 6641602571436743295004) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 7010528436916257636364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211553)) (node (node (lf 5436219409) (lf 819749694074175532) (lf 5436219409) (lf 5436219409)) (node (lf 483357) (lf 1103492968507588616) (lf 483357) (lf 483357)) (node (lf 6376087639) (lf 1044953870872805398) (lf 6376087639) (lf 6376087639)) (lf 3375457)) (node (node (lf 711654513434574986) (lf 918833286741590068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 1103500667370799146) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 8191291214212866113584) (lf 16712081641) (lf 16712081641)) (lf 94567328596012)) (node (node (lf 10847144912192639614982) (lf 8486484158687564480566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 7231862342004387381256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007253) (lf 954868679756480523)))) (node (node (node (node (lf 548875) (lf 954875280248963148) (lf 548875) (lf 548875)) (node (lf 127554490237064) (lf 1116998268757737530) (lf 127554490237064) (lf 127554490237064)) (node (lf 14966972615) (lf 1044943974328483848) (lf 14966972615) (lf 14966972615)) (lf 1121531563521933528)) (node (node (lf 95118293082253) (lf 9150395794262824747036) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 981901273039814740) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 1044949472155140108) (lf 6510288983) (lf 6510288983)) (lf 3211577)) (node (node (lf 7748434236364146507923) (lf 9150539918246993887276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144030826654) (lf 1103496267847827476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 999903577189629984) (lf 123709958095056) (lf 123709958095056)) (lf 3457393)) (node (node (lf 4228128799) (lf 1008905279289163828) (lf 4228128799) (lf 4228128799)) (node (lf 5973352457) (lf 1103492972668338246) (lf 5973352457) (lf 5973352457)) (node (lf 7584210991) (lf 7969930296323065118788) (lf 7584210991) (lf 7584210991)) (lf 98965106901044))) (node (node (node (lf 1597587) (lf 119855827861590) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 123152013983802) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 7010429357724455305228) (lf 132506252353681) (lf 132506252353681)) (lf 3482023)) (node (node (lf 647199) (lf 7527136358968959959068) (lf 647199) (lf 647199)) (node (lf 3691405351) (lf 123152013983830) (lf 3691405351) (lf 3691405351)) (node (lf 1558297154224209946) (lf 7674593214670058078230) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162443)) (node (node (lf 117108525670533) (lf 8264961099116549947444) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581232) (lf 134703328296992) (lf 1581232) (lf 1581232)) (node (lf 61029808365639) (lf 7231979452087373643814) (lf 61029808365639) (lf 61029808365639)) (lf 3219847)) (node (node (lf 10625612834976808796176) (lf 1035927976698921014) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 134706148212846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792661942320) (lf 8781623070961850581072) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 864791188308672523))) (node (node (node (lf 11074117765) (lf 1035951066443415563) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 8855392024062220468288) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7010456379322219577356) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 1695919) (lf 6715425585324827770924) (lf 1695919) (lf 1695919)) (node (lf 4362526773) (lf 1103458883646619656) (lf 4362526773) (lf 4362526773)) (node (lf 15101304989) (lf 7674728322658879438870) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 118757323341960) (lf 7822284277342989189172) (lf 118757323341960) (lf 118757323341960)) (node (lf 6778626117) (lf 1103512761596231716) (lf 6778626117) (lf 6778626117)) (node (lf 135805726941351) (lf 1044953871946547238) (lf 135805726941351) (lf 135805726941351)) (lf 954848891969896476)) (node (node (lf 1351717) (lf 954863183272247350) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 7010438362724686807048) (lf 130305886871749) (lf 130305886871749)) (lf 2023669) (lf 119852807700491))) (node (node (node (lf 1122437) (lf 774704903586414620) (lf 1122437) (lf 1122437)) (node (lf 11216124826914795126800) (lf 9150593972437638709312) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834291348) (lf 7674611223571009454092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162407)) (node (node (lf 11879456905) (lf 8264961094718503436332) (lf 11879456905) (lf 11879456905)) (node (lf 434221) (lf 134705744773128) (lf 434221) (lf 434221)) (node (lf 1008928926708908190) (lf 7674611231267590848538) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 981871590588432522) (lf 954862082821095476) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 1103490772168654896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040681643) (lf 7674728344649111994430) (lf 16040681643) (lf 16040681643)) (lf 94567060389932)) (node (node (lf 15503515811) (lf 8486511180285328752694) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (lf 8121147495) (lf 981890277923356683)))) (node (node (node (node (lf 1106053) (lf 1080976068271767563) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 1008922871206674490) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223439) (lf 8191291192222633558024) (lf 6510223439) (lf 6510223439)) (lf 136905574121688)) (node (node (lf 112710479093893) (lf 8264961085922410414108) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 1117009263874195540) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8191291198819703324692) (lf 66526963769429) (lf 66526963769429)) (lf 3359035)) (node (node (lf 10182981059645553156100) (lf 1080958476085805100) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4362592305) (lf 1103473178237517846) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 972885277557686304) (lf 6913040483) (lf 6913040483)) (lf 3391859)) (node (node (lf 6375596059) (lf 1035926877187637300) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061658411016) (lf 134705745281094) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175194343) (lf 1044953873959813188) (lf 16175194343) (lf 16175194343)) (lf 98965107015732))) (node (node (node (lf 1409359877) (lf 9060515926) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 136347495727162) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8855446076609906966672) (lf 7674512144379207122956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227913)) (node (node (lf 1187975) (lf 864776897073512476) (lf 1187975) (lf 1187975)) (node (lf 3691307031) (lf 136347495727190) (lf 3691307031) (lf 3691307031)) (node (lf 122610245001371) (lf 8781397859094644441110) (lf 122610245001371) (lf 122610245001371)) (lf 3375437)) (node (node (lf 10256632915856606773254) (lf 9150404814656219037748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 134705073340448) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 1044939578295173158) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408255)) (node (node (lf 1335331) (lf 864791189785149494) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 630578716770140168) (lf 42336231399437) (lf 42336231399437)) (lf 132507191877809) (lf 100062269456395))) (node (node (node (lf 7231862348606289805445) (lf 126450683117579) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 105559827857472) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522515988) (lf 747674506507845644) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227927)) (node (node (lf 2214731789) (lf 7822230229749414133804) (lf 2214731789) (lf 2214731789)) (node (lf 171528109342772) (lf 134699301470216) (lf 171528109342772) (lf 171528109342772)) (node (lf 8265136760400524181660) (lf 7674737329858134196246) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3473751)) (node (node (lf 14496727176) (lf 864790091213045812) (lf 14496727176) (lf 14496727176)) (node (lf 117111747289283) (lf 1103490771497566246) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 1044953872214982698) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1035913683047514123)) (node (node (lf 12148056227) (lf 981884780365398070) (lf 12148056227) (lf 12148056227)) (node (lf 114912724033677) (lf 8191029983444245594120) (lf 114912724033677) (lf 114912724033677)) (lf 2023651) (lf 126452897726522))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 8855473088855513284672) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 7453340366678639755276) (lf 48934106488855) (lf 48934106488855)) (lf 3309863)) (node (node (lf 1204243) (lf 954857684640153644) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1103472078054785036) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 1044939577489866778) (lf 122610177917086) (lf 122610177917086)) (lf 3457381)) (node (node (lf 2214830101) (lf 8855392017465150701620) (lf 2214830101) (lf 2214830101)) (node (lf 126457193447558) (lf 134705745100848) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857723052202) (lf 7969885257028256448574) (lf 130857723052202) (lf 130857723052202)) (lf 1116987274648551468)) (node (node (lf 11879637157) (lf 1080963973644058678) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (lf 974935) (lf 105559827677191)))) (node (node (node (node (lf 1597573) (lf 981901273039798283) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 1117009263874179130) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1044957168468213768) (lf 62128917192781) (lf 62128917192781)) (lf 16376496348)) (node (node (lf 7526974222789667537028) (lf 954848888547131420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 434197) (lf 8855446078252865290324) (lf 434197) (lf 434197)) (node (lf 15101272277) (lf 7010456384819777716246) (lf 15101272277) (lf 15101272277)) (lf 3211591)) (node (node (lf 99516339626131) (lf 9150620983040286703660) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356162593) (lf 1103490770423824406) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 999917870841004064) (lf 1859779) (lf 1859779)) (lf 3252619)) (node (node (lf 10671579287) (lf 9150620987438333214772) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500821782538) (lf 1103500669920936016) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507192058031) (lf 8191327255104513048646) (lf 132507192058031) (lf 132507192058031)) (lf 1035926877187244043))) (node (node (node (lf 2483134469) (lf 136348502523990) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 8043699256020504772672) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 1302667) (lf 8855392004271011168284) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 9150593986731289870426) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 7231979443291280621590) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490125)) (node (node (lf 12282159251) (lf 98961818337332) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 1103486373316771876) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 7969876236634862157862) (lf 131407277777095) (lf 131407277777095)) (lf 123154362793995)) (node (node (lf 6644129827) (lf 8486367065097252634678) (lf 6644129827) (lf 6644129827)) (node (lf 12248998395249496195084) (lf 7305541231908302716936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1085498367919587536) (lf 1116992771199516683))) (node (node (node (lf 319495) (lf 1080990363466727526) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 8265123235300205346880) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 936825693675978764) (lf 119311307530437) (lf 119311307530437)) (lf 3195163)) (node (node (lf 3288473609) (lf 810742497637990444) (lf 3288473609) (lf 3288473609)) (node (lf 11584834533905444192282) (lf 1103478674856214536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690001999) (lf 7969930271034297679894) (lf 53332690001999) (lf 53332690001999)) (lf 3440987)) (node (node (lf 85232590957989897410068490) (lf 7822338320538517733428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112163408068740) (lf 1103512761730449446) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870067985174806694) (lf 7969876242132420296752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810742494416699403)) (node (node (lf 12148056197) (lf 1080963973643943990) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132676) (lf 882780298318970888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859763) (lf 136348502523962))) (node (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 132504104607917) (lf 9150539935839179931724) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 8191237151226128269324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260715)) (node (node (lf 5570224147) (lf 94564711350316) (lf 5570224147) (lf 5570224147)) (node (lf 4228309023) (lf 1103489670241091596) (lf 4228309023) (lf 4228309023)) (node (lf 53332689952801) (lf 882796790993436704) (lf 53332689952801) (lf 53332689952801)) (lf 3424615)) (node (node (lf 86321998758028) (lf 98962758090804) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973270597) (lf 1103496270666399806) (lf 5973270597) (lf 5973270597)) (node (lf 1941709) (lf 8191291221909447508030) (lf 1941709) (lf 1941709)) (lf 98965106671668)) (node (node (lf 15637815463) (lf 918839882200645690) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 7305793433487435923464) (lf 7449862223) (lf 7449862223)) (lf 7986667575) (lf 1035933476472012864))))) (node (node (node (node (node (lf 286725) (lf 1116998269764829248) (lf 286725) (lf 286725)) (node (lf 15637815433) (lf 105559827677242) (lf 15637815433) (lf 15637815433)) (node (lf 13893198023) (lf 7674737322161552801800) (lf 13893198023) (lf 13893198023)) (lf 2039929)) (node (node (lf 81000833945388945089052676) (lf 810733701544968220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1080976068271964236) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 8781541968785162420236) (lf 53332287348821) (lf 53332287348821)) (lf 3260721)) (node (node (lf 14161207443) (lf 8486367059599694495788) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550638) (lf 1103472078591655956) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025179345) (lf 891817184522125344) (lf 123710025179345) (lf 123710025179345)) (lf 3375473)) (node (node (lf 1302559) (lf 981883681524891700) (lf 1302559) (lf 1302559)) (node (lf 5973352517) (lf 1103503967650562116) (lf 5973352517) (lf 5973352517)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999)) (lf 918833285130780683))) (node (node (node (lf 1335435) (lf 1080980467862077524) (lf 1335435) (lf 1335435)) (node (lf 3288703013) (lf 136347495612474) (lf 3288703013) (lf 3288703013)) (node (lf 123709085573325) (lf 6124985642184786214924) (lf 123709085573325) (lf 123709085573325)) (lf 3260675)) (node (node (lf 647185) (lf 1035913683047759900) (lf 647185) (lf 647185)) (node (lf 1098977826827436180) (lf 119853479051350) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 7305649325995941199894) (lf 52232909840411) (lf 52232909840411)) (lf 3408201)) (node (node (lf 14295408773) (lf 7822239241346715402292) (lf 14295408773) (lf 14295408773)) (node (lf 12953567408) (lf 1103490770692259866) (lf 12953567408) (lf 12953567408)) (node (lf 1603336999258325028) (lf 1044949473765752868) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 14966841503) (lf 100061329965110) (lf 14966841503) (lf 14966841503)) (node (lf 13893198019) (lf 1103512765085892696) (lf 13893198019) (lf 13893198019)) (node (lf 62129856716849) (lf 1071984268219891786) (lf 62129856716849) (lf 62129856716849)) (lf 1116991672963498036))) (node (node (node (lf 10000343173) (lf 123154362826848) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 8265096213702441074752) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1044917586317459468) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 1695879) (lf 1035913683048103964) (lf 1695879) (lf 1695879)) (node (lf 1107989974220161190) (lf 1080990361923141732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 1044939577221431318) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 14563860617) (lf 1080962874132086836) (lf 14563860617) (lf 14563860617)) (node (lf 8338874188302428700867) (lf 1103500666968145956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 8191291208715307974694) (lf 131407143526567) (lf 131407143526567)) (lf 85765799510027)) (node (node (lf 12013887651) (lf 954863182332723254) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 675614713043927048) (lf 121510062301387) (lf 121510062301387)) (lf 974931) (lf 116553870163979))) (node (node (node (lf 1630343) (lf 774704901707366428) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1008911876358930496) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 7231889365801174908940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244321)) (node (node (lf 9731940489) (lf 7084369473998944649260) (lf 9731940489) (lf 9731940489)) (node (lf 532533) (lf 1103496267042521096) (lf 532533) (lf 532533)) (node (lf 6376054863) (lf 855768595756744730) (lf 6376054863) (lf 6376054863)) (lf 3408225)) (node (node (lf 8043492070650799079562) (lf 8486421107193269551156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5839052867) (lf 134705745051690) (lf 5839052867) (lf 5839052867)) (node (lf 136355549880550) (lf 1044949474571059248) (lf 136355549880550) (lf 136355549880550)) (lf 864785695515344940)) (node (node (lf 10847144912193109417990) (lf 8855419040162426601526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898083468) (lf 7674584199774221926408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007221) (lf 105562176667712)))) (node (node (node (node (lf 286739) (lf 112159246434380) (lf 286739) (lf 286739)) (node (lf 127555161342088) (lf 981896874993221690) (lf 127555161342088) (lf 127555161342088)) (node (lf 16040714439) (lf 7674755336560062316552) (lf 16040714439) (lf 16040714439)) (lf 136905708437736)) (node (node (lf 112710479126669) (lf 819740897981153308) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 1008922871206690900) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1044953870201716748) (lf 66526963769431) (lf 66526963769431)) (lf 3227961)) (node (node (lf 1220629) (lf 981879282807259180) (lf 1220629) (lf 1220629)) (node (lf 105015575691422) (lf 1103500665894404116) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709958062288) (lf 127556100014112) (lf 123709958062288) (lf 123709958062288)) (lf 3482023)) (node (node (lf 6375612447) (lf 8486511179185817124916) (lf 6375612447) (lf 6375612447)) (node (lf 1477229061658427460) (lf 1103496271203270726) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 7449927759) (lf 8191291225207982391364) (lf 7449927759) (lf 7449927759)) (lf 98961818288139))) (node (node (node (lf 1597603) (lf 119852807929867) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1035951066443415610) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670284) (lf 7231790286609372577804) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3514795)) (node (node (lf 647215) (lf 7822284264148849655836) (lf 647215) (lf 647215)) (node (lf 3691405335) (lf 1080987063388209238) (lf 3691405335) (lf 3691405335)) (node (lf 1558295504352788506) (lf 7969741119849947774998) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195211)) (node (node (lf 117110136348821) (lf 819754094939258932) (lf 117110136348821) (lf 117110136348821)) (node (lf 1597507) (lf 134703462531104) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7305766428382346068006) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 1116992771199549494) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 1044957173300052048) (lf 202317723467824) (lf 202317723467824)) (lf 954863185621057590))) (node (node (node (lf 13221601413) (lf 1080987064931844192) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 9150539929242110165056) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 7453178237092054122508) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 7600842271574581133446) (lf 810742494819418156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8120623157) (lf 1103463281693196296) (lf 8120623157) (lf 8120623157)) (node (lf 14832804045) (lf 7969876227838769135638) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 14496743572) (lf 864790090273521716) (lf 14496743572) (lf 14496743572)) (node (lf 6778691653) (lf 1103478676869480486) (lf 6778691653) (lf 6778691653)) (node (lf 131407143297191) (lf 1044957170481479718) (lf 131407143297191) (lf 131407143297191)) (lf 85770967367708)) (node (node (lf 55528894341157) (lf 8486457137089800208438) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (lf 2007267) (lf 123154362794042))) (node (node (node (lf 1187977) (lf 8264916049926136627228) (lf 1187977) (lf 1187977)) (node (lf 11216124835161333678096) (lf 1035933474257403968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775721043) (lf 8191120057635816423436) (lf 52232775721043) (lf 52232775721043)) (lf 3211559)) (node (node (lf 14026940553) (lf 819749696892747820) (lf 14026940553) (lf 14026940553)) (node (lf 434205) (lf 1103512759717183496) (lf 434205) (lf 434205)) (node (lf 123160269373598) (lf 7674638252865355120666) (lf 123160269373598) (lf 123160269373598)) (lf 3375461)) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (node (lf 127007486173379) (lf 1103496269726875696) (lf 127007486173379) (lf 127007486173379)) (node (lf 15235375275) (lf 7969876249829001691198) (lf 15235375275) (lf 15235375275)) (lf 1008900883591462956)) (node (node (lf 12282355879) (lf 8855446061760190873654) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 7674593206973476683784) (lf 6376005711) (lf 6376005711)) (lf 8121147479) (lf 1008911876090232839)))) (node (node (node (node (lf 1138821) (lf 1117004867103031372) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 116554944118842) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192783) (lf 1044949471886704648) (lf 62128917192783) (lf 62128917192783)) (lf 2007277)) (node (node (lf 112711552835717) (lf 9150404801462079504412) (lf 112711552835717) (lf 112711552835717)) (node (lf 819754100241744018) (lf 8265123246295321624660) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901717) (lf 1044949472692011028) (lf 8120901717) (lf 8120901717)) (lf 3162431)) (node (node (lf 10537312403) (lf 1116987273641639980) (lf 10537312403) (lf 10537312403)) (node (lf 4362592289) (lf 1103478675795738646) (lf 4362592289) (lf 4362592289)) (node (lf 1892579) (lf 972886377069330464) (lf 1892579) (lf 1892579)) (lf 3424627)) (node (node (lf 4228112407) (lf 1080962874132430900) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1103512763877933126) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 7969930297422576746566) (lf 16175194319) (lf 16175194319)) (lf 98962757812235))) (node (node (node (lf 2483101701) (lf 126452897726550) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 1117024657037197370) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670224) (lf 7969660049559096819724) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3260681)) (node (node (lf 1302673) (lf 8486367050803601473564) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1117024657037197398) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 7305676347593705472022) (lf 120410684874907) (lf 120410684874907)) (lf 3391821)) (node (node (lf 10256777031044682629126) (lf 864790088797077556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 16443572256) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 8781505954281794551846) (lf 131407277777123) (lf 131407277777123)) (lf 3441023)) (node (node (lf 2617548835) (lf 8043645207327418089526) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 6051162634893771505672) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721) (lf 1035927978913873974))) (node (node (node (lf 1105927) (lf 131950455947364) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 1035933474257289280) (lf 12819243183) (lf 12819243183)) (node (lf 12544182333624451366932) (lf 765688905285763084) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277079)) (node (node (lf 3288473613) (lf 810742496698466348) (lf 3288473613) (lf 3288473613)) (node (lf 171531867521078) (lf 1103472077786349576) (lf 171531867521078) (lf 171531867521078)) (node (lf 1826911) (lf 7969885235038023893014) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 1269787) (lf 8486367063997741006900) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 1103496269055787046) (lf 117111747289221) (lf 117111747289221)) (node (lf 8781695141208057757862) (lf 7231979457584931782704) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1035913685531148316)) (node (node (lf 99517413499043) (lf 1008906378532274230) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323533) (lf 693629111553441800) (lf 130306155323533) (lf 130306155323533)) (lf 2023635) (lf 126450682773515))) (node (node (node (lf 352267) (lf 6715425576528734748700) (lf 352267) (lf 352267)) (node (lf 11879686289) (lf 9150620994035402981440) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 7969849200743446724620) (lf 52232641470535) (lf 52232641470535)) (lf 3326247)) (node (node (lf 1543675923) (lf 94563771826220) (lf 1543675923) (lf 1543675923)) (node (lf 4362592315) (lf 1103473177566429196) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 7969876230037792391194) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 86322065875085) (lf 9150539922645040398388) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250566) (lf 1103512762401538096) (lf 126457663250566) (lf 126457663250566)) (node (lf 129757540335786) (lf 8191246185913173721150) (lf 129757540335786) (lf 129757540335786)) (lf 819754091852234759)) (node (node (lf 11208532105) (lf 8855473083357955145782) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 7674701293364533772296) (lf 7449731147) (lf 7449731147)) (lf 974903) (lf 105562176782400)))) (node (node (node (node (lf 1204359) (lf 1008922873824018516) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 123151745466426) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 5534689831825006821388) (lf 53331750395921) (lf 53331750395921)) (lf 7449862207)) (node (node (lf 7527046280383705464964) (lf 85767678803996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 9150593983432754987092) (lf 3557072917) (lf 3557072917)) (node (lf 16711885013) (lf 855766396733489174) (lf 16711885013) (lf 16711885013)) (lf 3227975)) (node (node (lf 10537312389) (lf 9150666019036560490540) (lf 10537312389) (lf 10537312389)) (node (lf 532529) (lf 1103496267982045206) (lf 532529) (lf 532529)) (node (lf 1859747) (lf 7969849213937586257956) (lf 1859747) (lf 1859747)) (lf 3375481)) (node (node (lf 12819095707) (lf 9150666023434607001652) (lf 12819095707) (lf 12819095707)) (node (lf 12175256455500754599946) (lf 134705745363024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 1044953874094030918) (lf 16040911055) (lf 16040911055)) (lf 1080962875676033076))) (node (node (node (lf 4630618117) (lf 136347495612427) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 918839883811356736) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 6272568601973985820684) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 1433739) (lf 85768618557468) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 1080983764853358682) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 7305766419586253045782) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178833)) (node (node (lf 12282224791) (lf 981883680853540916) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 1103489671851704356) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 7674737338654227218470) (lf 131407277777063) (lf 131407277777063)) (lf 126452897726475)) (node (node (lf 11208532131) (lf 8855301946572114755638) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920104460) (lf 7674476113383164837896) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1085498367919587504) (lf 105562176487482))) (node (node (node (lf 581639) (lf 1080990361923141643) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 981890278594658368) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 7231862344203410636812) (lf 121510599237829) (lf 121510599237829)) (lf 3244315)) (node (node (lf 5435957257) (lf 8486313016404165951532) (lf 5435957257) (lf 5435957257)) (node (lf 532539) (lf 1103486371437723656) (lf 532539) (lf 532539)) (node (lf 6510338135) (lf 8191291199919214952470) (lf 6510338135) (lf 6510338135)) (lf 3473755)) (node (node (lf 87421711769747) (lf 918833285802065972) (lf 87421711769747) (lf 87421711769747)) (node (lf 116561454579844) (lf 1103489672254357546) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803303) (lf 7969885249331675054128) (lf 136905372803303) (lf 136905372803303)) (lf 810742500255236140)) (node (node (lf 810742502000967812) (lf 1116992771199778870) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8117504253868195217548) (lf 891787497707929608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1728691) (lf 136347495383051))) (node (node (node (lf 1400971) (lf 7822230220953321111580) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 1008918473160179788) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 1044942875085275148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867)) (node (node (lf 10134659219) (lf 1035922479140782124) (lf 10134659219) (lf 10134659219)) (node (lf 96111964126363120197550110) (lf 1103490769752735756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 909818389160312864) (lf 53332287299617) (lf 53332287299617)) (lf 3457383)) (node (node (lf 120956816408724) (lf 1035926877187522612) (lf 120956816408724) (lf 120956816408724)) (node (lf 4765294601) (lf 134705745215550) (lf 4765294601) (lf 4765294601)) (node (lf 1941677) (lf 1044949475510583358) (lf 1941677) (lf 1941677)) (lf 98959939239947)) (node (node (lf 15637733513) (lf 954868679756480570) (lf 15637733513) (lf 15637733513)) (node (lf 14027448523) (lf 7674728314962298044424) (lf 14027448523) (lf 14027448523)) (lf 16712130791) (lf 1035933474257109003))))) (node (node (node (node (node (lf 155659) (lf 1116998268757737483) (lf 155659) (lf 155659)) (node (lf 96768164659336) (lf 1035933474257109050) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 7969885227341442498568) (lf 14966972619) (lf 14966972619)) (lf 206716307161176)) (node (node (lf 81000834017446539126980612) (lf 8486313007608072929308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1117004865827799116) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 8191264172823892541452) (lf 5973401685) (lf 5973401685)) (lf 3309873)) (node (node (lf 12013756563) (lf 8855301941074556616748) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550622) (lf 1103489670777962516) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714764496) (lf 936853181466918944) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408241)) (node (node (lf 2214846491) (lf 8855419039062914973748) (lf 2214846491) (lf 2214846491)) (node (lf 5436383241) (lf 134705745264708) (lf 5436383241) (lf 5436383241)) (node (lf 7584211047) (lf 7969885260326791331908) (lf 7584211047) (lf 7584211047)) (lf 954862086109429812))) (node (node (node (lf 1597579) (lf 1117009264881107028) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1035947767908483130) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 6272559594774731063308) (lf 132506252353741) (lf 132506252353741)) (lf 3318163)) (node (node (lf 253963) (lf 1080949679992553500) (lf 253963) (lf 253963)) (node (lf 134152566636692) (lf 1080983764853276758) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558297154224275530) (lf 7010510428015306260502) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457353)) (node (node (lf 14295670933) (lf 819754093999734836) (lf 14295670933) (lf 14295670933)) (node (lf 1581246) (lf 134701180551200) (lf 1581246) (lf 1581246)) (node (lf 195719848296484) (lf 1044957170347261988) (lf 195719848296484) (lf 195719848296484)) (lf 3506553)) (node (node (lf 999903581552459926) (lf 1008906378532044854) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14698537163) (lf 134705745477726) (lf 14698537163) (lf 14698537163)) (node (lf 202317723713616) (lf 8191327260602071187536) (lf 202317723713616) (lf 202317723713616)) (lf 100064618299446))) (node (node (node (lf 13221568645) (lf 123152013983755) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 954868680830386240) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 8781325796003048243212) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 1433759) (lf 1116978477548732444) (lf 1433759) (lf 1433759)) (node (lf 1107986125593821334) (lf 1117019159478976612) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 8781505945485701529622) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 14563844233) (lf 1116991671687921716) (lf 14563844233) (lf 14563844233)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 1044949473899970598) (lf 127008828350631) (lf 127008828350631)) (lf 864776899422322716)) (node (node (lf 15235113123) (lf 8043735279319965663286) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 6124994647185017716744) (lf 130306155323595) (lf 130306155323595)) (lf 811091) (lf 9060401210))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 8486511185782886891584) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 7305676342096147333132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277089)) (node (node (lf 11879456909) (lf 7822239236948668891180) (lf 11879456909) (lf 11879456909)) (node (lf 532525) (lf 1103500665089097736) (lf 532525) (lf 532525)) (node (lf 123710025195727) (lf 936833390257373210) (lf 123710025195727) (lf 123710025195727)) (lf 3440993)) (node (node (lf 981871590655615114) (lf 8855355988668131672116) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6912860231) (lf 1103486374122078256) (lf 6912860231) (lf 6912860231)) (node (lf 16040878283) (lf 1044953872617635888) (lf 16040878283) (lf 16040878283)) (lf 864785690750451723)) (node (node (lf 88859811120685952352403462) (lf 9150566945342316298294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 105558888153099)))) (node (node (node (node (lf 548899) (lf 112159246549068) (lf 548899) (lf 548899)) (node (lf 127555161325704) (lf 1035940071326974010) (lf 127555161325704) (lf 127555161325704)) (node (lf 16040845519) (lf 8191264170624869285896) (lf 16040845519) (lf 16040845519)) (lf 136905708437720)) (node (node (lf 112711552868493) (lf 7084369465202851627036) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 116554944135252) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 8781650055176219508748) (lf 8120901719) (lf 8120901719)) (lf 3277113)) (node (node (lf 46732801187861) (lf 94564711579692) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 134705744871444) (lf 1581121) (lf 1581121)) (node (lf 123709823844560) (lf 891820483057057824) (lf 123709823844560) (lf 123709823844560)) (lf 3506545)) (node (node (lf 2080595991) (lf 8855446060660679245876) (lf 2080595991) (lf 2080595991)) (node (lf 1477229060987322376) (lf 1103500669249847366) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 7449927727) (lf 1044949475913236548) (lf 7449927727) (lf 7449927727)) (lf 1008905281637974068))) (node (node (node (lf 7158066364012550996100) (lf 123154362794070) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1080987063388209210) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 7305577262904345001996) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 864776896133988380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228309031) (lf 1117015860944044118) (lf 4228309031) (lf 4228309031)) (node (lf 12765570287405265141786) (lf 8191102048734865047574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293515)) (node (node (lf 7822230220957683957892) (lf 8486322028001467220020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4765294659) (lf 134704133701664) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7969849215037097885734) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359103)) (node (node (lf 87046201075363972919820304) (lf 7527136373262611120182) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921925) (lf 5534653800828964536328) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192074449) (lf 8781650092559614853200) (lf 132507192074449) (lf 132507192074449)) (lf 100064618528822))) (node (node (node (lf 13221666949) (lf 1117015861950873696) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 981890277923536960) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 8191048000041778364428) (lf 48933972254741) (lf 48933972254741)) (lf 3162391)) (node (node (lf 1187857) (lf 7084360466799689891884) (lf 1187857) (lf 1187857)) (node (lf 8120705079) (lf 1103464381204840456) (lf 8120705079) (lf 8120705079)) (node (lf 14832803997) (lf 8191237156723686408214) (lf 14832803997) (lf 14832803997)) (lf 3408215)) (node (node (lf 118757323341960) (lf 8043645206227906461748) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042086981) (lf 1103486373450989606) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7969930282029413957674) (lf 135805189808295) (lf 135805189808295)) (lf 1008892087498440732)) (node (node (lf 10773132750418740527108) (lf 8855392018564662329398) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121510062301381) (lf 7305586267904576503816) (lf 121510062301381) (lf 121510062301381)) (lf 2007251) (lf 6711361547))) (node (node (node (lf 1138699) (lf 774704904525938716) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 1080969471202197568) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 8781415867995595816972) (lf 52232775721031) (lf 52232775721031)) (lf 3227943)) (node (node (lf 14027202705) (lf 9150404810258172526636) (lf 14027202705) (lf 14027202705)) (node (lf 368669) (lf 1103463281961631756) (lf 368669) (lf 368669)) (node (lf 1008928926708908190) (lf 7674701303260138422298) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391845)) (node (node (lf 18143888236557) (lf 954862083760619572) (lf 18143888236557) (lf 18143888236557)) (node (lf 113263053914246) (lf 1103500667773452336) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857723248842) (lf 1044942878440718398) (lf 130857723248842) (lf 130857723248842)) (lf 1035922481355735084)) (node (node (lf 15503646887) (lf 9150593966940080570422) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 7674611221371986198536) (lf 7449747535) (lf 7449747535)) (lf 8121147447) (lf 1008911878707740736)))) (node (node (node (node (lf 1204357) (lf 116557292945492) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 1035944469373550650) (lf 11745468587) (lf 11745468587)) (node (lf 6510223437) (lf 8191327221019652587528) (lf 6510223437) (lf 6510223437)) (lf 2007261)) (node (node (lf 112711552966797) (lf 864776894657544220) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 981901273710936148) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1044957169273520148) (lf 8120967257) (lf 8120967257)) (lf 3244351)) (node (node (lf 12147925139) (lf 9150593961442522431532) (lf 12147925139) (lf 12147925139)) (node (lf 4362592305) (lf 1103486372377247766) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 999907975236206624) (lf 15504007363) (lf 15504007363)) (lf 3473779)) (node (node (lf 6375596055) (lf 1116991671688265780) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 1103496271471706186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 8191291226307494019142) (lf 16175194287) (lf 16175194287)) (lf 98965375451188))) (node (node (node (lf 4630585349) (lf 126450683002891) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 7822338327135587500096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653840) (lf 8191020978444014092300) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3293449)) (node (node (lf 1433745) (lf 9150449837458353291292) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 1008926170010091610) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 7010555464011580047382) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440973)) (node (node (lf 10256777044239291965446) (lf 918833285130829876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 1103473179177041956) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 7305793449980110340134) (lf 128108608643271) (lf 128108608643271)) (lf 3473791)) (node (node (lf 2885984291) (lf 8265006136212335362102) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 6124949611188743929864) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507057660081) (lf 1080963975187660854))) (node (node (node (lf 73735) (lf 131948912345099) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 1080969471202082880) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 882782497342226444) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293463)) (node (node (lf 5435957261) (lf 8043591158634331406380) (lf 5435957261) (lf 5435957261)) (node (lf 171531867521076) (lf 1103473177297993736) (lf 171531867521076) (lf 171531867521076)) (node (lf 53332690034775) (lf 8191246163922941165590) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 50031738724379) (lf 8855301945472603127860) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561924366530) (lf 1103500667102363686) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076843046387410583718) (lf 7305766433879904206896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1116978478555529244)) (node (node (lf 12148121765) (lf 100062269718582) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 6272586614173472079880) (lf 121509793800333) (lf 121509793800333)) (lf 2023603) (lf 126453166161978))) (node (node (node (lf 614411) (lf 810733698726395932) (lf 614411) (lf 614411)) (node (lf 16174686381) (lf 9150666030031676768320) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 8191210129628363997196) (lf 52232641470487) (lf 52232641470487)) (lf 3162411)) (node (node (lf 1812111379) (lf 981879282807029804) (lf 1812111379) (lf 1812111379)) (node (lf 4362592311) (lf 1103478675124649996) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 7969930273233320935450) (lf 53332690018385) (lf 53332690018385)) (lf 3359079)) (node (node (lf 121506572230797) (lf 981883680853770292) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 1103489673596534846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857051963562) (lf 1044943977952362558) (lf 130857051963562) (lf 130857051963562)) (lf 819754097288069172)) (node (node (lf 15637733541) (lf 9150620988537844842550) (lf 15637733541) (lf 15637733541)) (node (lf 6375989319) (lf 7969849198544423469064) (lf 6375989319) (lf 6375989319)) (lf 7986798679) (lf 105559827677195)))) (node (node (node (node (lf 1335431) (lf 116557293060180) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 6711590970) (lf 26941055131685) (lf 26941055131685)) (node (lf 7584096337) (lf 5682263784414951669772) (lf 7584096337) (lf 7584096337)) (lf 210014640652382)) (node (node (lf 7527046286980976582794) (lf 981870486714007580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 1080980466318475348) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950553) (lf 882787994900365334) (lf 16711950553) (lf 16711950553)) (lf 3260743)) (node (node (lf 12147990677) (lf 819754092120686644) (lf 12147990677) (lf 12147990677)) (node (lf 532513) (lf 1103500666028621846) (lf 532513) (lf 532513)) (node (lf 55531981545509) (lf 1044939578160955428) (lf 55531981545509) (lf 55531981545509)) (lf 3408249)) (node (node (lf 14966579355) (lf 864791188308705334) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 1103512764549021776) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 8781623065464292442182) (lf 16040911023) (lf 16040911023)) (lf 1080962874132037643))) (node (node (node (lf 2483200005) (lf 1008926169741606923) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 9150503900445091135552) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 7010438364923710062604) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 1695883) (lf 1080949679992782876) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 1080987063388242016) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 7674701301061115166742) (lf 15101305051) (lf 15101305051)) (lf 3211601)) (node (node (lf 819742003734659206) (lf 1008905279020417076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 1103490771363348516) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 7969885243834116915238) (lf 135805324288199) (lf 135805324288199)) (lf 810733703893778460)) (node (node (lf 11476967587) (lf 9150449851752004452406) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 8190984947447971807240) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1085498367919390896) (lf 105557411708939))) (node (node (node (lf 1122439) (lf 1117019160485757030) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 8486484164185122619456) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 7453232280287582666764) (lf 119311307415701) (lf 119311307415701)) (lf 3277083)) (node (node (lf 3288604689) (lf 8855247897879028072492) (lf 3288604689) (lf 3288604689)) (node (lf 483381) (lf 1103489669972656136) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 1044949472826228758) (lf 53332690001951) (lf 53332690001951)) (lf 3490139)) (node (node (lf 120407194837147) (lf 8043699249423435006004) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284410613892) (lf 1103490771766001706) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145191) (lf 1044946176036126768) (lf 16175145191) (lf 16175145191)) (lf 94567060160556)) (node (node (lf 10846928735012479320070) (lf 8265123229802647207990) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 936823494652723208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1108019663920054450) (lf 918839882200645643))) (node (node (node (lf 1663115) (lf 810733700605444124) (lf 1663115) (lf 1663115)) (node (lf 16174817457) (lf 112156897624140) (lf 16174817457) (lf 16174817457)) (node (lf 103367511405016791359471638) (lf 7453376395475658784780) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178801)) (node (node (lf 10403094675) (lf 1116987273641410604) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 1103496267310956556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 891809487940616224) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3285391)) (node (node (lf 120956816408716) (lf 1080962874132316212) (lf 120956816408716) (lf 120956816408716)) (node (lf 5973352519) (lf 1103490773510832196) (lf 5973352519) (lf 5973352519)) (node (lf 16175177933) (lf 8191327250706466537534) (lf 16175177933) (lf 16175177933)) (lf 98965375107124)) (node (node (lf 11879620745) (lf 105558888153146) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 7969876220142187741192) (lf 14027448519) (lf 14027448519)) (lf 16712130743) (lf 1080969471201902599))))))
set_option maxRecDepth 524288 in
private def p25868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x399606c80571cc93a7e02d8eba9caf03e402c8e569c07133c7014e7987fe39e26fbc07d1bed37662f08dd89b9301946e44dcd81da37321d5c07f0755027603c809c854b17941524dc180c637020f8c06303e1086e03e821a838701f40e144658bc6119209fc061027d026e03c809a813301e404c409f80f2027a235c5e308d5119e2f1846688c7178c23144698bc611a2151c5e505450a9e2f282a68c1b178430646118bc218420b2c07b02c9058e03d816282d301ec0b4437380ca0dca1bac06506e9182e2fe860a9bbf0cf46ef4dbb80c636ea33bc2631d11084e33b82129d3313440be4e659d3201a272ac51b005d38de06d8e548cf3399433c46978b060f6a099c19100b60ad4099467b805a07721b8c01d00560dc232fc0730cbd0dde03283768cbf056c10a867b0cbd19be125805b03223a7c3378e368ce70acc339466f8cde1c6c34b490d89ba2432358c6990d613b6617a88e29daf01c406a82270076020a76ac02b002e0d72769c2df11e13b462078eb49d9f04ec0854ecd816a02e42794e4f9c9e0852765c4ef09ea06c2323c2e1112d02be32380ae9d9303bc1ff80cc9d8f03bc762c401019918e631c80869d87015c7184ec1863606aa75fc0751d0139e60318e788ca7194c0d84ebd86660e7272dce5b015d3aee1228e369d7303bc75b469b8d361ab639586ac9d6f01f412880cc9cbb02bc72e81349d6b018c12980cc9d6710042794eb1880214142774eaf856a19ca756c40f09e53aae15a8e809d530aa41864ea78062021a325c64b015d3a9610f82688c8319040574e399c720782389c72d0e261722751c0db0ce5269617b89a49d43015c01a80689d3f0b6417e4e9d8c661a0a735c0d9047e19ca724c31b04d919ce02b8e6b0dc219cc0ef800d000a3922735c0570c6e195c7354e5b9cb6079274dc2551d1519f6370867c8d471a6435146398c7202ba321c643015d3a6674181aa9d2f18cc31e413381f204ca74ac43f09ae12a2749c19d04aa0c22108c0750421194e32986648cf71bfc33d4e798a820dd270cc07901ce08bc73c46c18bd20c9c1788dbf1c3118a631486c09d230bc4193462d8c5a1b2a36cc72d0db11c8639187208c9319240574de58daa1bac39c46c58e5a1b1233bc6771bca09a2747c4270b7d3a362f984dd0c453a2e0ce830c8e5f1cc43978e189d13100c0664e7381ca39ca717c0b5017638ba727c0af1c9e19e2743c1b90a5a079a742c71b0cdd3a0e33286338e3618ca72ac05b1ca93a0602c80af1cba04e273fc67f04d91a4e39886929cfb0324186463b8e5618ea135ce3304d539ee54d86ec9c87148c2e48e430dd939e602580989cef1cac33c4e5b9cb619ba738c05b1ce118e632087290c7139d606a822704d539ce03c8043013118a605786290c95191632280ae8d3b1c6c34e4e7183720782737c33308f20daa736c03101a238c2343c0590d0d39ae0348003026539a604182691ccf18ec732c72b0d01398e07c86869cc301fc1fe80cc8d0f1a1c05746538e36194a72fc0df064238d272ec6531cb71c6c32246878c8e14fc09946278c4e1a1a327c7290c9d396602c803501b238c603480af1c6218ba722c6ff0cbd1c2e38586208cd739143354e57831e04ca72ac03300d1394e19082689ca31ca4335465b8e56196a727c72b0c85393602d832103be06ac33587290cc1392e0d580af1c6219820b3c07b02cd388e1828e230619195632a86ff0ce1392609980691c8f193c722c7290c5d1936395864c9c871cc43884e418be237ca71fc0590265073e14e803f039d38f631386729c7703840d54e398ce602bc313864882d701ec0b54e378372077a0b5c10102d538d61348e33815e19fc718c7290c8138be02480989c5b0304061830c9c5702d4714c0b706191c2e39b85a90c5718ac3854e278bd218846dfcdbf0c0d389603d816a860f120c3034305860e031c1824e2384aa0caa710c497083e37c270fc49d0c1d18b631687269c3b09fc1954e1b8bd6181a70cc5e90c45385e08f8e138bca384a70ac5f706d211ea709c28b054538460d28e090611383e2ff860e8c1717843054e0d8bd2181a705c5f50c45382606584f09c0f13fc702c6c50e5a1b92701c12102f93806261861a8c1f178430747158e2a1722363c7230d8d37fe2f0855d0bfa18326fec6c30daf1cc436b460b8aba182a6fdc47b1bf31b0c366c7310d9937de12d821a9beb15ec26183a307b537ce30f85a70e5e1cc43824df18c0e37be27f84378e421c8c373442d885a02e421b4ded890e37ae21d84509bd3013c1b04dcf867a373a150c5e50541379e3358de58e5219fa34ac7290d29378e1bf8c0a86df01941b7469f8d3e14fe37f86548a6f0dc429b853f0bbd378605f80c5005d377e032840506dd377620780cc9bb713241f04dd98bfa18426ebc3e9084537562c1861a8c2717843094dd3880210d20eac11703aa00ba6e8c2570b41373e03f84050755372e03f83371b9513b61ff8065066a0dc2274c4ed019213a26e6c3ff0869372e1e183fd075537261ff836e9b8f173c6e2c4d10c35070e0e1821a9b871c7c377c72d0ddd37062a68dba9b7f1c7454dc7310e5d2a465488a9b09122ab2548c48d09262a426dec445088e00ba6ddc1c304b207c26dcc4d7087e129a6dbc48b082e36ca6dac48f092e2942541c419083e2a0a6d9c3690719) (q (ReplayFast.packedGroup 6 0x3db676383269e7b1bfc0b988610f37178479d46ff898e0ee441146dd9046118c2ea860e86c30d843cd88230dba11843a987710b061bfa3cdc3610ea61dc42c183b90dfd1d4e3a982eb0f351d4e36e82ef023e1d4a6f4c1cb05410d8636e836108c205cc43085e11bd23cf27b2c04f06b537a617782eb0ea604b43cd43619bd21b721abc35700360d827afc3c908593d3e31585ac9e9703a404e4f45879a0cdc1ac46dd9e8a208c1dc817310c2178430d8f45104601dc03886dd10220d247af83be8dbb160c7b743b98772212c7a584c90db6204436383491e9d0ee6039807700e21b7479c88410986204420b834907723d7e35b86c71e9f37b441b46dd80ee01c436e86b91e9e21042618811082e0d241dc4f4f8db61b1c248843d08a20d344294f4580e601dc03883bb10823d1426684c71022212c7a3c4171eba1b7435c83bc9e8b11942ea81730c1e21820b9c173091e20da6fac4d90a010eee260844308c905ce0b9871f1c1905ce0b985790db201cc03b83bb10963d2c30d85e31eea3d1a1ddc1730af20eec37fc61b0bca3dda1ddc6d90d6a01cc03b83ba82e71b6435a807300ee05cc7a5884b07773d147af417390a6217436c86b50dde3de42f4860500ee01c41dd884b02e6208c7a7846908ca0d1c24186ff0a42181c40885110e4a15ec3158565083e169c2c2856f079a0f0c645417390a61b6435a8f790bd201cc03b84931e723d0c30388411eda204439383a30ee21ba47bf83471bea3dec208875309fe140c26a81731eca12da7bfc6c50dde14842e384508777214c42e86b51ef201dc0388f7f10220eec411834f077d0eee36c86b500ee01c47a78469068e10641dd4f7f90a61b643778f7900e601dc2bd8f7f10463d3c23483470a4220dc28885c7095e21041d185750ade12dc12e84e70b4112be27184ae9eff214c1a68837091210ec36284509efb110c2344f7b812e060a7bccf790fab1d4c17187d49ef3047c7bbc79b05be1f527bac7d5097e0b7c3cd8f738bca186a7b8c57d1edf1dc47b6c2e10fa93dae2298f698d961c9c3034f6789860e8c25b4f658872114c41b8f638d8a13747b0c6e509fd3d7e4208f5d89b212aa7a7c07300ee10e42218f4e9eb7096c1844f598e3e181a7abc1d71e2504ae09584689eab124c229810d03053d4e22184b69ea3172c30d4f4f895a2102152c12d05493d3609084649e9701cc03b84bf098e3d1a7a4c27b06553d1e4208f3910453d1603b80710986204420b83bc9e8701dc0388f3e9e8309cc1924f3f88360ef279ec7711e7715f430d42db85120be416d4f39887a12b2350c25b1d151a7602d86a10d3a38f4322800903c13cde03b83f50c813cd626184bc8e2f1bf438846638356198c041469f80b211e438b869f02713cce28a856e9e63132c0c14f2f8086026a796c58307c53cae1588e3e9e530a042d8820a835b020c33181ac9e4f041c0b14f258636062c732445f809e117a72ac40d0689152628e8e548a87150c2a485de9e47133c30d4f2186820cfc2ef4e4f80ea091c16c8e4e9e3f0ad4099865503bd3c7615a80f51d3e3c6e32a8e3e9e330ffc1bb4f17836a3a8433581de9e2b10341bb4f1385160a82788c3ed0c813c3e03081a101993c362bd85749e170acc71f4ec9848a06e403a805b0c8a3a147644f09855e3a7a783c0b5061116de2db861a9e0b160411b4ec784aa06947634ddd834a3772781c5a11e0314542ba45958b2a033277fc0fd027d3bf61ff83749df700cc03446778342018433b4ef9835a0214331c63b0cc53bde01f829d02213bd619c835c9de7102c1bb4ddd84c63772778c40b06e93bbe1598e570caa0792741ce8303593bb6205836e9d4f3a9c74f4eeb8566395a774c3b501093b9e09a80118a7e0042772c5b50c353b8e19a836e9dc300b41ad4edf8bc2186a76ec47902713b6e13185a09d93077c154830288bf117c1ae4ebd855204fa75dc57d04653a9e338868f05a53a6674f86551cad3a1e36a85c89cdf193c72b4e6b81d20f4c04e4e69866a0d7272dc57d0469396674c809c842701d410f81b704250ce619d83390bbd391e0348e471cad39360188e649c931ba427f4de3847e378a398c0d50076089c3984e399c7a18dc03442c99d0a3a7a161c2c30bae0b226f1c0df1c99084e11e82128cf7006c33d473180e239a231cc0710c711cb602d8e388e57016c72d453780ca14da394c1891cb1075609181d48e470904724471b80ee3af238cc05d1d0d1c5e1f98e6e8e2b0194764470d831239aa381c0711d4d1c061c58de280d3015c03441df80b6077a043c071010d056e039815a810701c4041439980ee0e621b5c05d06d5078e02d81e283cf016c0f341e180b607820f2c05b03c904e602c8138826b016409a413780b204da1cbc077072d0e6e03b839a810b01c4042408980e2022237fc41b076d085603a8214873b01dc1ce46fb8e461c52378c7230df51b4639186d08dd71c8c37846b58e5a1ad2346c71b0d19190639486408d571ca435546e98dd61ba236fc6eb0dbd1b5637586d48d971bac36546bb8dd61aea354c6eb0d511bf638686fc8d731c3435c46a78e1a1a9a379c70d0de5189639886248def1cc437b46998d321c0a370c6e10e011a4637086908d1f1bfc34746678dfe199a334c72b0cd1172638c85c88e231c5c2e446258e221722008c6250021) (ReplayFast.packedGroup 6 0x115c49f84dd1d1a1ccc39c86c50db21ba43a184610c3514ae18f875488c3133c26884c5127224dc1e3893c88af175c0ea82a305120b94174887705ce23342fe87fd0bce172c24f84cb0fa6186c28784d50b0210443eb89448513175c0ea82a3126a115c1448a0288af0bac47882ed112e17fc4cf828513fe17f43fe85e70b961374230861f0e661ce436286d90dd2115c30d85810b06282439f89fa88c327fc26e85e70ba6172c2c28587141216042b7861b072a133c26289fd140210ec2428db90db61b4429586fa88af133c26884c513fa27ec50083c7887612142288db9075e13fa144c5d703aa0a8c49a82eb11e20bb444b85fd0ffa172c265861b0b02115a0eac5e7021a075414484610e160f1c17682e5112e27fc50481210b0e27f4461877b1405230e43884dd0d86226e54d861e8ef7075414484610e160f1c17284579412161c17688970bce127c26587d30a1e13542088df2878f1c2c1e3828908c2075408685ff0bce172c49d891f128a24d417b858705ce0ba431088cd10ee1ccc09086c5127221c421d893f08ae132c30d8583126e0d3c4a0470b878e0a24230810d0bfe172c385893b123e24d417b82e705d2233443b85810242186c49c84cb0faa24fa385c28908c2075408685ff0bce172c17682eb05ca225c478899f13fe04842c0828513fa186c21d84c50996280450184d710e212143618a9b0d9a189430f852b8a5611ea230c289078e075408685ff0bce1184090832706560bc41328255061a06943e9870b04f61dec44d88c311fb24fc17588f8913723d4175893a8ef724e417588f28e171c2c5118a19118628ba230c28903aa04342f3846105da0bac44e88650ef6228426e88c31136127430988fd0ac6229a47ec587083e37ca3bdc5ff0ef5118614483c7021a17fc49d887705de23342308939118624fc3bdc3270656095413c827b061a03240d2877b1127127c309477b8c12142428684c9086111861e3828912761dfc3bd81d50bce172c24e8a11127e1374230861b0e8716042c189450e7e24da230c93b127e137426084cd08c213a449b894109160d2c6c8473f8b0e287a144c3c703aa17fc2f382e305be0b8444988fd02421274431874310fe21d439f82f9051228444418e8d0e66285c2608881087e1c4c2898884943f106c6f94a178b963cea508c4c71edd283e763850e91fb07541e3889305c20b7c17188fd10a6218a47ec1d5078e224c08685ff064e0cac12a830d034a1f4c16f82e105e209cc46c88d50faa234a385c5870e15224e17082df05c60b7408685ff0bce172c467892110f2253417c812112961f544a8849f0996186c284850f0b02135420889570faf161c6f943c783aa17fc2f385d71046049c15081cb0fae224c16e82e3115a223c457828908760f1c45948939126225c17381d710c9224e17482ef03ae23c2435c4dd1c29212e44d82e913f91f5e2eb82a1024e075408685e70fae0bbc171884b10d6224c47a88c39d221f52449c5e703aa049c2eb82a10fae0bbc171884b10d6072c195810d04ca09ec74887d5143e224c45248b5856232b2452c5130a45224e37a86ef0d961c1c4388a23110f161c2d4487188761214229486b8396284447984dd142a144c29186ed15363a3430f82f10b0e0c9413d8a189097175c15087d705c60bbc0eb88f9093e184c41bc20106551f5e2eb82a10396049c41181d5021a17fc2f3832706560bc412a830d034220dc42582e110d621c445c889308760a243eb487185c20bc43ea81d710d121ae0eb886a90c3144c2c385230a62217637b86ec9097227444d87d5114120de24f88370c251f5621d87d490831ccc28986ef0a451f5e46183c78a26390a0eac5ff0bfa175c1e382dd05c60b843eb8823054221c40ea88b48eab121426e8e8d0a0208c6374873883ab1d443aa83270656095413d8231061a032476d81d48faf0b7c17182dd021a25544be8887125e048417c8327065625c412a843b061a06943e9898d0fab121474684530e6b1b1c39a47d3893e1ae62658508878f17f435c894305da0b9445283c7140d1ae62fe884b024e285a1e3c7d30bfa288408685e702420c9c50b82f10876114c36486c30d722a6c1e386228fa717f43e987d7090621043ea8943145a0bb417288a5140e132c7b747fd90ba285c24e87fc90bb212c4a182eb05ca23f4503885384e60caa425c5d705462104510843b0bfe26ac08684530d921b0c35c8a9b078e382c17882f7064e281a1e3ca210b96175426a84e309ba289c51684bf096e186c1ca850b08220f1c5078349076d210651085d70ea6121c50b483784060542411c11f054520462678f4c8fab120c5108485142e1ff409381210fa91ff62ea846506c2133c3eac94305da22923a9c12705450d862eb82a283ab08a40ea851b0ae105ce3ea83610ea621040b988610ffa127c42547fd890605cc430807300ee13647ae86db0db21b1c36886e509fe12744118837087a37b42f9837908f51dc622184628ea713140b988610bc23dc430d473d89320eea37fc5790c351b7620785a087730cf41bb436180e601dc03886ff10960d841dc8823099a13044088f4710810d861b0817310c21b7437f884b0ea61dc41b0817310c21784248861b0b061604408842d10a621741a584191b151bfe39e806f0dfe3cf43b882e70ffa3dbe28785090656))) (q (ReplayFast.packedGroup 6 0x39c61228e709fd7089c1354fe998160dec6014fe78b02186a7f2c1890361202e2f1835c87630ec4405834b103d3f8e68783811a213f867418ea09fb736641c58d9c9fa717946e24df98eae06a440245598d5a19b22aac5590ba615526a0c5e90c3d305e1d1856e9443160c04b83e48f5b063c510479d839a149a2aecd41182e120c3d685610ac615743c9849d0f3a107c40e882f108a3f4c42448258a26385429086ef0d9d1e76010801306ba01940318061104a215442d8839069a0da466482b31a6d1e4e7ed87b08abb305c24e8d410ac21824241806300c20b1c2ae82830f2620744178845109210ec7f14793982e12743d68d410ac61584241841f104a215442d88391fc237e41a685130dea0a74292455d982e12746a0860909061eb403180611b2e0b1c3c787870f160a0c20f843b0f3a15743c987991fc7144c7434fd3869a10ec7e98e149fc3018402f86cb1fb321c408681489a831eb47ec8d409fbf144c2904df9909a216c41c843b1c2a37e44384fdd89863dca7edc41f0f6d3536010801306b93506032805f1b42306e1c08c1a982f35043d6806500be3f6460b83811b3535063d68fd90c1e17fc6a0838b1a9935063d7837f1a81365e2ff8fd09a9b0194030805f182e2f4c2398c088f5b1eb430787ad1fb2031405985fd0bfe184c2b184351b2e35343da4fd9818a03042784fc983ce195409c4e01818a02cc2178e011b5f031405984350afe10ba6cbc529018a030c059806500c610d42d08d451b2e14b46d747ad8f5a031406080b300ca017c0108013093a13c42b184351826365c1ae837d1b19353603180611f911eb624e84831fae34c46a687ad0f6935366988fd70182031427884830186018c0308d411fb20c2c6618fdb0bf20da46a64fdb85ee1fea7ecc0c1018a13c46a084830c1a17f47ec83269a9b030406284f100c620bc41a84ff0dc62a6c30f852d1a993f661788fdb06d23f644174fdb9fb221226a0c06500c6018466b82b31a813f662f38e498c46392439c4fd78bfe18327eac4c50c353f4e6fc84509fa3018c030828b058d1eb63d887af1f9a1eb27e7c34d1a6d3d867d28f609d0f17dc7438e149f9b10ec70a84ff0d9a1b8a7e5c06500c6017c01080131a7a2fb41be835d1a713f266a282b319b93f1e2b5856d0aa13f1618b826c9f8708fc3964fc1836a3efe12681e088cf006c0108027005a36f42334fbd9bc20dda7ddc3370755392e0c583191c9512c62588e248d5f0e642c886e10d5d3ee60c780f902713ede0ca80f51e553ed605980b1066e013c0174fb3848a079a7d8c105027d37562f28dd49f5f05fc79880ff1c49052e030805f02953eb6222835a9f57132c2854fa9869614827d3c5230b8e114a7d2c4911f470d347bf4fa18e0e16b27cfc17f02fa012404e4f9d87460f8a253c4d9094d3e6e2c1809704693e6624d83ba9e0301fc03e8f009f2f0c9413285a89f2b1bac3844f9380f201ec0bd4f918d9a11f2659ccc7055e32ca69ac2b31a693e3e20c85a69a6317f43064cc399860acc6984f8d882e13fa7c5c49f0c1d188654d86209eef01fc03c8027002a15ec7bb4f89869e14822e4c5c91f0f1b2c2284f8589a20f827c1c5750aee15e42d04f818b2616f27bdc34d08a13de605e80bb061a0c9a7bbc35d07c53dd621e84529ee337e42294f6f806201a229ac5350bbd3d362c082349e8f1bcc2904f3d83ae08da74dc1ff0655397621a83e09c87008c00a85e50bc604ba6c8ccf11a1205bc63a4cad80f201ec265817e945f013404e41c5838a071c2ef4a2780ea08f4324469b87e20ccc1b5869b0739288e1fa83330a5a0daa510c0f90e7d287e03b83f30c81286609182a6942f06740b14a0f8be218824fdc40d06e924ee2dc88fd87fe10c2461c2510452203e0df821a8e5f1cbc38e43b186920d3440743af87620ebc616489b8c561c92443c54d03e1020e74b80828ffb01f412d80cc8faf15ec2b8477b81ea03e460f475f820e389239fc0591cb919e6028802e842308f4134867904211c2e2d2826c8df7066c080813e877310141dc43c7833a096c181428981ce027213dc4d11ef507562eb85ff03aa0a8c13d82df05c20a241e3875f10a623621e3c2e105be0b8c16e85d70546172c43c88cf12a2132c79d42898bfe07542eb82a304f60b7417182df05c217f42f385cb051225544a688791242233c26e82f91d1a1ccc39c86c50db21ba41e3861b0b02160c4ab873f12910f1e26784d1098a252c4a483c7129d0a2617082df05c6214c37d886284f70a2413d870a851317fc0ea82890ebe175c151827b127d1d7e24f814d064e0cac0d0874384aa0c32385c2890bae0754151885305d60bb43af876311fa219424f84cb0fa611861938a0f065509ee14481d50bfe09ec17682eb08c2219437dc3270656095418680b5033a06840be817b02921344021809c88c3214c1444457881e374213dc2890bfa07543fe85d70546179c49d84dd08ae118443b82ef119a1c2c192827b0df62514382858711351c2e43b82ef119a0bc474687370c560cac37dc26504f6221c4a2446189ba0c9c1788e8d0e661ce436286d90dd2118222bc5d703aa0a8c49d84dd051217f43fe85ff0bce172c30d8743119a0bbc43b832706563a6c0be42898bfa07543fe85d7054617fc2f385cb05120b9c17482e5119a21dc49d891f05ee) (q (ReplayFast.packedGroup 6 0x387a71ac2431c6943c6090846aa1df15fc76f50ed85d62412854c4d9215143ae17b8e8ca0ff41fc53550e98092039c04c4a6389c6136455749e793ce298a873c95505ce2372437c2ed10dd4396267812108d1370e6e18606a1c7138c5554f658982110c7b24a1189362842870c2cb11dd3d9623183bb066e3d926f7cdef1c19437e17388d29f0f3e1c37a50afa15e181a7bdc4911ef5436617290d8a1bb0cdc83750d3a1a6254286dc34f1efd43661758908a1af0bac48150d585ce2382869c2e711b143461728a6aa19f0b94538504f8992413a43ec8d305de21f2860d0c10de943361778884a197137430f45f9850a17e4312432584fe0c92839c6e90daa1b2c2f9843b09ba41ca864c601058d431e2ff9096a18b0b4445950b38bae183284bc5630c1921a6175886890df0bac437508ba11625d48598a4ca117425c845507f859627ba445d0c520fe222a862c2e905da2562861c0e901354306365845893870b2c4e150bf841e3cbc11c50bd85a228f285dc2770b8142e65608485156542de1a78deaa16b35e46b983791ad942ce16589d093cf0b2c4f3505780c2415a3becc4b18a2187462747418e820bb416f87448e831d04171877ca163123c30350af8e3e1b646dc50ad87fa10d2855c0c9061510de28084370c0d42a626e8aa4825713341aa812aa14f0b344f950a5893a118a851c805059a1ea2850c84d09ba20e284fc2df141142760ce8308a1330b9484c509b927e0b744a84a1b85be286a84cc2df1415425e16882cd136142561728a4aa0930b4482449b5859a26d2849c2730471424621d8a4ea11f043413d508d859e2552845c94b059e249282ad05512a54206840895092530b3c494508989c625e27aac4d10e3e1b147aa488185c62202843c6cb0de942162c38e26a1070b445245081859e24aa83fc2e5116d0c4e18985a8a0fb10f483dd05d08a541e638385a6a0ef17c42c3861e84530834114820aa0eb17f42a84a8b89b21374545507388a211ec6fec37909fd129e2538dfd08a141c61a68f7f0e3d41be028835ca0db1b5c371506ba0760542834c2cb0f71419e83382df05ca27f2833c93905ba252a832c48f1c4d418e26e8500a0c30bd4519505f869a37b282ec6cb0e4e383282dca9b141d41661688a52a0af017c0a45055859e24b2829c2d11591414616589f4a09f109c2854a0f8b0e283a7fdc2d114c9222644482e3128921e67fd8878915b413c17682e51159413e43e82e91295413620f85aca097122c5475049859a26e2823c0ff025d41164ab8931059e2672803cb35174e13ec5ce488391060bb416f88a0910724fc17188829feb1e3c176874e96673fd427b84fd1665225e16f82ed05ca225a43cc87905c624d2801c94105c622127fdc2e905ba21da7facb3109f62e82314c0d90c511abe1fa86ae9f5f132c7d741ad81a606b27f9c1a3027d393e0c88e4e88ff17b423f4fdb8be23fea7e2c2411f891c2e071870a9ca7037c729469f832e1a7a78ec1951e393c7e1258f1e9d4708fc7514f9d88223f6a043c03b010d3dde02d90029e573fcc7fa4ee989863e7206bc0d71dd124ee077893a9443065479544af887e12ba391c0df0e45221e1f8871a8e33092438c44ef833e13ba0b2c19f02c900e601c90068f3f1344510479189923dda3c2c261110d1c0e06887028963067c25841c384b2070a3adc05106b51c8602581dc8dd7103c12e80cc8d6f106c27f4307860e15f435b46bb8936143a35bc2df05d61d821dfc26506510ef62d6826506550c1e183857b0f090c1e2be875b0af21e7c1838795069601dc0388419077a1adc37582250a4d0c1e18385790f3d0c1e2bd87850f2a0d2c038857b0f0a1e5430c8077077e1adc35d87210dd61c3c29085ad0b86144c208841b02e61e4482187a3060e143a7d4c5131f51410e2b08d30a0830acc7d9503f8bb6155a71cce3903c940f62ee82c6a0773bfc0a94fb3836a077a7b8c1b91f6511fe21d847e9097212c16e82e31159216616e82e3115d11fe23f84891ee111fe244843b08fd205617682ef11c11d663d288590eb22054087834f160d3fbe26384649fb70e0480447019fb630543808c189fb73fbc7ed4c7d98fa300c041c031010540e67ca85a8896304242585037836a092c0ef4f2f81ca3cba81ac519005d36fe2f48dbf0c3d40ce19a8dc8a06314ec78a502f84960abc395408381a2020c03444b5821212d4712502d81b201a2277c407096613ba815c57b0a360e842b7502989963f9a813c03301b601a2812c1a10615408e0de81f0a043408440e848d102d40862498489105d3efe2968fbea03f13440c1500180c240041be8381199540762668468a0370de46095019887a11421e5c02100260f2c1ad50178e3e1b146f650158a0a128c275416589660592809c5e30941198e0698662a023065c807c4790269403616187b0a0170d342438d86a01336241c38d9888bb008400984c308ba0d62803c17101a602125eecbdb17be0de45ee500580ca017c6058c0306f23052801c071047e0354325500180c2017c5e68fff86f22f427fec01d0026126c0974e83856a1c32314ce8300d1021e1138086884718a42114ffb8b0e14ba7fcc58705ee283a7fbc0db047e190439f862f000601a27facd89071236727f9c37d0706364a7f8cb8d070e2dfa7f7c383070236a27f6c1b90e59) (ReplayFast.packedGroup 6 0x18402f8055059a1e3c0a4810d08fd0156030805f02920184141884f00ca0434650805505a21e3c23fc12708fe207202ac06500c2017c5e780d9109a1cec06280c100aa13c466b818d09ca06c433286610c663a143208ea11d3e08fc6528cb5118632e20a7c283109e17b4030805f029e04345e3902110392f1e030805f029e049c0908ff4909b018403280631952017c5e380c501660e041b48cb1195621242af843485070a0c426882e85070a0c032806300c232a48d18cb0909b0a0c2ae806500c611e42388d3f093a1c4640e806500c60084009884506ba3f3a141c55d00c6018466491a50f6217fc8638fd7058e21342b0828310922114289882f0bee0da423b87110dfa3f6a8d2c2b31993469c6648fd70f62018c02f820d018a030c06080b300c20abc8d2843504fe0c2c66251a59992019402f802100261c048d29000a34f3324032806119b1332606280b300ca018402f80210026158c8d1843519a62f3c1c3838b199233548d2c49d06b9468e2b0884906d220ba810d021234310ec7b54fd18c023f428cfc6010ab546768108827090a213a430c5f110c11c2e121870a9d470acc7514f2d812e3cb2043c0d5010d3ba62bd8ee8a27b131489e477189821dc27f0c5ff1f153ca612b8f2887bf03647f043dd87be18641ee519b855e40da09ac189026946663388635232f01a400281e08f5b01cc3d6519583ae0a82316c62d222d0d660278358a327126c7f75191893614228c7c271064546360d485008e5f1cbc706518b89b2382a8c4c04d009e05ea8c3c07900fe0f8a8c2c07b00fe12f28c1cf2b1831460609d82c6a2ff17542eb810aa2f718040f790fe81cb039404e5101a2f62932680cd011ab20c846845081a20242020e4c1e90391341e683817a8a97152c2ef517d834a0c22888c6010aad274688889d0888f110c2238e249577133c0909108951b0a4c7124a6394c62a3455d517b890e29628bcc2dd119944de24a91369f3304847cc517788220e4a8bac11d00a5459e03f9166a2e7047c0c14ed985ee3b628b8c4bb22df1004278513d82c244f28b6c4f1097545ae128821a81af00f406b5169833a38928b3c337005d459617582df11f104d607a8134a2c717741515111892e44428b0c4271e9543ce87984bca2bf057c25c51478c020a442ef4a0ba28e282a8aec2530aa5456e7f98148a2b30b1c783c1050bbd368605b8f069837368460d8daca2af15d42cb821a8237046c0175153851a0a3c01742918522454a735c063018644fa48bc04d1cd5242e48b8491121545560d18150a2a70a4c0174ff7880210ba554c05b1fed282e50582f9137d2a3626e8aa895172a2c5465151885e16fa8a7c15f02f94536248848b12d5385621f84e31c29291688982d11489452e04b8f8494d7047c15349a585ea26924f7d113148a0b4416589d193de2742522ca45149a12445354a45892a2912680c31706323402546ca8d09c62a528a4c57d1fa927f64fe82f91361451e17b82f5135945160af84bca287132c76f4f2d89a23cb28a0c4c5096d393e0dc8e4ea277105c89d4e0789b2381a89fc06101820c24161513d889612e2490c92105f224d289dc3490922362a89ccaa71b7d44be8978a4aa24b44944b55137891e29025e6cccb179a0e0466451358df605f2899c5d70c1d44c619a8372a0bb0d3482e5071a0e2181a1dfc2f1077d417682e9018a25f0b444b94a3f947e0a82848c43d212144b616589ce923b24740e6899ca0d341a43d050e1893e143a369c6fd0da541a68348804a0ab10a421280cca0930b344c25035a0924152382c7051c19146628b903483d714640f58556a1af123c4bc507f86a611a27fdcde508f93a467488e8c9f233e4438e4a3f83a6076c017496992d228fa4e1cffb131526d6168896e929f41fc4c84929929e0b44494494f936a253a484c90921c223824b4c9c312d1279e4f389888e0b436c38f46218c421c12869d0d721a544ae049901ea25305540be4f6189223d82893c6a90de943be26890ee862b3a3418a8500920f241c4ab4aa789b21374553490d89b22432483c2eb120d279616589e49ec3107c7b05079883e3e9483c512585962712891d0870a4d4486086848308a517ee2fd847ca23f02e4278470f8e1e13fa219c0c90865226e44d85aca23b12447b1cf631bd9381e1a484170922381c80c511b89ba41da387c6e90e1d446637b87049ed317b47b48deca22f0d246f650d98596296286ad0d921aa25624f7c49113dd291624b8a44a227444c88ac991092225d2889c497092a25b2888c495139143ce20384f09cbb01e403f80b1017e3972557c05f00c2054254eca9d0922125c8794a9d953a1254557510f8df6053254eca8d091e2a72886c36f0aa92abe2438aaea1e7122c549506d899e048424e90f308c9342e46a82e7129912ae27f906d095525de26e84d912ed341e37d814889ef13dc6bd84fd1a1513de27c84f71a0d442e6848d7909f635fa884c07b00f2060286bc2e521ad43c626790f09cc701647315107882e125c27f51058242060a6a0c4e31a81440e2c385a6a20341fc16682d1136d43fe2ab8553081a0dba87ec4dd091a36fa256c155095943c624e90f09bb315846ec50fb8d8e1c22253c43d094d43e62c285a8a1ef0da47ed50f58a26229437686f315361bdc39290771fb611bc70d50f38baa)))) (q (q (ReplayFast.packedGroup 6 0x25aa7e7c617034a1422460c9810bc2178c549810f11813e562f085e31539242e2f285e10bc6444c48581cd21722a827b6c0471cd13c8e2f18e68994b038c6524ee184ea08e276fc5e31e453b767bf8f589d8b00647704e41881e101c7994e3380ae016402e8bce9bf7063c0c38bc4835f13ec0d74731863609043984df18c3205fa66bccd71d41135e2f684d71be1188e2f98ffb0c45039602180e49bf337ac21d8dfa9bd3133c2344dc38b0e39026d7c5931e6534b6157824b03c9281e50382f91375345e2b186128b6f0184287850906563db4284850f0802068c19584f3230a173c2db861a85ff03b46e48027019a0bfc8c745b78af616da1b3c05d06ce1902670c02706b507160e2821a99af3a741344cc98316326a663c61b07a216da65cc667036116de2db8cb581de10c2657c0b5019210c235dc4c70d75328600b8ca09957067c0b14ca785760c8a624c07500e63122652c2431c661c2a108c1b7043e0842109cc291846084c6134ca180560d6a14ac02d00560a5419c46538312194c71f4bc78a5206d40f0473b85661cea4d7c57d228513de27b910a801f002c007872c8c3f0fec1f784fe8b130e8c79a44e18b12138430f4923978e26bc1688922978f0b3c166894893ef098481148b180a20772450d0b3054121b68a9802f022e0a8a430c43b091241ea42fc4c51dbd213e2bd8ede909b169c7ca8520908b049c15347b78f6e0efc4224849869a12546e18526908b161c81c88a49083218415787b68e2f1c5c297483b8a2a154a417c51510573ccc6ef855a904f22c4413827310da0b844504827865622c23f7c30106451f3637e87368f8f0ea425b47b79082283a3d8c9f714ea0b2c4cd479381da017c0d28ec48f1f01f412c80cc838f086c0e3856e8f17065c76e476d81da14147fb462584ee077223ec6c50d490a1e312847d155e031406084f100aa1db426e828709061374397428780c60184143476d8186018c16882cd0eda44fc3d4476d80aa0b342f684dd0eda387471087b68edb137424187cc8c4b11f455783cb0f16181424180c5018213c4031806109420b343d782c3058e213c17885dd0e5e20bc3a7447d8c4a11f43c54625908a157431287a08e231db402a447d85be1f1a1e5c3cb08ef120c55743cb8f1e0f2c23e84770aba1c442508793079611f423b80c5018213c42ae805500ca018402f8d17109a37e23c9c3cb08fa11dc3c7855d20d218041b4885e8e23031406084f10aba01543bb85d500ca018c03087111b36352467088270f621ce4374918d10221d5a3c7c47d08ee157441d4477879611f43bb8055108a20ec2ff847705961e2a3bbc055100a1e3c2ae447d87961ddc23e80550f1f13743f2477785a211f402a84dd0f1511f61e5806300c211f416882cf0eed11f603180610f020b343f787a8888303d4220847c87972f1c415878f07960b3406280c109e218142f387cd0c061e4c39747cd8f9a21225e3c055092e0f2a3c9c06500c61e4c2aa85851b7d1e4e06280b300c6018402f855f0c0e1edc21a87930e4a33746a28c130c56065475185ac909f0304030805f003a058c426c121029121260318061058503ee07d80f508a520ae415884589ba0152415c74f0f1e0f2c030805f059a1ebc4158150905f130425c482b80c6018416182f10c0220d41e586050b96017c009801f0906421441c827f040e12840ee84c11fcd207621d847a8eef1ddc3f7c2c30f9b0bc4397478f80aa1e2c26e80c5018213c41e5848d00c60184397828785e20a1c1618776879701541e587a10f161db626e855c8e770ac4696471180ca018c030876c879701541e587110e76031406084f1104e20ec8ce806500c601843c7876d9a9233846cd876d0f63179c311861f056a14b43dc860110bd1e3e1e5871109411db6030805f0e661b147ec47118aba1c44304874f0b9601943b6861b1b5e353480290091f3a0df46c7476d8b96019422e84c31c0240141d88f9d1b1d1d3e02a84dd09b220aa388c5ff0182017c83544e580ca018c0308cc7194e14b465e43cb8baa015406280c109e2139430c87110e76137426c882b096e0f2c852473b89ba20ea388c55d0c491396272862585be1f6a272c0550aba137426c882b09823b7a23bc4dd0f5d0a1e031806105070ac41578cae80ab0154417414f89aa1cba02ac055029e018c03082f1056240320a7c2870f1e053c42488450506213c24785ed0c0e1c7c37784e500aa019403184770ab6175c30087b10e5e0acc23c87530e21139628885db1bd2148a23bc283109e16147134287829e2124141884f00ca018c03084770f621804161828705e2156c2c2906488ef0a0c166884e850f018c03085db0ba60b1a0a7c14f0f1e0a1c3e6414f829e1ec4141884f1e26072c42285130a461bcc392848f1c350a1e0a787b100c6018416182f100aa0a0c42785ed050e211424785131c361cbc38f84770e25053e0a78283109e018c02f8207059a0b3c3c787ef14d609cc3a782ef0ed9053e0e580550506213c2f682b3108a144c29186ed0de61bdc392853308e6386a02ac283109e018c030805509ca1e3c16687b105860bc43e68287029d11d6105827303b9053e0a78483109a0a0c42785ed00ca018c303872f1c4e1c7423a85850a5a18944248511233d13960a7828300c2017c23fc149024e128202ac283109e) (q (ReplayFast.packedGroup 6 0x47be29e8c38a3db0e1461a51eb8a5216842d88c38a3d3017c07580cca3cf0aa415d8e571839478e1c083831866141461a506181de470c61946798316090432042479852019c0788153019e40b475080051846471c7e181f71849059603a82470c8902960b28bad014a30d433c8383185d19e61f3837502ca19e46198bad20c230ec1fa91e3186102960b28bad07ce029461983eb185e479677191c3870e30b2052c165175a029405683e7027a38e461783f7238630da71cc2a915de3b8c77e836f185a14a43008f21006e0ae471c8c2482cb05140b251e3a3c630dc03383e7027a470c0a951e387ee470275cc23f048a30a475c8c269bc7100c8e1416595de19e4619816518560adc15f8de3185e0fe43c982631875378e7908dc88cf30fac1f48c2f0cdf377c618416582ca119e076815282cb054c610813b027a018415480ab07ce30d418c82ff185e0fc41fb83f9186230dc61d807f019a098412e8257184a309c61481b91bc619bc0b68165183d0bfe17f8dc920663bf423391371bb2440219cc3390cf1478602e83e900ee03841bf8c35040a30a48ec91df0c82198433f91d5083e0c8413651df831247760a28c1ca3b70aec61251d3a3a630da8ebc0771872081461491d9184203841f5805d031a19048eb51d9847e07f461251d7984213ec0c68c39040a30a4070866123ab0c840d851d388f211bc60e91d1828a30d28e7c54118711e4e1fb8793186d47361bf8c32a36b46d461291cb07062eb28e5c1fd187146d611f82b31f6619c429f91b5184147266088c2aa383377c61743c7878e2eb4187832118523a4c60f80730e5a06d40ff8c229fdb01d47f643c780b6470450b800100ea01cc18782a9184e0f1c60f51c7830a063461b91c58802470e28284f0942f46643338673035630740b68001055e30ac8e08073183e040450b51c18c821cb43178005205946fe03a8077184e30c41fe87fc800307943958e5100022a4a6f3c381175a0934296837f186a05146108c1d06420acc3858de703c946f60d2840100be03b43fe82631bba01fc61c85af1e0615ec218479387e20fac6188c3300fe1e4a830c53b18713fce7518c1c9d5f3abc60e436780e605540d080611fe62eb40a28c3518420dfc0c38c33187203b41018401040a1ff461181fd1852309c10f8c25047e037c7298e7106ce19fa7f9c1a107060df41c08c35185a30cc20085051fe613ac00b802b020a0d6c1e18f349823187461b45398a5a0cbc1fc836a8a6b14e429a408b8116060a5ffcc1117fe0e046c54c1186f20df460841358b0209dc09a49359da60b84173893494e341845384a15948e0bd450a4a07940e26e417c8a04940f0bdc17a89a89357281c17b82f513553b6676c88e505f223c2811d023041d46ee52688b7021e25628afc4c522bd3b4e17282eb1da546e630b85e10bc6442a7c8cf911c1946de0168376a36b06242398136a36703d43435039a0722e6a8d8c3fb0c8146be024812e9e8b01342f18f44a00b178c80251ad809e04ba8d5c4f5094146a61e1856ea34f01347914cc3866e0d7241dc59310750a0e1418cc2a34b24ac47581cd13d1468e0b781ac8e6b1cd480c519f87020de46014f4d893e13a200cc0190eff00b41ae4763901a105c419834b1b1d1d763b1877f05c21d72782c11f2211189678286251e9945b620d850288a710ec24484529e7b01e403e8f3c8ec70b7c17587629e0b01e403e8f048c4b00540128624817702fc05d807f00f645b2780c57d1e0137162c18dc4a27f175c2ed8550a17307bc1064f4d80f201f47a6503f8bae40fa1b0c3610c193e0e05f80bd00fe01f47c142c583de155c2ed82c4a14b075c5354cab8056112479a8cab096d401e090827a8eeb08dc227c0e7013504d60eb823280230a6c2f085e51302113c00885e50656253485c85e30c2e17843ba8321026a2cc23bac5e30bca0cac4a690b90c2e17845b781358942053c2854011a00e0b3c2f28927021a00440a986170b9617442f085e30942142c89f82c503de07ec77890128023113c2e585d100d607e40ff8205002246141634011859e0c3c22785e10bc61794845892d0ef21dd41a68ba316b22cd45a48b87028a06d401f835d16420cb407a80110269401e852919f0c2e142c2f28979040a401a1d3c3a7096d467e30b90a50a1604348cec5e10bc6463e2508152a31b17342e585e10aca07ec2ad501395d6404c5ce5185828a2e8a852c44f0bca25348528326a27f0bc426a844f0e5d442e28584a0a1730c6418b8b289d2f13ec0c681b08e073a5c38150b38bc207bc2b250a585e2053a83dc55b0ac916de1c083870b6e2e4a809c38117252d3e2f09012962f0df45c14b1396262d3c1598b16a0730e045c74b1385620abc589500d81ba036c5b650099d3a09b27ecc3c901d20ff421845b7970e0144791444f889e120c08686170bc2178c2f29009065605340ff82050b6e40e45a448c1967e0e045a1444f889e3f642f183570906043430b85e1153a230428783d31e61113e806844f170d40368048203201a113c59e5069849a08fc5ba5065836a08fc0f05039853a444a810c38316fd2a4e3178068889f113c549500d853a17842f28fd913014026241810d02a52a4e2f085e31fb22a4a802c3d306ad3fee0f88206918317842f288c09feb03940a94fd98bc644dc2f282d1092a) (ReplayFast.packedGroup 6 0xc843b68c3b237a16bc61584350316466c27a8cb90ce11db66108321036a037c02f81331f7e19c474286670d06394c1368c2723fa1ff427a8c2b031606c227ccc2100be04cc2058eed00560cd419e8c39040a30a43b684f9029a30d419082ff027d1db61028c29067a30c403b8335185a30cc1f491ed23b2308406f8ef123be14ec2a08c3b184a169402d8641064239fa27cc40b0a0a1db42758dcd0afe130c1f141379c7a3dc2099c18509f230940998c330e5a308409b8c37034606940cf8c1d1856307c3bd824b056a01cc34384131e1504de0998c33184213ec1f6872d09f2309402d8185026e30740d0819b1856307c1258073015e199c5544137826630cc1f68137185e03248db819d185647743d651b789f230948db8bad239208fc61481ff184606d460f8137185e03241598eeb0cae38f40f191dd8a520dd28e4cc1f00e61dec0998c3307da1cb427c8c25030a0acc34351b7826630cc09b8c2f01924792785c3190ca52aa618c81b08f5b13e4612813318661cb43d6818504960ad439547ad826e30bc064807718620cf41b7472d81c2308209bc133186604dc8f846918a52168209bc137183a051409991f9186504de0998c3307d613e461281851842038409b8479186e06940cf8c2b183e1dec12582b523c104de0998c33184203841f586911856067460f87ad09f2309411f8c290d2230ac0998c3307d60e045d684f9184a07fc61182b3026d1a460998c3307022eb43968c351872080c3488c228e5b4734099cc390e5a2eb461084f9184a0814614823f01be13e46128133186e46c47858073000e307c0cd819d183a30ac55482b5236d04ce09981a3183904ce0cf8c1f034a30ac27c8c25056a04cc8dbc655236d46c61fb91b1185d46de27c8c250e5a2eb410192029e171cb45d68203184613e4612805b030a02bc324853f1c7a46dc7858c1ca36f13e461281a118560abc7d94f0b8e5a2eb41018c2309f2309402d818515521dec0ce920f18552aa627c8c25030a3c2a396c4f9184a1cb461581a1033a307460f8aa90a7e3baa554cc390e5a30ac0d28c37033a308406c8aa9185e46c460f807309f2309402d81850c6a3a8461191b7015d46c61fd83f3187646c461851b789f2309411f91b695531cb4615819d183e01cc61080d9034a30dc0d08c1d0ef630e427c8c25030a0fdc23c9011155214fc61486351d420804611472d987213e46128185019202d412591c9183a066c0d18c1f186e308403980d90e5a30a42dc831923ba19840d884f50869477627c8c2500b6061450f864118620fec1fb8c3b185e46c619e90308e5b472460e8c2101b2066c60f8073034630dc61c8185019202d418d872d036213d421a84f9184a092c02d81850b4616bc3918c3b236219fa396d1c9183a308406c819b183e01cc0d18c3709f23094125805b030a1984333864123320fdc294872d185d472627c8c250496061461080d90ce546de1008c28944316cc21a472d87e6480227cc18509f230a40fc8bad1442482c02b921f185630dc31a86330cce308406c831903622a4c74b84f5183a30cc0cd8c1f00e6403c2d98c3b0e5a0fec322500f819202d421a44f989f23a9606f8c209443068490a44f989f21a161908c2089f3488c32781851d4a1a0c34286330cce487c5d681f51842308c0d884f9236e30ba27cd00f1856288427c8c369443068c0cf8c1d0ef6288227ccc2109f230d434891dca36f485c8db854d187647ac8e451b78192031c8db81f09d4b099490b91cb244a30bc90d8c23041e15046dd8c27047a3a92912d1cb2446193c8078c2b24362eb49098c22a01f06140d0819d034a30743bd900f186d488e317921f2443472c5d64e53847a087c729521f987207ec0fb8c291846487606d8ea0a43707dc61c521983f630e2909c0db062e090466b821d043e484a90bc13d242b47ac60e52138386309a8e4cc1d0342068c8e4520b83462a4c60e51eba3962a4a8f0c0730d0d2a4e09881488e5b093c61581a1029100163968641000a2a4a8e2c54d1e293c7e0d0813e9d2f037474b4e9998720f1e0fd8c28826f308402f81370a5a30ec61c91e118620f1c0758c29047e0c847d992130ce10f1e204807f04c603340ce8c1f1d3215ac6134137836a3084070818900be078c338853f242604dc71f83c7064211e43bd824d185230dc03d8c3b01d63772768cc210312472c6128ed10ce214fc09b8e3f08f247143bd4ed1836a3efc7d981e3187608ec11f840323d630a2348cf1f18660174610818907d603849078c2505620c649098ed10cae1a449054ed19842062402e81371c7e11e4003877b186e02bc03d819f0482093c6148c3b01d63b42909cc2101c20624333868f0356484617682d2a41f0ac40da824b03be19c4742853f0c8a48360038e3e9e3f0ac46108189239630940da824b03be3c7c3388c1f0a7e04dc23c91c5986e067c8e2520b85320b4a904c1f90645481e1588c1ca40b187461d52039f66308a900c3b9186100360ca8059056a3f243228e811d0a00340f34fc9800e00247e44de784be379c6124fc380ea06e47e151ff8476094c12a8c25185606e415a8fb983ce19547dc51fd8b46169421a8c32a3f7307415d8c2aa3f30dfc61a4f07857604fc0818f06836f06dc12281e0a3ef0e0461951f598620ee461751f3987207f48f8c3811759))) (q (q (ReplayFast.packedGroup 6 0x472c1fc81f7175a1904611862f1d4114de0ef80ad1d4a151c61481fb04f10f1e61c85371d4a0f1a29bcc2b187214f461d81050a6b077c61783f9094b02b460e8073031e10ae07980a30d0d0ebe0c7807300b2028c07980af0a7e041471f4279a2fe44fc2a885d90215084605682b31839077e0ef80ad183a09e4108437184aa096c6148c271d4a3fb213cd1cf04f10d9e0568c1d003a008c099836684f300ac13c837686cf3b1c0778c2b1d6a0ad4612427983be0aa40568c1d0052032c0f88211856630920efcfb9081630dc0568c1d07ce065c1ff8c330e5a03cc0518405186201dc34341938caa3dc2082c0ad240d040632e8e8503720ad40ef40ad832602b461d8261184a098c615825d184e3c240c980ad187609846128101183e098c615825d184e0b640dc80a3020a19b2056c193015a30a412a825104a630ac6138c25042219b413c8529055e3dc213cc2110cda064c0568c2904a6309412a8c2b04a2309c13c8c2f055e1c6213cc19301960dc2108c101183e064c0568c2904aa30ac1288c2705b2094c61281b90146041673b8214815b02b46128101183e064c12f8c2b04b2309c16c83171d4a08448de40ad80560ebc02d8ea5015a064c0808c1f00e6041408180a30056192471e8279185602b40808c1f00e6064c065802b06de153a13cc0cb04b6309c0dc8fbf04f230ba056c101015a307a13ccaef0a6e30e20c9c02b094a064c1b78c2e8327064c61d8023003a04cc25280cd019e14d46158279184a040460f8073014614b41fc8c21030e1c6a0c9c023003a04cc25280cd019e14d46158279184a016c0808c1f00e6041408180a300562bbc1b38c310326152c21585df0ad20c3461382a903723a7c3368e851cee1ab4322821502b21b822a5c1330a6a152c615419395de04cc08181050a6a30ac1b38c310a52150c0c98c2e86cf159c2a585de8327008c00e8133094a03340678535185609e46128101183e028c1f88193186e02b402d80730e5619241548e3d06cd064e03981930e373aa439546e18a2a30422a5c2bf061915162a58c32894b129413c85470a8a2eb406c8c208a8b30ec61080df18521cb461983ff03fe2aa461144a58202307c05684a5080a0ff46178c3307020dfc8e88bac894b040460f807301460f9c13c8c2500b6192c3588545186230ec1f380730146016c32586b10c921b8438d84a5186e102c2008c2f186614b4199859108320e6238dc3e70056005c1ce839b06620eb41ad8c2c8a8b0f9c206840f081230bc61b871b186114d613c8c2500b6040460f8073014606442a285470a6a0f9c206840f0812192c6178c3718621ac438dc4a50e3514d62a2810502062bbc720853518713906011801d026603342a285470202307c13c8c25005610ac7228e411861391601585451c8a3c5461785470202307c03980a3032209e4612805b0046007409980cd0856192c358833302660e74723c4a309e539162a285470202307c03980a3032209e4612805b0056008c00e8133019a10ac32586b1186e391461884a518230e741998c109c8b307c720c05b0ad6393c613442b885630dc1fb8c119e2a30ba215c1331e2a30bc1f58c330b4210ac2784547803a008c09980cf0e5a03342018c328a8b0074011813318761514067872d019a30cc2008c108a8b30ec2a28c1104f230940808c1f00e606442a3802b1de6153e617852d205d151e1fc83f523e9151661d8279184a016c080802b0a8a174c1d78c3b183e064403980a3005202bc72286670c3a30dc2a384071c8246dc2bb4547832203cc09984f309e2128c27a815b18420bd40d84545820a040c57785150bbd0ebe1f783f918663724617427982760414081802915de07c413c8c2f0a8e153c2ef4279820a040c01481f10202307c05183af23962eb42a28279032630dc20091f68a8b036c74c427995de15148e58bad18760fe402e807304f10ebe9108023003a04cc06680cf15de0414081802903e2151461d83f900ba040460f8073014602b413cd1c91c6102b60c38c20814708ec8ac8c3b005209e405191ef03e1028e14982a922b230ec7858c2f04f202b4051802b002e0074011802915de4864614823d0482309c61585690ad60aec15e85df186230746de81090666307c7238bad03ea308c8f391b50ca230d43568ed106ba0e641d78c329c8f391c8e4c035237b486c61151b78afa086a8acc2431852486413c4fb980560dba785c2791e1630ec1218e989e1700ac8e2454b986e30c41c08f0a8a8b15142a54e8989e630da13ccc25047e30a4099802304763a241258c2b003a03341228c27005237dc13c8f5a9d1300746128e8918660914613824b1856093461d80a3047603cc0998aef081e30dc186830905520a4c610830f0ad213ec8ac82bf0ca63072785d1d717593a261268c3b0266100c75c4e7f805a0dca729c24d08f214b47dc4dcd80b2016c8ed8c1c9973062c6104aa9984a06d46178fbf0cea3a1471e86a31552474c6128c2f036a3efc338853f1d0a0fe4126805b18421db4619872d197230d40a291df183a1914159920c99730dfc6174aa987f20934296805b18420dac0058aa9186e1db4619872d06fe19248ef8c34955330840c6864501be30a41028c388f5b095c744476d98721db43bdc20518511db61018c2301da100427c8c2f1842037c8ec81fd184a) (ReplayFast.packedGroup 6 0x30940858c1d001604cc09f4137814230a461c80a3184203b45d684030b5e0414612810b183a002c0998ebd014230a411f83211d4a3a7c7428683044209a2085c2b30e19042623380a2820b02dc08540a3985216bc2018133014630d4084814b019a01f46138105184a042e29e85a0820b30d408485af0806042c342810482171a447384105847e3a9408241099d4a08ec131825d04c230ac6138c25055e0c5c74f81059d0a1a0c134821f1846080c5d68389070630b46178101866a40c2051c5af080610d42188c291d4a04cc2828c37184246c40c68321020a309402d81010a520424051826304ba30ac61382af05920592051c0a30199042602f8061020f3fcc5d6410598523a9409980630f1e07dc109410186423a94099805b047e3f0c50b8c27175a01f412e805f0199028661c85af08062bbc07780a1040a14ec5d68c2f015a0df46638c2c815b10c4264843481471e4424c8564814330e420185af1ba100767128c1e801f03bc3d6400d8016009400a802700fe30c461c83f1185e14ec7de400b8266008c00e802b015a30740ef8c2f0202307c00583e707f20fdc1f883eb187630dc6188c3309660eac2778c2120aa098412b8263184a30a4615876d1d062eb2005c00d001630dc0078c3b02b6041408580ad183a028c0798c2103121cfa007c1df185e041c612852d001630dc0068105021602b460e80a302aa003a006c10b020e30940ef8c2f015a307405181090142064c61d852d001a30ac12a825b1852309c6f38e71186619d43518a230a7230c46e58c2c8143032c0858107184a002c61b81df185e02b460e80f301421cb47528c3318520d9c12b8251027230ec61386570a5a04da0c9c10b020e30940568c1d014603cc131825d1856309c0ca82b51d7d04260858107184a002c61b8101183e02b460e80a301e612cc61880770212064c61d82631856065475541938202307c0058c37096630c4251810b020e30940ef8c2f0a5a1a6a084c0cb0216002c61b80ad183a03cc050872d1d4a30cc61483670272194435681088217041c612800b186e077c61780ad183a04cc2398c3502161cb47528105186630a4065850506ce095c12884eb1876309c2968f710ab20422085c0ad183a042c0aac1891841042e0568c1d020e3094159810b015a307405180f30d0e002c61b8101183e0074011813300ee30c420384b31d9a0332085c00b186e040460f81330196042c03b8c31096613ca085c0ad08563072083c00b186e041c12c8c2700ea028c1298c291d4a02b460e805904be30ac0ca864b0d6204243208661019604cc610831b032a3b2a084c101183e077c61784a30966221c6184107a442077c6178381001630dc0828101183e077c61780ad183a0164051802b003a008c0998c3308023084066818901da2eb40838473186a141427584a3096630c403b83330c863b0c3568037006a0e5c6168c23075a1d6a083c00b186e040460f81df185e02b460e80a301e61cfc03b837d186230b42598dca820b00740118133019e1cb406684011865002e0858c2502aa040460f810500160aa43508c2700ea02b460e819703be30bc23c80a301e61cfa005c10b184a041412f80ad183a065c0ef8c2f08f2040460f8109020e028c079802915de1e2c32c86a302aa3a0403a80770016309c618836b0a5207c42b682bd0bbd04160858c2502aa30ac0ef8c2f01e602b460e8105032e11e40518e8102b64812085c211021630a40ef8c2f05b230ec2968193015a30740cb8479014603cc13c8fc91d01064e0ef8c2f015a3074079825104aa309c61582b503261e2a16cc10b185202b460e819703be30bc23c80a301e6095c2a382d8821702b460e819703be30bc23c80a301e63a940858c3b05b31cfc0adc07500ee309c2b58c3082173a940568c1d032e077c6178479014614b4007c69d001e0daa080c15b18560b6461481010266042c61280ad03be30bc60e83710f262eb46108ea90e190dc60ad8c2b05b230a408081331d520b646148ea50949056e16c8c29021630940568c1d056a056a16cc3711876042c61280ad183a063c05180230266095c2a382d923d219cc5d642d986e230ec0ef8c2f0812103c201854482b70404752810b184a12940ef8c2f015a307400e802302660f9c1f580cd186603b45d68e831841040675283711876042c61280ad183a063c0ef8c2f014603cc09980cb04c609746158c27056a0b6408084a502b60fdc2518e8886e3042c61280ad183a063c0ef8c2f014614b41fc83af078e30a47528535056a0dc461543c7875e032c0ef8c2f0216309429680ad183a063c079813304a209546138c2b037247fc16c82b51ca611cc38c8535186e30d4336872d0cb630cc80a815a875f077c617810b184a14b40568c1d075e0acc13c43af815a30740858c25056614d213cc1df185e02b460e80f3003a008c09980cf0e5a0334619840107fa30dc34f8c308217042c0aacea51d31042e0aa8279078e02b460e810b04be0ebc615410b80e602b460e818f014601640aa8279078e02bc29f81df185e03cc014813303e20aa414991f31d021e2c0858c3308e630dc2258eb118690f1e0ef8c2f015a0074011802902660f9c1fc83f7187630dc13081f1019a0a4c085844b1d9909e60aa83c704be14dc0568c1d031e01cc0ef8c2f00b2028c8f78c3b04f2)) (q (ReplayFast.packedGroup 6 0x40aa0f0c41b0b4d077e222917a837b165c2ca41b98b0608e20cccaa71571064e5ff8387180d059628a856482b716042c1843082b3144c4264155848a3fb209cc489216d04de09b86010bae04e44ea82a3025a272408688608273180409b89d50bfa179c2ea892b210238744f681550272133c090817d1bd2181c37d83470e3e1c940a486ef0d4e019c1c984191382401c4f4879d11d504e62fe84a10c0204dc4ea85d502aa17f48408139021a18044ea89c90876179c7b5413990a604e20aac483091220444e441378baa0b340848979026e120c244881112d904de16681090c0204dc4c54139829a054c37d806b00da39640bd4137859a0b3c4a88e1d131e25e42f385d50c0e1c7c39286c50d4e04dc0868121234225b209bc979026e258409c90b712d904e62678de902fa0d1c37d84190292019c1c9413784f604ce46c82e1127d042e89a81488213175c4114107834a13c2082c3a31e1902e60178dbd06a637a2055c583229502960b88730814306740bd401d84ae16cc140400d81c23c42005c331073100162d084090ae900060008c1d02162a4a000c005016602c40858bad001604cc577813f001a30bc00e8c290002309415d82c1057230ac0508c23037a0ce411d40a18216484c5d64001801a30bc0858bad03be0074614823f02162eb40058133027e02941548005019e07940008e51014e30e43178247184100760cc800d800a02e40858bad1dc6003483080f0801b002c099813f000a033c05c80b302162eb457780ef1c7230a46e48efd1d72090428b8601026e3092002c0ab185e0034002840b02ca30da002c005186602ac617810b23ca2eb2006c0051866042c5d691c3015630bc19a80ab185e0dbc0858bad00ae064c7528109184a08fc0558c2f080a30c42058c37143e19fc0028c33081a30ec2d2826d061e00346138133003a3d6c615401d83260424612823f1d4a042c5d68057015630bc2028c31081630dc50f867f000a30cc2068c3b0b4a3f12006c005186600340558c2f03260424612823f02162eb47528057026601d40dc8fed144e14a433e8387185a0cd478a83771876032c6528215061e0bd47648c2a800b02840558c2f000a14a477e4005820a30c461d80ab185e0ffc0998065000a041c3fe8c27021230940dc800d032608fc0058e710cda19d473b86ad0d3208542c885a308620eb41cd84a302b20072002c105186201dc00281930212309411f8ea5020a30c403b810b175a015c00680ab185e14a42768c2d006e38c2002c00d03260424612823f02162eb475280570009041e65c8c2a820b02ac8e0400d815630bc0068c3b07ea19ba006c139186e064c0848c25047e3a940858bad020e041461580ab185e01940068ddc8273064c0848c25047e3a940858bad020e041461580ab185e019409983ed07f60fcc6198c3b1862098c7304107801604cc0aa40ab801604cc09c80ab020e0556052813e827304e4619810b175a05541c18c35238e30820aac109184a04e46198155032608fc0858bad1d4a002c0998107027e0aa400041558a5a028461d410783260424612810b020d042661c810904be30ac12c81931d4a09940fb821306363082084c063026604246198e611862056c0aa8c2e82b70424619806302660ffc06680271872150478c4155821230cc0318133072a055461b84010f1e056c200810b175a478c21a415b814230e42da857282ab042461981931872028461d816504863a940858bad00ae3cdc31781f71d42308a084cc3902aa064c752810b175a015c2a081f71de2308c61b803507da056c61d8e7f048607c408483b9186201dc718415b8a8204cc206815a832707846198c29033201940c98c39026608040fd8c23184a08443178e51036e3f046138c3b081a3ada108c10b175a1cb475041e19852066403281931872042c5d6813301420ffc61d8eb7184e09240fd8c25037208040f08c231ca200d4108423b86fa30b2110c3c30861066661781930331087e2638356833330e40858bad040207ec6118c25006a066461d8fc11ca20846317902d1841066608581991759064e0858bad243230940c98c2f03bf14b461d8199814247da0c9c52903263bf4619419382162eb42948387226230b20b2c18d1841056e03280cd004e0dda0aacc2f0273042c8f841379e0e30aa085cc391842042c60e8059031204e4619872d040a07f41018c29184a308c8ec832105663ecc3388e851c7a14fc33386831c7e04dc1368007082a192209cc77b014230ec0858c1d184203b43b68c3707f6080c611818900b2017c0998ea523b207f461282b31f66483c7428c2b237e191209bcea523a9042e0a28c35021604dc8e68c2e826f042c10180a1184630ec8e58aa88217002c099813f028a30d4610805f09f230dc0c6810b18660ffc17f83210ef5042e3bd810b23b20994610872d0822002c0998137185e0c840a284f9036230dc28686611bbe04fc6188a1f1b9a0c8c3f6413786fe4742085cc2109fa4742084c197033247ea082cc1d032a3aba051c53b0ac902860508c29187216bc2018133014602c405980b701da30845d68105184a042409b8c27021604e40c68de3186d04e61548321027230b401b902d1cca18d43479210827308fc75282a91e2e308c0df800b00a2459c0178c31066a30bc1f886910001042e6148c21175a) (ReplayFast.packedGroup 6 0x3d1a0d4c11f0291030e09691631bd100861558e6b00420b3c3d382dd0555008615581a91cd62abc06180c10f720c0c3ed82f307960ab41be84e500c2017c010845f0291139603180610eca32ea133c267106a218441042679c361c7c37786c5039622944198453103d06a673581a90ac606a42b082668797019403180610795099e06180c106161d1c15582f70352031403280630b42099c42d84e50e760da441c426785560bdc165806300c2017c3aa87990ea2081c0eb876f04ce32dc1598d288ea30aac1008a6b05d21d423aac0630ea91d961598d2a8eab161c69a84e48e8f2abc24f87110f5d11fe28983690a4221747ed43cb8e7632f2156c06300c2017c5f382b3179506a615580c301820c2c309860d0bae17f415688350f6a0bdc16587991046127424f8751104201540d48754855b0194156831907961ebc1b48d18855b01941568d7706d21eba155c0c301820aac23f8fd70f520c2c1e582ac85570aac23fc47f0f0239ac85142ab8ac239ac3d487fb0556200406280c3018201940318061061616843f2858706d21cec659447f88fe075c3b282e10f7911fe3de8a6b05c61d1a1e5c06300c20ac41578cb0855b018c03088651a650aae06180c100ca018402f82ab0ff639ac3d487bd06060be41568cc5179632f427285af070232fa156c2ab0ff639ac3d480c101860c0c032806315de1cea155c2ab00ca018c2af85150aad0aae062806300420aac3fd855f0b264432155c7770c0a0aac1e5806100be11fc0a842ab8fca1ddc2e5806300c2123c15582c305e21cbc27187e9097e1bfa155c3690eee123c2f3806500c601843d482ab1a7e32a424d82ad0fc10aae3bb8369091e019403082b30556335424d87e18fea1f84289834d087617223bbc0c3018201940318061100a1f943bb85fd0bfe0c2c3fd87a906d22eb639d8cbd055e32a23bbc8051f161dda577c3690fc92ad610885d91ecd21be43790cd11b52aa667482b319351d4e09382a70ea60a3c19581ff1c26052478f83269523049c54882a6954707dc83d41c58ade15d412e81c495230cac0ff815294f3032c186487385c60b844394a4394863e748cf8c0a948730546c7837d1b3128a60be836b83061bec1b54a27899e11aa511cddf0cb1258e4b7834912c525de4bb9089130528862f18a9d1745287e2be8238942f234c479c2df11e5282630e8d7893f3364c6ce83791b51279e89b9100938301c403b8c4c931301cc731400b8d5a002a329c0f901be0c8432949699b2a16946ae495185f228224a7c43f1485252618c8321196d112e2258449005d24d62ff8e1e915724d417282ed115524d64a482e910f524ae03680f092532a445618ab5090a2a8a475cdbb040d147655f84dd156106566fd8bd503122f0a0c8c57d0a3a08642b84187830e063c0c4819519c9061e475818703223272475ccc91931229e0eb82a68dd701f43754889833a3c9a443c0db00ae090c1fc8e3090cf146c28e867c90cb0acc662442b992a337c6a38d25085635f2426c2df10c920460bd8183098a45a23fec07500e2319a3f6c34f21823e223e6c55f0b791eb62438ded08fa0e323c9c6e309fd072610c851d03911e3e1498ece8f17157c7c0477f883616b23bdc0871cce39d23b6c01519c11d6e1318308825f00ac00d812e8eb30144734473f83a20764017472d81aa09a2395c0d11edd1c6e85e89628e33109c2e0470d8ada177a370c92312d11a8e537905313291a7e4ca90a715911a7644482df05da229a081c1031e3d058e0b184bc8d3318642b74685887e1a1234bc2f91c151a4651482df13111a16271847a8cfb0464092802e8ceb121c83946738be6432a338c39f1955119e07784668cdf087449a401d81de007232ec4cd20fd196e2608f528cb315e46d7465780e231220b5c19b02d519562f287588ca315e48ab464b898a453a234c335067e11a2324cddf20660f82323c92913cd1916264850e879b013419b83cd06b508861fe82208c8703547f54641833a1ff2314c5d52079064e0c98bff07060dfc1bd8bfc8327064c3148389070a3012314cd8507162fea0c9c1931b0d18861a784931db916d621d8f548b2f099420885ac8b2b449c6db41e18c5607822c8c4dd1c9115a62c08ede8ab309f4195454f869a37e22a5c36909ba37e21f9c58707e513f627e8dea8a8f3f8409f454589fa417a288c5110a41126626384991c1e14fe7d88eff08c9118626584608a73126c40844a9887a3dd4254810d225114de6ef86968a6b17cc85844fda10e148227cc4c723210b1630082c489df1254382419383263652275c0510efe0772259c35706ba01346ed44a5a08a12944de82d113f1129616582cd14ed122603880571cd9119e2018a2088570acc7db8655206d10560c6818b0e5d101e289907707ef1f347ed43f58aea15bc12e85a087e718842d341598b0e05621e3c25f03e10ebe89982a086e3416c376436b81ca05221b3c4cf03050bfe1a6834b14f10b660c48e6485930b2443382dd10c90b26173864685830bbc17188fe82c7058c0b4819f096d002e1fa800a807b00c401d803d17c50af6790836e8577062431442b9809e3bd213cc5611fad096606d902d06424022124cda91b260e1c60c4247a4120b0a11dc0492185026e024809a842b26944d94213a102253a108c57b182d0796016821b04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x105c4b340ab8f3e157405545978b2e06e243ac2e905ca21d2473c8e71eea23a2465c2e71195251620f8a8084a7094c0f8488d85d20b7444646558bc219524a0c49b08c106a624981a88d0b17cc34244d7891a135a0d7c0e1035d20ce1708832925f06740b3492d89964382152c4cf0549241e01a902c8ce3130c33842b780e62702081c2b702051976222865c8cab390c32a4867806a3c9233cc0df0cf100360c6800c90b3036c66b41af831a06ba3d8c8670f611f6e42c87db120d223e4cf82e3111d241e42c89fe8ee71dcc24a848f138923ee2c1808f1dc109be13782088c8701c432148f9815a1422479c12722c6464a478cd531d4e352a472c94f148101562a4805491c70b84175894491bf237c46982e11271237e17588f28fdb1fb487690e691b725fc1728a56919f0b94496428992f60b94529410b8216134414448cda12a25ca44ec89d11460ba450248bf917e427c4ab48bf85ba0b944a248b394ca0b944c5489d85ba0b8c459489786c62072144cd070ab2027202ac5c500520152117c22f051121de1938863a0d606840a841db83b6286242ac85510c60b8443b48859bd622fa43cc15301fa05423f2d0a90fc9066e0cd8175029121b644b8878841b408c106486790ce0b34846486793760b44497486585c2280a094c12905c20b7c465412991c60bac48f40218252076c0e9802082530a8415381290a91205e40b894105c2236a010c54900420a8a42ec85d05ce0b74471485d933e0b84472466f9da619bc8bc88ce90b70b444d9485585de0b8c46644bd897a0eea427c90705ce0b9446f4839899e04845144835897e058a419c2ef05d621da40fc48f092a2a3a192c81f064920861a48a84903f3874182481785be0bac47d480d8a32154a402c0e50305200613a806d041d091e123814888eb0c9c28484750a1d1fee2718df88f870c043e1475b833a1d6a3fac2d112e11fb617290e68fab10ec26e86230faa043454947b785a225f2164c2c90f6e0b8c17788f08fd3005c04e47e5a1c62ada0e3c1c70ae512f622184c102c603fc25e47e1816a447a3edc2e911391f1e2f184430bbd12de25b86170bbd1f0e09e82c28f7b0b9c47c45c18c2a1702235c4cd08d6119423183530cf911ae266844508ba19f41aa846a8f7313c40cf84bc8f6f0ba4164474b82421d2a0b4c0ff02d10a4e1499180874f139c1d347b5a0b225ea3d7d0c511091ea617482ed12a51e9e53682d113251e8621381b9015643743cf4799a2260b344e847198afe1c623c3d15b0a151e0608f814c86cf025c268817e86b70d6c04b83668d7313246574461995a118435c414b89a2052a3bbc4cb02fa05ac0a64773859e44da3b7c35706891dae2648dd48ed316742cf80cc8ec700d415d47578242060c0be80e502d605223aac05108b91d46137827501991d3e02f857686b7133c232846b088a0d6a3a6c4cf025a0a945138fef00a23eb22cbc5970f3d1d2e09580b888d311a481f435b86b601340c147478406042a0efc5d903bd0ec60ce83b11f560f546f846eb833a05f2258c4cf0a72048424d8509096205f204fc0e7013d004e00986ea8897004c225473f8026219a388c0130e7d19f6009867c8c83004c32044618026118228cc0130a3106f600981bc8dff004c730433980260ce2007c013001d02e600980b88c43004c8a345c5802621b22aec01322cd1526009915289cb004c82a429180260a42256c013142111de0098ddc88eb004c76340cd80260332017c013005d11760098dbc8797004c7d5800f06550ec66578faa860718ac1de4287864245b2133c5e505160af20d4c34f0c42170c2e28f870a41060686d8f588297025c7968181072a12b208dc4d1109d031670791211c2503062c18097046d02ce074843080c7178c37f40618026112c3e3802e80bf004c2a44055802628fa010c0130252046a009c0210796004a010c05500421d1c195405580260f2c14380130796157402a85e11b2e017c24e80630f5e0184059874f1c021394261845d0ec502ce2b1801280c3015406280b3107210d420f8fcb05663534030406586fa34e2031c01307961c44009405f80260f2c2ae805509ba00840098dd9106a2a4440b814b021a0f2c2ae874f08ee072c41985130fda203426184e50f6e428200fc03505b1004e02f80130ea2080400f806501821d54031874a80cb017c0d4401f8ea2004c100802104e6017c00f8065035306a4143406580aa124c706871f0d8a019408680c1854e0a1a032c8710ed60bbc3a6405f80261d4401080c104021cec02f406385c61f0a02fc013003e2abc2418e0d0ea200841399057021a0c0c7fe805f0f0e0bac3b4405f8e4a18ac38f86c508b20d34265802104fe017c30d857b0761017e1328065231a43e442a401f8ea20084139877308ea0bac3d0401384ce1d44010827300c6017c1058013003e077423ac751004209cc3b981a905de1d5a133caaf00420c9c24184751c5a384c7898fd1021a049c13344758ea20084031805f0026007c23a47658af613247b944e58af23dca030c06500c2017c8008bcd09ca334a3aac127050d1d461958020854b04b415285dd08c91d1e01080c1050e1cee78985458e860c9a0d4c06100be06a2272c387179d117e1a685130a890f2e24f8aae8607126c55742f389823df20dcc09703710ab636482ab8a26) (q (ReplayFast.packedGroup 6 0x1e44091805503a6146c3a7467183b6041c28a812303a61d3a23ac055089600ac23a45c594161254153c9fd05ea0bdc4d14253841e094c1054123854e0a8409185dd0bae176c34c44c3898619c401185c48e9f15ec7868bb10add1cee1a4834d150d1bfe1a5834d14f50b2600182c88d331794083857b038919860fa903e8ca30de46b745559af22fdc1c08d728a93340445a89be8a8b15e4328856e82c700ac26083a902c5150e06380b50501130e33884c3017600ba23ac3a910690fce2f883f288cb0e8478643c78a3615da1d8d0f309710db67e38344864b33441bc8cd885af15ec00242c790422a7a160c5450655055e4e48a951172055c55442bf90e60b0445442bd841e150410342b986ae290a022c065008a0acc4788a78851f28448c1424984920a3c1be83871ae109266b58bf1070235a2081c24902060e241c28c148207300c1c58d8e8007000c0818e9b054d000e08f8002854b06941d8412d853e0d5c3b68ec5025a0a943aa846485470d3488e429f899e13441ab41038006047c081428f97e60de45fa40038ea6000a133c53d040d09162bc85931055045e1598045979a2a247ff8bce80070a5c00181171e260a841538f79051e0a3402281411c3a28fc0a3885304ce0914195827122d62a42122c30f0c320cac23a856503f245ac12242678006045c15082671bbe0cac145c20503f240fa133c00310a6045c15385e50542176c2eb8147147e3c4c0a0828d0bba3de41878297038a1864195820503f245ac23a8245953a0af20d0ce2714c506565e58d42822f3a6c001410780fe0e8402a40d9886a02fc201902b00a900362be90928007000c78983250656076c0018f131ef20a842a4828d051e176c13e827304e245ac0ca800d041622840f8887709421d941938117195e0694521850b1bbe153430c8f32801b000c789887703b6000c150828f051a09cc06c827d0132176c2eb85dd054e3c4c0a184a1064e222400640d98006041c1d7400d84e645ac32b876509ea07ec18785e5052e06543a18185195e06942858619038a377c719806501b22a9c5ee8bbb155e034c0d882b30cc22f245e882450019041e00182a7028607ec13981db04fa0264150828d22d63c4c7bc8549051e176c2ee82970e76410c4e8832711122bbc0838195068a0e9476d419586ae157478641078c0a0c3c815857706ae0e94083806514660b5c5538bdd17762abc0ca84fb05662f42001ce1d00060caa08bc51b04be0f1c066876906da0e942a8902b0baa1dba001c11710f20544138827d03ae074c0ed8327034237dc001876504ce143c2868619097e15cc548859d09e5099e21884030dfe02fc3a74003822e054c14f85e502a20c9c43182bf0572074c0ed887904ce000c41b8a9d2305045e001827103e609f441b81d303b617942508765064e040c1ab8117053e050c1518f7900aa017c14582c71486377c77889fb0d32142a163c05f0862100c1d285548517017c14585d5058e290c6ef85430aab230c2bb42c7886232bc38a84030aa90a8e13881f304fa075c0e981db0f860b1c31490c91bee174c7c18055019a0e941a289fb0aed000e4e881db106e3f5c7bc805517aa184c30685d70546050c193832d0ba6410c30281f31c3209f40eb81d3061e0a5c5eb8357198644c41d6857b20563f741fa8477125e0f9c00182d70d161a2434686ad0c9e19941cc8a191452303c27d8c0c97af290c6ef89fb1bee15da5eac42d08ce40aa5e5cd6119b633dc11f8eee978715f42b583a10ee9001600285709777300480d8c089763097410d4a918ae63744002851b1bc115ce2b8857300fe017a513c04f06b9040e08183268007289c16b800300621a243278c1b188a404464143cf879e0d5a53cc2b3155d23c675382d30d1e18d43958c65070e31aa06cc06501b20acc5484195832a1a24346864f0cca29e450c40d980ca23c475380d101b23152577c9a906e922d645a82b3055e330245ac8b51a5d09b61368e9d00d12ab64fd834480cb01945564ab79352403c7148434955f0b4c7538689179239bc5eb48f185a62a4434686650d12193c7f28e571fc60e1c673463381b608fc13486830c663a148cb42bd99c6352c15988f08517155c7908de10579099e14585e504ce3c846f04a3f9d3628fa519ca27006200d45194aad97da2fa41bc8bea82070a8c081814880cb01941c383811a6d01960328d3c954f2ee45de837917751cee4e8873a95270acc5ec4a91979a2a261c3837d19a5289e16b868f0c6a40b43958a269453065416b86890c9e28645148a7981a606c251fc3af028e0a9a39dd00f0656080439d4a33806e3172514cbaf176e3bac5d84a2798b60e0462c4a19978a2f647758bd48e1f107c38740018e563bec0004a119e563fa2502c4010a1106665538198918f231c1718a3293a30cac7f0849f075e07fc43b49c5882e2a220cccaad09c606624d4c0cb1cf926860d28a79020d1c3e38785ac92070d34891905e878b10b477e83c506891eb61a487ac8a73048429c488f8bd617b452a488d911a223a456c9a3134e26a40d489a0846f01f403c823690cb0d1c48147bd90ca0b743de48ab915a060445549c1892a123c4b5499f816202f414048e5a12223924abc337228114e62658183012209ec29c849b1f5a289a481c1cb0b2d21964328902929f28e486d8a4091d3) (ReplayFast.packedGroup 6 0x25b21b0c2df11ed0d1646882e1126d0d0e20c83c086831254177433f8a120c8c0d284f2867b25cc7ba898685df21f4176886885730bbc17688d8855b0bbc17688d085433c9c1d8429f892e435a14bc7030e550a3689b82d113810a2e0ab83691355099e0cf80cc84a7125480c4249830a3dda11dc0b5086508be2f68f908097012c11740839832020c646420d89ca376a010c021041908a6268844b073e3cd48a0914502ea45bc7c2421ba13a05fa010ce170041085620c8944841b00847ab82c883b700540ed41f19dca064a0edc02706ba461a0ebc605153906f62898530835b103c1fa41a79eca12f20d0c4d50b0a2ad20b4c0cb03e1054e1ff8cb4825b27ec77e85ba824700c412c4117893a345a084c3c31ec9030e8aa906a817b34141908d5680ab42b41f14045a16a01146b5837f1ad101161bd83851ae1008602a88230186011402a85db1f06008400d90a5023e29ac05e81231e6208bc04e80e50211030e02280550996429408f8f3102fa1bec0a4867101c902f6265811f0e8e29aa05bc0cb2155011602a80b7004201f400a8023008a3c1430c8572816f02f40228055214a006c015802d205615e40a98573074a086c8b580b722a102f605e8045205502f602a8045017a05a41a0801b005a030a084c0b7041902f600d802d008a015428d80bd018715bc1e386190afa086c05b809d22e502f608b80bd00aa030c24181090c21030e08b8055066e030c1d48395214a10b40018305025a061e6bb86511af904b650382a71db20d3417082e70f7a129c5004117822e01541018a6a822f0cdc05e842d008a146c08b80550186000c1828249140e0a9c0ab845f1355045e2b09074817b0cdc0228055017a030c21685650942045a05ec3370a36030c09680bd0aa104b606180bd154629aa05ec5d705421284096404580aa01140b4818700423c1403e80bd081a1864781865906ed061e0228187081a410c1ba418780aa047c85285e5008a05a41a0833f1046175c0e2861902fa0cd406184a10df61e020b4c07f067a0082032c51b03ca1192022c06500aa01142688fd302d20f648b9416980aa208c08f85dd0bb644241a2802080cb011402a807f07420082022c0551046176c8528045051a1514032412d885a04b40b4406580aa29ac08f90a5104601140328357053e0dac70140658bb617741a280651f060082032c003018601920a9c51b0a89026e12b8280808b01540a9811f06c2054c02a90a51046175c84b800314d6047c03f80210ad60cdc1a1801b005610242b383050ac2080c0fb85a1016e031c1d4809d027e060c712809b085a000c14b8ed905ce01120a9c05514d6047c03f8021066e10240c38169085e01b40a9418780aa01fc010833701861282032c42d00ca198415c4065860a14f4101824900ca0abc42e41698326080c08b4157842a0be44d289fe826b121c550411793f2045c6c7837f1b11045e1c2837b1b31041e08b806481b3051c521409b878a092202ac1db0592061c2c18f3d00aa229c8ca828d03ae026c0d084c302d2211447d80030bae425c08685db060a041c23280d92056085c2c29043035a0fd46dd83471cd203242078eff037a18440a88205034e13dc09a822902ae284a0d3c2a7034e08a624387da837b04342418147040e09940d38305037a06643f285a90e0e3e8c42541bd97f235d41c08d7a834f281c15389ab055a11620c3c2c903ae026c0c381a1893e0eba0c3c1db0592075c2be81a7114e46542ee85d70bb6211404d8f3d00aa061c1ab81a0835b176c2ee856b1caa16820d0c57d232a176c2ee8f7309a60ea4556856e830f15846ec814706ae082c1b68ddf1b8215ba09accf11a1233046ac88b50ca5026e16481a10ed6026a051c267041d026e1649195051a075c04d82770b0204d485f8239042e157c7978ffa8137000c16481d7108a229c086852106ae068427a9195051a0c140ed857d1e7a015423a8169013608a40b481bd0afa043429083570bb61774182827501463ccc19e83a5051610c412440a3889e09d42be81a702d20434290835709ea08741828bc30ed20d140c280a31b82082c0a381ad13ce231c37f831f1a05026e10e85651002094c68f8cf31ade026c0a0804118f234340c391a2837b15f4086852106ae0c140de822984723cbc11d82bd049106f62be85db0bae17740de8f33067a156c0fd913e837b113c13a857d034e0434290835709ea08741828bc30ed20d140c280a31b82082c0a38773035b35b463a8d1d1b22342402081ac834f1dd411941a18592229c8ca828d03b608a42618169034204d42c181d704ee076c79e805511f6465414688a700060c14083902b042e19640de81f1040e050427481a68343000c16481d7108a229c08681db045214848ca8dd50b063cf402a828d098623ec2ed85dd060a041c232902b01b216141ee8e6907ae08e42aa84570aca360c54e81a08aab0434290830505162a7425085548b873dfc38343dd868a0f740518dc104560822290ca0714160a9c2e2834d08b21b2436586f30e4e181c2e185208d331bfc39d8aa084530b240eb857d045209dc09a90bf0472157c79788ea8453076c164857d1e7a01540eb8845232a176c2be80031ee6134c1d485750ade229c2ee830506ae0d140518dc10452051c0a08a9d116a22320e9c49f1a2d048e47981db020e))) (q (q (ReplayFast.packedGroup 6 0x8742508dc516020a5c5734275840a080c0dc408b818e04f410d82c280c7214c1aa802100c618042af81ef011614e41468e0d0e3e02541ce827508550e760f786010dde008422b81cb040e01b42154095804214e41468e0d0e4a18ac265813d195e0b0c37581a50a1a051c04a820704ca22fc2d6819388320e7204ac28d08b5022e031855f03de1804302842d01160d5c250857d105e14ec0c9806d040a02542154179869a0d2c51b40958c0a018c253808b094207bc1aa813d012a43242e88a1f02f23cea253c08b004210bc22dc1cb1c1a1c7c37784578a4e114e1a5839c8117018c0f7860106aa022c229842a86b707bc0358453157604841ad814521920b0c3148e030522384487289571519114e2678121027a1bac161408b899e0484045406380c600840c0c3dd051a0e740c0906680c70d543028565099e018a215c57d1e021da441743a58b0620bc3b488fb074a1c421aac85308b105362c1882f0b3e167427280cd0ea2023c4954095827a0532029c095024a0d54029435386a640ac1d08aac874b13341e58353074208b41f14341898e018a19ec33d05a2263c4bf85b512e50cf65348a4b0b6a295a143c7250c561c7c3778a49050e292a192c6f90e660d02191c97312e20a1e45288651fbd04e61ee83d70c0e1c9c374871d15361c94315871f0d8a129c09c82870302257488d8964850f129c4ad894b050e1512152ca4921ea29020e2c02107ba0f5c303871f0d8a0b444a781c50536114a0e2ca49061a292a0b0c4d100f6009c0b09186835b034c77c4161a3120d7202fc5d900be05842c44195835a15ba0c3c14704f5057e001808c80c3131489e8060811b214c046413789a2025c0bf82730af23d02046c4e1026e02341938559074a0674160413789c2023441c808d068a0b3428d408d89c2057c70e89410af6057c27085e9024213440be86fb029a120c30387250c561c7c37783b102923e4c32e84bb0bc6181404680c90dd6192c0ae900f06de0c8c02f826503fe08140fc8187079a116c1fa856f038a161409b85a92271061e090842b030e0c941588128811b15ec04684d102fa178c2c88447068e0f34288856f038a1da4301415f89c2057c193846105e2120c0ca814f209d06560af84e108c2120c1958265064e134416086eb034a0a940868fab032a104419e8e0d0e3e1b142eb8456867b226c706430d9c1a1c9431586fd0e3e1bbc2f485131fbe440c2c383790a5d094e70687250c56068410882f10b0a3e5a0afc4e10976057c032835c832b1d0c6e381a522bd0596268901f02fe04548b4415f9c3a138425d84d102be05f4193857b09a2181437586a10e860c3412f82630ae61f5c01481dd02c9057e19384e1097613442bd9187022a017c2aa89a91c56057c8b4817f0a62138408a805f135238ac2aa815f22d20bc4086857b1c1a389c38f85850d8a175c2b9856f067a070c12d880f1ebe421478785db040e051c0ca841f04a5176e1328e0d0e3e1c9436285d70c560cf482682528baf1b1416682eb11cd17161b78dc908163eaa2c8c4d10b2205f22ddc4d102420ec40be83d90b23111c80e45798d423e6a25dc11d225505960b2820882bf15ec1d1821102be1da41fa415f89a20e8c0af84ba8acf2c5c5c74555834a0c3412d82630fad146e16f88ac868b06a4170851b03520d14170870512711516253877f12b504e64bc896d027225821d4c3a507523892298c6050f31146e49f84931271138601084c390da214c24bc021073d1166010886c8343389c0d0872e84a7260c129896c88af261c4b98253869a094a1e0cec511610ede26e8dee873b0e741688a3708ae28e21cec95b08ae25721a1c5150c410036010800d10d90cc619882cd10b50cc64a682cf124d0ab688183791fb507862bc878a801b003401084c0801b003424b81e1055a0c3c15cc2ed104d0a7e4b0834b0685078600682ad00420a7a006c00d05da0b7c44c82ad061e003417688271c1a1c9c37487250d4e1c7c35a86ef076d003601084c31c3a383439386e90e3a2a6c392862b0e3e1ad42f48021055a0c3c15c821d08b2003444181e1010245b435b877f083613842c58f3f0782037c26c826906620e7435686808573383439386e90e4a1a9c38f86b50dde00841db82b888cb09cc2be90be88b3008434e42ad855a214c789839e88af0d3422b4341a0ee11bc7ed42c98a2643da156c2c9055a126c35d84f90802119406142ad8042214c43782ef0682116438285ef055a224222cc34108b23d62260c4c120051196076843085933d2416484651ef212b2232c34110de383422c871e8267459409941638886058a1e5c51b08c901fe65683ca80c301fc030418f831e2622290c5e11441134e2f9859085730ae441341e18e4a078426144a7894e259a261c87b05c624da0d4c8d911a206a446944c185da0b7c45144a7931e06a44b943b79f520eda23ac5871f1d0ede24b8f8d082e0d2c26c84dd076e1a6c1c644599f460bba03fc07b00fe12ea22bc4951ed1113e8418970889702448ba4433940a143a217cdb505a20a7a1eec5ed0bd61edc44743d78c0a29121e3c8e3122505460fc8150878b04847fa83b08543110c26082a10f8d0ec62679104875f133c3ab43a98fd23eba1d2c4cb1f3d0e7e42a883305da21321bbc14710090db61038ca702910dae4b9896b2236) (ReplayFast.packedGroup 6 0x3f7c3768a9b0dee0dac16482e5148102e652482e512e1024e13c8021119a024c46d4095882e4472049c4871bd61b2437989031fbe052a045c49100c710ec43540538626283a01fc699020a128454e8d8a804b0094263849b007e11840458094807f008c012803f1fc2008429c888a807f008c0128fe100c50096012809300a600fc0498023004a033c05c812504e61fbc08c860103de0e9205cc2730fde24d418780f302c6298c27480b9085a04142b28dac81730874294860103de10ac216810500da304c6a286331ac500fe0498025007e014e7a48496807f024c49a802305520c3c16a868d0d061a2c35680250bc600fc1d6865d019e09cc02987ef052202e4017845d0f1e0d0c0b3856509463d9c1d1916f09e20f9c207839b1b4a357c3858da2819f008c0128935057d00fe0498025007e09cc10e893500460aa418782d50d1e18d43468683085a04140678565192a11946b29027182a07d47978d47191608fc39640cf84e61fbc49a82a9061e0b5434786350c0207bc28a82a114c610ac2748c93019e01b477d8c12807f024c49a8025085a008c082803f0226159453184e91b59044e154830f05aa1a24728852903de298c2748d451a5a3a7c0f18d7b1aa206cc6fb403f8046041421682a9061e0b54345864d089a008417983c1024e159464a8d25102a0a6c01f8112824f18040f785150f860a82092c73f01e611141a941059506271456140f38232049433e87110522072205cc1d10391024e0128021004624d444540899ece084408285890fc2067c0094029893a3762012c2290042049c1d8802501261c8401481c1037e041404440938242009432e81270762024c148802305520c3c16a868b0c9a3874836816d017213a4531808901e604ec03f85651a4e3bdc64b40b98242133c2f1864b0b76186a012c021004a02e41d74025824e133c090817d076203940cd836d04fa28bc012413992b20b744a341278042008c86a849d21e2376468b83470223434c42787ed0213107c0ac40b982420f04179406380424352011c063004600843ae407f83de4322031c063000601fa04ac5090a1e100404a407f804601fc1cf4095867e13cc3e1813d02a1022e35d849b0ee2042425e407f80c6008c302808b06561184193855904e2120c178830100fe0ea4272814f1f5501fe19582710ab2033423084cb064e38741d384e70baa17642248fab00fe171421283fd06ee15dc0e18df7037e41ec105408b8116075c706871f0db21b1437780631c3a022c01180950172285c08889770352235c26884a882230a6414d8fa681730bac4bb86c0812b383438e86cd0e3e17a40b6830f00460aa40998095142e3dfc1a880b905a62354345886109ba1934220811081730b7c14d886111e9025647182eb05c20c341a289430a2a094a045c02300c612b404a84830242022c05c83af011204ec123813305e2243439740b98046018c2568095090638740458e0d0e4e1ba438f86b507620204090830f05520bac17082d312ee1a246df872f0d2a093c17882fd048e105409d850101120a7c4c7409582420f1423583bb00520222045c12107620bcc32583cd0cb61f842788a2f0196103c2dd81c68113048425d84cf02fa02e40f487c31c49020e30081ef0abe2032031c02100c501f61a68fde80f3126c7cc877680c719bc011c0230006008c70981271c2e04340b0406184320182012c44721c9008e4298023004a018c30081ef10750096011860103de0a4c031802508b232b429c8079097614648888ddf1cd23cb203cc459004a14e41ab807903b201ac22540798046009422c8cad0a720a3430081ef0526018c28c880d2222103404a8e0d0ea20e7438f4025804618040f7829300c6181422c80250b06134404b8e5d00f212842908dc480f3134430081df21ca1d2c32481ea804b181422c842f0046018c216802509420d5c6d48d9303260bfa012c60103de0a4c0ef8abb0242133c8728ec5004a0d6c10540258bc61c4423483388047008c012806304ee1c6403c84b120520d5c59a8b8716e60c840bc40798046018c01282770e320f7403c828d115501e60118341004b008c436816d00c6087429c828d0112160c04b827b09760454706871f0e4a1bbc37e862b00f2072c0dc802500fa020c0c38c7d00320d742ae80ab067610941fa4083897632b4265816d1b26020c00c81f90aba022c1064089804621b429c818080fb147c1a6844f055a44ba03cc3dd109244bc45287f50549014e0ec8052804b07b4137402387ba0224012807d002a008c03c886d157618941eb81390c0e02ac7cd8725067a10441328f4e82970a644cc408980c60d54436814b038a09dc7cd809709a20eb40b683d7043a181410b821b0942359c6468d8101aa0c5c12082691cce02220e2c35507ae018c30284a106ae114c6c9414b90da0d541eb83dd0c0e1c7c39286ef0db218ac09c8097067a07147bf83470f3e165c20881cb0b5a2294291831d0b8e3cb404b8ee907421c4408a814b14bd0716392862b0e3e1bbc14382d1064504e60e2813886ab21b4114c4cf0bc63cea029c06b00a5058642588610fb5018e4298062829b45a4114802e80c7018c1aa80210c0a401c1468275029a09dc3d0414d8c0a018c1aa8583200e0584010828d04ea025c26885650c0207bc045814c84eb401c13a8097075a)) (q (ReplayFast.packedGroup 6 0x1bcc03e8a2a8453287424e814b000624fc7eb8d31134e28b412386c30451091e50e814b087617e42898a2a8463052c114d05f14550886575821b97260df45c34219875a003210bc587059244642d342159d5a3acc2df4211802a1b82106c0211261082e010892684130c747d0415b81d2056a0fac2f503410236046860503df0054252405f80be08420a5c0210295056e1ea815b1e9507b639186790cfd07ae3dc84e883d3037c76041e3844e0a5a0efcb0f0c35023600a808c81230054010908a80c315f411c8ebb012201820eec487038507460e8801500421ec20e8c85312360bac0e841d98e6a462a0e8c003133507261e18dcb044210b4762835719423ed439e41c7802a422a0e2c0152069070e00a8331130243644ee41bf8f0a00b48e241bd802a1a7a0d3c327002a0694711419b8b0e17d454d86f7141e0abc0de4193893e11820a8c015060904d600a813e822b00543d8410f837e00840ee4109891a42ba07dc10901f62252084c57b1fa6025604a893281f70b8c4d640f39bbe3bf489883da812b0b7c4d640938a7627ea01fc7150ab50056010803f002a1e5c16f87d0807f005401f80931c2e2272049c003007f064c01f80950126431c00a80fb03b203cc38d848f0b0209dc706871f0e3a1b1454d86cd222e043c24d84b1034e070c6a08e150b0a1f340e840fb90a6064a04ac093002a00fc863809503b207242f6848d0c0e1c9c374871d153643f483184dd1d1a054430f824f1bde1fdc3f980e10f52392a04ac03f1e92064a049c03f218e00544cb8193218e00547a490ce8117024c84c8946807f064c01f88531fc2022c079801503b20254084814d1c1a18b438d408b807e064c7f088530a72005408a403f81e600541548135011600fc55f8ab110ae2a145648929153e17a4303843b0a3a43f4397871f1bde10dc117824f07de1b1420e841501f61a1a01fc08b026a03cc01f4095821e2a8201fc015085a2a7401f84a1012a0d5c5558a8f227629fa04ace0d0e3e1b1404a8a81222e2a6204ac215076d022e0798015026a025400a819310a60a2400a819310a622cc0c98853026a03cc04585611bb2120c0cd408b8326214c09a808a812b2afc5588a85058e025454f419b8be6005426e821509a613fc17886e7058a1b4444b8a14826b03cc0c98015126a04d455f8ab1150a1a8c564848b082e09cc19485ed0a3a0bc47244135832624d400a885303b207140e440f3826a064c079827b021a00547f0885303b214e40cd8861021d066e00a88531fc205368678996826b00540c980f310a63f8408ac88b0f521eba084c81f026903ce00a8193038e04542c184d1012e053c0cd81c903b2122c13a814d0942042430081ef0aae0a4c28b80f2821300540ec81c90916160c084836903a31e9c563414da00e064a08ac4d1012e160c13983290976424c13d817f03a204540a6419b8236071a045c0150336107c26983110115071620f848b0be613742698e21038907663da8ab28393270c56041c7802a13020d4c4dd083e06a20e2c01514e1070e52e82d1130907061ba8d9a821f26d4523408b92a61fcc3fb8a6d148e137433a808b1f9a1ce436786d10842104c3398e8d0d8a1b9c2c788710a02043c72541b989ba06a627f823120ed066e248904a8327005440b418788322afa0c0c55d07c1052e4b682df142504f633a87391d2104ee26e84d3077e1c3a09cc3110a55046604780f082271c1c1de405580aa10b2067c00311bd024e16e82df12b1020e1a6895a804b0dc47ef4023869616547d44015804200943ae8853004200943ae8625017e02c40138015004621b46568abb20ce020c21a835d0f3e0d34049408390120b943d2402581063f840108023004a214c0884025804600840418fe1004a044c08c81388107009404180cf1c1e120c7eb90c710a60084099832b064e081417888df1f461f5438383c7083e0ef2067c0230042044409d8f490042044410e813d05be1e8c4c880cf133904f651a8a310fba033a09dca1b12e9033e1a680ce82330a6416f89031449044608888e105c2251a088c2eb05be23fa082c34d022102e620f84d2807f10b41ab803e8107008c01080250172431c08290d504ee128454e813b01061b2415581188223144c27e40838a5218040f7855f21720a4c035806d010614642cc859b0aae0334734813d1a76356c66682c3047e3bbc84e8cf48213134404b8275029e3672082c34d022502e601280b9069a0084833405385921bf437887370e12014a079c711029502e601281050042060413c8111043a02e407985131fbe1bd437786cb0212061c1928dea830f294417289788303008445f4167887617dc2e441638be2152a0b0c6c30d8a2a6c372815189ba0c520a7cddf0c920f8a0a5c209041601ac28c880d21fe155c23383350a6d049e7ef86ed0dde2a6c38380538b0e014a092d11b1cf63f7a082c0250042008c0828113024a049a09dc127022604ec88a8deb130104ee14d82e510e22962093d0d11321049601090d5043a049417287a3019d049640380ce823329d4172899a822729341728974820b29dc172899c8127024c13c821d004202e40798fdf08be1bbc383810908ea29f2079c02102e6033c53382e51319033e20f8f611f4a41e424886a50dca1c1c30f83930a0616b402b80db063e063471a40b98172) (ReplayFast.packedGroup 6 0x1374743802311ca022451b404f809e074c526404f8042013a0bbc0211bfe071a057c18b048207a433380ae82e7173483d4007800e07b20b5c0071dcd058600391b282bb001c4434151800e19e2095c0071d85047e0038422815f001c0574109800e09aa07fc0070e51032e0038e5e818b145412240c19e3e0522059c41f11d102a66bc82af1a85020e1a58082814f122c0b0905e80fb075470f407785ba268a03ac49d052501ce88b841906061b22038c01513c901be175836080c305341a681c680ab00842af856304fe0452017c40104cd001e00a8055005e001c16880210ef1015600382cf005d013e30281c6805f00bc0018015000e057c3d982cd0f2900be01780210f0500be0038015059a1eaa003c109000e00bc3a482e30f7d00be174800702121d1416e8748800f001c0958007005e00843d1402f8212001c1658806800f04240598007005e1d9c16e8760805f0b8417387be80130f247a54007809e018401782b700e201dc03a8c69000e31cc6d08640800f01dc017807100c2001c02a8c88800f01840388077005e0adc3ad8c73018a05ac620825b190e05dc23c8c7f13f601c403b8009000e029c05485290a9a317c15a8f1b03cd015612d818e809f0314030802f04b601c403b80cb056e05ac6208c87213a31cc027840d01fe31fa027c07700e207c2017c25b018a01842f08071005e032c0648409080a0c2402a804f02d61d7c25a856d0bbe17fc2fe82ab02e636ec156811e805f096c0628061005e015432b807100ea01bc3ad8c6302a20304039815d00f9054603a80710cae05ac61e8c6d1b9e1ff407fc47902ed01f61d0871080e7389401580ff04f60eaa02ac0610cae01547498e5a80ab018412d823a805f096c062806100e215ac01785ff0bfa0c140b983b91b76013c08f816b02a100be062856b0bc200bc7ad804f0ebe12d4386404f84b6018403980710ef900be2b5807d06ce1344877902b032215f405a806100de057480f802f009e01520a8c2ad055501f612d80c500c201c46e78fbb075600ac0a8816b22d20aac0bb82ad190231ec14f824700fa1fc2123c2470dc637f2156c17700e218746428479188d0aae0388c7718e230fc23c883109b220b20a8c25b00c201cc0388c4f18a218740a88c4a84b70314274423b80e201d46378c6d0c3a318a0f8cc89031f1874643407d85ea01f20bbc7e705ea1f22062c5e122910186030858110be15a404b82ad048e1b0c155807300ee3d7426c86df0e7205dc3df87e305be1a5c21e8783018a1eaa0bbc2dd0f82381c3e24061812e01840f882ad00ee01c412386b31e7e063a030c177012e1314156823b04b6200c409841700c20bd43ec4061812e131411d807300ea018212dc09700e601d415f82c3083e01866758cef045a08ac12d917d00c10b0e04b82c308360bd43e042c380e601d4675822b062e33b211dcf5f047645c215fc07300ea1f7c3df8f4305be1acc3c186931c2e0b6c3d542ad8fe20b7403e4247848e0aae3f582dd0f95091e36b807300ee3d72117c0151b7507c640182dd0fb1063e3ef82dd0f8105de0bb879a816726bc059411f98c2323c2968c808167450c08f80b3093e3cc41ea86448167127c117874d06ae063c07284cb0bc202cc30581f10a1e458400d8f18831f047c79840b38996143c21980b2823f047c11741098212063c118c49f052508be1839142827b1bac0664109845e08c409e883d046208bc09e824700ee01cc421810910523ce436d86d10d8e12146f584ab06f21a12123c22f046204f426c8842821308bc118813d0ea6042209ec003048e0a4c24e881b027a20b2123c293093a091c16f82aa848f091c36d86c70f1a1e2421f8f7b0f290aae12386db0d8e1f1421e8f7b0f9d091e03980771e7236e440c4231845e214441f8831052601cc03b84af0db61b1c24e814b20be211a117c18f045e000c3a0422f8bc23f540018306831f000c084c1090f4504ae00a87ba82130b7c3ee40bb804225c202fc01502be008430285e900be071c123849320e1017e010801509c2133c302815f048e070c24684dd21fa38342c287270dd2063c88382710256042413780bb00bd04262468e0d0e4e1ba426e91070e3a1b3487e872f049e17a434281091c2a38841b286ae831f123470687270dd21c74366871f0db243f426e872f049e17a43028439088608c4117847b04de0fe474a84d7031e37d2154c57f1d1d05360e2814c80ab025c02a879e854b09dc2e042a1922a057c487429f988611cc640428f99f6314c1d98cfc82071c04898810283e307c4147429b853221020b4c37306ea00b40b442938c26383c195820510ed0a461398918851b16042b190ba8513074400a815f02290a1e476815f11dd09e6165801513c102e624580b884eb107c7d28fa0831f03840c741e9831607a2084c5ed021109c600a892284df00543234253802a27ba099d09b04a6263c7a4813284a7094c4c6904304dd094e129898a84df426c4c8801502be262a109c0150425094e129899112f20da4137849d08fe101c1a3877112ed09be22f814a84a718144c58247802a057c1094231845e0ac43974229a1f616a203ec02100fa08c4518407d80fa008449f8015045108c600a823080fb075403e4231927e0b344d34229934e0b2c501407d8c1e287424e8229029615841188a2d0d92)))) (q (q (ReplayFast.packedGroup 6 0x7e4575400d801a185c30a800f029e469c6ef80191e5a1794139886c8033003430a8ddf0c2e003c0a791a707b6372404085e50cf60102007c00d1bbe173430a81810bc60d5c006801902a6003a00cc00d1bbe185432c812c801f07545ce400d8012009c2f0800d040207ec00c8b3f16a6006c2dc8565231a14a40078caf075a2cb414b8907003a2bf4317822b1ca206dc5af401b801a080400c8b3f03f62d4c0da85e5002a00d400485e10bc618545c68ff1071603741ab8ed5171e01a41d684a10c5e18c414b864f1ca219a457e919b039e3d145bc8b0909663c7c097817516363bac5924019801a080400485e10bc618541c0838306fa006c5a18b81173600d41ab8ed5002a12841d6829709ea00647a284b3008604fc58e80670bc617945978149007e0aea021c4f50bca005403386170bc60614597850b07be456c01fc16d025d006e1be8383070200341008009004e09942f085e30bca16e48c68585001e32bc1d68297003a09cc0a681ef038e170c2d5400d80ce00242f1821b06ae0eb480983d3052e2c0a005c3d3052e2bf2004c5cd0b96178c2f2821d001219ec0ff906f040207cc87f83730441002610e800d007e002400e8dc91bbe40cc77e801b0a5201045658ad515be2b8c7a583ad15d607ec0498ad715da3f04005866c808300746e4801b1dfa40cc07785e10bc601040218047174612842828b03174e2cd404c9161031a05b40f3830f1cc9011e1c48b8680873724049902b1275010601b80351679007600480ef004e178c02185b9231a095c007801d0806119c657832709ea3c3c0d2819d02920194513804115fa2b2c1be8afa8083178c6578065144e38cc0c285cd1fb238bc3a7816d036601045708b3f165a1d8c58d4041808e2b5456f8ae9159e2b44197804101f205aa023c37d167a0f7c59540439606245c1104009840a07e4023805b1606010c004405b8c2e17842f1861516922c0c5ac8b931732245c02d81b506662e1c1bd804101e9011e0fc82050b9a172c30a8dc91bbe0ffc77e802d0aa6095c2d9916b1e0500fe01f8047040a2e72023c03f001a006410e804715ca2e341c18b9d173607ec058403f801a006410e803f008e404c10e800d003200fc0fd809f0163178c2f084a109060874006801901ce185c00a80b121d2026400b8786816308740068019008e039c2e685cb0bc2178c2f28fab09aa069c79481c7029a070c2ad843b069a2094144409f8c2e17842f2801510ee143c0618b330425011e07386170c2a377c8d383db013a027c00d80491dda17842f18fab231d00fe30b86151ce6039401f8ddf234e0f6a01fc1f9040a17342e585571726081430b85e10bc618542f2837f174612840a38fab03be069c008803986d2045200cc6170bc6185457f801915f60d5c0a783e115fa0cdc1c0835d008e2b2a00cc38716060814565400d8162087400c8081001a00e40c88b93017e0d1c01f419184a2009c30b8615029e377c38a8efd0cb232ba01fc2510c2e178430a81fb0b72159401f8caf029e0f8c2b5918c8073094401386170b9a172c30a820503f22e4c0a787151dfa32bc2c98552801b006404086170bc2178c30a8039173a2e4c0a78357170e0e1c34c838515d600341bb8ba28073006404086170bc2178c30a85e5040a00e41f2819115ca2b7c1c283b50d322b9c108800d0942069c7d541918b9a18547f88ddf0303024c2b740398102185c2f1861506ae0eb40a783e115c22cfc19b80d11d42289c3188b090c7600e459640198102185c2f1861506c6006403380d106fa0e0405f901317022d0c0fd835707c23a843178e510ad6064205fc251004e185c2f1861501de060405f8b86803301741b180810c2e17842f186150032091401d824715d602fc0fc8b8716b20dec19781b501eb2e8c25081470a0a05140ef8ba7166a2c840c680f502d711e40b5424781de094401386170bc6185410281818b720a048c6800f080632bc193856b1e1e0f8c0a481e5144d00661b186170bc6185400c820515ca0de456f835707c20cdc5138acd00220da42b580552319006630b85e30c2a2e745758379170e0d5c76a8019008e060205fc5e3003245aa058c081017e02c211bc1dd038d02fe30b85e306ae0f2c513818309c102c604086170c2a02c411b814f048e02fa11bc5cd0c2a08dc05f8ddf0ae9091e058837d048a088c5b2820515b109165a4820515a908de1bd837d043a185c2f085e30d32003411b8223168a0ddc56a42378c2e2d8c1bb8ad8817f2cfc1118b5e804f009c2f2875c81632cf41118b5c804f02fc013836f0bc6185430b81db016209dc11b8431040207fc809419196aa06447e08b9e83db17842f281ec84770ac44df41f1856217ea0f6c2130bc2179426e81c283d317842f2890883cf150c4cf85cd0b9603bc007915d050100fe30b85e30c2a03bc01f80bf03b610c201fc5cd0b96003c01f41d5870e2e1a0c8cb55173e14b45c6418f95ae2b842968aec82ef03541138268817b13240ed40b9817a0c5c18c8cfe8113122c269404f81122954010804f12f90226010897d10a60bac488404f802a0b2c4ec4023802a291c0118021038e292c0278a491bb2127c520814b054e02e2027c023149600844a5829b1361008e523804f029605dc5248513002a26c402f8a4d0042345c84b894b090617542e982851482) (q (ReplayFast.packedGroup 6 0x3b545ce85650a5200ac8378051005a0cdc33d83e1015608b48d68b61161639c43358efa8073000401385e3070e0e0401c8b5916a22d4c1ab91a70eb204041d68af5166e2d6c12185a50ef500e61c083870002002c00485e10bca00ac2db85650a5200e47f8853b00822e2201cc6170bc618542f283571daa41bc0288759005a0cdc33d83e1015608b40978b5f161239c43358e368057009c01c4001804e002c00485e10bc62db456d8b4d201a00043178e51070e0e045b48b6b16e61d640808565167241a45e3400180120e1c5b485e307022dac19a91a7144e0002013c009007e009c015820e807f005401385cd0c2a36ec4fb8570804f002c00485e10bca009c01f8aeb15ca14f4021caed0083169419581ee807f00fc10e8027001601042a0853d03ee23040218b9f04860c7442c40438bc217941c08b950486169442c830f03dd01060058027173a01045d5854d202501062e685cb0b0a010c2a8403f804e002c020803f0a8215345ce8bab0087010c2db8b488087169412185e3070e2e1c1ab91a7075a1dec581403f8016010401390130a7a07dc460803f172a0e045cf403f8b9a178c30a803f171a0df45c0921d06ae18c41d6863b010e2bfc7a2856e807f17842f2803e8083009c00585e10bca2bac572853d03ee2bb456a803f8b4a06f4046891c804f002c0048b7316da2b6c2a0838116d5002e013800b00121784021803f0aca14a40238ae700822b7c1bd82bd15c1010656a8ae700122b6c30b85e30c2a0d5c1e983ad03b608e45658041010e1094214863d1f9e3a14066906504be2b5a023c5e10016010c01f80090aca0af400485e3008e015402d403f95d62d245d1803f00a9010e0138043001600242f085e30bca0054107832b040e15940f7814d038e14f42a0825f00c23d841098505168e2dc45c88ba9006a0c2c0c2815c80c3005430b85e10bca173c26a830b033a070c25c84e304dd010e01385e115d615945a7850515d2010c859854104be2b8400485e10bca0cac0e1902508f22b3a021c00b0073002410340278072002c56a8009004e081c0048ad315ba062c56d824115d614f42a08aed15c20fe402e8225019500e60218027001600e40a48009057a002419485e10bc617940518061001202045b5806516fd0206004808116ce2ca45ba8b1507f2093c07f408180ae4874317806516ee2cac5c483f902a101962f185e506ae3b541e991ad02da4874318863b006a3b5c57c8f2515e100ee0048b6b16f22cb43988afc8073010c01d8027001600242e6861502860af4051806500723f642b74039801200e400086370c4e02041be8b6b16f202e457e824102ed02060048b7716d22c1c59580a515f501962f1835707a6407c2704043804e002c00485e316722cec1208043167e0df459e835707860f4c5a08af307e212240c58b268087002415e403b8086002c00485e3008e00ec573805b96de2e3c1be8b8306ae0f4c1d681e3160100ee00485e300aa2b6c56e8ae1048201741bd8adf06ae0f0c1e983ad15c62b2c1f8803b01aa089c31c818b15a5015600485e307120e0c5bf8b6b06ae0f4c1d681e315f9011e56a8b3f07062d12021c009004e002c15e40418bc6075c485403f87fe3b8c023402780562df401f86170c2a03cc575800b004e2d2201fc00b00562bac5a48b7d00122dcc1948b35063600fc013cb93004e086a01fc5e3004613b45c3834902f228f201cc00901b6034457b402b8bc21592013caeb006a00245b982410c2e178c30a8b350316009c1f88b991e8a0cdc1e18b0306b202940ef402795d600245b980db0255002e0e584110036002c56f802706c6003c2f085e30bca05340e385270dea1aa40ee838c804f00245b480db0bca17342e585e10bc6086c5bf81f70aca2a8c1c18b510a5216145c1823f23320cac595866703de05340e3832120f2084c0d88505031a2e12005c5e30bca0144791802715c200ac33d821d06ae0eb40054027807201440138ae306660fc40048adb1e46185c2e685cb0bc2178c30a85e506ae41bc1d681db07a619ec11a8acb15d607dc5518ad70b0a003c12e81ef029a071c83c82130732139435882488073178c1ab85e5005619ec10e80090bc20eb41e9829715ee2c0c0fb856515ea14a457883210c6500ae028880a804f178c19b83c306bd006e2f085e30bca003c03040198bc2178c2f28060801f0024195400d8bc2178c2f2814d038e0d3c1084009801207ec00c8009801e00242f085e5001a27ec00d8b93002a009c13982a106d20a2448c40278bc2179401c81c28037003c2f085b10ac90036007800d0012009c30b85e10bc6006c10082050abe2b5456b8015005609cc13e828705660abc5678add0cee218c23b910a805700540078585001a09942f085e30bca07bc0a681c7038610ec1a6848715be405c76a8535005624cc14e822908a900ae00a800d05660abc5678f1f15b9006e2e685cb0bc2178c2f2855721fe2d640158335170e006c01f827300c100fe00a800d15d603ac00780090bc2026c14382b3064e3c7c590401b8b960312007c00d003607ec007401b8b9a185400d801d9bbe15ba00dc01d040a006c00485e10bca2e4c5d58b590a5a04541448290803b006c00685cd0bc218542b78ddf031e2bac02a85648037172c30a801b03f620ba00dc5cd0b96154c00cc00d001f) (ReplayFast.packedGroup 6 0x6646ef84b68027004c8dc8ba280270d8c00680090c2a16fc008c0010b9617840fe8172801b161400080670012185c2f085e30bca00341958019038e004424a8e0d1b7e1c9426a86a722ee142a008c0010bca1784004800d065601b42f181c70032005430b801309c200ac0a381410a1e142423b8011200a05fc0e1802f090e09842a4402b801a13842f085e50bc6002419581c70026000403680190c2e3cc40158145005a142c20190050022098c09e402d800200ac0a2800d09c2185c0be85e10bca178c004832b038e004c0368015081e11dc0cf80cd04c22c4c04a402b89c2185c0be8015221d009e00085e300320d5c7978afb165600245b480010bca178403585e3064246ec45b8b0702de411c59140138bc6185405e8cad0eda1952006c5e30bc212840064011802a00242f08b6916562c645bb8321047500362f085e3153a17842f2800d00be003c0a6400d8b0a17842f2800d001e4354000806b0bc2178c2f28019042605340e38b8320f20d5c1ae91a703de025c1e98b8f025e0a94586855f00220da40e8400d8012000430a8b010026003411c401380122dbc00a8013168a089c19581e880270004006c2031745002e00085e31ed900060058001005600b4009802707060e241c58001001a109c5c6402d9f2a004a013c0130002009c01684271f2900b6009800b0002178c1ab8adf06f62b84015ca231de1009e0098001001218542e085bf15ca0dfc1c28ae102022b7a009c00b0bc2178c0158ae700762b840098adf06f200cc57240138056002c2f18ed500262b3c0d181348027178c1ab802b15ce00ec570805d00122b6c0008615005a00fc02083d3009a3d142df8ae506ba009c0238013047e08f456b822f15b1004e57183e900122b6c2e68615002607942ba4013801600042d180090c2a087447d82330212061400940478bc601341ae8001001218541ab83d30b7e185c0ed8ed50016179433d81f7011e025c1168ad708ee46b456c8add1e3a2b32020c03f0056178c1ab8ae7001200042f0804100870aa425040419596178c1ab83ad00122b6c00085a30c2e18542d783e1066e41bc56a877b047a15ac56c403f80562baa016c00100120782015c0090bc600b4015803b16de2e0c1ab91a7066a0eb4580906f03c62d1201dc00b0002002430a8b4f0a0a00ea015c02d001600242f085e3007e00ac0198b6e805700b4015803f8002002430a803b8b82024c2df402b806e002c01680010b4600ec5d18b310b5e00ac5d2403b8816185c2e78ddf0a0a07aa016c0010b4600242f1802d06ae086c0068387006e0df45c68b6b0b5e2cb45ca802b84860962006c5e306ae003410d800b0002168c004802b16d214147fb85af165603a45c48afb0486048a016c02d007600241be8b6b0002086c1c38b8d0b5e2e5412185a300120df45b5803700820c3c00c403b801a178c00585e1005600ce28284a0805b0eb400485e30bca00b45c78b6b00660f4c57e8297043a089c2758b3e8067178c2f084a10002002430a85bf0bc6185c0ed800b165a00cc5c583371e8a289c83780f115fa2c24460847702e200ea019c00b165a13d45c68001001218545b580db0bc60eb402b85a3072a0fa46eb84b30d7e1af419686ad02a20e5c5bc84a3034a0852016c5e30c2a185c0ed8057000200241c08033084e0aa401f84b3172e0cb41f8802d00862d0a016c02d165e00245b6800b0002168c2f288b10232001c23b8b7a808700245b683ad243a18bc3558398807f2cbc0048b6d0016178c19b8f45144e41bc57f80f116162d0c23b817110ce2dea019c5e3070200cc2f084a08067002c00086170b9e2e6c2008427078607aa006c56707124082005c0090656178c006803f0036002c1ab800916d22e1430b85e10bc61794595818d064200cc58381430a12094c5c14033806639940b684e08017000400580090bc2178c2f2842704a6010c2508b6e8087178c2f085e5001600042138253001a00fc00d804301fa050c5c18ba116620f4c8d6818d06422c040b68e4c8087002c00084272339010606d826c807f00340058001007e01045d08043172217842f184a106fa109c1ab8b8480870ffc5118374808300fc006800b07062e448198389170900fe006800b008600fc0208383163501068198389163100fe021800d001600042f085e3007e2c7c02084a106fa109c1ab8b18808700340058001001218540cb803f08e211e400a804116de2e3c7518b57037e39e42de40418bc2178c2508411001217842f185e5084e0cac10887ad038d00fe004832b0bc217940e1400d8c2e17842f1800d15ce142454e400d8016000400485e10bc61284213835715be0cac00640398a1207b2005c00b0002002430a85bf0b82185c2f085e3012600e48858ae68073185c2f085e3221640e2015cb7f17020e0456f4027801240340718ada8017185c24185071f2900060138009040e178c015803915be3b541ab800100162b94071802715ae185c2f086150bca41bc028802d066a0cdc33d8ae107c202ac11683eb235e2b645758acd0aca14a400a801102aa061409f915b159e11e45744039801600ac5728001001217842f2837915c22bac2b2853b008500ae00585e1007200ac5c0837d171a2e742b2853b003b173430a801c8057002c013803916aa002480686170bc2178c30a85e506ae))) (q (q (ReplayFast.packedGroup 6 0x1a34333801d00622f845e281fb152500c60d78e3b03122f4a00fc03f061e007c0188bb917c630045ed803d031a13ec33181ad039a061a018c061006a00c462e406181ba0e0400a80690c6218d431d86670d1e00740308c9f1a1e315c15983b902d20a3c042406185b23a5c667401f97fa3444665801f1a41017e02c83270656012400bc017064e0474408404981ce027400b8049002a030202cc11b000500fe001802100ae08c40998e1d007e25ac4bf805b12f500fe0018021046204cc02c8e1d0166410c02b82930906017c01f895b0076259201fc003004208c4099805f2086015c1498483007e25cc0b18998807f000c11880210266105c0018021046204cc02f904300ae0a4c24184dd037213fc01f897080bf016401080570106258a02cc00302360164010900280bb08c400140599c3a000c01082310266016402d80030042015c4b5841f0526120c09d405b8006107c1498483069a3dfc089405980060084118813300ae25cc1a680590ac2000c01082310266015c4b9834d0526120c4bf843b08a21b2437e86a70de626642fb83690a2637e41c6838f0a5e14cc29284db09be108401a824d025501660018057004225cc4bf8293090634c430689990bce152a02bc075000501565e782b117e5014605c837b1a01013603e8002808f183c0014027834a391a006c0c71c11000e001802710a60032001c003001b0084006404389220762020c1f11d1900fe7028dea807737ac23e8db2801300241fa40398a1210cc723400987460022019c4c5001100be25f8008805b055c14582a72016281a015c2f709a50036006808a804f0034088401d801a0b5200dc0df015d006644288ba801b005400640139aaa0c8468140118c8a087c287400f8022295c010894d002a26cc007804f0536294a007d043001d004600a89b300422534142800f1bfe425c68b811714a6013c2f384830046144c1a685c905d62394480858105da217c457400f8042070a000c0011fcd003601080110026003c0068019021a181404882d1059e125400d907d001207d448f401989c2006413d86050122006e277827080330b3c16888ca8027003c02f84e100263e64007801309c200340118495069a13bc706871f0dde1b1400c81a1004224840ab879d08763b6484784548033181401082108027003c00680090022008c24a905c80231384090800f00be01e4270400f801a00840e2400d90a6057c005c003102d0026005800f001a00240088411125a296c20f8a61082e43bc51d4011801e003452e801114c2002c007800d03a6045c52d8a4f0546008a008c00f001a2974527801114be002c007800d0ac200a444980230546296a008c00f001a085c527400f8022003c0098e1d157a2a5c0398aa48027003c70e8019001600441d68013085a0d2c1ab801b05263d341958d8d04ca066413a8a8a8037006400580110696004c0a58ab9208601cc0ac804e8033004c008841708322ae2009c00b03260022008c00b0012064c00780110026002c0048015003218342ac904300060a4c193832b026e12ec57781fb040a042c0a1801d003626a421a401d80020a54513401b802a041c0944019a086134414986091ea20c9c25d816505822bbc4d4815b07b2036437540138006257c16f8a0c8023000c00580091e9243bc037895e801f002c8368008801b003401082dd12790036165800b00120054006849f125a1f4c0e98dd9082213540388dc313c5003600a800d138e09e44ef80a713a5003600a800b04f2002487884b10052045c4e9834713be278c09280708017002c00a800d001e057c4f0400f804200540af9048801b0084137400b80421a42004c02100120b7c4404009913e0bb449e4001800217842f185e5001e08da000c0010026051400680090c2a002c2df85e30b9a0cac00c8b8323520d5a005c0130002002400d80110016051419580191705006e00991850001004e0098ba3003a004c008800b003500760068013174a00245b78243163e000430a85a30b7a16fc1018b4503fa2d5c8208e850d0639d458090050037006c5c140138026003400080090c2a007401385bd0056003400485e10bc62eac5908b73173a2e4c12183ef00b216940718379170e0d5c1d68b35031246ac08f402b81da14146e94027803a004c00680090bc2178c30a8011006616fa008c00d00210076006801c8027009c009800d001218542de8411000217342e585e10bc6179419581ef003205340358159170e0a247348550804f000410181fd001a0024015802716722d2c5888b47166e2c1412182b3032e0fec0168b26805700040048617028e0cac01c8ba0804f004c0008027200a00ac0fe800d001217842f2832b005e045400c8b8916a22c645c28b071656163412182b3032e00b606f8160804f00042f08203005615942d181fd001a002430b85e3005a0cac0c1802700860d5a013c02f004e006457d402f801200645b44027801a0024013824320d22d6a013c77b075a0864013402d8bc200ac2b285a3001a00245d28b6f163e2e84580824307f601640cb86428057000400980ed001a17342e585d103fa01fc2af855b06c6002c47e800f0002019c009841107221a9c39285e100322d4458c8e0d056603ea009d1b90026003400486150b7e172c30b85cd0ba2173c5d28b6f0a0e2e845cd8b8f0b4a) (ReplayFast.packedGroup 6 0x2041e88194801701e403980251a0200840054005800e007c0398efd004a014402683cf000a004a016c007003e01e40398efd004a02e46808051005a00c4239846f1292328a018c021009d00b603c8007003e14248078073004214fc042804e804f001c00f8079018641ac05a80c911f2403a012c007003e01e40128caf00da08148354025804a08140364025800e007c03c8025201e41aa012c4c901861422008c007003e01cc03c8021002200940368087009a00c402d8d01040a030c83586b90a11009601080790022001c039804d004a0b941064025859604cc4b984910075004603c802100e6001c00f8011004e00948078ab700ae3bf4043916f06d213746ba40278022008403c80730082015c003801f00da3bf40438369004e030c033805b1ae6015401881a300f9009e02b8369008217d4031850909f21324017802300620bfc3fd401180f2020c0204007802a104403980790042001c008850d0a1e3bc4026802f005a26a40134011806a0044099808b008a0e140464045808a018414d8028808b0b2c0268090802300d400b8411083e021c1b4848b09ba011403280110632010403182af0562144c29986d3090101964d489a10381011668a8ef11a3500460228ef109ed001e00a841100e601e40108011000e024c01ac08f001a0b2c4f5841f13e9003602b841f00d5001e0108079082200440398015068e02348988d1501c2001c0328d73031600340818c07018608040fd8d9b1a4634fc1f68035049604aa032c07900e600541a38411002244c4010808d1a2a001c431800d840a3672003cd5d0642001c6cf800d1b3613ec0358061004a00a47ef819b0dd9003600686dc800f357420883ef12d2009403284fb000e366c4d08d72811b023402740498092003a02acbad03fa0152049c37906d2013a048c41f0296275408289e8811f04cc20f8998801700c40278089069a002a046c48b0266022c172802900d60a6c030408b93da0b2c012404f801e013c0438127011100c624380308113003c4eb82cb12f5021e00789db059625fa042c4870916052a016c045000b00140164083800a2542001c28d000502060e4800280ff3e2c001407d8932000a03dc547000501e668b800280eb001450340739bb2000a038c0051a1501be24f800280db184c001406b800a299a007c005001d01a600287f8804700140114065800a1ffa031c00514dd01860028a6480bf00144aa405d800a254a02cc00514d9015e0028a7280a700144dd4041800a26f201bc005120900a600289b6804b0014534401f8042007c0128041059600a417b804b006e04ca025c96b229a134a014c003003e0104165802100520bdc025804f098612c404481328097000c00f8041059600840258133125a130a025c003000a007c02082f700420b2c08b80150052127402584d31af225fc05b8edb0b0e36aa025c48b07e625fa020c01f002a0094010804105ca2492020c01f00060054010906d10e900262bd8008804b007c02582cb0042014c00e802512fe121c01d4025803e012c165802105ee00740208487009e25ec1a680248083008400f804b05960bdc00e804107e6264a020c34d0081014e001801f00960b2c01085630c260a340e984830266001417b84d31a15012e001804b002a008400f8053026624b443a4053802a04e4105404b85ca007a01dc995133225fc1a6803a80833dfc104401f800a0074020801f001d01060018dd9009a001401180050096010400a8021001e014c6ca836912aa26ec142805700b236ac2d08edb04c202a202cc005002a26ec02b8a73001e10ec2c580591af2016e002830480b3005c00a861d05f60ac415782f903e2369c66d8d430d9e1bec0d18eff1b761c4c67b8e471922353c0dd80f70cbd015e0028015016e26ac6bc4053800a27ec77883751b56369c05b8a08809700140078487009a008a024c005091604cc5348a65136e299c20385f50b0e0a14289846d0e2d010600280031bfe003c68b801f8006001400a8483093a127c011843b008226e4532801f09ba1e4a020c43b069a37ac36486c30d4e36cc002801514ce007c4dd403f939a0b2c05d403da25a25ca01bc0030016005401081d3093e3764018c005004600c4165897312e225bc1b48ff90a260fda018c0050046273c4e680531395006600291250045002e0028023002a00848924005800a00641a68853001500664298057019d001602b8853004200141778031007e0bb40018e1d00ae00740028293090600f44648037003100f6001801d000a0a4c241841f00b623140dc88bc806f1b2436186f30d9a018c7ef88bc806300fc002830f00ba0ae200fc6cd15361374020401da086000a00bc5f10be6013a002c0030656007402c804b002e005419382551c3a410c2ac8273040218342e980051d163e7a002c619021e001200ec32b04e6000c02c832706560954149801d01ca03ac0a3817b0142081403d80cd1fae26a200ec05f1c3a016402e842d064e0cac024805706ae000c0d3805d208605b401f8293061e00540858143003e00c400e8037007a0a6467c403d9cca0b640c68cdc803b00546098bbd17ca2f445ef818d007a034c0d586630cca088c3468bef003a36ec1598bec8063005402e8021061e0e1c01880d717662ed45e08bbf175e07ec27d8bb705664692018c63d0c7e)) (q (ReplayFast.packedGroup 4 0x5c004802100160d3417281330022082c17b804300e20ba4000803310fd00460028483004213747b18df908220b9c1b4800311b9002e01088cf000e007400280170012120c01082cb0266264c4bd836909ba43ac6f2881c800f0024026814b000e002c03b80228017008c01082f70016012c208800321bd001e02680090046052c00e80050042120c00c8007035200f2005c2cb004500260378004800f00fc0114005802a0014003801f00e601e40078009156e403c8b7800b00d6014c24584dd1b6235fc1578d4903fa41aa005c007003e01e4004900f000a003c0398efd002200841b4858720d603b421a84030092367a004c005001e0044003801f00f2011c2ea85d30012031c05a80c9195e02b428481a50346004c0028007003e01cc03c805305ae15ec0ca8dbb010222d423184870045002602385e700da00140078007003e01cc77e801100420024098903b00fa01ec10280231daa121c21d802500b2017c034800b0c460d341768df31ab6344c6c383f900350026012806d20d607f4003801f01da011c2e98005001e01cc03c8053001600244d48401050500960038005001e004c0084009815a10c401c80088027370c005c4d509c600bc284400580b6001c00f802701da01cc03c8005005a374c200807f086217542e9800b08c6) (ReplayFast.packedGroup 3 0xa801d000e00040018021011200841a6804e800700240008007003a005c0108003000a0b9409940058006001424184dd001606a41b48df9103a0d3436a89f30e7243aa005c0050906002c56289f1083e00aa005c005090600841a68f63083e41440474003800a120c001800b001a01641a68f62801713740d483690a9e018a001c06b08be0182000c007003a001400b800909060004007800b000601ac03080290a260d34142816680071374001834d00b20da440e86d50e7201d4746400389ba3d8c6fc841105d60da400180368017001424180210266017c02e84dd06d2153a000c007003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25868 : (runProg 6 (evenMask 217) (s25868,get4 s25868 0) p25868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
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
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h84 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4458,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1009 84),(R Z5513 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2012 71),Z6860,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z247,Z4944,Z247,Z247⟩,⟨Z1232,(R Z5732 u114 114),Z1232,Z1232⟩,⟨Z2214,Z7019,Z2214,Z2214⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R Z5238 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,Z6086,Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7440 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3824⟩,⟨⟨(R Z703 u94 94),(R Z5388 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1825 36),Z6610,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2813 126),(R Z7792 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1078 30),(R (R Z5554 u93 93) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2048 36),(R Z6886 u80 80),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z4972 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5777 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7195 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3649⟩,⟨⟨(R u76 Z479 76),Z5314,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1623 28),(R Z6226 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7541,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨(R u71 Z748 71),(R Z5420 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1903 117),Z6690,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2876 u127 127),(R Z7830 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4631,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z5608 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z6911,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3382⟩,⟨⟨(R u71 Z327 71),(R Z5027 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,(R Z5841 u114 114),Z1387,Z1387⟩,⟨(R u126 Z2380 126),Z7261,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3696⟩,⟨⟨(R u76 Z574 76),(R (R Z5334 u93 93) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1701 65),Z6378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z7615,Z2649,Z2649⟩,Z4059⟩,⟨⟨(R u65 Z847 65),Z5457,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6729 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2930 u128 128),(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z5629,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6968,Z2180,Z2180⟩,Z3469⟩,⟨⟨(R u7 Z343 7),Z5206,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6002,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u63 Z2409 63),Z7287,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3756⟩,⟨⟨Z632,Z5366,Z632,Z632⟩,⟨(R (R Z1764 u100 100) u114 114),Z6474,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u84 Z2701 84),Z7723,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z5482 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,(R (R Z6791 u52 52) u80 80),Z1974,Z1974⟩,(R u126 (R u121 Z2992 121) 126),Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4464,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5518 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2019 71),Z6866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3105⟩,⟨⟨Z271,Z4949,Z271,Z271⟩,⟨(R u57 Z1248 57),Z5750,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z7026,Z2245,Z2245⟩,Z3581⟩,⟨⟨(R u65 Z431 65),Z5245,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6142,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7457 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3828⟩,⟨⟨(R u7 Z710 7),Z5395,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1833 36),Z6626,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2833 63),(R Z7801 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5564 u93 93),Z1103,Z1103⟩,⟨Z2071,Z6890,Z2071,Z2071⟩,Z3328⟩,⟨⟨(R u7 Z309 7),(R Z4977 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5794 u107 107),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z7220,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z483,Z5319,Z483,Z483⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6306 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z7579,Z2613,Z2613⟩,Z3866⟩,⟨⟨Z774,(R (R Z5425 u93 93) u114 114),Z774,Z774⟩,⟨(R u117 Z1914 117),Z6706,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7844 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5612,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6920,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u71 Z331 71),Z5048,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1392 u92 92),(R Z5860 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),Z7265,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5341,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u36 Z1723 36),(R Z6394 u52 52),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2656,Z7627,Z2656,Z2656⟩,Z4071⟩,⟨⟨Z859,Z5466,Z859,Z859⟩,⟨Z1954,Z6752,Z1954,Z1954⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4927,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1203 u20 20),Z5635,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2187,Z6976,Z2187,Z2187⟩,Z3489⟩,⟨⟨(R u71 Z364 71),Z5214,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6018,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7323,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3762⟩,⟨⟨(R Z650 u93 93),Z5371,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u36 Z1773 36),Z6502,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u117 Z2758 117),Z7769,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4214⟩,⟨⟨(R u84 Z945 84),(R Z5488 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R u57 Z3019 57) 63),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4535,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5542 u93 93) u107 107),Z1044,Z1044⟩,⟨Z2030,Z6874,Z2030,Z2030⟩,(R Z3121 u92 92)⟩,⟨⟨Z290,Z4955,Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z5758 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2253 36),Z7163,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3586⟩,⟨⟨(R Z461 u12 12),(R Z5280 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z6178,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2507,(R Z7463 u80 80),Z2507,Z2507⟩,Z3833⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6642,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R Z2848 u53 53),Z7812,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4287⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4595 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R Z5570 u93 93),Z1115,Z1115⟩,⟨(R Z2079 u100 100),Z6895,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3352⟩,⟨⟨(R u71 Z318 71),Z4984,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1347 28),(R (R Z5804 u107 107) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2334,(R Z7225 u52 52),Z2334,Z2334⟩,Z3670⟩,⟨⟨Z493,Z5324,Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z6334 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z7602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3881⟩,⟨⟨(R Z783 u12 12),Z5433,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1928,Z6715,Z1928,Z1928⟩,⟨Z2911,(R Z7849 u52 52),Z2911,Z2911⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4667,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R Z5618 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6931,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z335 7),Z5197,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1407 28),Z5966,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2394 126),(R Z7270 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5345,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1732,Z6418,Z1732,Z1732⟩,⟨Z2660,Z7679,Z2660,Z2660⟩,Z4102⟩,⟨⟨(R u84 Z891 84),Z5471,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1962,Z6759,Z1962,Z1962⟩,(R u121 Z2953 121),(R (R Z4400 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4932,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1213 84),(R Z5641 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2196,Z7002,Z2196,Z2196⟩,Z3503⟩,⟨⟨(R Z386 u80 80),(R Z5222 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,(R Z6042 u80 80),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),Z7366,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3778⟩,⟨⟨Z663,Z5377,Z663,Z663⟩,⟨(R Z1814 u100 100),Z6522,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7777,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4235⟩,⟨⟨Z969,(R Z5494 u114 114),Z969,Z969⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3029 57) 63),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4555 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5548 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u36 Z2042 36),(R Z6879 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z294,(R Z4968 u93 93),Z294,Z294⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5768 u114 114),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨Z2280,(R Z7173 u80 80),Z2280,Z2280⟩,Z3613⟩,⟨⟨(R u76 Z470 76),(R Z5298 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1612 28),Z6202,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2548 121),(R (R Z7472 u52 52) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩,⟨⟨(R u7 Z725 7),Z5409,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1894 u53 53),(R Z6666 u52 52),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2857,(R Z7825 u52 52),Z2857,Z2857⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4610 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),(R Z5599 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6899 u52 52),Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u71 Z322 71),Z5014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z5820,Z1381,Z1381⟩,⟨(R Z2344 u125 125),Z7241,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3675⟩,⟨⟨Z519,(R Z5330 u93 93),Z519,Z519⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z7607,Z2644,Z2644⟩,Z3885⟩,⟨⟨(R u1 Z823 1),(R Z5437 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1946 u46 46),Z6723,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2923,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4688 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5623 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6939 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R u7 Z339 7),Z5201,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z5982,Z1461,Z1461⟩,⟨(R u63 Z2404 63),(R Z7276 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3735⟩,⟨⟨Z615,Z5350,Z615,Z615⟩,⟨(R Z1760 u100 100),(R Z6442 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2664,Z7701,Z2664,Z2664⟩,Z4116⟩,⟨⟨(R u84 Z902 84),(R Z5476 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1969,(R Z6780 u80 80),Z1969,Z1969⟩,(R u121 Z2961 121),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4939,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,Z5714,Z1222,Z1222⟩,⟨Z2207,(R Z7007 u52 52),Z2207,Z2207⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R Z5228 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1566 63),Z6066,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,(R Z7406 u80 80),Z2461,Z2461⟩,Z3786⟩,⟨⟨Z696,(R Z5383 u107 107),Z696,Z696⟩,⟨(R u36 Z1819 36),Z6574,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7787,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4255⟩,⟨⟨(R u84 Z1002 84),Z5506,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z6853,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),Z4449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1012 84),(R Z5514 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2013 71),(R Z6861 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z268,Z4945,Z268,Z268⟩,⟨Z1235,Z5736,Z1235,Z1235⟩,⟨Z2242,(R Z7020 u52 52),Z2242,Z2242⟩,Z3547⟩,⟨⟨(R u65 Z427 65),Z5240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1600 u93 93),(R Z6094 u52 52),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7453 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3825⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5390,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1827 36),Z6614,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2818 126),(R Z7794 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4571,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R (R Z5556 u93 93) u107 107),Z1082,Z1082⟩,⟨Z2054,Z6887,Z2054,Z2054⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z305 7),(R (R Z4973 u93 93) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5786,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2295,(R Z7199 u80 80),Z2295,Z2295⟩,Z3651⟩,⟨⟨(R u76 Z480 76),Z5316,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6262,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7548,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R u71 Z749 71),(R Z5421 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1905 117),(R Z6694 u52 52),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2878,(R Z7835 u52 52),Z2878,Z2878⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4643,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z5609,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6914,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨(R u71 Z328 71),(R Z5036 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1388 u92 92),Z5850,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2382 126),Z7262,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707⟩,⟨⟨(R u76 Z576 76),(R Z5335 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1703 65),Z6382,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z7623,Z2651,Z2651⟩,Z4060⟩,⟨⟨(R u65 Z849 65),Z5462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z6748,Z1951,Z1951⟩,(R u57 Z2939 57),(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,Z6973,Z2183,Z2183⟩,Z3470⟩,⟨⟨(R u7 Z344 7),(R Z5208 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6006,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u63 Z2413 63),(R Z7288 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3758⟩,⟨⟨(R Z646 u93 93),(R Z5367 u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,⟨(R u84 Z2710 84),Z7724,(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z941 u20 20),Z5483,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,Z6798,Z1975,Z1975⟩,(R u126 (R u121 Z2997 121) 126),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4514,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5519 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2021 71),(R Z6867 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3118 u128 128)⟩,⟨⟨Z287,Z4950,Z287,Z287⟩,⟨(R u121 Z1265 121),(R Z5753 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2247 36),(R Z7029 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3582⟩,⟨⟨Z436,Z5275,Z436,Z436⟩,⟨(R Z1604 u127 127),Z6150,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7458 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3829⟩,⟨⟨(R u7 Z713 7),(R Z5397 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1836 36),Z6630,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2834 63),Z7808,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4590 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5566 u93 93) u114 114),Z1105,Z1105⟩,⟨Z2076,Z6892,Z2076,Z2076⟩,Z3335⟩,⟨⟨(R u7 Z315 7),Z4980,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1343 28),(R (R Z5796 u107 107) u114 114),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7222,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z484,Z5320,Z484,Z484⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6318 u80 80),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2625,Z7597,Z2625,Z2625⟩,Z3868⟩,⟨⟨(R Z779 u12 12),(R Z5426 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,(R Z6710 u52 52),Z1919,Z1919⟩,⟨(R (R Z2903 u52 52) u64 64),Z7845,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4655,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5614,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u71 Z332 71),Z5193,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1395 28),Z5954,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2390 126),Z7267,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5342,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u36 Z1724 36),Z6398,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2657,(R Z7628 u52 52),Z2657,Z2657⟩,Z4082⟩,⟨⟨Z864,(R Z5467 u114 114),Z864,Z864⟩,⟨Z1956,Z6755,Z1956,Z1956⟩,(R u121 Z2949 121),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4928 u107 107),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1205 u20 20),Z5636,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2188,Z6977,Z2188,Z2188⟩,Z3498⟩,⟨⟨(R u71 Z366 71),Z5215,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6022 u52 52),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2449 u107 107),Z7338,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3763⟩,⟨⟨(R Z651 u93 93),(R Z5373 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1791,Z6506,Z1791,Z1791⟩,⟨(R u117 Z2761 117),Z7771,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u84 Z947 84),Z5489,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u53 53),(R Z5544 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u36 Z2035 36),Z6875,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z291,Z4959,Z291,Z291⟩,⟨(R u121 Z1277 121),(R Z5759 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z7164,Z2254,Z2254⟩,Z3589⟩,⟨⟨(R Z466 u12 12),(R Z5282 u107 107),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u30 Z1608 30),Z6182,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2509 57),(R Z7464 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3835⟩,⟨⟨(R u7 Z720 7),(R Z5403 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6646 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u117 Z2852 117),(R Z7813 u52 52),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4598 u107 107) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),(R (R Z5575 u93 93) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2080,Z6896,Z2080,Z2080⟩,Z3353⟩,⟨⟨(R u71 Z319 71),(R Z4985 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1349 28),(R (R Z5805 u107 107) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2336,Z7226,Z2336,Z2336⟩,Z3671⟩,⟨⟨(R Z514 u12 12),Z5325,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1672 1),(R Z6338 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),(R Z7603 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3882⟩,⟨⟨Z811,(R Z5434 u107 107),Z811,Z811⟩,⟨Z1931,(R Z6716 u80 80),Z1931,Z1931⟩,Z2914,(R Z4347 u114 114)⟩⟩,⟨⟨⟨Z87,(R Z4675 u114 114),Z87,Z87⟩,⟨(R u71 Z1161 71),(R (R Z5619 u107 107) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6933 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),Z5198,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5970 u80 80),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2396,Z7273,Z2396,Z2396⟩,Z3721⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5346 u114 114),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1743,Z6422,Z1743,Z1743⟩,⟨Z2661,(R Z7683 u52 52),Z2661,Z2661⟩,Z4103⟩,⟨⟨(R u84 Z892 84),(R Z5473 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1963,Z6761,Z1963,Z1963⟩,(R u121 Z2955 121),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1219 84),Z5644,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2198,Z7003,Z2198,Z2198⟩,Z3505⟩,⟨⟨Z387,(R Z5225 u93 93),Z387,Z387⟩,⟨Z1554,Z6046,Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7368 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3780⟩,⟨⟨(R u30 Z664 30),Z5379,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6526 u52 52),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7778,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4246⟩,⟨⟨(R u84 Z997 84),(R Z5496 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4445 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4559,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),(R Z5549 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2044,(R Z6881 u52 52),Z2044,Z2044⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z295,(R Z4969 u93 93),Z295,Z295⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5771,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u76 Z2281 76),Z7179,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3644⟩,⟨⟨Z472,Z5305,Z472,Z472⟩,⟨Z1614,Z6206,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7483 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3854⟩,⟨⟨(R u71 Z742 71),Z5410,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1895 u53 53),Z6674,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2858,Z7827,Z2858,Z2858⟩,Z4295⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4614 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5600,Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R u71 Z324 71),Z5018,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z5821,Z1384,Z1384⟩,⟨(R Z2345 u125 125),Z7257,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3677⟩,⟨⟨(R u76 Z522 76),(R (R Z5331 u93 93) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1695 65),Z6366,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z7608,Z2645,Z2645⟩,Z3947⟩,⟨⟨(R u1 Z830 1),Z5438,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1947 u54 54),Z6724,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R Z2925 u128 128),Z4363⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4698,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z5625,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z6941 u80 80),Z2164,Z2164⟩,Z3443⟩,⟨⟨(R u7 Z340 7),(R Z5202 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1473 u61 61),Z5986,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2406,Z7283,Z2406,Z2406⟩,Z3737⟩,⟨⟨Z625,Z5363,Z625,Z625⟩,⟨(R (R Z1761 u100 100) u114 114),Z6446,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2665,Z7708,Z2665,Z2665⟩,Z4191⟩,⟨⟨(R u84 Z904 84),(R Z5478 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1971,(R Z6785 u80 80),Z1971,Z1971⟩,(R u121 Z2962 121),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4941,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1223,Z5715,Z1223,Z1223⟩,⟨Z2210,Z7013,Z2210,Z2210⟩,Z3522⟩,⟨⟨(R u1 Z402 1),(R (R Z5229 u93 93) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u63 Z1572 63),Z6070,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2463,(R Z7415 u80 80),Z2463,Z2463⟩,Z3787⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5384 u107 107) u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1820 36),Z6582,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7788,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4258 u93 93)⟩,⟨⟨(R u84 Z1003 84),(R Z5510 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),Z6856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3034 57),Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4462,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1015 84),(R (R Z5515 u93 93) u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2016 71),Z6864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071⟩,⟨⟨Z269,(R Z4946 u114 114),Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z5740 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z7021,Z2243,Z2243⟩,Z3548⟩,⟨⟨(R u65 Z428 65),Z5242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6114,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2485,(R Z7454 u80 80),Z2485,Z2485⟩,Z3826⟩,⟨⟨Z705,(R Z5391 u114 114),Z705,Z705⟩,⟨(R u36 Z1829 36),Z6618,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2825,Z7798,Z2825,Z2825⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1087 30),(R (R Z5557 u93 93) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2058,Z6888,Z2058,Z2058⟩,Z3323⟩,⟨⟨(R u7 Z306 7),(R Z4974 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1339 u94 94),(R (R Z5790 u107 107) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,Z7208,Z2310,Z2310⟩,Z3653⟩,⟨⟨(R u76 Z481 76),Z5317,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6266,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7559 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R u71 Z751 71),(R (R Z5422 u93 93) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1909 117),Z6698,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2888,(R Z7842 u52 52),Z2888,Z2888⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4650 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z5610,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6915 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R u71 Z329 71),(R Z5042 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1389 u92 92),(R Z5854 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2384 126),(R Z7263 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨(R u76 Z581 76),(R Z5337 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1706,Z6386,Z1706,Z1706⟩,⟨Z2652,Z7624,Z2652,Z2652⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5464 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z6749 u80 80),Z1952,Z1952⟩,(R u57 Z2940 57),(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5632 u114 114),Z1182,Z1182⟩,⟨Z2185,Z6974,Z2185,Z2185⟩,Z3471⟩,⟨⟨(R u71 Z361 71),Z5209,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6010,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u63 Z2418 63),(R Z7298 u80 80),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3759⟩,⟨⟨Z647,Z5368,Z647,Z647⟩,⟨(R u36 Z1767 36),(R Z6486 u52 52),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7725 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4202⟩,⟨⟨(R Z942 u20 20),Z5485,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1976,Z6801,Z1976,Z1976⟩,(R u126 (R u121 Z2998 121) 126),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4518 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5534 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2022 71),Z6869,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z288,(R Z4952 u93 93),Z288,Z288⟩,⟨(R u121 Z1270 121),(R Z5754 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z7032 u52 52),Z2248,Z2248⟩,Z3583⟩,⟨⟨Z440,(R Z5277 u107 107),Z440,Z440⟩,⟨(R (R Z1605 u93 93) u127 127),Z6154,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z7459 u52 52) u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3830⟩,⟨⟨(R u7 Z714 7),Z5398,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6634,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u63 Z2842 63),Z7809,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4591 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5567 u93 93),Z1108,Z1108⟩,⟨(R Z2077 u100 100),Z6893,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3337⟩,⟨⟨(R u7 Z316 7),Z4981,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1344 28),(R Z5799 u107 107),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7223,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z485,(R Z5321 u114 114),Z485,Z485⟩,⟨Z1659,(R Z6322 u80 80),Z1659,Z1659⟩,⟨Z2632,Z7598,Z2632,Z2632⟩,Z3875⟩,⟨⟨(R Z780 u12 12),(R Z5429 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7846 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4662,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5615,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6926,Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u71 Z333 71),(R Z5194 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1398 28),Z5958,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2391 126),Z7268,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5343 u107 107),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u36 Z1726 36),Z6406,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2658,(R Z7630 u52 52),Z2658,Z2658⟩,(R Z4086 u107 107)⟩,⟨⟨Z882,Z5468,Z882,Z882⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,(R u121 Z2951 121),(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4930,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1207 u20 20),(R Z5638 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2190,Z6979,Z2190,Z2190⟩,Z3500⟩,⟨⟨(R u71 Z367 71),(R Z5216 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6026,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7348,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3775⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,⟨Z1803,Z6514,Z1803,Z1803⟩,⟨(R u117 Z2764 117),Z7772,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4226⟩,⟨⟨(R u84 Z948 84),Z5491,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),Z6813,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1049 u53 53),(R (R Z5545 u93 93) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2038,(R Z6876 u52 52),Z2038,Z2038⟩,(R u126 Z3204 126)⟩,⟨⟨Z292,Z4964,Z292,Z292⟩,⟨(R Z1282 u93 93),Z5761,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u36 Z2256 36),(R Z7165 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3606⟩,⟨⟨(R u76 Z467 76),(R Z5283 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u30 Z1609 30),Z6190,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7470 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3837⟩,⟨⟨(R u7 Z722 7),(R Z5405 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z6650,Z1871,Z1871⟩,⟨(R u117 Z2854 117),Z7823,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4602 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R Z5584 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u100 100),Z6897,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3355⟩,⟨⟨(R u71 Z320 71),Z4986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5814 u107 107),Z1358,Z1358⟩,⟨Z2339,Z7231,Z2339,Z2339⟩,Z3672⟩,⟨⟨(R Z515 u12 12),(R Z5327 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),(R (R Z6342 u52 52) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,Z7604,Z2640,Z2640⟩,Z3883⟩,⟨⟨(R u1 Z814 1),Z5435,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z6717,Z1937,Z1937⟩,Z2916,Z4350⟩⟩,⟨⟨⟨Z88,(R Z4682 u114 114),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z5620 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u58 58),(R Z6934 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R Z5199 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5974,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2401,Z7274,Z2401,Z2401⟩,Z3722⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,⟨Z1756,Z6430,Z1756,Z1756⟩,⟨Z2662,Z7697,Z2662,Z2662⟩,Z4104⟩,⟨⟨Z895,(R Z5474 u107 107),Z895,Z895⟩,⟨Z1966,(R Z6764 u80 80),Z1966,Z1966⟩,(R u121 Z2956 121),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4937,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1220 84),Z5645,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2200,Z7005,Z2200,Z2200⟩,Z3506⟩,⟨⟨(R u1 Z389 1),(R (R Z5226 u93 93) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1557 63),Z6050,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,Z7373,Z2454,Z2454⟩,Z3782⟩,⟨⟨Z683,Z5380,Z683,Z683⟩,⟨(R (R Z1816 u100 100) u107 107),Z6530,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7779,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4253⟩,⟨⟨(R u84 Z999 84),Z5500,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4446 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4562,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5552 u93 93) u107 107),Z1076,Z1076⟩,⟨Z2045,Z6884,Z2045,Z2045⟩,(R u63 Z3231 63)⟩,⟨⟨Z296,(R (R Z4970 u93 93) u107 107),Z296,Z296⟩,⟨(R u28 Z1302 28),Z5772,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2284 76),(R Z7193 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3645⟩,⟨⟨(R u76 Z477 76),Z5310,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z6214,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7535,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3858⟩,⟨⟨(R u71 Z745 71),Z5415,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1897 u53 53),(R Z6682 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),(R Z7828 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4615 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5602 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6905,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R u71 Z325 71),(R (R Z5023 u107 107) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,(R Z5825 u114 114),Z1385,Z1385⟩,⟨(R Z2346 u125 125),Z7258,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3689⟩,⟨⟨(R u76 Z525 76),(R Z5332 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7613,Z2646,Z2646⟩,Z3955⟩,⟨⟨(R u65 Z840 65),Z5440,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6726,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2926 u128 128),(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4699,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5626 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z6951,Z2173,Z2173⟩,Z3445⟩,⟨⟨(R u7 Z341 7),Z5203,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5994,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u63 Z2407 63),Z7284,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3738⟩,⟨⟨Z626,(R Z5364 u107 107),Z626,Z626⟩,⟨(R (R Z1762 u100 100) u114 114),Z6462,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2697,Z7714,Z2697,Z2697⟩,Z4192⟩,⟨⟨(R Z915 u114 114),(R Z5479 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1972,(R Z6786 u80 80),Z1972,Z1972⟩,(R u121 Z2963 121),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4942,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1225 84),(R Z5718 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2212,(R Z7014 u52 52),Z2212,Z2212⟩,Z3524⟩,⟨⟨(R u65 Z415 65),(R Z5230 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1574,Z6074,Z1574,Z1574⟩,⟨Z2472,(R Z7417 u80 80),Z2472,Z2472⟩,Z3789⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5385 u107 107),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1822 36),(R Z6594 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7789 u52 52),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4259 u93 93)⟩,⟨⟨(R u84 Z1006 84),(R Z5511 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2007 71),Z6858,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121),Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5516 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2018 71),Z6865,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z270,Z4947,Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5741 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2244 36),Z7024,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3550⟩,⟨⟨(R u65 Z430 65),Z5244,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6138,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2501 u128 128),(R Z7456 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3827⟩,⟨⟨(R u7 Z707 7),Z5394,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1831 36),(R Z6622 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2830 63),Z7799,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5561 u93 93),Z1088,Z1088⟩,⟨Z2070,Z6889,Z2070,Z2070⟩,Z3326⟩,⟨⟨(R u7 Z308 7),(R Z4976 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5793 u107 107),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7218,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R u76 Z482 76),(R Z5318 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z6294 u80 80),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7564 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R Z754 u80 80),(R Z5424 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u117 Z1911 117),(R Z6702 u52 52),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7843,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4651 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R Z5611 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6916,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨(R u71 Z330 71),(R Z5045 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1391 u92 92),(R Z5855 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z7264,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨(R u76 Z587 76),(R Z5338 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨Z2655,(R Z7625 u52 52),Z2655,Z2655⟩,Z4070⟩,⟨⟨(R u65 Z856 65),Z5465,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,Z6751,Z1953,Z1953⟩,(R u57 Z2945 57),(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨Z1197,Z5633,Z1197,Z1197⟩,⟨Z2186,Z6975,Z2186,Z2186⟩,Z3472⟩,⟨⟨(R u71 Z363 71),Z5212,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6014,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2429,(R Z7302 u80 80),Z2429,Z2429⟩,Z3760⟩,⟨⟨(R Z649 u93 93),Z5370,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u36 Z1771 36),Z6498,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u117 Z2757 117),(R Z7728 u52 52),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4203⟩,⟨⟨Z943,Z5486,Z943,Z943⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,Z3018,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4530 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5537 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2023 71),Z6871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z289,Z4953,Z289,Z289⟩,⟨(R u121 Z1271 121),(R (R Z5755 u107 107) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2250 36),Z7035,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3585⟩,⟨⟨Z459,(R (R Z5279 u107 107) u114 114),Z459,Z459⟩,⟨Z1606,(R Z6162 u52 52),Z1606,Z1606⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7461 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3831⟩,⟨⟨(R u7 Z716 7),Z5400,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6638,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u63 Z2843 63),(R Z7810 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4594 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5569 u93 93),Z1114,Z1114⟩,⟨(R Z2078 u100 100),Z6894,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z4982 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1346 28),(R Z5800 u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2321 u61 61),Z7224,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3668⟩,⟨⟨Z491,Z5322,Z491,Z491⟩,⟨(R u1 Z1663 1),(R Z6330 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7601,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3880⟩,⟨⟨Z782,Z5432,Z782,Z782⟩,⟨Z1925,Z6714,Z1925,Z1925⟩,⟨Z2910,Z7847,Z2910,Z2910⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5617 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6929,Z2151,Z2151⟩,Z3422⟩,⟨⟨Z334,Z5195,Z334,Z334⟩,⟨(R u28 Z1401 28),Z5962,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2393 126),Z7269,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3718⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5344,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1729,Z6414,Z1729,Z1729⟩,⟨Z2659,Z7678,Z2659,Z2659⟩,Z4094⟩,⟨⟨(R Z885 u20 20),Z5470,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1961,Z6757,Z1961,Z1961⟩,(R u121 Z2952 121),(R (R Z4399 u93 93) u114 114)⟩⟩,⟨⟨⟨Z194,(R Z4931 u114 114),Z194,Z194⟩,⟨(R u84 Z1209 84),(R Z5640 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2194,Z6981,Z2194,Z2194⟩,Z3501⟩,⟨⟨(R u71 Z370 71),Z5220,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6030,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2451 u127 127),Z7365,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3776⟩,⟨⟨Z654,(R Z5376 u114 114),Z654,Z654⟩,⟨(R (R Z1813 u100 100) u107 107),Z6518,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7774 u52 52),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4234⟩,⟨⟨(R u84 Z952 84),Z5492,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z6824,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4554 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R Z5546 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u36 Z2041 36),Z6878,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3205 126)⟩,⟨⟨Z293,(R Z4966 u93 93),Z293,Z293⟩,⟨Z1288,(R Z5762 u114 114),Z1288,Z1288⟩,⟨(R u36 Z2259 36),(R Z7170 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3609⟩,⟨⟨(R u76 Z469 76),Z5296,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1611 28),Z6198,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),(R Z7471 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3839⟩,⟨⟨(R u7 Z723 7),(R Z5406 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,Z6654,Z1893,Z1893⟩,⟨(R u117 Z2855 117),Z7824,(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4603 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),Z5598,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2082 u100 100),Z6898,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3357⟩,⟨⟨(R u71 Z321 71),Z4989,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,(R Z5817 u114 114),Z1379,Z1379⟩,⟨(R Z2342 u125 125),Z7239,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3674⟩,⟨⟨(R Z518 u12 12),(R Z5329 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z7605,Z2642,Z2642⟩,Z3884⟩,⟨⟨(R u1 Z817 1),Z5436,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6718,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2920,Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5622 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6938 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3428⟩,⟨⟨(R u7 Z338 7),Z5200,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5978,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2402,Z7275,Z2402,Z2402⟩,Z3733⟩,⟨⟨Z609,Z5349,Z609,Z609⟩,⟨(R (R Z1759 u100 100) u114 114),Z6434,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2663,Z7698,Z2663,Z2663⟩,Z4114⟩,⟨⟨(R u84 Z901 84),(R (R Z5475 u107 107) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1968,Z6767,Z1968,Z1968⟩,(R u121 Z2957 121),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4938 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1221 84),Z5650,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2202,Z7006,Z2202,Z2202⟩,Z3517⟩,⟨⟨(R u1 Z392 1),(R Z5227 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1560 63),Z6058,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,Z7388,Z2459,Z2459⟩,Z3784⟩,⟨⟨Z687,(R Z5382 u107 107),Z687,Z687⟩,⟨(R Z1817 u107 107),Z6570,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7780 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4254⟩,⟨⟨(R u84 Z1000 84),Z5501,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1995 7),Z6852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3032 57),(R Z4447 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4566 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R (R Z5553 u93 93) u107 107) u114 114),Z1077,Z1077⟩,⟨(R u36 Z2047 36),Z6885,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z297,(R Z4971 u93 93),Z297,Z297⟩,⟨Z1322,(R Z5776 u114 114),Z1322,Z1322⟩,⟨(R u76 Z2287 76),(R Z7194 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3647⟩,⟨⟨(R u76 Z478 76),(R Z5313 u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z6218,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2570,(R Z7537 u52 52),Z2570,Z2570⟩,Z3859⟩,⟨⟨(R u71 Z746 71),(R Z5418 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,Z6686,Z1902,Z1902⟩,⟨(R u117 Z2864 117),Z7829,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4623,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z5606,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6908,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨(R u71 Z326 71),(R Z5026 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,(R Z5840 u114 114),Z1386,Z1386⟩,⟨(R u126 Z2377 126),Z7260,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3690⟩,⟨⟨(R Z545 u107 107),(R Z5333 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z7614,Z2647,Z2647⟩,Z4058⟩,⟨⟨(R u65 Z843 65),Z5441,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6728,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2928 u128 128),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4702,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z5627,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6965,Z2177,Z2177⟩,Z3446⟩,⟨⟨(R u7 Z342 7),Z5205,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5998,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,(R Z7285 u52 52),Z2408,Z2408⟩,Z3739⟩,⟨⟨Z629,Z5365,Z629,Z629⟩,⟨(R Z1763 u114 114),Z6466,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u84 Z2699 84),(R Z7721 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4198 u93 93)⟩,⟨⟨(R Z938 u20 20),Z5481,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,(R Z6788 u80 80),Z1973,Z1973⟩,(R (R u121 Z2964 121) u125 125),Z4427⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4943 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1226 84),(R (R Z5719 u107 107) u114 114),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2213,Z7016,Z2213,Z2213⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R Z5233 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,Z6082,Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7437 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5387 u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1823 36),Z6602,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2812 126),Z7791,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5512 u93 93) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),Z6859,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3048 121),Z4457⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25868 ok25868)
