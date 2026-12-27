import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31672 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053954470104891403) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 8265096220299510841420) (lf 15369281699) (lf 15369281699)) (node (lf 1062970472097464516) (lf 91266445082662) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192090855)) (node (node (lf 112710479126669) (lf 6863008536317934354460) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299260428) (lf 9150639028225121796196) (lf 26391299260428) (lf 26391299260428)) (lf 52232775720983) (lf 2039929)) (node (node (lf 99516339626131) (lf 8634031084182186917932) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 882787994900283400) (lf 135802505322647) (lf 135802505322647)) (lf 15101305037) (lf 3227941)) (node (node (lf 121506572230797) (lf 8855473082258443518004) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868503918561476612) (lf 8781559983183671934988) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 61029942616103) (lf 1026906486007955484))) (node (node (node (lf 1204359) (lf 1035945568885194763) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 9150621000632472748108) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 8191327250706466537534) (lf 7449862223) (lf 7449862223)) (lf 62129856716849)) (node (node (lf 385035) (lf 7896161312436369653788) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1103464381473275916) (lf 7449485359) (lf 7449485359)) (lf 122609976533143) (lf 7986864191)) (node (node (lf 10256777044238822162438) (lf 7527091336166825705524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34088820293658) (lf 7231790286609372577804) (lf 34088820293658) (lf 34088820293658)) (lf 1008928926440472734) (lf 3326257)) (node (node (lf 6375596059) (lf 9150503894947532996662) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 792716004769005590) (lf 125908377182341) (lf 125908377182341)) (lf 1108012517094375590) (lf 1008900880973791243))) (node (node (node (lf 10000375941) (lf 1035953265466703883) (lf 10000375941) (lf 10000375941)) (node (lf 11812520100) (lf 9150611997831264501844) (lf 11812520100) (lf 11812520100)) (lf 12396716473473078771728) (lf 974899)) (node (node (lf 927837191354318982) (lf 8855464061865049227292) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 1103490770289606676) (lf 16040583343) (lf 16040583343)) (lf 14564384981) (lf 3318163)) (node (node (lf 14563942549) (lf 9150422829054728552500) (lf 14563942549) (lf 14563942549)) (node (lf 4228341815) (lf 7010483400919983849484) (lf 4228341815) (lf 4228341815)) (lf 1153045214564909216) (lf 3178833)) (node (node (lf 6509830173) (lf 8634085132875273601078) (lf 6509830173) (lf 6509830173)) (node (lf 14564253893) (lf 765696606027989018) (lf 14564253893) (lf 14564253893)) (lf 58830449360938) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 6715389547731715719196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204361715875) (lf 8634112172065223917654) (lf 129204361715875) (lf 129204361715875)) (lf 1728659) (lf 2023543)) (node (node (lf 3422724115) (lf 8633886968994110799916) (lf 3422724115) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 1103503967247908926) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832787659) (lf 3293455)) (node (node (lf 10671579283) (lf 8265105214304626065460) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 765688909446594572) (lf 5033730115) (lf 5033730115)) (lf 8634112179769926238370) (lf 85770966892555)) (node (node (lf 11208532131) (lf 9150539925943575281722) (lf 11208532131) (lf 11208532131)) (node (lf 15772262603) (lf 8191147090228696973344) (lf 15772262603) (lf 15772262603)) (lf 15906726061) (lf 1008906381149601846)))) (node (node (node (node (lf 286727) (lf 1026937272333533268) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 9150539935839179931724) (lf 12148121765) (lf 12148121765)) (node (lf 8707854107422429315212) (lf 7453340383171314171946) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192058031)) (node (node (lf 112711552835717) (lf 8412535038512355262492) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 9150666053121420951658) (lf 130303739125901) (lf 130303739125901)) (lf 52232641372183) (lf 141303956299993)) (node (node (lf 12147990677) (lf 8412679162496524402732) (lf 12147990677) (lf 12147990677)) (node (lf 135252682399894) (lf 909820588183601160) (lf 135252682399894) (lf 135252682399894)) (lf 14832738461) (lf 3227943)) (node (node (lf 720662262378037388) (lf 9150666023434607001652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 8191327223218675843084) (lf 117111747289283) (lf 117111747289283)) (lf 4353927054535982596166) (lf 1053928081825431563))) (node (node (node (lf 1597587) (lf 1117010364392734806) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8486466160781729382484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14966972615) (lf 1071965570347958342) (lf 14966972615) (lf 14966972615)) (lf 62129789599792)) (node (node (lf 647215) (lf 8634031075386093895708) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 1103486371706159116) (lf 4228243495) (lf 4228243495)) (lf 8191327264458147414166) (lf 7919616062)) (node (node (lf 12282159251) (lf 8412535051706494795828) (lf 12282159251) (lf 12282159251)) (node (lf 12752216234) (lf 7969660049559096819724) (lf 12752216234) (lf 12752216234)) (lf 53332689952801) (lf 3350935)) (node (node (lf 10805829787) (lf 8486457137089800208438) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 8191210135125922136086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66527500755045) (lf 1053936877918584843))) (node (node (node (lf 13221666949) (lf 1117018060974129252) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8855491114249139077204) (lf 1400875) (lf 1400875)) (lf 5704933395) (lf 64877763379250)) (node (node (lf 5435957261) (lf 9150620974244193681436) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 1103512760522489876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1777879) (lf 3260681)) (node (node (lf 14496743572) (lf 8412634130898297126964) (lf 14496743572) (lf 14496743572)) (node (lf 105015844192430) (lf 738667311682322444) (lf 105015844192430) (lf 105015844192430)) (lf 7181475939) (lf 3318163)) (node (node (lf 15100813471) (lf 8634103147273783115830) (lf 15100813471) (lf 15100813471)) (node (lf 14497136836) (lf 7453340374375221149722) (lf 14497136836) (lf 14497136836)) (lf 131407411962059) (lf 1035926877187244043))) (node (node (node (lf 221195) (lf 8633850931400998748188) (lf 221195) (lf 221195)) (node (lf 1053937981860438178) (lf 9150666042126304673878) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 48384216547396) (lf 8121147447)) (node (node (lf 14161191059) (lf 8412535047308448284716) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 134703462809670) (lf 3557072917) (lf 3557072917)) (lf 14966939803) (lf 3227927)) (node (node (lf 1286173) (lf 8855401024664405458996) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8781442889593360089100) (lf 13624713411) (lf 13624713411)) (lf 57181383442468) (lf 128651921014795)) (node (node (lf 15235080355) (lf 9150548933142830039098) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576194228418) (lf 7969849211738563002400) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15906676941) (lf 1116992772206690358)))) (node (node (node (node (lf 286739) (lf 1053958868151468043) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 8634040108973627719756) (lf 15369412773) (lf 15369412773)) (node (lf 5436465223) (lf 8191264189316566958122) (lf 5436465223) (lf 5436465223)) (lf 1080995317913796782)) (node (node (lf 918828891648401540) (lf 8264979100320919928860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 134701314785288) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 4353854988144777674774) (lf 140754200461528)) (node (node (lf 14295670933) (lf 9150593961442522431532) (lf 14295670933) (lf 14295670933)) (node (lf 8120623157) (lf 5534689831825006821388) (lf 8120623157) (lf 8120623157)) (lf 6510338127) (lf 3162411)) (node (node (lf 990879889489035404) (lf 8264979114614571089974) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369609413) (lf 1071933684510949388) (lf 15369609413) (lf 15369609413)) (lf 127008828350631) (lf 1116978477548142603))) (node (node (node (lf 872488965) (lf 1035951066443415563) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 8412724220483030745172) (lf 12282355879) (lf 12282355879)) (node (lf 53331750412365) (lf 122052770775120) (lf 53331750412365) (lf 53331750412365)) (lf 140753663541484)) (node (node (lf 1433745) (lf 8486466129995403804700) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 134699570495500) (lf 11879702695) (lf 11879702695)) (lf 9076798001593970114710) (lf 17248952545)) (node (node (lf 14429905047) (lf 9150404814656219037748) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 6272568601973985820684) (lf 1564735) (lf 1564735)) (lf 53332622835744) (lf 3227975)) (node (node (lf 10671579287) (lf 8265105215404137693238) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 7010510430214329516058) (lf 13893165251) (lf 13893165251)) (lf 1621361844068098150) (lf 819754097288069172))) (node (node (node (lf 188423) (lf 1080990361923141643) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8486511197877514797142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14430150867) (lf 2023651)) (node (node (lf 5436088337) (lf 6715425585324827770924) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 134701181108260) (lf 11879686289) (lf 11879686289)) (lf 16711885013) (lf 3195149)) (node (node (lf 32437539397651) (lf 9150503893848021368884) (lf 32437539397651) (lf 32437539397651)) (node (lf 860289795624386718) (lf 8191102043237306908684) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772459235) (lf 3309929)) (node (node (lf 15100813457) (lf 8855473083357955145782) (lf 15100813457) (lf 15100813457)) (node (lf 58829040083011) (lf 909811792493494298) (lf 58829040083011) (lf 58829040083011)) (lf 1071986469458690250) (lf 1080962875676033076))) (node (node (node (lf 42333143965709) (lf 7822230220953321111580) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 9150612004428334268512) (lf 1417261) (lf 1417261)) (lf 117112149942421) (lf 7986798679)) (node (node (lf 945840594210685075) (lf 8265060173910305767468) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 134152566636692) (lf 134705073340496) (lf 134152566636692) (lf 134152566636692)) (lf 122060556288154) (lf 3162395)) (node (node (lf 17594132414484) (lf 8634085131775761973300) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161600707) (lf 8781505939988143390732) (lf 14161600707) (lf 14161600707)) (lf 1099008066820260036) (lf 837755296490422283)) (node (node (lf 55528894275619) (lf 9150593969139103825978) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 8191327234213792120864) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 963872580610506763)))) (node (node (node (node (lf 1106053) (lf 1117009263874179083) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 8486529206778466173004) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 7969885257028256448574) (lf 6375989323) (lf 6375989323)) (lf 1076488969238724782)) (node (node (lf 253969) (lf 8412634117704157593628) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 134705073340424) (lf 1433647) (lf 1433647)) (lf 122609976631495) (lf 2007277)) (node (node (lf 7822230220957683957892) (lf 9150620983040286703660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 6124985642184786214924) (lf 1531963) (lf 1531963)) (lf 15101321423) (lf 3178801)) (node (node (lf 4228128799) (lf 7822338321638029361206) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 7453250299084138692628) (lf 15369543813) (lf 15369543813)) (lf 135805189808295) (lf 819749693805658123))) (node (node (node (lf 1409392645) (lf 1080987063388209163) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150593983432754987092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53331750395921) (lf 140753663541424)) (node (node (lf 1695879) (lf 8634085118581622439964) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1103472078591655956) (lf 12819226795) (lf 12819226795)) (lf 66526963769431) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 8412553066105004310580) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516155) (lf 7453178237092054122508) (lf 516155) (lf 516155)) (lf 1153045214564942040) (lf 3162443)) (node (node (lf 14966579351) (lf 8855401025763917086774) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 7305676349792728727578) (lf 15503843527) (lf 15503843527)) (lf 58830516477995) (lf 918833285130780683))) (node (node (node (lf 1368199) (lf 1080992560946429963) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 8486529212276024311894) (lf 102815948431523) (lf 102815948431523)) (lf 1761491) (lf 2040053)) (node (node (lf 11879587985) (lf 7896017206044386557996) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1103492971191943216) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1843417) (lf 3162383)) (node (node (lf 102814874558611) (lf 8486457135990288580660) (lf 102814874558611) (lf 102814874558611)) (node (lf 401441) (lf 7453250294686092181516) (lf 401441) (lf 401441)) (lf 15504007363) (lf 3342703)) (node (node (lf 2885984291) (lf 8265096210403906191418) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 8781650062872800903194) (lf 13893214411) (lf 13893214411)) (lf 1071985919098699946) (lf 1116991671687872523))) (node (node (node (lf 81000833945388945089052676) (lf 8486313007608072929308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 9150639026026098540640) (lf 26941055082509) (lf 26941055082509)) (lf 9003002017000365523092) (lf 16577781975)) (node (node (lf 10182981046450943836164) (lf 7896161321232462676012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691307031) (lf 134706147213416) (lf 3691307031) (lf 3691307031)) (lf 1810645) (lf 3326235)) (node (node (lf 88521223397525) (lf 8634103146174271488052) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 8191246158425383026700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1099008066820014244) (lf 963856091224653852)) (node (node (lf 10773348923200854310916) (lf 9150620990736868098106) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336164282380) (lf 792723701350400036) (lf 42336164282380) (lf 42336164282380)) (lf 7449960551) (lf 1080966172666970123))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767563) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 8412670172889455689804) (lf 99517413499043) (lf 99517413499043)) (node (lf 990904631520952460) (lf 1071947978161913894) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192090831)) (node (node (lf 112711552868493) (lf 7822239228152575868956) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 9150666049822886068324) (lf 97318390292645) (lf 97318390292645)) (lf 48934106488855) (lf 8121147497)) (node (node (lf 117108525670547) (lf 8855392013067104190508) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 891795194289242120) (lf 135801968320663) (lf 135801968320663)) (lf 15101304989) (lf 3309861)) (node (node (lf 88521223348365) (lf 9150620987438333214772) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931139) (lf 999876089399083020) (lf 13758931139) (lf 13758931139)) (lf 65427989127239) (lf 1026906483658555403))) (node (node (node (lf 1335431) (lf 1053959969609433174) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 9150639015030982262860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 909835981749305414) (lf 13893198023) (lf 13893198023)) (lf 62129454063665)) (node (node (lf 647179) (lf 8265096193911231774748) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 1103469879031496716) (lf 3154468903) (lf 3154468903)) (lf 135804653068439) (lf 7449862207)) (node (node (lf 10256777044239291965446) (lf 7822239241346715402292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34088820228122) (lf 7305577262904345001996) (lf 34088820228122) (lf 34088820228122)) (lf 1843297) (lf 3277107)) (node (node (lf 4228112407) (lf 7896161326730020814902) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 7305766419586253045782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720617126) (lf 1026915279751708683))) (node (node (node (lf 11074117765) (lf 1053967664244621323) (lf 11074117765) (lf 11074117765)) (node (lf 1360036) (lf 8634112170965712289876) (lf 1360036) (lf 1360036)) (lf 1728595) (lf 811091)) (node (node (lf 1187857) (lf 9150611967044938924060) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 134700107169812) (lf 1450033) (lf 1450033)) (lf 15101272279) (lf 3178761)) (node (node (lf 10738647188) (lf 7822338320538517733428) (lf 10738647188) (lf 10738647188)) (node (lf 105015911309487) (lf 7453205258689818394636) (lf 105015911309487) (lf 105015911309487)) (lf 1153045214430691488) (lf 3244369)) (node (node (lf 10625756950164884652048) (lf 8855446061760190873654) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14497136836) (lf 8781415875692177211418) (lf 14497136836) (lf 14497136836)) (lf 131407546245323) (lf 1008905279020367883))) (node (node (node (lf 145136138895364) (lf 7527046286976412385308) (lf 145136138895364) (lf 145136138895364)) (node (lf 129205167055019) (lf 8855473100950141190230) (lf 129205167055019) (lf 129205167055019)) (lf 1744981) (lf 991351)) (node (node (lf 1812127763) (lf 9150395803058917769260) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1103512763341062206) (lf 1482805) (lf 1482805)) (lf 14832722075) (lf 3326223)) (node (node (lf 12550660251) (lf 8412679166894570913844) (lf 12550660251) (lf 12550660251)) (node (lf 5570601027) (lf 8781415867995595816972) (lf 5570601027) (lf 5570601027)) (lf 1876069) (lf 98965106622475)) (node (node (lf 11476967587) (lf 8412679170193105797178) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 792721502327144480) (lf 13893198019) (lf 13893198019)) (lf 16175177957) (lf 1008906378532012043)))) (node (node (node (node (lf 155659) (lf 1026937269984591883) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 8265105227498765598796) (lf 11611185285) (lf 11611185285)) (node (lf 1062970472097415308) (lf 7969849217236121141290) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 131407411994831)) (node (node (lf 112711552966797) (lf 8486322014807327686684) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 134699569741832) (lf 97318390243469) (lf 97318390243469)) (lf 4353854988144777773126) (lf 1153058410315284696)) (node (node (lf 14295474325) (lf 8634040091381441675308) (lf 14295474325) (lf 14295474325)) (node (lf 135252212498582) (lf 999907975236206600) (lf 135252212498582) (lf 135252212498582)) (lf 1826911) (lf 3260711)) (node (node (lf 990879889489084564) (lf 7527109351664846848054) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311491) (lf 8781623033578455236620) (lf 125907840311491) (lf 125907840311491)) (lf 4353927054535982596134) (lf 1080949681536499740))) (node (node (node (lf 1597603) (lf 1117010363385823243) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8634040113371674230868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 8191327255104513048646) (lf 16040714439) (lf 16040714439)) (lf 62129386946608)) (node (node (lf 81605370723245044590002182) (lf 9150539909450900865052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1103490769752735756) (lf 7449468967) (lf 7449468967)) (lf 9076798002144061571222) (lf 7382745150)) (node (node (lf 14429642899) (lf 8486322028001467220020) (lf 14429642899) (lf 14429642899)) (node (lf 12752216218) (lf 8191020978444014092300) (lf 12752216218) (lf 12752216218)) (lf 53332287299617) (lf 3178821)) (node (node (lf 10805829783) (lf 8634031089679745056822) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504384708614) (lf 82470352060438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528037642343) (lf 1080958476085461003))) (node (node (node (lf 13221798021) (lf 1053968765702455398) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 9150639019429028773972) (lf 58827026571307) (lf 58827026571307)) (lf 5839151171) (lf 2023669)) (node (node (lf 2214731785) (lf 8855491083462813499420) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 1103503964563554326) (lf 11879702701) (lf 11879702701)) (lf 16711885015) (lf 3293449)) (node (node (lf 14496825494) (lf 8486421107193269551156) (lf 14496825494) (lf 14496825494)) (node (lf 105015844192414) (lf 6272640659568023879692) (lf 105015844192414) (lf 105015844192414)) (lf 7181492323) (lf 3178857)) (node (node (lf 10805813393) (lf 8855464076158700388406) (lf 10805813393) (lf 10805813393)) (node (lf 1769670) (lf 855768596964950042) (lf 1769670) (lf 1769670)) (lf 131407411962027) (lf 1053941277911760948))) (node (node (node (lf 352267) (lf 9150359765465805717532) (lf 352267) (lf 352267)) (node (lf 1053944579064430763) (lf 8486529217773582450784) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48384216547348) (lf 974951)) (node (node (lf 10403111059) (lf 8486322023603420708908) (lf 10403111059) (lf 10403111059)) (node (lf 29140413874196) (lf 1103512763877933126) (lf 29140413874196) (lf 29140413874196)) (lf 14161633435) (lf 3277079)) (node (node (lf 18143888236557) (lf 9150548929844295155764) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 7305766414088694906892) (lf 14161584323) (lf 14161584323)) (lf 55531914428452) (lf 810733703893778460)) (node (node (lf 15235113123) (lf 8412724206189379584058) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 8191210140623480274976) (lf 1679437) (lf 1679437)) (lf 15906676909) (lf 1116992771199516683)))) (node (node (node (node (lf 548883) (lf 1080980467862077524) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 9150548943038434689100) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 7453340386469849055280) (lf 6376005711) (lf 6376005711)) (lf 8855513644349823500462)) (node (node (lf 918828892453732493) (lf 8412553052910864777244) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693907596) (lf 134701985955848) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 122610110881991) (lf 2105589)) (node (node (lf 99516339626117) (lf 8486529189186280128556) (lf 99516339626117) (lf 99516339626117)) (node (lf 991287) (lf 5682263784414951669772) (lf 991287) (lf 991287)) (lf 6510338079) (lf 3195179)) (node (node (lf 1302559) (lf 8412553067204515938358) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 6125039689778361270292) (lf 13758931077) (lf 13758931077)) (lf 135805726941383) (lf 810742494416699399))) (node (node (node (lf 1409359877) (lf 1053965467167572064) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 8486511196778003169364) (lf 15503581351) (lf 15503581351)) (node (lf 62127843434573) (lf 130849266532432) (lf 62127843434573) (lf 62127843434573)) (lf 1153054011731837104)) (node (node (lf 1695889) (lf 8634040082585348653084) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1103512759985618956) (lf 12819243183) (lf 12819243183)) (lf 1777753) (lf 141303889133792)) (node (node (lf 100615985488019) (lf 7527109350565335220276) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341815) (lf 8781325796003048243212) (lf 4228341815) (lf 4228341815)) (lf 53332220182560) (lf 3260743)) (node (node (lf 12819095707) (lf 8412679167994082541622) (lf 12819095707) (lf 12819095707)) (node (lf 14430036163) (lf 8191102050933888303130) (lf 14430036163) (lf 14430036163)) (lf 1621361844068098148) (lf 819754091852234763))) (node (node (node (lf 319495) (lf 1117019160485757030) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 8634085150467459645526) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1745107) (lf 2023635)) (node (node (lf 5436219409) (lf 6862999537914772619308) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 134701315325990) (lf 16174686381) (lf 16174686381)) (lf 1777877) (lf 3244301)) (node (node (lf 10404224882845061103626) (lf 7896161325630509187124) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 516145) (lf 7010528436916257636364) (lf 516145) (lf 516145)) (lf 15369789635) (lf 3342697)) (node (node (lf 1008894837821505680) (lf 9150620988537844842550) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175202411205714526218) (lf 84669375315994) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1071986469458690218) (lf 1080962874132037643))) (node (node (node (lf 42333143932933) (lf 7896017197248293535772) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131685) (lf 8634112177562782056544) (lf 26941055131685) (lf 26941055131685)) (lf 9003002018649834406084) (lf 16712130791)) (node (node (lf 1220629) (lf 8486421102795223040044) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 16442523728) (lf 1499191) (lf 1499191)) (lf 120960373571738) (lf 3195163)) (node (node (lf 17594132414476) (lf 8855446060660679245876) (lf 17594132414476) (lf 17594132414476)) (node (lf 15235342531) (lf 7453367388276404027404) (lf 15235342531) (lf 15235342531)) (lf 1099008066820260004) (lf 918820090991050763)) (node (node (lf 55528894341157) (lf 8486529196882861523002) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1071944679627227168) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895) (lf 1026922976333217803)))) (node (node (node (node (lf 1204357) (lf 1008923973335646294) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 8634103159368411021388) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 8191246185913173721150) (lf 7449731147) (lf 7449731147)) (lf 1974385)) (node (node (lf 385041) (lf 8486421093999130017820) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 16442523656) (lf 3288719403) (lf 3288719403)) (lf 122609976631447) (lf 2007261)) (node (node (lf 1237015) (lf 9150638997438796218412) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 6272559594774731063308) (lf 34638576115755) (lf 34638576115755)) (lf 15101321375) (lf 3211569)) (node (node (lf 6375612447) (lf 8412634131997808754742) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 909808493958610964) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720846534) (lf 837764092583575563))) (node (node (node (lf 2483134469) (lf 1117015861950873696) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 8486529211176512684116) (lf 11879637157) (lf 11879637157)) (lf 62127843418129) (lf 140753663525040)) (node (node (lf 1433759) (lf 9150593952646429409308) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1103473178103300116) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3252619)) (node (node (lf 10805764245) (lf 8486340042399976734772) (lf 10805764245) (lf 10805764245)) (node (lf 516151) (lf 693631313797922828) (lf 516151) (lf 516151)) (lf 1013431976714764448) (lf 3195211)) (node (node (lf 14966841503) (lf 9150548930943806783542) (lf 14966841503) (lf 14966841503)) (node (lf 15503909063) (lf 7453250302382673575962) (lf 15503909063) (lf 15503909063)) (lf 60480320979018) (lf 954862082686615563))) (node (node (node (lf 1630343) (lf 1117021359509012586) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 8634103164865969160278) (lf 129204227498147) (lf 129204227498147)) (lf 14430134467) (lf 2007269)) (node (node (lf 96767761850508) (lf 8264952087519248678956) (lf 96767761850508) (lf 96767761850508)) (node (lf 3691421747) (lf 134701986218032) (lf 3691421747) (lf 3691421747)) (lf 16711950553) (lf 3211535)) (node (node (lf 10537361555) (lf 8634031088580233429044) (lf 10537361555) (lf 10537361555)) (node (lf 4161142816) (lf 765688907835981836) (lf 4161142816) (lf 4161142816)) (lf 15504007331) (lf 3252619)) (node (node (lf 3422855203) (lf 8412670162993851039802) (lf 3422855203) (lf 3422855203)) (node (lf 129206509478091) (lf 7010528447911373914144) (lf 129206509478091) (lf 129206509478091)) (lf 16175177963) (lf 837769590141796363))) (node (node (node (lf 81000834017446539126980612) (lf 8633886960198017777692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309604) (lf 9150666047623862812768) (lf 26391299309604) (lf 26391299309604)) (lf 9003002018649834291348) (lf 16577781943)) (node (node (lf 10537312403) (lf 8265096202707324796972) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 666609712007053320) (lf 34638307581975) (lf 34638307581975)) (lf 1810637) (lf 3211553)) (node (node (lf 88521223397517) (lf 8855464075059188760628) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8781541968785162420236) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 963856087935844363)) (node (node (lf 10773348927598900822020) (lf 9150639005135377612858) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 43985633050636) (lf 7305766428382346068006) (lf 43985633050636) (lf 43985633050636)) (lf 7449960527) (lf 1008918473160097803))))) (node (node (node (node (node (lf 286725) (lf 963886877550231636) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8486457149184428113996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062962225558880396) (lf 8191327237512327004198) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192090799)) (node (node (lf 95118293049477) (lf 7896026204447548293148) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 9150639029324633423974) (lf 97318390292621) (lf 97318390292621)) (lf 52232641470535) (lf 8121032793)) (node (node (lf 117110136283283) (lf 9150539918246993887276) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465886920854) (lf 999881586956746760) (lf 104465886920854) (lf 104465886920854)) (lf 14832804045) (lf 3162407)) (node (node (lf 121506840682645) (lf 8855491096656953032756) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295802051) (lf 76972793921548) (lf 14295802051) (lf 14295802051)) (lf 57731273252903) (lf 1035913683047514123))) (node (node (node (lf 1597575) (lf 1080981567373705302) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 9150666036628746534988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 8191264204709729747014) (lf 14966972619) (lf 14966972619)) (lf 62129789796432)) (node (node (lf 385055) (lf 8412670146501176623132) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 1103473177566429196) (lf 4228243499) (lf 4228243499)) (lf 135804116066455) (lf 7919747166)) (node (node (lf 84023517546408279781031942) (lf 7896026217641687826484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32438948806682) (lf 7453151215494289850380) (lf 32438948806682) (lf 32438948806682)) (lf 53332690018385) (lf 3178809)) (node (node (lf 6375596055) (lf 8265096208204882935862) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 7453340372176197894166) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 1035922479140667399))) (node (node (node (lf 13221601413) (lf 1080989263955099748) (lf 13221601413) (lf 13221601413)) (node (lf 1441958) (lf 8855473099850629562452) (lf 1441958) (lf 1441958)) (lf 5839167571) (lf 811059)) (node (node (lf 1140957193) (lf 8634112140179386712092) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 1103503964429336596) (lf 3288702993) (lf 3288702993)) (lf 15101272279) (lf 3211529)) (node (node (lf 118757994446996) (lf 7896125296833490157620) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911309471) (lf 720652913172807692) (lf 105015911309471) (lf 105015911309471)) (lf 1859683) (lf 3342673)) (node (node (lf 10805829789) (lf 9150593966940080570422) (lf 10805829789) (lf 10805829789)) (node (lf 14497136836) (lf 792718202181648410) (lf 14497136836) (lf 14497136836)) (lf 131407546245291) (lf 1026919680147488820))) (node (node (node (lf 145136608681990) (lf 8412490002516081475612) (lf 145136608681990) (lf 145136608681990)) (node (lf 129205167022243) (lf 9150621006130030886998) (lf 129205167022243) (lf 129205167022243)) (lf 46734814781461) (lf 8121147495)) (node (node (lf 10134659219) (lf 6863008545114027376684) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 134703328591940) (lf 3557187621) (lf 3557187621)) (lf 14967005387) (lf 3195157)) (node (node (lf 12550627475) (lf 8486466143189543338036) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 7453277316283856453644) (lf 5033746499) (lf 5033746499)) (lf 57731139018789) (lf 116557292929035)) (node (node (lf 15235063971) (lf 8486466146488078221370) (lf 15235063971) (lf 15235063971)) (node (lf 15772278987) (lf 8781442900588476366880) (lf 15772278987) (lf 15772278987)) (lf 16175177933) (lf 1035927976698888203)))) (node (node (node (node (lf 286731) (lf 1035944469373550603) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 8412679180088710447180) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 8191210146121038413866) (lf 1695823) (lf 1695823)) (lf 131407411994799)) (node (node (lf 774704907479523460) (lf 8633895967397272535068) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739076749) (lf 134700106678280) (lf 130303739076749) (lf 130303739076749)) (lf 4353854988144777773078) (lf 140754200477940)) (node (node (lf 12147925125) (lf 9150548925446248644652) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220062870) (lf 6979977224) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510338135) (lf 3309863)) (node (node (lf 990879889489084556) (lf 7822257256844736544822) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 999876090070286348) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599) (lf 1080949679992307723))) (node (node (node (lf 873787397950718084) (lf 1026943869403299936) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282290339) (lf 8855401042256591503444) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 999910174259544138) (lf 16040845519) (lf 16040845519)) (lf 132507192107185)) (node (node (lf 1187975) (lf 8265105201110486532124) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 134699570298892) (lf 7449600047) (lf 7449600047)) (lf 9076770979996205891734) (lf 17249018097)) (node (node (lf 12282224791) (lf 8633895980591412068404) (lf 12282224791) (lf 12282224791)) (node (lf 104466155389082) (lf 666609717644263436) (lf 104466155389082) (lf 104466155389082)) (lf 53332622901328) (lf 3162439)) (node (node (lf 12819112095) (lf 8855392018564662329398) (lf 12819112095) (lf 12819112095)) (node (lf 12027736550504854511622) (lf 8191327228716233981974) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 66528037642341) (lf 1116987274648551468))) (node (node (node (lf 1105927) (lf 1053968763756265483) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 9150666041026793046100) (lf 58827831877675) (lf 58827831877675)) (lf 5839151123) (lf 2007267)) (node (node (lf 3288473609) (lf 9150638988642703196188) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 1103503965234642976) (lf 132503030849709) (lf 132503030849709)) (lf 15101272277) (lf 3326217)) (node (node (lf 14496825492) (lf 8633995059783214399540) (lf 14496825492) (lf 14496825492)) (node (lf 105015844126878) (lf 7010510422517748121612) (lf 105015844126878) (lf 105015844126878)) (lf 7181459491) (lf 3211625)) (node (node (lf 15100813469) (lf 9150611981338590085174) (lf 15100813469) (lf 15100813469)) (node (lf 1769668) (lf 8781505947684724785178) (lf 1769668) (lf 1769668)) (lf 131407411765419) (lf 1053941275965161483))) (node (node (node (lf 614411) (lf 6715425576528734748700) (lf 614411) (lf 614411)) (node (lf 1053944578930204834) (lf 8634103170363527299168) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734747664404) (lf 974935)) (node (node (lf 14161207443) (lf 8633895976193365557292) (lf 14161207443) (lf 14161207443)) (node (lf 16376045732) (lf 134703731048522) (lf 16376045732) (lf 16376045732)) (lf 122060556353738) (lf 3293463)) (node (node (lf 15944730714125) (lf 8412724202890844700724) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 7453340366678639755276) (lf 15235326147) (lf 15235326147)) (lf 57181383196708) (lf 810733698323546123)) (node (node (lf 1017906985415508131) (lf 8634085135074296856634) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535388921925) (lf 87967910199328) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301) (lf 918836583665713163)))) (node (node (node (node (lf 548899) (lf 1117009263874179079) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 8634085144969901506636) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 8191210149419573297200) (lf 7449747535) (lf 7449747535)) (lf 1080995317913600174)) (node (node (lf 918828892453707908) (lf 8633913981795782049820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 134702925594632) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122610110881943) (lf 2105581)) (node (node (lf 117108525670533) (lf 8634103141776224976940) (lf 117108525670533) (lf 117108525670533)) (node (lf 991285) (lf 5903624713299868942348) (lf 991285) (lf 991285)) (lf 6376054815) (lf 3244331)) (node (node (lf 2214846491) (lf 8486340043499488362550) (lf 2214846491) (lf 2214846491)) (node (lf 15369674949) (lf 720657309608706068) (lf 15369674949) (lf 15369674949)) (lf 135805726941351) (lf 810742499986800684))) (node (node (node (lf 2483101701) (lf 1053965465221333003) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 8634085149367948017748) (lf 15503646887) (lf 15503646887)) (lf 62128917192783) (lf 132507124990128)) (node (node (lf 1302663) (lf 9150548916650155622428) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1103464382010146836) (lf 16040468655) (lf 16040468655)) (lf 53332287348821) (lf 3162371)) (node (node (lf 118209782145171) (lf 7822257255745224917044) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341807) (lf 6272586616372495335436) (lf 4228341807) (lf 4228341807)) (lf 123710025179297) (lf 3293511)) (node (node (lf 14966579355) (lf 8486466144289054965814) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 6494019610548032061466) (lf 15503777987) (lf 15503777987)) (lf 1925227) (lf 837768490630152203))) (node (node (node (lf 581639) (lf 1117019159478976523) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 8855446079352376918102) (lf 102816082665643) (lf 102816082665643)) (lf 14295916739) (lf 1859795)) (node (node (lf 10805715085) (lf 7527082324569524437036) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 134701583761450) (lf 132503030833297) (lf 132503030833297)) (lf 16711885013) (lf 3293453)) (node (node (lf 102815008792731) (lf 8265096207105371308084) (lf 102815008792731) (lf 102815008792731)) (node (lf 516129) (lf 7231889365801174908940) (lf 516129) (lf 516129)) (lf 15369789603) (lf 3285391)) (node (node (lf 1335331) (lf 9150639002936354357302) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1071941381092147226) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1071986469458493610) (lf 1116991671687872519))) (node (node (node (lf 42334217805837) (lf 8264952078723155656732) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 8855473106447699329120) (lf 26941055131661) (lf 26941055131661)) (lf 9003002018649834406036) (lf 16712130775)) (node (node (lf 46731190509573) (lf 8633995055385167888428) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309031) (lf 134706147213392) (lf 4228309031) (lf 4228309031)) (lf 122059885199514) (lf 3244315)) (node (node (lf 15944663597068) (lf 9150593965840568942644) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161633475) (lf 882782499758440460) (lf 14161633475) (lf 14161633475)) (lf 1099004218327990436) (lf 954848891969896476)) (node (node (lf 55528894275589) (lf 8855464078357723643962) (lf 55528894275589) (lf 55528894275589)) (node (lf 43985633099844) (lf 7453250307880231714852) (lf 43985633099844) (lf 43985633099844)) (lf 7584211051) (lf 1035930175722176523)))) (node (node (node (node (lf 1335429) (lf 1026938371845161046) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9150611993433217990732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 972881979022901310) (lf 6375989319) (lf 6375989319)) (lf 62129856913489)) (node (node (lf 647185) (lf 8633995046589074866204) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 134706147213320) (lf 3288719399) (lf 3288719399)) (lf 118211661586583) (lf 1941725)) (node (node (lf 10256632915856606773254) (lf 9150666019036560490540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 6493920523659648335884) (lf 34638576050203) (lf 34638576050203)) (lf 14967038159) (lf 3244337)) (node (node (lf 2080595991) (lf 8486421108292781178934) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 8781650059574266019860) (lf 117111747289221) (lf 117111747289221)) (lf 1108016365720846502) (lf 918828887084204043))) (node (node (node (lf 4630683653) (lf 1117015860944044043) (lf 4630683653) (lf 4630683653)) (node (lf 11812520100) (lf 8634103163766457532500) (lf 11812520100) (lf 11812520100)) (lf 62128917192721) (lf 974947)) (node (node (lf 1695903) (lf 8486529180390187106332) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1103478675661520916) (lf 12819226791) (lf 12819226791)) (lf 14564384981) (lf 3260675)) (node (node (lf 14563860629) (lf 8633913994989921583156) (lf 14563860629) (lf 14563860629)) (node (lf 516143) (lf 8781343810401557757964) (lf 516143) (lf 516143)) (lf 9445746397716005191840) (lf 3244363)) (node (node (lf 8191210140627843104918) (lf 8412724203990356328502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023044291) (lf 765696604417376282) (lf 127008023044291) (lf 127008023044291)) (lf 60480320978986) (lf 963869282075574279))) (node (node (node (lf 1188959098322862084) (lf 1117024658043895920) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167038635) (lf 8855464093750886432854) (lf 129205167038635) (lf 129205167038635)) (lf 14430134419) (lf 2007253)) (node (node (lf 1204243) (lf 8412526040109193527340) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 134701986414640) (lf 3959857203) (lf 3959857203)) (lf 2040025) (lf 3244303)) (node (node (lf 12550643867) (lf 8855392017465150701620) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 7969759128750899150860) (lf 1597507) (lf 1597507)) (lf 15772442819) (lf 3187075)) (node (node (lf 2886000675) (lf 8634031091878768312378) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 7453250305681208459296) (lf 13758980291) (lf 13758980291)) (lf 15906726117) (lf 954863185621057590))) (node (node (node (lf 112709673787525) (lf 8855247889082935050268) (lf 112709673787525) (lf 112709673787525)) (node (lf 26391299309580) (lf 8634112179761805312100) (lf 26391299309580) (lf 26391299309580)) (lf 1761367) (lf 16577650871)) (node (node (lf 12147925139) (lf 8412670155297269645356) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 765688905285599240) (lf 105015642742935) (lf 105015642742935)) (lf 1810589) (lf 3277089)) (node (node (lf 121506840682651) (lf 9150611980239078457396) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412128323) (lf 8191264172823892541452) (lf 46734412128323) (lf 46734412128323)) (lf 57731273482311) (lf 1008892087498440732)) (node (node (lf 11611185315) (lf 9150666026733141884986) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 7453340380972290916390) (lf 112713566560397) (lf 112713566560397)) (lf 7449960495) (lf 1026932871938015243))))) (node (node (node (node (node (lf 548869) (lf 1008922873824018516) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 8634031101774372962380) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472097464460) (lf 792726999885283370) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192058063)) (node (node (lf 112710479093893) (lf 8264961085922410414108) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 9150666050922397696102) (lf 95119232770189) (lf 95119232770189)) (lf 65427317907527) (lf 66528373178456)) (node (node (lf 10537312389) (lf 8265105209906579554348) (lf 10537312389) (lf 10537312389)) (node (lf 135252682399910) (lf 765696601867108360) (lf 135252682399910) (lf 135252682399910)) (lf 14832803997) (lf 3211559)) (node (node (lf 121506840682637) (lf 9150639001836842729524) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543875) (lf 1071933684510752780) (lf 15369543875) (lf 15369543875)) (lf 61029808136231) (lf 1053928083772227612))) (node (node (node (lf 1335443) (lf 1080981565829988363) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8412679184486756958292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714443) (lf 108858631127110) (lf 16040714443) (lf 16040714443)) (lf 62129789796400)) (node (node (lf 647199) (lf 8486457122796149047324) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1103478675124649996) (lf 7449468971) (lf 7449468971)) (lf 9076798002144061571270) (lf 7919747134)) (node (node (lf 10671546515) (lf 8264961099116549947444) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 666609716033650700) (lf 105015911211163) (lf 105015911211163)) (lf 53332690018337) (lf 3326265)) (node (node (lf 6375858207) (lf 8412670160794827784246) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 7969849206241004863510) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129454243941) (lf 1035922479140667403))) (node (node (node (lf 11074183301) (lf 1080989262411497483) (lf 11074183301) (lf 11074183301)) (node (lf 1441956) (lf 9150621005030519259220) (lf 1441956) (lf 1441956)) (lf 5704933443) (lf 679987)) (node (node (lf 2214731789) (lf 8855473069064303984668) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 134700107366420) (lf 7583703085) (lf 7583703085)) (lf 16711885015) (lf 3227913)) (node (node (lf 118757994446996) (lf 8265060178308352278580) (lf 118757994446996) (lf 118757994446996)) (node (lf 860289795624386718) (lf 8781370831999322030092) (lf 860289795624386718) (lf 860289795624386718)) (lf 6913040483) (lf 3227987)) (node (node (lf 123705863954589) (lf 8486529194683838267446) (lf 123705863954589) (lf 123705863954589)) (node (lf 1622212) (lf 7305766421785276301338) (lf 1622212) (lf 1622212)) (lf 130307900137643) (lf 1026919677798285323))) (node (node (node (lf 106507) (lf 8486276978811053899804) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 9150639020528540401750) (lf 837765199746654370) (lf 837765199746654370)) (lf 48933972254741) (lf 8121147479)) (node (node (lf 10403094675) (lf 8264961094718503436332) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 134703462613062) (lf 3557187605) (lf 3557187605)) (lf 14967005339) (lf 3162391)) (node (node (lf 837756402579759250) (lf 8634040095779488186420) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13356277955) (lf 792710507210866700) (lf 13356277955) (lf 13356277955)) (lf 57181383442500) (lf 125353386082315)) (node (node (lf 11476983971) (lf 8634040099078023069754) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 855771895499833376) (lf 15772246211) (lf 15772246211)) (lf 16175177901) (lf 1080963973643681803)))) (node (node (node (node (lf 548875) (lf 1053958870097805396) (lf 548875) (lf 548875)) (node (lf 12148056197) (lf 8486466156383682871372) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 909820588586516522) (lf 5436465227) (lf 5436465227)) (lf 1080995317913796814)) (node (node (lf 918820095555379332) (lf 9150404801462079504412) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 792728653582860428) (lf 134700240912392) (lf 792728653582860428) (lf 792728653582860428)) (lf 4353827965996922093590) (lf 136905708437720)) (node (node (lf 14295408773) (lf 8634085127377715462188) (lf 14295408773) (lf 14295408773)) (node (lf 450613) (lf 999917870841004040) (lf 450613) (lf 450613)) (lf 53332690001951) (lf 3326247)) (node (node (lf 990878240020267148) (lf 7896044233139708969014) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295867589) (lf 8781650055176219508748) (lf 14295867589) (lf 14295867589)) (lf 131407143526567) (lf 1116978478555529244))) (node (node (node (lf 1089541) (lf 1026943867054456843) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 9150548947436481200212) (lf 15503515811) (lf 15503515811)) (node (lf 1071978770998051014) (lf 1071975465952673872) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141303419363505)) (node (node (lf 1302673) (lf 8412679153700431380508) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1103503963892465676) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061472918) (lf 17249018081)) (node (node (lf 14429708439) (lf 8855256909476329340980) (lf 14429708439) (lf 14429708439)) (node (lf 12550750362) (lf 8781316788803793485836) (lf 12550750362) (lf 12550750362)) (lf 53332622901280) (lf 3211591)) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 6272613645666841002010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1621357445551800420) (lf 819754091852234759))) (node (node (node (lf 73735) (lf 1080990363466727526) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8412724221582542372950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12470386349580669698066) (lf 2007251)) (node (node (lf 5435957257) (lf 9150666010240467468316) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 1103512761327796256) (lf 16174686383) (lf 16174686383)) (lf 15101272277) (lf 3178765)) (node (node (lf 1269787) (lf 8855355988668131672116) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 7453232280287582666764) (lf 105015575691422) (lf 105015575691422)) (lf 15504023779) (lf 3228009)) (node (node (lf 123705863938193) (lf 8634112154473037873206) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 8191246166121964421146) (lf 1663051) (lf 1663051)) (lf 129207851638955) (lf 1080962874132037639))) (node (node (node (lf 1155085) (lf 7527082315773431414812) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 8855464099248444571744) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 48384216432660) (lf 974903)) (node (node (lf 14161240211) (lf 9150404810258172526636) (lf 14161240211) (lf 14161240211)) (node (lf 16376045716) (lf 134703731245130) (lf 16376045716) (lf 16376045716)) (lf 122060556353690) (lf 3326231)) (node (node (lf 18143888187405) (lf 8486511179185817124916) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 8191210129628363997196) (lf 13624729795) (lf 13624729795)) (lf 125909316706469) (lf 819740903148535836)) (node (node (lf 1351717) (lf 8855446063959214129210) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1071944679627030560) (lf 44535388921869) (lf 44535388921869)) (lf 8855504637150434525356) (lf 954865381221548043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009264881107028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 9150593979034708475980) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 1071953475720052784) (lf 5302214727) (lf 5302214727)) (lf 1080995317645164718)) (node (node (lf 139275) (lf 9150422815860589019164) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 16442327048) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 119311441649815) (lf 2105565)) (node (node (lf 117110136348821) (lf 9150611975841031946284) (lf 117110136348821) (lf 117110136348821)) (node (lf 171531867439156) (lf 6051198665889813790732) (lf 171531867439156) (lf 171531867439156)) (lf 15101321431) (lf 3309867)) (node (node (lf 2214846487) (lf 9150422830154240180278) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 8191075026037589147668) (lf 14295801989) (lf 14295801989)) (lf 131407143297191) (lf 810742494416699403))) (node (node (node (lf 4630585349) (lf 1080987064931844192) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8855446078252865290324) (lf 127005875298467) (lf 127005875298467)) (lf 62128917192781) (lf 1153054011731837104)) (node (node (lf 1433735) (lf 8412724189696705167388) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1103469879568367636) (lf 11745452199) (lf 11745452199)) (lf 66526426882133) (lf 3187075)) (node (node (lf 118209782210711) (lf 8264979113515059462196) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 7010456379322219577356) (lf 4228341791) (lf 4228341791)) (lf 141302345490593) (lf 3342663)) (node (node (lf 12819095703) (lf 8634040096878999814198) (lf 12819095703) (lf 12819095703)) (node (lf 14430101703) (lf 7010528444612839030810) (lf 14430101703) (lf 14430101703)) (lf 61030076604459) (lf 918833285130780679))) (node (node (node (lf 1237127) (lf 1080992562489983082) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 9150593984532266614870) (lf 129204361732267) (lf 129204361732267)) (lf 14295916691) (lf 135256306630866)) (node (node (lf 11879456909) (lf 7822230229749414133804) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1103490772168654896) (lf 16174686353) (lf 16174686353)) (lf 16711950553) (lf 3326221)) (node (node (lf 10671595675) (lf 8412670159695316156468) (lf 10671595675) (lf 10671595675)) (node (lf 4228259873) (lf 7305676342096147333132) (lf 4228259873) (lf 4228259873)) (lf 15772475619) (lf 3309935)) (node (node (lf 2617548835) (lf 9150666024534118629430) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094792527882) (lf 8191327230915257237530) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1062978719843958954) (lf 1116991672695062580))) (node (node (node (lf 80999653353768227677749252) (lf 8412526031313100505116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 9150621011627589025888) (lf 24741897609229) (lf 24741897609229)) (lf 9002984002601856041108) (lf 16712130743)) (node (node (lf 46732801187861) (lf 9150503889449974857772) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 134704670769240) (lf 4228309015) (lf 4228309015)) (lf 1843421) (lf 3277083)) (node (node (lf 17594132365324) (lf 8486529193584326639668) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235375299) (lf 7453376395475658784780) (lf 15235375299) (lf 15235375299)) (lf 9003074083391570215076) (lf 954848888546885643)) (node (node (lf 10773132750418740527108) (lf 9150611983537613340730) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 43985633099788) (lf 765702103586127908) (lf 43985633099788) (lf 43985633099788)) (lf 7584211047) (lf 1053944574500093963)))) (node (node (node (node (lf 1597573) (lf 1035945571099918422) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8634112166567665778764) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 999903577189777470) (lf 7449731143) (lf 7449731143)) (lf 62129856913457)) (node (node (lf 253963) (lf 9150503880653881835548) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1103463281961631756) (lf 4228259887) (lf 4228259887)) (lf 135804653068487) (lf 140753864851676)) (node (node (lf 10256777031044682629126) (lf 6863008549512073887796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34088820293674) (lf 7010429357724455305228) (lf 34088820293674) (lf 34088820293674)) (lf 14967038111) (lf 3309873)) (node (node (lf 4228112411) (lf 8633995060882726027318) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 7453232285785140805654) (lf 125907840311429) (lf 125907840311429)) (lf 1071983720075411622) (lf 954857684640038923))) (node (node (node (lf 4630814725) (lf 1035953265466703879) (lf 4630814725) (lf 4630814725)) (node (lf 11812520100) (lf 8855464092651374805076) (lf 11812520100) (lf 11812520100)) (lf 12396716465226540220432) (lf 974931)) (node (node (lf 1695919) (lf 8634103132980131954716) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1103486372243030036) (lf 16040452263) (lf 16040452263)) (lf 136903762043093) (lf 3293443)) (node (node (lf 14563942551) (lf 8855274923874838855732) (lf 14563942551) (lf 14563942551)) (node (lf 516127) (lf 6272613637970259607564) (lf 516127) (lf 516127)) (lf 1153045214564941984) (lf 3342667)) (node (node (lf 1318945) (lf 8486511180285328752694) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 8191120065332397817882) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 60480320782378) (lf 963869285364187188))) (node (node (node (lf 1188959098322862084) (lf 6641602571436743295004) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082649251) (lf 9150611998930776129622) (lf 102816082649251) (lf 102816082649251)) (lf 1728707) (lf 2007221)) (node (node (lf 1543675923) (lf 8486313016404165951532) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1103512762401538096) (lf 3959873587) (lf 3959873587)) (lf 14967087307) (lf 3260687)) (node (node (lf 102815008776339) (lf 9150539922645040398388) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 8191120057635816423436) (lf 4765294659) (lf 4765294659)) (lf 15772442787) (lf 3219847)) (node (node (lf 3422904355) (lf 8855392020763685584954) (lf 3422904355) (lf 3422904355)) (node (lf 129206375243971) (lf 792721500716531744) (lf 129206375243971) (lf 129206375243971)) (lf 15906726093) (lf 963870384875814966))) (node (node (node (lf 95118293082253) (lf 9150395794262824747036) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741830492172) (lf 9150621013826612281444) (lf 24741830492172) (lf 24741830492172)) (lf 52232775721031) (lf 1117028512710705334)) (node (node (lf 14295408787) (lf 8486457131592242069548) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 909804095508938760) (lf 135802505322663) (lf 135802505322663)) (lf 15101305045) (lf 3195173)) (node (node (lf 86322065875085) (lf 8634112153373526245428) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 909804097522712588) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616135) (lf 1008892084880637963)) (node (node (lf 12148056227) (lf 7896161338824648720460) (lf 12148056227) (lf 12148056227)) (node (lf 130305886871693) (lf 8191210143922015158310) (lf 130305886871693) (lf 130305886871693)) (lf 110620845065368920025317422) (lf 1035940071326973963))))))
set_option maxRecDepth 524288 in
private def p31672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b41ea43a780aa0e9a1d7c055075d0eb602a83ac844f014c113422b80a608aa112c053044908a60298228824b0144092411f80a2047a090c0510241048e0288122823b014408e43d380da0f4a03cc06700f11d4621b83f487af01b41eb468b8cb21a2a227c75b089d1d3e3ad874e8e031d6c38047498eba345a39cc75d0e711ca639487588e8f1ca43a947458e521d12391c7490ead1c0e3a487508dff1d2438142e18eaa0b8237ec7550df91af63af86fe889f1d1c22742e18e460b8200bc6bd002d32a60298ca8997f038c0288cbe8d2319643484c578cb2315a2b9c65b0ae5295602c8a548473016411c44758cba11d209cc057027115c632d85708af3196c2bc45758cb615d22bbc65b0aed11ee32e847a88ef197423b44738cba11ca23cc65d08f10bc632f82f08d1b19643464d5f8ce6322a176c65f05d930de02c8c369abb15740164d5b8d661a7a345c4c70cea1a2a6acc5ed080101960668064877f016c1df4d578a42355622c84f29aa7033402e4d5185f201725cfc2f505ee2e7a1bcc38306f11cfe394873e8de31d743784d4f80520e8a6a6c0e70059352e0d580c09a9300ac1d14d47825203c2389c3bb0959094e38982528dbf0aec30c40ab8dbe02aa4cac33913291b3e367807a9a8b0cec4404d43885603026a0c04f198934fe0358ce89a7b1cb43614d3b89b214e269cc0b3011934de1b28d188db71b6c0554ca9854632a239dc75f0e751b6615780c080c3013c05586d90eba1b0c03080051959334616a80c08e63011404746dd8156334408f405f81561b6436e875d0eb61b0c398805f000e0e9a69ac2fd06a134ce02c82b1018134b60cf80691a5934c629184409a5f0bec02e4d2d81c60bec6744d2b85e60d42694c03100f5349e36387149a4b033420b86ba99b7103c0278cda9a47013c1d4474181561b643ae8741087d348615d826e9a3f013c003805e8dc71b8c0554d1d808a023268dc04f023d34662db83d68d77013c35d4d178db202aa68ac04f00c932b665682249a270cec4c74d118d8e1c72653cca700c9333e027805e9973013c01b805e8e1b14a4220405d809e01743a4870d044600440028cb880bb013c36586ed00b91b6e66782288d73005c05586db0d711c5e3a487169a1f0ad430c4d0d83c60a4a39bc7290e6d1b3e36780aa9a170ad431846d3809e031403b805f0d8e1b4a684c1b30e15093e035824e9a0f0a5c14a82af04dd3416259853c8daf1d1439486d68dab1c5c3a486d49a070ce44f64ce581ae0a2c6724d0183ce0adc13746bf8e2e005c3a486be99ff17c42ce46e18dc202aa67ec2dd064133ee11a830699f30c544fd4cf78cda33d628686a899e706cc1a84cf185820d32677c2df06820c82664c0d519911b96372875f0d8932960578ca499db18ec30a471381561b6c38947118eba1c42675c1dd0b0e08aa384c75b0e111b1e3ad86c699d301440558cd10249339e05e83508e371c4c38d82c88da31d7c36847198e320b22672c043011933760fe823e999f333c3844ccb80a63372367c6d90eba1b3a382c04501211b06433887903e622f235bc7050e1a1adc36086c30e6a332a671c6dd01551aee05586d90dba1adc35d86c30e62332e665806099c31d6c3984cdf8e1a1d2439a4cdd83ba089266dc365075133661b28489075d335e15c826e8dd3014406680ab0db21b7435b86bb0d861ba402ec05d0006047238dc75f0e3533560d6834c999b33340554cd38eb61ba2668c6e9199f1d6c36e4ccd8dbe318c08e471f8d821c7a665c007075133260c18ca48dcf1d743734cc780a200d40658cc580ba329e0558ca70d851bde3aa86f6998706cc1a64cc185720d3265accb50e0932fe0ce811c997b1d7438246f38ebe1bca650c0af194132ee14b81e304dd1cb63ae872c8db71d7c36d470b85660d32375c6eb0eaa1c2a65cc11d00ba32de3738cb58eba1b0a659c6c10e1932c62a485ba995f0af41854cad8e1a02ac36086e099570ae41354ca983ba088a38cc0ab0e32329e3ae86d8994b01040464ca3815e02c41a84ca181620d3264fc6630d4d0d2e1c8840086930d2c05d8348993b19f464dc1310611326632e838f0a0a11ca0f4c1e90cad325e0798148992b04c41854c938102102a648c6630d51323e08482ef8cbe0bba347c659098e1a3a646c677190d322e32c86ad0d15322618a88dc990f19643474c8598be00b2641c66d0d51320633786a898ff02fc2904c7d8cba11442608507021611d263dc65d02220bba63cc6590ce61a3263bc6590d1531d601380290ac131ce2848081039e0632638c1eb057609a2395c2b904cd1ad615b826887030e0400b872b0eba1ad2637c5df09f60f842004c6d86560cbc0f182b904d131ae250849901e11a46357869098d30b24633c7050eba1c62632c73318c71d543754c61817200b262fc1e50cad3176318863b056a316e21680c098b314042034c578ce61a3a1b5c36b06da195a62ac5010815314e05680b503a5314632c8690989f02ec0e94c4d81b20b62257c2b50c2d12a625786530951312e32f82110af1312610d82070059311e284869e988b1714621c2bb04d531060f38266987f193c2f68c3d8a021a7a52ac597186d28de07480ef031528b65168a37096e2952516c4b9097628b261dc45508ae00b261cc2df06660c7a61bc1e7056e08e261ac2c704f5) (ReplayFast.packedGroup 6 0x395e06b80909c6b0acc1a8469189b61a4270fc5470ad137be22284b508d5377e2fb86a690ab0cec640484d89fe11ca418c6770d5a1a32406c45909dd1f2607381668f4f17d435347858f9221543c286af101a20c23c2c7a70f0a01a40338173037e2134406883110a313dc2a1484d8f4e1e144268bfd106121363e484db10a920363d38dde8feb0dec23447a7901a2144033806b1bde38543d387f48fff114c64c47a782ba1f2442a84fd0cb21e9c34f86af1062203442887ff00d201b4033806b109a2cd412e8e1e9baf0ae41a747a7901a2144036806b0f4e178470f4dcd8a320fa2420c45308e51e9e3d3880d1bea2142406c4fd1cad1ffe27e87c910aa19643ff8dcd10a11ffe27e87c910aa1964034806b0ffe1a7c71a818f02ba384c3fa47ff901a20c46e98dd70ffd2036036806b1c3e1f2442a806d00ce17742ef88410ffe0fe41bf880d1c9f135c3f24e358f92215435788311bea1e9c0458e4e909b13f4036806b02fe38d44268e571c3a214272bc7c910aa19646e6c6ad1b9a1a7a71ac7c910aa196471a86ad1ca7176c34f4e3580d201b40358e3507c2177c27984f1177619542e882bb085a185a727c06d00ce373c3ff4dd58d5a1a7a5a0c5e30c751f263e4880d1682208626987e589f2114c23a47c99ca61ffc41087c91062393c6ea884d168213243f281490796142c24e8e0e8f931f2442086630d0e16b44288dd5109a177c28086b10c6217c4352850b1a75208672987ff1baa213425d84b71062208472ac3e11b49394e3e4884100da019c728c37f07f1393e4108e4d8a1a33dc725c3550a5d37563e48dd49c9305741974e4788a611e2722c08b0815390e10b82f09c8313ec0458e3f82ba063a71ec1311c7719f425847e58cc61aa41988313193a1f9271cc67d061138d63ff8dd310a11f265a083151c6a1f2271bc39508f538d610882f09c67036429c81af18b938c6358869e9c5f1ac42a14e2d8a161a92715c45108e9389e2858c909c4713342394b419c462d0441880f31c4d38a612e832e9c4f13dc034806702ea1e1470a87f51c320574648850b09dd389625985389c4703cc221845308b220344108e21896e11aa70fc84d1c3b17d42df4e1b8aa2174270cc3311c2f05741954e1580d201ac709c33906453846198832a9c1f13ec1f084ec9bf713f47014b419bf6203425d8b410a5a143441080f308de38361bd8e0b89920f32704c67d026213242554e07888611aa702c67d026213042554e0382ba13ba700c55500592d065a0880d1bf737ec3c280f300d2019c0ba4b41968214a43318dff86aa1aa25a0c4bb0a5e142c286882108b203cc034806702ea1e1427e84ef02ba055c0bf8da300ce01ac59f87f5067233045a04dfb822e37ea6fec5550aa600b26fdc3150f9137e61bd840a9bef114c2764df580ce01ac6f64cd1859a33426f9c64b0d3d34160df8d04839f073c0e380c09be3042c23a4def8f4e37b6163827c9bd703dc0ba4de984220bb26f3c5ad0d0d379626685389bc709742e94de18cb61a7a6efcbfd0f09377612e83289bb70b741924dd983c609a26ebc5df0bd221346eacdd11081374e03680671b9d3746036806b1b95373e21b83f697fb01a40338ba5838205ca5cfcba5173e0be45fe4dcd80da01ac2f185db108221346e5c5490b8133ce15c832719e53726029873519c232cc671800d0449371e06a80c09b8b13ec2794dc386ca36e23acc05109121d6463281249b8300dc6dfc0cd199d36f62ab85d09b7700dc6dcc3a91b6f34f46674db59702161c5bb4ba5973e2e926d9c51d08b213b26d8c1b101d6059a6d7c61d0afe17fa6d6c2f70239150626c853b8a821a5c29d4dab8d22074a6d4c65718be00b42a9821c9b4f068c17d811c9b4b116427b851709d9125609c84950299368e07381a902f2059a6aec6850b61337e0b380ef09d91c6e13981d90e3530b666f8ca8984b157c6ae4c23984a104c20e8c22984b30b42088c249b4316342c986569b3f158432b4d9d8a0e1a7a6cdc2b305b136661b983710cad094e03582a5063a094a6cbc501080132d665a82249b2b00d40314d9380ae06dc0604d918d9a1d142204d8f8bbe175a6c6c5510ae1362e17a8ca89a97015c6a54d898a8e15aa6c3c2a719c53616197834c98b706ec62d4d83897a114464c4d8186be0e9a6bfc603018135f607281388df7070c03c86d10df535b62168d6c9af70c0432b4c5b8582316a66fccdf075935e62ed85d69aef0be465f4d7585ba0c7a6b9cb771ae316145bf428d851a1a7a634c29d0b02187c63482249adf12240924d6d8582185a6b5c5d70aa2157c10e46d586ce0efa03bc6d500ed35a623e857b077d359e62f821c9acb1784148471b85361c6c1284d638e121d0a6b0c5df0d3d34de01382ef043934b63738cbe9a530c641a34d278bc20a4a692ccb7199d348e6938cce9a37333c65b8cbe9a330b041a747018d5a31420fbc1f70e021c5268bc6c7199d019602780648d9f019c3674cad80a632b236dc0530db533ae0368d248d6f015435b4cc7832e331a386c4130e1933660368d188ebf01b469b475d855234b23adc05519d51d6620c8cd88da7019c3694757832e346a3aac4111a451d4e0338d2880c7013c031422380a6088a03dc06700f50946035825082a701a40a943ab80aa0eaa1d4c055075101de033807687ab)) (q (ReplayFast.packedGroup 6 0x167e3dc87a100ce01ac583859f16e607bc13f87a296e701ac0368bf500ce2d643fe8f7b07d62e6404a804116e52e66036806b00d22eec0338b5902fe2dce1748b988b3f1ee43d08f831ef61ad42cf8b65816209a40f182d70481167e3dc87a11ef61ad45838f830bc60034050806d00ce3e1c7a3859f16ca09040f1821d04d22dfc02582bb15fe2dcc5c08dc10b0232d22cfc06900ce01b459c81b50d6a3d1c31682af16fe2e041348581004607ac3c286d90852167a7c7c42d1f1b0aec0604f8b80da019c5b68b6506ae2d0a7c3c6b50ffa0fac048801d00862ee613482af04812c1e3dc87a10ffa3dec1f58097001e0004051806900da01ac21283e900560dbc2748f8717722c1c66786c30e5a0ea47c4c54b0b813e1e1368f8584d20ae41954f838ffa3dec1f585ef8f5617bc036806700d609fc1fc85c103de0dec2a285748f473dec3d585e31ba21e8a7bdc5eb0bce3dce6e888468f5321642f387a88f431ee47ba87fd00da019c7bd85e11f06374c1fc87a106f60dfc26c8f7310213dee7ba87fd00da019c6fa8f851ba60fe43d0837b06fe3dec3cf4f859f061e8c2ee87a89f0717ac2f088428f43019c03588350bc217743d08f77105d3dfe0ae8f5c9eeb01b40358e1c8ffb019c03587fd0bd6178c2f488031bda1e723fecf7500ce01ac3fe85ed0bca3de63d18ded108d3dd67bc8f750bc217b46e888009ef3019c0358f7783e609fa7bac79d0bbe37443d447bb89ba31423dccf7f0f8e1eec3dc85df1ef11eee3dd806d00ce0fda3ddcf7f0f8e3ddc3e9806d00ce3dd43dc84370f860fe41bd837f1ef61eea7bacf751eee1f4c310806d00d6177c2df87cc9eff3ddc3e98f750bd63dfa7c0c66d0d493dfe16387969efb12f42394f7b899a3dca7bccdd10f993dd67ba87d31eef176c2f187cd1ba21f1a7bac06d00d63dd470e87cc9eeb019c03585e104fa1e5a7b9c4531099017e02f8001001e36da7b8cdb9044d3dbe2a885dd0ae53db606686b69afb35f40a646b79b721ada780c1dd1e013dae023811893e716b42d589f294fb16b42d58a7c9ed30dfc740448f896e11142474f6789fe11d250fce1f0ad2152450f4f6581ae0a2c16c4f63865e0a0c6364f61948e0dfc5104f5f8a5611027aec45309dd3d6e0da87c89eb3156c0164f5789761a1a1e9c36107da0f4a35ac1e70d693d5615482f50db53d4e75086570b9e09ba7a8c5df0aba0f7c2e84f4f836e0d3a308c1e10471183e30780bf0c213d3612e82909e970a1468e48059e96201c25c88049e9712ec25b881a9e1b161c786416f8a12064201cc03902dd3c4e0eb8f129e930bcc6794f4780ce01b45a74f45834a3d0e244811e8df713ec203416f82de1bea7a0c0210032133c08c4f3f8bee162279ec05b00ae195432884b09e7717dc19d8e8e8ea70fac3a94f3983ba32b2665c2a319953cde2f3869e9e6b153c2b94f338caa19442564f318cbe311a797c5470acd3cb61548d2e8b47168c328859e9e571b9c08e4f298cc61a92793c3e10ba139162f68e449e4b0ce46484025817200947924e9b833a3a6a792c5e50bb60fa26dcc015000a36e2791c4dd1b753c862f185709e3f1b0c39683a69e3b17ac34f4f1b888a11a26ddc05b079534461af8dba961f34441644b0b817202d402d80571e361482582c05b00ae2c3c582848316152ffe19d8bfe9d7b0cec75e4f1b88b212b2375c22b0dd6049278cc4fd0d3d3c5e02c805706153c562a785a08e671b243998d1f074d3c4e14e8cac8d6f1adc1124f118caa07b2787c32b04dd3c3615582249a2f345c3a14f0b803e00940158c3b08ed3c2630585570b3534d615e8d349e0f02cc05886189e0b116c781c3770cad3c06151822a8c6b18d434a86389dff13ec1ec8db29dfb1ca42ff4efb884e172477cc37707d13bde22c864109de053c1904ef5862a25a2779c3cf0b753bc603a81769ddf19943434eed88a23bae33e86569dd3134464c4ee78a92159a772c5030a7d3b8e0d68e729dc3198c3434edf8c8611942b54edd8d3a06340c5804101213b6e1f084089db3153c2b84ed78aa2095c2e94ed580ea0fea769c67d094d3b462a585ba9d9f17b404582929d9b0e1c1cc802c9a9f006c6a74ecb899e1f92764c04501293b1e16186269d8b00c43674ec3996a333a760c2df06823a9275fc5470c913af65d482f917fd3aee21b852c9d730b0c1404c7789ae31da75bc5e30d3d3ad628484069d67134c23a4eb18be21a9a757c4c907760f22756c0f3031d2ae607b8ab89d5715242b44dc3882e370a754c24d0b793a9e2fc8e8e9d4b093418f4ea38d263a860f586569d3f195c0f5832e9d3b14d42904e9b81c61b7274cc3e91d2f13ec4064e958552069c6714e93821a0bc2748c1b3064e059a747c66b0d4d3a3606c8e8b835a0302744c0d9035e0302743c2af0506078c1334e85876600b2741c4591c053a062a4856a9cff0fbc1f68b209b6f36dc1d34e7d81aa2c9a73dc4111b6e0eb273cc5b70e3539de2cb82389ceb033c20786dc9ce70ae406044678bbe174a07cc46701f2333a372c0df01c62c4a07cc6e501f11b7602886dc9ce3012c0164e6f83b209dc1274e6d8ab239ae33d86569cd302cc05886149ccf020c1494e658536076413982509cc7107c2bf83a89cc306c40758138868f0ae41a34e5f864e1caa72ec5bd1cb70cc472cc2490651) (ReplayFast.packedGroup 6 0x3b5e18a8a409d8b0c545254cbb829e27625cbcdcb1c3a25ea5cac05702852ade6e58e1d147d21166e58e1d10891df63be8ab6957b2af431a8e870ae52af631782bb19752ade5528aa1154636c46e081429127376c449480f857618d23c3cddb13f51df627d840b07ba09240b28259101e13ec205839104b2059427d840b06f60f7412483cf07262a8401680ad1b821df43c080f7156e07045cb852517291e063c08dcb0f0d203e1e78391072600b4404c80f1b96202255bc0f708dd2abe189886c95570aec3194aa99bb627f2552c01d003609bc05d8166954702c4057826f004e059a550c0e702312a564c38a91862624b2547c92f06262622545cddb112927660e08170861b0d5c27d83dd049209c40b2832704b21a7c186802d11230e4c20546d3955a2abc2948aa2861b192c1e7801900ae016408c830d00b6016402b804d0cb20fac412889113b21b4c07b881706221f72369c05900ae1b4c3b78a9515220bec54749d9958a2b0c55f8abb151a104c06481a705523b12448caa915162a7c5558aad155e2a8455281a7019e107406f848905521b72412c65b0efb1f146e587ca86af13ac0a784fb07b20f7412483cf00de0a1c14283fd0112020c5ce882506ae1a4c3be8e831b6227642bb86511ea60adc1868891126e33bc49349d99d3a22464ec8deb11210d5e0a78249079e1a7c32d877d1d063a741ab89d99bb627621abc14f0efa09241ab80f71123376c4484357973a2adc05d87c903a60d5a55bcb9d04de030401381a902320d5e55b8abf06ae2af274ec96d1b9625c2741c25502c603023bec7c10efa37ac4034825850e01bc41285791d053a5618a88aa9d07053c12483cf1d06372c5d288a49d1b376c70e89de9d072e944544b9d85723a440d98021018121f66ed89dc909f255c6e5895a904b0a1c2bc887c8f171e2c427882501ee17e42868b9c90fb01bc43e814f04920f3c7418deb1bb622546e588929d07053c12483cf04aa058c0608e831bd6372c3c04e839bd61e1a73dc3151185391618a88cc959f0aec30a487d850a01bc275814f04920f3c567802702ca09bc15d86351c8a2e9470e887c9c8b21ec0e0817310f533b673b85c10c8a15241928938959f0a14037814f19da2b3c34986351c8a00b475086b30cea1a2433983bf078539de709893c9c8b2e943b54e23925216a44954e1b897612d44b54e0386261ec2567c69f0c6e370432586591d2209241e78acf005a079c12c8db1061a380c6d783131dc224a42d6892e9c0712ec6d74acf8ed61f2c3e881c10bea2b3a676c285050e33b26e0c1a903a533b615d8ced0d2618646e0802d1d42164c1e34dc180b209026d7c9891c3a261a24ac1b90929094e0cf82529a6f039469b40c7819e3d7a01cc0c7007136b63358f3e8e67033c3994d7188b238226a9c0531d2934d60678e7a8eb306943ac4cd9883e36ba65ac29d1aa5123e333848e98e317847a64c458342054a620c4fb1db5304632e8eec981f0acc7464bf5835e3a725eec1a31b592eee358863a9773179431d470d81a21c3220dc41b19b11d7e20b875e8eb70a9c3ad46d380621b4a5ccc4ff1c452dfe27e8bf496fb13e47bf43d3881e0f4a5bbc0d71e952d962848e4496bf178476b4b5b836e34d2583c5a71c3d2bfe15f8e76908706ec68c47fd89fa3a0a3dcc5dd1c351e8e2e58c708f430adc620479f811e011442146398c72019c035827f0f3d18e63cf81f3101517be2e383ff0512028a2cfc5e70bb61794051859f01663924049459f8bce176c2f280a307d2392400f809481471ea45b98090814302842ed87a10bba211c3dc85e10f5607cc05141c380860872051c06700d609fc3d540a18f421ee43fe83eb0f4602842f785eb1ee502860e1806900ce01b45838b3900d62d642cf8b7d0bce1ad47a380a1017e09ac1938b6d01461a8c5c040a380da019c303842b16fe1e142c28b768143070c583859f0142019c0e1806b00da2c1c5ac85e70d6a2d92050c06d00ce2df4033806d01422ddc02d806700d601b45ac806916721a540518b810c721b640d986a316d90286033806b00da2d642f386b51e8e01b403380a115fd028e2f3806900ce01b459c806b16b218b462282bb064e03040d48f8a8143025c05180a100da019c6b886b6967f0fa4229836908f12cc61f4802b06ea380c1364b07960e070c033806b16b61ee43d0859f16be1ff41f58b9908462d5c57e80970002333c04b800f0146019c03586c30d9a1cb43a283a70e1a122423f8b3f166204fc5ae4b73803a007c584c269017e0fa2583c7b90f422c1c35a87a30ffa0fac5b980bf05760fa41b78b0896e71ad43fe83eb04d200ac1f4842708462c26036806b0b463e243c246fd8b0e1ada0e1c7b90f42167c3d187fd07d62dcc7bd85ef03861a7434a80d50a7e035c3d18f7b00da01ac2f186fd1822303c5ee85291ba220ba37ec0b10d6a09a40f1824083871e8c7bd87fd07d6024c0b480970002027c034806d00ce01ac5dc8c1117762c240bd8bdd199e1b2437e81c30a520fda5dcc3eb0122010c00e86b517712fd60ae84f096e71ee43d087fd07d62dcc0598b9987d20da41b783c696e71ff41f58b070e0a024400f83e908460f1a583cf7b0f47019c03587a29087010472347a9816202cc134802b07d1167e3d087b900ce01ac2cf87a390b21ea42f18f771085))) (q (q (ReplayFast.packedGroup 6 0xf741ec84fb01161f44404815b00be204c14b405f80be0f741ec84fb01161f44404815709d6232c2058787029e09241e783911bb60c546e589f68f0f053c3c3405f87ba0f6427d808b0fa2017c404481383c6204c4f34809831e0634277846110120a5c0f1804713cd202640480d9038a1b6202fc05f0fa20f641ee814f02b6055c04582491cee2adc4ee8296956f202416886d891971964465869e93bb09241e781e313ce08645cb48cb90120abc36c826f01b23a8c34486770cea23066be814a912719cc2ce4809804602dc13747d1811613ec1ec83dd04aa057412c8e41031a13bc074813b0ca60cac0d687d1101121f618787e8901300b46078047052d017e1ec83dd10fa017c04584fb031e063427780e9020e279c0e2880890fb0f741ec805f0116056c0ab880904de279c15782971027012c5b248098046078c668829680bf022c27d825502ba0964720818d09de03a409d865300be0cac77181ad0fa30164411404d89f609241e7804d09de193c32a8461064a2024409889310fa0f7412483cf0fa22ada449c95b1c3a257218fc339063d204e1ee8249079e204c460878b0d5a3b6c4498ac313cd2306124887d91962772409c249079e1f444274809809a0c9427d84ef08c21954327880d07ba0f3c409887d157a1f44124869f10121abc4604abd89f60f74560889313ce078c2bb83fd157a1a7a560c249079e1e2c35886ad1b963d2c3568ac1062a33dc562c33913ed2b0618a8a5e90fb0f7412483cf10fa1f445cb487d87ba1e2c3588249079e2b04449887d1587078c2bb83fd15792b066e58e9d157f24e455dc96313db0ce467b489589de20de327869e9027013419284fb09de20341248813112a20dc35789ec906f13ec026880d09de0c944098249106d1f4644987d113cd27b667c88cb867235d244ac64f0f1520de41b889511962ad44f648959a062ad419c8894956b03dc6f749e784de02dc016483793ce0ce441b4a8d89ae14e24f6cd751129232e6ba89ec906f35d44f348139a02195432983d9127a204c4b88c3f0d6220da422c1e30ae520de567898506723cfc2ce897e90270ce418647d183c63d4a3c5c4fb0d3d0c9627d84ef08c21954329864f088620341ee8249079e0964195869f064a1e2c35886af0fa2204c76247d189f60f741e787d1108a00b44498808906717d464f4809862a372c70e8a828fa32024016808911261f4407b88cb1166233454688be8fa337e4236478b84b209541ec824910662b3c419833107ba0f3c3c587d110272adc449802d1c3a204a3e8ca3519ee28aa3c5c83309f60f741e787d11182224c08c802d00b2016c2d28e1d0f1620da460cdcb1e8e2ad46f780f71c3a230255acdcb1c3a29723e8c3310fa200b404488909553012c2054aa5862a0c3c4e64aa3861e2752419c6ad07b20f7427d805f1b260cc41e78833005a224c545ca8b1b963d2c18a8cf714bd2a2e4f5831519ee299a419c059016a208e185834e8fa320cc67b8822864b13ec277864f0d3e0cac12c84610caa20341ee82490fa22a2c35783cf064a00b4449884f1b5e2e5c4c2896712f22a3633184b71bcd2a2e1ee8331079e0c9401688931d3a2e5c18647d189f613bc327869f0656096412a84610caa203412486b10d5a1f441ee84fb00be0f641e78dcb10fa00640608345112627be4be893f862624a2449c39f043215da43ec119005a216e6298b9490970e441e347d1866225c4186ccf712cd013612483cf029e0c3402686b10d5e0d5c3e887871c3a053c124831515511e1e18a82490f0d1f461e782491cee3874124893e86af1f4412c816507b2013435886af09f60f741e7884b06ad215e18a8a829097092440488459c3a0c5442e4809862a216a3e8c04d0d6209640b284fb07b20f7412483cf064a0d5e741802d01062242192c7cb1c3a1f42026c357009a2a9455084fb079e09240a783d913de2a8c5ce8acf064a1a7a3c0c8cf01ee2932192c65b0f02372c449832501ee3a323c0ca8b064a03dc43e4325958a2afc3518ac8809b0d5c27d83d907ba09241e7869f009a2b3c3c0825902ca13ec19247818cb600644048aa11089013627d869f04b205941ab83d907ba14e4026805f815a020c7bb802c809b196c1938249079e3a0c026805700b2016c7a088090f0203dc5628abf156a2aec5608a8d1586069c154841d0912033c02f484580b21934325805b0b4a196c422878110ae212c07b85f715910d5e0a784fb04920f3c1ab8de119d924fe709893e9e7f17dc74749ef954614fc0d48167004e008413786d9155520960d480c086af13ec1ec83dd04920f3c0b282590d3e2094192ce83005a020c29f840b01b23dca186c14f07b20f3c1ab8f3f061a20b46d88aa31a022e7419289ef062a0c3c18289c493df1ab44f74325879e092449b89710b821914192482d87ba09241e7882d1ef620cc3e08f7f1c3a20da7bfc6ad062a20ea7bdc25902ca13ec0168f5f873e102a416c25902ca0f641ee8249079e20b47418f5f00593dde16a840b1ee7012c14b4f5f84160b4414b4f479b96387453749eb862a29e2416c8331b9620b2186cf3f09f60c346f089ea93df09247a38ddb1c3a27ba7a9c3910aed27ae1e789ea9e9b372c7a5c31514e127ae124814f1d3a27ac7a3cddb13d927ae6e58ddb13d53cfe1ab877c9ddb07042994edb9b96) (ReplayFast.packedGroup 6 0x3dc4ec8177029e01bc196829306623f0a7e2c97d12a23a0e1bf83f91d063a020f2c1e514a53f0e161835a8f7b32c421cc5f10c610796263804d00be1a4c19784eb062a12ec405861b03ca10e443b87bd155d3ede1fc8e8383de01bc14a47bd8cf60ca432b8efb0f7a3a0a21cc61b08720792711c50d192110e625d82710c360f3c0e08e23062624a449087b30f5e372c658852f0a660a9c20a85130d4610e438c835a9c4719ec32b8efb0fe91ef633d84b105fa168a0f2c4bb079e07943de887710f222b62d48ee08f7b1ef445641e586ee3d3c1f4801d03ca02cc0478294915b12ec1898e231dc11ef613883290cae0cc433e84bb038222b40358fad0a5e14cc289850d0a2210e41ad87bd05361c627d6c94912963e562fc8cb09e9f0ddc2b04ed7862a2a4274ec30f134139ee762895a898f131c6f3c20d19170b4c1234ab5829e203251ac54f0ae615c410c836918c20fa2515c6b113d713dc34f48b788c2059427748b3896612dc45984591f291f1e4bc8f8912ed131e124804d10160f3c3e388b708b227ac55a8dcb062a131c52549eb916e11643e3825504920134405805f079e28ac6e58a350966129c2548ed30c9619d47a7832b029e138c34f86b119160dfc1fa89eb119a12ec45c49eb81ee05c429589ea9917288c25d8a14946b131c73d4a2b916e11643e3825504920134405805f079e28ac25984a709523b4c32586750cf23d3c19584e30d3e1ac451a8a81097629b251acf89062a29fa515c4c71f6e1704321846b01ee379a45bc7c704920134405805f079e22dc55a8dcb115228ac76b84b31d3a292c40484f7146a143464588550cee26aa74ec4b309723a7451a4ed7862a292c40484f7105a28d255aca3d1f1228ec2e085bf0a8a17c461f8ed6916f1f1c12c8255009a017c1e78ab5101213dc27188b709661c02508ca111f12296c25a8a6c942329ac25a8a58916f092445b8dcb142222cc5c8889c9423372c07b8e25142220b450a48b7916e296c536882d117d22de1248fbf116e22bc286866d1f593efe07b8e40956b1f1c124804d00be0f3c55a8dcb1cf63efc4668a2314ce03dc1bf8fc1888a11b27dfc4b30f9a3a7635884f70a7139ee6e58e4501ee0c545118e2586fe11ba55ac7c7009a017c1e78ab50d6213dc7128e9d01ee39ea74ec31514be3a36222846a956b3edc1248de7062a29c455a8a5e8f8f0924026880b00be0f3c42787c7101213dc27084c710b53a0e4378b9110e5216e42d897110f6259c733c1c1096a204242dcdcb12da258c25a885a972311145b4c37f08d12a5626484a6951716fc2e08dcb0be215142a58f7712ed1f1e3e3869714a70b4c31d48ad8f9a216e6e5887712da258c416c1c11023143429747c78f8e0cac27583cf009a092416987f50be2109c36f83e90c761a4c73685bf1529202e1b7842307d11fd616986348f8f2024124804d079e0cc419384ef101a110c32783750d3e0fa4358842315161f1a3e6c4bb096e294c6e58a4e8f8f092442783cb09661fd41e347c392fa372c4c3405f89fa0574277832f08c20dd412c83e918c20214083818e809b0134724805e8efb109c30c476d861e0c544d74769861e26ba3b3c30f111d1d8e25b88ac8da70d141944357865206cc19743258cc619ac53f405f809a0f6427d832f02c6017c19280191542216a192c04d07b20cbc0b1832480bf1ac434f864b0652017c02b8059016e208a02fccd100be0b0431b432599a2017c19482c10c69017e6688e670181013602f86d309f60134192876300d209241e787690eda1d9c1ab476d8cb638c23b4c2490ed91d9e3b487671d191db603487650ed21d9c6ed87ee8ed301a46ed87708ecf01a40338dea8ecb1db45fe87c28da701343b1806900ce09241e786d31b96202c6f587828ec701a403387cd0f1237ac40846d39b961f1a1abce1d0fa50c96369835706491d865c38b690c462e42369c259009a01a403383dd09f60c940b286d30cb61a7c3b38089005a1d8c3b28deb0ec11d9e3b483248da70c940b284fb07b20f7412c804d04920f3c3b3802d1d060224205804b052e0364369869f0ed31df441646d380ce196436988351e9a3a723b3c7671b961da25f8c1c117e13ef62a285709f7702f41a74fb9884e18d26a6c47308ea0da46a64fb7862a2a027dac4531f67134c64c4fb18572330a7d7c31313913eb67878fab86621aa27d4c6590d5e1a7a7d3c45b00593e96237846905d23b7a7d1c4b3096a3dfc5334fa18cde0cec3534f9f8626248a7cec1c501813e6e11a85a29f330e445b24f9786f62d927cac679094d3e4e33a84a69f230ddc1b4857095570abc555484583d621127c5c67b060d3e1e21386309f0711740164f7f826212a27bdc5ab1ddd3dde33c859a9ee70cc43534f5387223b627a5c20d0ae53d1e19d892c9e83191c2354edb8626249a497c313125d390672085c09cef109c30a4e418c8611aa6f3cdcb1cf537860a7832a9bab07040bb4daf8a8e169c2b34d7d841a15e2681c66b0bee1a92263c675098e129a67cc345061133b61228283048530fe339859a973b13741e14b978bea17e44c04b958d2e18c2564c02d1587117432b4ac18d6218c255ec45d026a38ea55bc1c10a5d279e07b817693bb0c3c4dd48cb81a61d02409c6ad0c75202632c8dd48fa31ac429f4787974a28d2026c04d00bf)) (q (ReplayFast.packedGroup 6 0x1ef25cac80b079e217c43d8b951c833e441f484271e9a284443c4b9590f60f3c43788770f8f0dfc6e583f904ee3da231bc4e1009a18dc5ca87c71f220fa4213899f062a288c7d6891a8f8f01342708637172a0c5407b880b079e23d43e380751ca22a0435683f906f61a2c1e18a5b09663a323e3ca1b14461f1c32c867713360fa4485c3751e0523d647a891512360dfc237846d0966110c2228f93121523b607b88f5122a0dfc18888ed08de11b425984b708863b4c4854b9590160f3c4708fd11f220fa4213899f172a261a31bc4e11016013431b8e411f220fa4213899f1e9a0f3c18a8fbf1f5a3f5650889189f7f28445104fad80ea37ac0a7832e9e9b3cd4741c5a3047618d2720c63709c201347204e7b829e13ba720c3151cf6390407b83cf1d063d3403a87bd1bd60fdc0bb814f037e13bc29f844306ea11ac1f4852b133629c27a6c3cf14221ef450cca1d18f2286275cc6770d193a0e07b86b10d5a0cbc0a78deb00ea276450b4e4181ee381c1e787bd122e284463c89129c0f1ac4356832f19762442682c4b70976293a478c1f31d560bac323868508d5216e0e088f08c6f138402686371f220fa442d8f8713361ac44a888e3065e25d403a87cc90b73e441f484271016216c5cacb951a09216e7c883e9084e2e5442d4d058cb60f3c197869f09d61ac4682807507f20dec2b885791df607bc6f9ceb90c6934164a384bb06263a0c490485b8cb6202c42d4b0986262342508c54b0bf216ea42dc32f0d3e13ac35888db0976070429783130a1a234471e88d88c6f138473d8636909f1a344be46378c6e01341e7884f196217c442d837f07f201d4471899f8d5a18c242dc9511f5a1ab463c484f901225f231bc4e11cf618da411ceb10c6107de0fb8dca8c6f138402686368f6f3eb465885f10b3518de1e7880b0c6e0c6441187b703ef0dfc65882a707f23da403a807303b207dc73747b790460f3c405863700d623541258cb10be217ec31887b70c361ac41978947029e12ec0e0852f0a66144c5d280c90e81208e4a488dd00ea208c422814f09de0dd47c383e8908b2e940b9896d037e1f42411c6b1065e25b43e6c14f174918de42d8dcb0b7e252446e896d0be201d4358827d058618da09dc0a30d6a2cc40ae818d017e02f4277818f0656194c09d882289c30134584884509c2213c4cf87cd115213f44048ec48f9b0c5435a824910160f3c68287cc933f0134584884516e6028c405887109fa2cc40ae818d07c6063c1d181410789213e270804d16122114124884f14221ad4124880b079e267a427c3cf009a0924584884509c2213a508c901140e3f5451e499f9b963e242df8a3b0be2168a3e3c8f5133e07cc16d82ea89c30134584884501461ad4124880b079e341427087c70f9a23345118a8109fa05740c7837f09de03cc221846c8f9b372c2e085bf118615142a585f109fa05745088a7e8f8f13840268b09108a028c35a8249062a202c1e787c710f613f40ae818f09de1f340798e068f8f16fc2e08dcb0be2151443b87c709fa0574508c5a50ca613ba270c04d1be634145848b7302d20464422824910160f3c7eb84e114213416356899b07d200ac555caab04d1284648d8a231faa2a024cdc6ad1f0d1386124880b079e372c270899b09ee3d342e085bf1f1215142f88c3f14d5266e07b8249079e20246e58a711f7e1ac46828e4089c30f3c1248dcb01ee0704508869b09c23efc4cd8f891c8212cc6af817700ea244a4cdcdcb061e266c2e086770a8a195a7dfc9171de22872508c1c10a460f3c1248dcb01ee05a405187a90d6a28446e08809162a245c03a8a1c94230f3c6e5880b09de2034329865506ea3efc50883e9084e16927ebc7c31fa2372c2df85c10f8e17c42a28c3e9fab07cc7e9c07504fd37ce0268b09108a0c546f947cd89660f3c40687cd0d6214e26f9c3cf1016092442d86b51fa2372c4b684f71b9616fc2e0896d0f8e17c42a286b11be6169242dc16910b52c2601380291611216e18a885b1fa323844bc894d1f9b0dfc545c07507f121165b98f9107d22114630485b862a2a2c42d4fcb91c225347cfc07502e5216e291831510b5131e021808e809b131c02688091cf7138c19747699fa60d3a0f2c05f0ed2257a02fc3151f3d01360f28e7b009a017c0f28fcb1d2a21c27e5c04d03ca131c40583cf1f960c547e78a391456192c326865b148232c42f885f90b36291a7e5cfcf12aa28ac325864d0cb6255c65885f10bf2166c4ac4fa39f460baa7e2c3150ecd294e18789c483cb3f440f28a531f9907967e8804d00be07947e28a538d62294a7e2cfcb1175079602684c703ca1ac427b8a2b065e196c0a7832906623f1407b8171037e14fa7e2c6b1079e3f1433186a70be20b4c31941e5898e07927e8c4c70a4607967e881e49fa702c405f82cd07d20a4c00f808e9fa30b4c10682909f9f07041978329029e0cc45d2835b00de0b0c1494e83838214bc2868e3d12890796263804d079e07947418fcd94f20c544b84fa38c8e11b2741cfa314e23a0c50b4fcb862a21d27d1c31512da3a0c4a341e5809a202c02f83cf03ca3f2c54089871446233407b837f07ea11bc7d1852510aa27527e5c4bb062a3f264bc8ee1062616a449682d312fe3f1e11a824483cb131c026805f079e07947e388c31d06227a7e3c1c11f8a) (q (ReplayFast.packedGroup 6 0x17944058f9a89c30c54447424b85ae18ea07ac4bb12dd013627084fb116e013407a824b0da6326c4388e950eea0f641ee8d0f0e821ab427d899f0c76342c67286190816153c339839f005a07841e085a08da7092c07a84e109f60f3c36987bd0d5a2254187868d0cee220a3dec3cf01ea092c3698ec5079e03d412586d3062a22ac5488a408da7256c4388a9112ad092e27084fb116e0134369824a8e8315e42b9839f1c01092e07a84e109f6092c3588a8d0d620f3c3a08ec5062a1ef4520474192b61ef44ab424b89c213ec404824a8bf723f47ca88fe84970f3c02684e101ea3c0c762824b0bf612cc18a8a4103e63a0431cc37b079917ee25988fd1202241447d8cb1097217e447c8ef911fd092e1f5861b1d8a3d0431c83151482205451c8dcb19620704297824b0bf614cc28986a30e820b141ad4f41862a2412781c95b12ae25544af81c1196217e44ac8e07096612e44a98ef988b2129a703c5f10a5e1a8c6fccfc30c6903d602684e101ea13ec45b86d29a17342c31d4d0f8d5a357c4cf8cfb9a1e18ea64dc4fb07b2057472484ef0caa31b4195857705720ff4134818d109e008c77146d389f61b4a55ac67b06151b4e425805b0da5231627586568da7196c1c8840b0ae215e432a8651008636a207ac0f509c213ec36988c50d6222543588539079e2ad464d84db1199326e35887bc956b1ac429c84db1185231636980f509c213ec0268ab5193623140ae87fd1012299c67d8a78918b21ec43488cd03e61ab4462837b1772102c161806f0501326e4048a80956b1b4c07a84e109f601341e78c9b15220f3c6fc8e0703e61ef427d83d9079e1ab43c78dcb196209242f8832f061e3a040b1888f06f62ad41944e0790d61ab465885f918f2219a6fcc87f0d5a32c42fc8c7910f1326e64d815d0ffa202452f8a7119f719b42868fab0655326e46186ad142231e445e46d3862a03d427084fb0da621ec0ae87fd09de259c327869f06561ac41988e2312e11b4e07a84e107b20f3c3698c9b127d22560ae8894993715243e2c5c10492392455746d38f8a15242e08cb1049217c472486d306521dac1a180c1187f0b5c31a4ab58686102c06080d70c692a4672482491b951f1627d88770f8a0574724832b05720d144f7c0c1109f02040e5818c81eb138402680f5109e0c5454880f709f62ad469d84fb01ee2ad44f7830f13821a3433a8def136d2ad635886ad13dd2a4627d8a910d6234ea548c0f7106227be53c81c11bde05c455a8a6693373d04175484f809a138407a83cf109e2a444cd80f709f60f3c4f7830f139a284463c89c693370f3c4cd8a919b9609243de80f709f60cbc703814f03e637ac740806f1bf1266e27d80f713de0f641e78a111d72212453f899b046a19ec31d8307181e1f424f7c6b10d5a266e5388def13b22ad452f484f809a138418a80f581ea213c4968a91130e1ab421c8fa0909f25e4427899b1d72261a4cdc4fb0cc6266c33d86310be23ca4353833113de34ec4b849ef8a1a326c4b3499b92fe22b425b8d7112cd213e4bc86b10d5a25c44c384bb038222b4297897f0a1a1e5611a867b192a259a07ac3cf01ea1e5442749999cb61a9a427c7bd12520cec7538977062625f4339884e8f2b1ac4356879491d30b5c16780c08f2b0f3c4f78dcb19620924197814f0f2a24c4471897506761b3a3cac79511d20cec49348e989760704351852e8f2b2c243678eda894f19e41dd84a681eb03d427d83d9079e1ef43ca48918bf225ba3cac3cf142225dc33d884f079e28444bb867b0f8a1a04474853f0c76303c67d40f58d5a1ac427d88b707b20f741e788e91b9632c4124832f0652053c275833101ea25d436788e281eb0924194834306621b4c15386b10d260fac07a86cf0f8217e4060896f0cf6195c2ad802d0f2701f444846cf83822e9413a835a81eb0cc43ca879311b603042fd8c91174a2764061851301ea1b3a474c97d12da12ec0e0852f0a1a28444b18977102704c411a867d06151f3618789988c6f0c3c47444e189c2392431b87cd10e222a440583cf1422229c40988a51f220fa42138f4c90270f3c4548a11114e202c65885f1062a266c45547cd8c6e1f344ad88131f220fa4213899f1d89204e02686370f9a2404503807512b628f40f9828105860c544098a4a8f9b18dc270880b009a0f3c61f8f9107d2109c7a68ef91422281403a8f870d620cbc3e68a329df3284447f4c3f8c6e01341e7880b1fae30fc7ec4df398f228ea61fc3cf14223c0c7c981f3196217c461f80751be530fe4058a051412266e61f899b1df13e4e4058a41147619644cd83e906ea0ddc7368c3f1f26269a781c3cf11fa3c0c4824fd992ae3c0c4af4fd7862a39127d6c2810be20b0c31a4e4591ae250c5cac07507f221961bd83c68c6f1384724880b009a18dc5ca8865113a21a445988bf1f220fa4213899f1c8922ce0f9837f11662334462c56b0c86151c23488c50966357a459c56d0b5215ac4628643116611a2432c04d09c2392431b8b9510160f3c4328f9107d2109c7a6899f062a226e50888c89133284444d4865809a13847248637172a0c54432880b079e22643e388c3142219644cd88bd07d219cc1ba83771cda166c4448f938be23e8244cc80b079e227c44c899b196228441f485f111360ddc61f4865879e21944358f038d5a) (ReplayFast.packedGroup 6 0x1df67c2832e8d9f02fc7dd45a5846e16920b9c33106590096004845309f213bc0a788b716fa05cc01287690f8e0f3c3de877d11361df41e783a10d9d1ef640585e3079e3e441f484271e9a3efc3678fd50f8a226a3dbc555040215ca012c0091f6a00923cfc5e31db100960b98025062a00245be880b0bc60f3c7204025862a002422984f9116e13bc3e38173029e00923bec5e30ef9009640585e30ac60f3c3cf8f910f7a0fa45d28427004a3d3403a8a1111bd1e7e2f183cf074228444b7877d9e6a081451a43a18bc627640798479167e0e841b48c610b831554102857282e700242298fb30f3e00245be85c108a613e4277877d02e61edc43581f30fa23a023dbc00908a613e45be84ef0f8e17043be8173079e1edc4888a1700ea0fe43e8c37b0f9b134c23947b788a613e4277814f0f6d1f0e18788ee8f3f002427c877d0f8e2df4461845309f213bc0a78a710382276407984750f3e12cc4084173829e0f3c47187c710fe25f44ba87c3038205c40b980f304ee11e41bd8e808f8b01d45d247878cf2195a3bec3150012114c5be877d10ee3ecc0048b7d079e284443c8cb10be2152440585a3079e08d43e2477d8b82002422984f909de3ecc0a783cf0f8e1ef40e08ba513b21e1c079877d19611f1e3588de48f7b236c4a387a580ea0fe40ba837b01e611e23c3c94900ea23722e0c5c10ed33ed4004476793b212cc3c345c18bce002427c865d1456114c277814f116e2df43b487a509f2114c2e08a530ece1ede0e089d901e611d423c84b306f614bc286879f05d23a023cfc4c114bd170632e8453079e1704124879f0d9e3f3c44d479f89f2114c32e867b1cda195c1f4855b01661e7c63045c19b963e242e08a7f0a8a39aa3d2c3150ed11e1e07987e48ed3179c004865d14562df41e787690f8625d443f82491f9d1da60048b7d09f2114c277878702c624fc2f383cf1b9609243b483288f0f179c00484f90cba28ac45b8b7d08a60f3c3c387c112da32c46e58891049219ec736865707d2156c059802d0f3f1e7c3d482948f0f202c2f3800909f2114c277814f16fa0f3c3d287868f5313e4229804b008e11e23d2cb7d08a6372c1248fcf06520cc467b8873097a3b4a3c3c5e710ee07047e789d9049203cc2df877d88ea12cc70347758bc6267a3a7c6590cee195a3a0c1bf06b51c562848c92887310e435246d3837e14ea367ca1114ed1afe2fc866b0d4918de11a8f8a8bfb0b9c32445fb83de01bc12482948b3f19f478244db897626f2224c64b0c9a166a0fbcd0b0ef901362808538804b25245088f4d12950026004804d0bca178c2f3869d0eea00940fb8a071152240403a8a3d03e609fc124832f029e05cc0df87d10f0d07de012804d0bce17943ba800903ee178c45283cf196211242fc88a68893178c45283cf196217c418786d311050fde2f8863486eb122459541f786ea009402680090bc61a541e783f7089207cc0fb85e51412179434a8eb90f9911262f185e70d2a0f3c4828c790bf50fde5208a111be50dd618a802483ef01d47d68cb0804b01342f385e50eea002440583cf1c8a21c2004c04d0bca202c2f185e7079e1dd40048025117e21ec43488b3113900962f285e30bce1a7434a80251fa203dc0fb81f31f9a0bac32286470ad211ac259868518a2288a0fbc0f711da23d2012ca1b12f2245403a80f71bd6053c406817714b606fc6f787d114d900261e7800903ee1f1c02685e30bce17943ba8375004a1a541e78a11117a0c5463c88c286eb07dc0128009009a179c2f287750b3e028434e807501ee22dc1e78deb029e0fdc0bb84ef065e0654068837504921ad45b983e91f1209f413f8119081a3c4c58c41f7804a01342f385e50eea07dc2f28695079e112418a8c79113d11262f2889883ef0094004804d0bca178c34e8695079e07dc0f980f71b96092419788f105d6053c323864102e211ac19481bf09660cc4628853d0d52149c50b41f7879e284418a8a1880ef191c1754009804a18dc26d8009079e0c641bf8cb11b9617f47b483f907ea07d473780c900ed002631b84db06fe01342f385e50eea00940fb857b0142186c18c83cf01ee0fe4039837f0a9232c46e584490bfa0024127856708de1c543a78d5c88930dfc6588dcb054e112226dc637009a179c2f28775004a1a7434a886301ee0f3c6e58249065e053c0b881bf10b60c5429e84db11ed18de02685e70bca1dd401281f70bc61a5431b867b062a1a3448b41f78142179c1e781f70d9e1afc50888668d7f0dfc2f38319079e03dc1fc807306fe32c46e585fd0bf21e94224cf6908da07c4737844708921afa367c5e50bce3e5447941f78bc6179c5088912804b01342f385e50eea202c2f183cf03ee00943a087c70bca21bc2f283cf1b960cec124832f029e1b3c4a383130f7a25423a0c949172a21da012c1f7009a17942f183cf0e82009449087c7125100960fb804d0bce17943ba83cf004a1f1c33d85e51016178c1e787b71df61b4a012c5e50bc6252443b80750bca178c01285e70d3a21140a786d3065e0cac21387a9068a39ca3a0c74103ef01342f385e50eea178c18c83cf10be23740fb88d491fb143435247758d3a04ec7244741809a17942f183cf0e820f3c0268775079e3b423bac5e50bc61dd23dec69d0d2a2a323bac5f90e83252c3e389768da7))))) (q (q (q (ReplayFast.packedGroup 6 0xcc427e8c910a163e2c18640099ab63e4c0044d5b82ba3f5c3fe40099d2a2a340ae84fd1e260cac1978c170c9e22cc0d684f10276063400483ff1ab53f6e285852e9fb3009432e8fd91fb6114433e815d1d3d3f6e7c980249fb305740128c1711662df27ebc51f182d3f5625e8e2a9fa307fc107802c99ff19ec11a8559076a1682427c34f0fa30b0415e85a2804b1024546802514e221240ae84fd06560cbc3be8331005633dc52f87fd08b222cc28e84f31ce6213c1f44025951a1f444888e9512ea07cc53c8cff004a3da450b4c958bca18c23e8ca8d1d2a0574195832f06621ad43e88987061e33dc4ea8a67172b19f464a47d182ba0cbc3be81eb003a1ad4124832b05720cc45468cff09fa009409d8c9b0a1622cc0798ee90fa233dc2f885f9172a0dfc354863f08d92e565098a210cfa1672012ca8d1d2a0574195832f04921df401181eb0d6a0cc463684fd109e00941a28b9507b23bfc6e28b7f0a16316c2148ee90b4a17e46418a64804b13f40ae8a8d182e3be445984f1112a00943594fcf8bca102a67fca8d1d2a257c0ae8a4b061e26bc197877d11fa092435a81eb148e3ba433d8cfe9f97323c7e4c31512d93f0e1898fbf862a24a27ddc31512ad3ece76c8eaa94a7294c4ba4b09862a2c2274ece9d12a13eb61248ee89f5736641e34f95810e05ba7c9c4531e253e2e2788f85879e372a7bec50b0d513dde21b85329ebf19dc643c4dd190d3d4e163835b1cb63b6461a4f3d8216135423a4f058bca202274fce9f0ef92a3627e815d0cb22a3479e86750ffa116428e84f31e0a0fa279ec15d08123c4c229845f0efa0cbc00e84dd074604ec459852108520f1209dc4fd02ba04ec2784f1389fa05746fd8b0b89e622cc5f44a8d89fa057432c84dd1e7a3c4c33a87fd08b22c2c6e283dd1d3e2a327a0ccf7144d3c4e78984dd0ca6321a79ec107010e063a789c15d1b8a37ec1ec8f039166148277cc4fd02ba0cac60b88b3035a13c41ff818c9dd315242de4d4380b6350a76cc1ef05d93b466cc83be88133a542044ec581661482204c15d08113a560ae8dd69cdf08442ba4e6d88b6195a6ffcdff0a5d38463d2846a9baf31b417647a581e60bba21cc66d0a1a10e2346c045031d10263d288b3182e057420486770d1931e62fa8fa0982f0cbc6eb832a967f0b1c313493f86623cfa346c68d18f1243e2fb86268d1f19d434748ed8d5a1a2a1a5c5e906951026487840911da25d2204cc17167e05742048e6d121e13f432d87a50a161acc34f8e11037e24fc25d852e9c2322cc0c68edd016202cc1958d850146355a49fc95b127e257260bce6d121e25cc4b88e6f0f49243e18a8e1111db102473687a50cb613f4359869f02ba22cc28588ed121e305c21b8531037e3b7405887d0982f268419d8ed0921f21544eb48ed967e3a540ae88b30a1623b432d832f06561df419882b91d8a3b4421b852d096a243c5338521121a17d4059842d058e0b6460b490f88b219f44874ed1944617d43554ec599ee1aa453486611d5b116432b4e95949624145048a4d058e10dc2fa86289c230c547368a7b14f205743d2850b0bea38443554e6d82ba39b273ac42507d11e960ae84fd0f4a13c2737c50b127d392e7258c909cdb178c63c4d0f8cf2343a72ec3bb079539160f78e418a9e15d2703c3bb1eed0fbe1f786289c0319ec6874df38bc63cd26f2c5f11b53142c7944d0f8776168264dc18b031e03540484c938c7e11a263cc8ed18da15ca62bc2130af1314633486651351307628485e9010e3d7a204cc1d113a1acc1c8840891db15543be44098bd223b428485e9167e102427484008813056428485e90cb6002420480870ae215e432a86511e7a36a260ec15d183a22cc28485e90a420e4460fc3d9080130762f48c9b16fd2fa6212852097cf015c0a54b95804607b412f80c096e7015c0a44b3f872a141c2298b7d02ba11cc27988b3084a12f42904117822e0bba548c3b50b452a3601681590ef928f651e8c1f0a562faa51ec5270a4a2f9a51acbe9183a14a46104a1b80da39d250cc5e90ae128561578268940f0ca43d18656927f17d4794490f8cb6155432b490188a23df247fc50d1f0123f62a585f91cba3a9a47ac5070216391a479c67b046a153c2ce468d8d2a1a32478c67709aa321a476cc6d0af1237e2fb85ab0c49237618a8a5291730e543cf48b383760caa454c5e91ea5227632d85e9188d226e12481729133135462b48918cda1a9a2ddc5f50b7618f43534883866218da43cc4fd031e062c05183d91b8d21be0378eac90d3137462b48678cea321a431c33119ed208616386288f4b13f4724813b0bd2326a3b4c1f30ad91d9e33585f711f90e8600484f90f8e002432e84f907421ab479b84530ed213bc0a78b7d004a0f3c3b3887b12e207047e547678d5a13e422984ef029e1e943b3830f1d7222323b4c3a110c600223b3c9d901e613543f243a18ed2002427c845309de053c5be80251042261c43d8971074207047e587671f910e86012800916fa21ec0e084f908a613bc0a788b707423f2a410c02500122df427c845309de053c18a88cd14f2276407988208f4b285445c87a5121d13462f18578804b002401286ad09a23142431c4531dd1217e32282ea90b707041ad48458cf6156c32b47d1869e0caa2d2c6550ca616923dec33b0d51) (ReplayFast.packedGroup 6 0x2fea41dc05b00b2015c6028bad1856198435486a505f6161c3f4867b10a5206e1ca8f208fc314343ef47c18f82206c41d87e10cfa3c5a83ec211048541ee02c80570ca20c2a83cc2dd0c9120ee79183131075201e27c84ec8f833c8c41d87c120f2201c0a0907a900f41e42598057028603cc0888e8d100d41ee02b8143191e314a83cc0570296052483c810918a541e6791883b0f830c543e050778cf63c5a6f1c5e11bc541d61ca8840a0e711f44028817096a20ea818c2bb1d423c3a65ac2f91969308e2858c22a05f176c8174dcd89fa373279ec5071e7927be28289ee9fc717ac6be4c418bbe31026dbc4f72061333627e8fe28b8317ac2e0484189f22102202c0511999100e202869d08051cce3998c630eae004c0018db69d3701a474d5071877641be26483caa0db0b4c1048246a0d715c43db8ecca0d3133c7b35067858e0d6a832c20905d933ee15a8e88936f33ec31849ab935612dc4db5063826213240a44fbd88d611a4173837b1f7a1922830c67b046a04d4185505f82520c2a82ec2cf0c1218d282dc5e3073e315a82cc081080d0e362a9838d0ae1415e46e8edaa09713f482550558cfa12b2829c305047615cc828c65106112cc63318b30a09f165432b504d83760d32825cfeb09e636cc0da80c0a09319ec2d0412f825e052a823ccc1035a06cc0c641038a0e30ec081802ca08b1804304826ea08715548165041805a0564195503f825603c2736c67d1cd940f60ac8d4781f6351a81dc50d0a5940e67528a66a06f0cac0d68c16a06b09347095033849a09ea818c517101940be30085d2a05b178c2b9502b9e0e18d2814c1590202063a472c33b06722392813c33906413f8e0ad8fe29dd711647755025855e0ad42e95023855e099a810c1e304d9407e1b4802c984710646115009a012238a128c5b704a12cc63368b3097d32fa4279501d8582186280dc4891d3540662a885e30f72175c0f19004a02f0f74200500789fa11840ad9007202b39d4279500789fa3fac27783e902b631827fbc15709dd040e7fb810302b203c409f818a9893401c62450138bc609b480287b8a0230ce44f0500f861640360768656a0170ce47535009928209344c3500782020bba802c5d70c0a099a801c101005940060dc814a828b04a40a24fff88b23faa7fec15b09e53fee19c86a89ff305ec0758142958719f45614ff78a0e30ec016810308e938c62818e309c77022c75a4d1382620c1260ac3391a252fae0e6853a97c33e8471d86a686b32f841a9835917d52f8660a835517c13fd633f86569fe70cec71dc339132d04de09b8e3a9fe303a432b4b698cc62da27f7c1af0a413e760e58f9c9fdb06340a0818e9fd713f42764fe989fa2022129c1dd04a53f9e19c8f3e9fcb01fc0c64fe388c213ba7f0c25d1c913f7e22f83e8838f009425981c69fbb0cc43d3440988520f2a0e3c15d065e1df40e3825f0811071e00488b3038e14ea7edc1f31d013f661d983ca96fb37641944a8d860a0cc46484025804a2df45464e958b5216b44c04dcd82ba13ca546c00908a605743be802b15192df6004815d16fa0cac3be832f18e6055428c80231ce52cc63358a64951b140c5be8dcd09e524be05880af069d225648c81f31305208e0e685428277198c4114025804a0024358815d112a04ec1978b31182d20ce159834e804b3a54012815d06561df41978a8d066207ac12486b500de20cc18a89851dd224bc2f88b970cf61672419c833062a37b44704fcb862a25727d6cfd105d93e1626c8e2e9e831a5420047fd898638ba28ec5170ff9009628e80249df324740f98988951b002428181cd031921e643e87d6804b21e4546800902ba0cbc5988c17004a1ac409dc0090a0605743be801d19360cbc35a802b0276073428c854307d204f42798dd78ca60c2a012cdd71df2299c22280249df3057419786b504921df40f5802b0012140c09d851907d213cc3298ee90be217e42fa859d150d2cc60048503017a146c5988b7e9baf292c004850302ba1df4197801d04921ad464d8ee90bf217d45238a4d0d62375c4af81cd061e150c4d7813d15692a36348800890f321e4546415582aa22ca551c4d907992a36546815d06561df4197825f08120d145518c8f130d22562f280090d62057444a80230ef931de33685f50d4e0cc47d6832896d319b433789ba912b140c0ae889506560cbc63985190a3639ca546c00902ba0cac19782490572102428d8f8516fd21e6004887905c319dc546401785c2005a546c6af18ed21e600485031df23ea2204c00902ba1df4639802301820f6428c8b7e804b292c5b48a22801300942048009151a3f2c53840098a3a3f64012840900120c547ee84b912c5002608b815d0efa008c004832b068a0d0c1988f1308860cbc27e8409004a3f647eb8f4108d603cc0c58879037e3f6c5bf4fdd92c614347254fd79a0a3e4e25c8a269d67042c7594f59812206326adc5591eb127be2f2838f080100964f78024861b156c11785a0804b009418a830c93df1974229815d1f263a7c33e8d5a8a3b14746ad430d991e0c344f78edb02ba31b43be8f8b845a090a4f7c30d151a25d408b8024861b0c34004851d82ba11643fe84fd06561df4279851f0a3a0d0c011802b13de0fa247cc4b9097623e2186c30d062a3f62186cfd91d2a057419782490656)) (q (ReplayFast.packedGroup 6 0x2c6414e8b2715f6398c2c68b249cc701b420780609ba31b0c68a4d2f9a2a2bea2c6c58d0b262a7c272865699b334bc588450f8afe0a8431080d30822015428783a90e6a338438187230e8616bc2d88cd9088237447318ce28a1f188415080d30afe104402a800f0a1e0eb439a8ce10e061d0c67185b10882398e19f85131921143e00786210542034c20880551cc61d0c67184410a1e19b419f86a89cc7001c06986c71a3f333c57d4d11963a0a84310841101a62cb41238d1f0e3e0b241388d109a3f1cd43658d1f1cc534468508b1903c215fc38185af0ac6344459082ef1ed9454e30e8b26a2a3105406786211b2234528a7c07f03214536264814a93b70ce44ed499386760ce44c94995867626528a5c499093e07a28a4c611048d451e2528656a28b19f42554ff789fa3fda5cdc5a90d0d0fc6284840087db0fb45cd83f1164d0fb61f983ed1649345e0678d1720e5450e1af8e62a2833d8453f40df81be101289fc445096e11a289ec327069944ee02583a2a1cb011432d865d21c944e60248118a1cb0da4872507387da41ca89bc2ab00c144d663186c900c51b5e36b843ea267058c1954c058c023012898c1c90a7544be0e4853ca25b249c47381f3137944ae19c833b132144a622887869f0b140c0e68f84a1570e4485551278bc60e542bc49e780ea279a7dec4451f7944962668e2ea24717b4623512186721a9a88fcb170aca2c8288ec52109ee13ca88dc45909e944662f38808a22f03fc09584c102914456014845f1b8a059e0b384eca2270a14159832f03660302888d10f04b20ca2887c02d02ca0caa886c3d90a3213b2885c25d22130594197510784ba31c4882c29501ae023a881c5ab0c4d440629c869d0c6143d687a895ea1ff07bc12350fd8d261a6431d50fb996e048287cc65b0cbe43de74a89770b5625ea87ac37f12a143ce1db84aca1e3033c0668adaa1df34cc2ce422783ae089a876c425085a1742875cf2f130543a61698bb8a1cf34f403150e587fa0e8a871c0f712a1317605e86930d32317286fc65b0cb2197486f50e18c96193c0d781ab0955437e52090dd949a169c52350db89660f2a86cc65b0cba43642d585ad1475436632d865d147e16a4522424b8d261a6412550d7876e0f2a86ac8c90b4e233a869c3b9079543461678231048938ce34d86930d3238ca867ccfb0c61433603783fa9c672eec7198e2ea1971a6c34981d10a85432633783410d4d431e2f090c58aae174a6cec65d1b39430e1268c34a18309641974217842e3cd285fc20d217b17ac2b9439b8a0a0e6c23950bb958600b267dc42d19f542e61f08b7ea16f178c31848b3836a22ca85ac69d031942ce22890b18cfa04c42564e0588a23812857c04908e542b62fa85bca05f155c81750ab8bd215e2854c0e701d213ba23cc50708f1429e3008dbca14b194c1834bc180d601a45e050a38cf20c347a5802ca143107c37e509f83320344371509d8a0a11ea84dc5ad1dcd426601a8ccea12f0b0430a50959d42099a849c1b3064e337a848cea10e55423e1b2841707514236076813882cf06d40b34bfb80d601a459a4a3d85f22fea51aca3d1469422e672828503d94226211836f077d37266e483a9001e005465647798bba1de2843c3e11b89421628c8538a1070c4c18a8920a10304c40a54b0f819a2c3c667507f857e18426a4c04b1a920872839c40f087d3db6025821c9ebb380c01647c789fe1f1a7a5c559077a1682710c4451c41380e07e82ee9b031a1c31e85689897178c10887b7189615cc178836d009203f40164d6f8caa13bc27983771ce9314e282840a985708d433d8c058aae16725ffc3e709d92fc626c8bea97cf012c80f4bd78a5a18743524bad853a3db25c4c9d3061e260a582c26304aa0022546c1a902cd061e0c3869e8e43034c164843f0e8a1c8243ec2f9195121e620884831b0120ee15b80c081f3105c1b283a6806700cc07c4805833a047a3f0c1a51add1efe2e68ace8f1f17842a88f4a8ef315442e9476b89f23d7205bc6c9199d006600c80b700b2015c18a831306161ec205cc5571bc5006605b801900b2015c18588788033137402b8149017202d429087c1004200643b581190ef214345828f2320e6015c5d68059180a052c17c817903062f5c5c480c50062346a3bcc0b70f7e016402b830b061e1f7a3b5c7c1017202d429084530ef23c8c3f0878f0fae12e46f8876b18a62fc23c7cf2308a60c544028df10f1d1f8679187e110511de63e08779100b05a402b883a8ef3114c2868df10ef102de79180b68fc30c543df40b78fc2314c05b84b317cd1f8605b87e10ca621f42598df1100921f63e080b70fc212ec33e831318fa1f723f0c0b70966015c3f0883b98a6052a3f0c0b70ca641fc2598df120e502de7018a8d0fc23c8c33080b7107630ac40b40b79c061f847918a8d017211f405a852110fa02dc02c80570f8233dc1988304816f02dc05a80590fd20d3c5ff487d8fc23c8c54687d710fa198433d88530b0e1a9241dca8d0fc2380c26980b908fa02d42908f231075380e5468f2320fd1f8654687c11c0641fc33b86750fc20c3c3df507f8fae20a433e887c9c0714343e04a8d862a2a343e08e030cfa14343df4a8d80b2015c18a8313151a1ec278bc0df089a12326f8c5071be13ace2838eb2985711142454bfb85ee) (ReplayFast.packedGroup 6 0xaac89b41b98aae17342ce40b580462c640c981b903762c447968b1e80c7336458f4023a32e1b9c0118b1f22d206ac80687568047465c3738063032606dc0d98f4316221b9459180b5023e2cbc0118afe9e87064c0db81b303762c443728f431655465e3618afb00ca365458e406395f6018c11d8b1d019a3744031823b163a0bcc8cb406395f60bcc58b803500c61b0c3739157163e0bcc37391690eaf06ac0d48756a32f1b9c8ae9157836e06cc3abc757162144d663186c91a29447e01a8b1681c72cac0dd81af22de2c5205ac0e3035a02d458a501b8d861b9c5ee40e395f62c7c156916f162a06a40d78b131656108480d8035162e08ec07180cd1639406e0d486e5226a2f7205ac1bb165610840d98b1300d2064c57d80cb016a406c8ab8b22816b02d459642f785ee2c7a3abccbf1625038e071806903260bdc20240b5817a02bc05d80b515f6026c15382ad05422c6c58f8b1d03ce3b8c0db81b303762c545888b130dca2cac11d8b17006a333c68d86c30d960bcc373870304721d5c7a2857b09022c8c59483c1223e454c2d7515780d23a6c6a08481006e2ca41e08b20a2ab016c06082bd05662c64873d15716390dd6155840d0852108c5958b27164a033c8aa8e62818f15fc87383ac8047079c58d81e1162e008c8cb8597018e0dd4591519783ce2c6c0f08b1708fa00ac0119193164612242418b2b165210b462d8cb717ea036a8cac597232710ac1df519185362c740638cb69ee316147b84583965a2c441798afb019e050c06c8d150d861b9c65f8b130b06463e11d8b168b072bec15880590286076c412457d85fa45ba242c0d91a95076e20880351e721b343a286c30e5a033c0ed8b2f0c3a15fc2208d3519b62c94212850d1655076e01a8f390d9a1d14361872d084e10b45928b2b19b603e423f8489090a160c2be8b291622076c386813f1629076e05980351e721b1435e82b10c36169c16c864904e2076c0fc518d9622462e17e915ca3131874596500d85ee2c4265ac6a3165d319e24b8b11201a2cac0d2805b18ce2c6465a8b1d181e2c7c79680cf164d319e24b8b11201a2cac0d2847d0246318c3648c67230b019458e4d958476365458b500d89262fd2633c0d904762c5c01a8b27019e34cc68d81a916251bae0698b2684570c740a940118346014417d800d19c633a4384801104550036005800d0dd509fe31080d305320af415c8b19163609fc58b8ccb18ce32b2465c621119534a658882fd163d031e57d8b2d018600d466786c30d96031c38f8b1d053609cc1648623164d031e59380c7082210545918597165d031e06c8b15164e030c05786e70e5a00d42bd806b153e031c5918d350eaa11f40098d29014a0a941538b1f165e163c2ca900d1622122408e8b2b05e6210a806c2fd201a04e2694c04f198e1d24588819503322c4c58f82fd1cc1031e06c8b15164e00d479c857b03de1b0c36586cd197a1c0c3a28d291632165c5978b2d0c3a16bc063911f21330f045944d2983b20a8c1124cb795f600d406c8b15164e030c05881971a522c6484c840f082246145928b2304724224179847d199e32dc091509981862bec06c8b151a522c640cb803500d602cc0588a9f21322c8c8c4823905e6333c66386c3054a1b9c58f812305fe11f4768509981b22c5457d819700d6013c59380c3016602bc3998489213211f459586c30d9a1b1c3a4874522d60a9c58f8b2f1ada186c698cd310a4146260618afb01b22c540158197009e02cc1df847d21321b0c36386e722d6048c8c3cb1f05e624ba8c2ca9f081e10442098b2516462cac8a590889a53065c1518d50849f0a6c1398d29049d460e2bf8b2ca2c3066c58a916115f5460615e8a9f004e460432b8ac30cf208e28c0c0dd004e11f415e80590b1e08e417981210dde318c39b86c922fe2c8c55e8c5b1e0e172407c8b24a2ff06cc21580c122fb030c697517b8e5a1b9c8bd82f305fa048c588517b94aa30dc59191798af60eb28bbc4a1165545d60dd85cd22390d1e19381bb068d45ce6a88b189c5f1a747175171a2c63dc28b7c355163d0f4e59380c3164232e4361873907a545b61d48d3d9a7a34528b5c06b054a338a2c6c057026245ac0a68b27013a029c208840f082610545918b2516562cbc8448cfb0b1a2c728b5cafb013a02a409882f3164e1044207841516462c9459783c121122c842bd859719722c643618cbd045145a61aa8b149ce30dac738516780b22a7c84c8ccf162e00bc0f08037005a0dac59051658752458e2c28b2ca2c32c740698035199e1b0c3968d11165e10b42138b2b164a03e4244847f162204fc594515f806a370a1bacc5b06e945761a98b1e9e73033c6674f0d81a6188c2204dc98b9a1862656c273059130b602986e3195a1cfc00a83d6867f01ac79c427f8c42034c0f782ab0b0e107c6e48f0d0e3a1d0c1648441067e144c354866d0cde30b413f4f0d8b0e107c670870907520054786515b81a60aac8504c6988222c9a395c4e916491ca620a8b268e470bcc1a745ff8c3e160414e872300d601a40068b1b162631a41128327057209c4387826b0e5216d42ff4723853a014c65686e10e3207540ee872304e22c6c2ff8e5f0e5616d43be51378b023b0c89b5159965613a458951578586087c12251558a261102761c001001a3b0a2c6c57b0b2e))) (q (q (ReplayFast.packedGroup 6 0x26c0cf80cb1632014c01480ed08321b8c39f85990dee0cc406e8027153e2cac3ac8b25188a0c7458d8f0f0b9616d432b83d706ca2c8c25291928eb32c4c12986f187d213ec277425380a616d42e682531635106654f86f11656107420c8b23164a464c89a91468de31aec6348b228d7712848c94599883e0a640758b13033e032c58c805300d203b404d8a9f015616445958b270822103c5918b2509423684844459188262c9a20fc299083d15fe2da8f0f163514d62c08b2c883f2cbc0658b1900a603ac3948b13033e01a404d80ab0dee067c06e833902a5032e09480ca854f107c57d91830d750a963518b2a819703b40138a9f0472032c59182838b22166432b40cb953e03b401382390b1e2cbc0758b1301360e940658afb05320a0c0d08b2b084a2c9459386f11a210a6605a8b2685072a7c2c78afb165e107c2bd80690d75032e57d8021004603040618a9f01da009c11c858f165e107c2bd80eb162601a404d86bb0042008c06081a1032a2cac58a8e7d1d12344204dc027153e0a6406582a7165e15fc11c809b162203b42c7409b853200840118283054e2cbc01380cb0afe08e430580c1054a2c8c05280dd0136008c7a2811f165611f42418521165214d489b409b8532009c065857f047215ec1528b230152026c3778c630e6e1b241d480071a3d15fe17982a7165e032c052809b01ba15fc58e829f163e0bf45888da715f515fe11d8b1715f635dc59342a7854a2c8c054809b054e2c941b28afb165a15fc8b646f1964608e411d857b162e457c57d42a7855a2c7c14c8023069e0a0c1538b1b0b9e0a8458e82ad163e032c04d8a9f05e60bf417f8657162203bc589823b162e2bec01a8d1a854b0a0c0658a9f054a2c9437a8b2f055a1bc458f46f58052009c57f85970b921d62378c2990042008c1528b250846030449782a5164a0a0c1538b1b0b9e032c54f82ff08c2195a152c0cb014a026c06e86f105e60a9458f82fd0dea2c443dc8b2f054e0a8458d8b1d1d0e2c5c57d8035100b349408e47b9962200a42cb919308ba460407842a58506032c0148a9f055a0a945978b1b0b2e172c3accac323251bd657d8b27014a1bc406582fd16220bcc06e811d18c61b2417782ff079e0a64014802100461bd4597842b0b2e03048c98d9522fe31ac22e84ab18ce036a37ac2830036009c2f882a70f722c6c12e8805043a447a378c3cf0506032c14c8029003600840138a9f04722bfc2ab8dbd0b322cbc3dc85df165a0a8458e91530476195c5938b1715f630ec01a8d1707462c82141c0cb0532037401080230dea2cbc15682a705422c7c58d8b1d1a021ad4193831905062c4c58b82d1165a030457d8035164e076c79c8b230d8610a43788c4516551cbe23080f08df31d6409246f581960a6406e80270dea10ac216842716462cac59286f904720bcc3978b1109121f843accc6501f11cbe01380cb05321be411c8a9f01d603b418182fd163e40c48b446f98dea10ac5918427164a0d942168b2b019602a406e8a9f0af60ea439786f30df20c64622858f01de2c4a37cc6f50af6109c592842d165610ac59180cb05320374013802304de2c6c1528b1f06a22d6c17987591621184e16b86128deb0a640658a9f08c218642c7c58f209d032e14c8021004e008c58c82ab053a0a8c5978b1d1636455c065826919a21852065cb1905462c6c1548b1f22ca0c9c01480210036455c1558b2f004e2a7c2e580cb16561bd422e8ac9094603c237ac46122e9032e58c82a316360aac59785cd164a16d41548b1f22ca0c9c5898319053a2c748ab8afb0042303c58a80a901ba311437a86f90d8e1cfc1eb80070195459658c802305522c7c1518cc11635455e58c82a9163e0a64011834d05562cbc2138b2508562c8c1b2842d16560a8c58d82a9163e02a406e8319064e2c4c62286f519c2459289ac4270b923a621bac58105560894387874506e916962d288449b4f44d408e4d77857e00d405a8023165a369c6678d330d86036416b872d0dce455c5889137002635dc30b5157962a455c8b75169854a2c6a8abc2fd125d44de58a819717ba461c08e4f438346014405a86c30046002c3a482a9053e2c6458e8afb04762c5c5968da71a6637261aa80d91629369e21581db164535de2bd85970eaa2c8a402c0b5199d1c6601a918e84a310541568ce283633c3459640cb8196333a0c9cb2d03b62c5a071c2a704a1018e03582730e31008e59380230826038a011cafb164e02d40118b1900c601a4000800b162606c40d98b11163e34946d34063964e02d403180231632064c03082a9163e06dc0d98b11162606a668a86c30dce35da05ac0cf15f5018e57d806300462c641548221163e44d48ab40638af606a459480b50002018a0d4c1a91646008c58c8193017a02ec1e08b2d16421d5c01b8b2f1a8201ac0368b1b1b922c920d4cb2700462c6420881a9162206dc0d58b1f162a0aa40688afb0ebb458c35b41a9964e10440118b19032606a458a80d10eba122459581bb036a2c7c58986e505520bec03484048ebb2c9c0d48b15082203443998afa83532c9c2088023163206a40d781ad15f62c4c5958b1f019e12243ae40b580462c6405a8b2b1a2a1b0c36386e71aa62c7c0db81b316222c4c24086e51009018e0118b1900a6064c6628069162606c40d980628eaf) (ReplayFast.packedGroup 6 0x2c442418b2908fa2c9c0068b2b05320264589809b01ba009c063800f032e2c542748b250196047a129c1650699047e5978b2700c22c8c0298027023e08e42c18d10823f01845918365053215ec8b640cb885a2fd2063c00d1656026458980b780da1caa007c051080a1b8c6a082f30e6e001c11c857b0ea9003604c8b1301de018459180531622009c54f8489001a2c6405b82bd001e0bcc11c858f165e032c3758b1d04762c5c5968afb006a031a065c099162602dc00782f3004e003458c82bd04722a7c077858f19e62c6c0358b2f00a62c440d280611646026c153400f801a2c6405b82bd00a62c440d280611646122404c8b1301de026c06e8027153e1f843778737053233a4035806d001e2c6c59283af064e15ec68082390b9e0bfc32b40b785322c7c0308b2301ba014c58880cb0fc2334c0068b19034a1224028809b19d245ac58d82b7024232d2006c0b700c22c8c08f8b2f0b0e014c58881a50912026c06e8299001a33a208fc11f163a014c58881a500c22c8c244809b01ba0ad414c86dd02430264589802700d601b458d81211649047e57d86eb023d04862e6816504dd047e0298b11013606946a84099829e014c3974061953e02640308b1908c20a0a05bc05305f22c42030c05316220be40304099964e00a404c83bf08ba018417980531622026c0108a9f023e2cac249849f016e065c0d1819d162a2c7c5898c0f163a195c1a3854502422c6a115c0371a2e1caa090cafb165202d459683cd1a2a188c1bd86cb0e3e1c0c16482730d0a15ac2d940b7805202641df805315f602d423e8b110136037405b8a1b02422c9208fc0b500a62c440d2841315f602de0148099077e11f40298b110136037408f80b70db902761938b1a8133018417980531622009c05f823905f22c62030c0531622014404d80dd00c21034214842308562cac5928b27165e069403680b50dc633a43a2848116520f045908b2d0c3a41ca030c09918c61b2457d809d163201848c241258dd63452090c05308262cac27484e501e101860118a9f00c20ac46998729024a2c9a04ecafb0132318c36486ed1966026c0a98121163a027403041218136048466741539b7e048600282228133014c588802304562c7c1298099014e06940cb819d16562c5458980ef02a62c6409082a51cfa4552090c0531622037423e8120854b018458e809b0052008c54f83bf0af636841148b2f0e1e18843a28d3082a702640a9425380a62c4406e811c8457014c58880dd03460472030c0531622014404d80dd005208ac15882b3055e2c6458f8b1b034601ac030829919c508ae0298b110136037401080230182030c06c8afb162a065c08e8405016f318c00080b682a7014c58880dd00522a7c0d2819d16562c4c2738afb05060efc23e90fb1a2904962078b2f164a165c37a86128197014c806406199a61c240928d691e01014e0298061165e0afc58c82c1163e0aec58d8d8b00a6018459780eb16260b0458f82bb16360c7406580dd02a61c1a030c05300c22c7415982af05622c7c58d8b1904561c1c129857b05ea3c02129c22b0e0e014c0308b1d05622c641598b1f055e2c6c1298b2305ea1d6a129c05300c22c7407582b3163e02fc01483bf18d60a92115c0eb1626014c0308b1d05662c7c1578b1b063a032c06e81538de6054a030c05300c22c640cfc2bd22b90186065805301d62c4c034809b00c22cac21085350dd60cfc58d82b91eaa2c7a030c7290dd6032c0cf8b1f15f6032c0758b1300d2026c02980bf0052018459185871ea9018625083bf0af601820cfc6eb0bfe2cb2065c053017e02c40758b130136008404c81a1033e2cac58f8c5b057a2cbc57d8b190156428459140ab80464552029c0cb1632094c0298b15090a439a029c417165e1ca40758b13032a032c58c8417165e14d40658b1900a603ac58980690136008401182530182030c05586f704562c7c06e86db05e60d4418c81528833428457d4417804608ac58f80cb163203ac0768029153e10fc37e8b25082e15fc20c86570b960d3c58d82f3026a32a4383873b0d7515fe011822b0afe2c7a20bca9f004603b41158b1f087e1bf4592857b1b42105c59146fd8b9215fc32b443f8042008c12980c1018608ac58f80cb163203b4075809b00522a7c80e86150af6368430d8b23082e2c9437883e907d6210c59382f3082210fc6b18228882f008401182530182030c0658b190136105c35b8afa8d7716d42ab83d723260d9459145998b921bc22bfc301069d107e3618d2e84a70a6420680cb163203ac589809b04a60684595842d08522cbc59186fd15f5094e0758b1301962c6420680690136014c67186c71a5d08ae0658b1900a603ac5898069013603740138331033e107c14c85990dee08ac206842b085a109c3718b2316562c9439f8c4506ca0c742bf83d68457166437b841f053203ac589819f0662032c58c806901da026c0138023153e094c2bd8da1164608ac58d8f0f0d7616d42e68b2b164a1074616422b833e037411546bb9e1e172c2e686570cf24472129c5990dee107c14c80eb1626067c19880cb163203b406e8029004e106435d8b2504a63c3c1158b1a8d7700a420f87590d762c8c14c80eb162601a404d819f01962c6402980ed08321b8c39f83650c3216d41eb4759883e0a640758b1300d2)) (q (ReplayFast.packedGroup 6 0x2c7402a8b19053a008423e80630d861cb465e9163044a00541d54063a30a2bea02acb1d0042001406180b1015a2bec0068a9f0262018c5918497093a12942508b2903d22cac11c8aff077a2cbc0168b2d084200bc30f80c700a9018e00280c315f637443968021026211f40318b2b000a02c4055857b229102ae20e872d0759018e010847d000a02c40068a9f0936128c24a81e91cfa08e4208917880430034011813900c62c74010918b163100860108b2322c6018c58e829d15f60084591800d004604e42c6800501861ada031c0211646003401181390b1a0bcc00280c315f6018c58f82fd163234543618cbd22e1018e6e480048043008409f8b1522de0034011802115f604e42c68005078204fc06d83d3164a2cb4844857b00c62c840618cb90d8632f417982fd163232a4113875716362c5c5978e870b9a0c9c7b14021800a008402ace7d02990086002802100aa2c72010cafb1652003401181390b1a001406180b30586036c0e88d150d9a1d1401081b080ab03640a640218a4a1484595400595f602d407c8b23164e064c002842908562cac597819b034a2c54588813f165214948a8400581f22c8c02a8b190326001458881a3163e008c02d8e73163604943618cbd10f900160558b27004203e4591805b016a015458c829d15f60034011813905e604943618cbd1952088c1148b1b000a15ec84486d501822c9459082bb01de2cba092cafb024a02d2055c19f163e03e40558b22833f064c07c8b230346069c1294193833e2c6c01080f91646016c05a805516320a7457d86eb009e008c0c98ce300da2c9421180c105762cbc0ee857b1d85077602a8b190a6a1e120cfc021016a015458c829d15f61bac027806b19c6064e57d8053016904860cb8b1480432c9c2c88b2b016a015458c829d0dd62bec0908021163e03e4591805b082a316c597412181f22c8c00680230b1a04e42508591165503e659380b500aa2c6414e8afb0dd610443ae405580aa067c05a4055964e016405a82c315f6008c59680c103ba0484591850f165e0154216842704722cac59282f30326463424486f901f2000c13741dd965a07741dc8b2283bb15ec57d80b50dd6143c5978427164a34f466d41db853632b205acb1d016a2cb2077c3ed1a2e0d8479c85f30d861ce41ea40c78a4a364479c40b595f602d42bd80c7016a008c2c08585165e2c8c15a8d42816b02d402b80230286052426c81d30992323c00c40b5816a2cbc57d802301de2c640ee86d916360a646658cbd1ba103be07780231a660ee459181db231d09be39b86cd1e7103be57d826f018f2c64063823b162e076c59180ef164d076e57d81db164d09be05a8b2f0046077436c8b1b0532332c65e841e83bb0aac57d840d05321adc591842908462c9c5958b250c3a398c1ba81a1034e07745898b1f16360c9c74381d7162d02d657d8023056a2c9c06080b5081a10ac213842d16462c945958cdb00da1cd46708cb31b8600d458b823b04de2c6213fc1e11ce109be57d80231aa63dc43918b1e84a745dc58841958576168a031cb15033606548ac405585862cbc2138b25085a2cac1b2806d00aa02d4206821f03c2079c58b8b1b0536458403186e119c6188c38b8ce11cca0e9c1d485b9090e162a090cb1d0c461bac2158423165e2c9409081e103ce2c5c73c8b1a8243108c5928429165610ac59786eb001a08e40c9812115f5064e0d281a71a510486027806d054210344658d411cfe00bc1b38c6081df026c5958413016a08ec58b8035018e10ac2118b2f164a2cb430e8ccf1a2e1b3459087450882149484c409b8852031c0778b29085201640278023163a04841df84a1162204943638193013603020c9c0b5057a0adc15f8b1f16362cbc0d1806b04a104861b38b21006e0dbc5928d17023f188c59640ef88520f042498b21211200dc5928b2d018e2c743118d16818f008c69980b784762c5c01a80d9162a2c9c061800d016e30dc6bb8b1b199e2cbc65b86cd23122c443a2870d092a2caa05bc0d9162a02dc2be8b10816f030c11d8b171a2a1b0c37380d9162a0bcc65b8cbf16362c4c1aa81e7163e0b4472f409b963a12cc058914906a62c7c17e81488133030c6674061801a008c23e848316220bf409c40538dd601463638d1480432c440d18cd8802315442bb400f8bc20a5a006c061164631a40088099165e048414c805100a62c4404d80dd001a02dc58a400d80c22c8c0078b1900420264597800d165633ec58e8afb22c62eb205bc1970db902660308b23001e2c6414c809b08310046028800f1632018459180531622026c14c8099165e161c0088b1f05662c7413f8b26813301440078b1900a62c4404d80dd05820aec58f8b1b03460bec69f40518532018459180531622120c594847d001e2c640068b2b013601440cb8b1501962bec8508b2e80a3014c588800f16320be40068b2b01322c4c05b80531622026c06e8404801f003c15b8b1b00d6026c1588b1d0dd6014c5888051057a2c7c0d186e30e7e0afc597800d165602645898061164613a43af8b24801f026458980ef00a62c4404d80dd004e008c54f8299001e031c597858f024208e41798ce90346094c58f40c7801e2c9c0068b2b05320184591805316222bec3998b1515f6018459180211a2208ec0c98e88801f2bec0308b2300a6) (q (ReplayFast.packedGroup 6 0x5c20d2ca8f02470c3c18a89d6818b031454385f9151103162fa85f71509004e0628031199e1b0c373872d00ce013c0d2841d1e8a12246628013024608841d743759eba0d8608682ee86bf412c1f280c10a3e3fda1a3c07505010cfe27e815d19350c7632c86751d590bf62a882fb87223c8217cc5d70ba20aec30b42f7a19e18ea17ac50508e50af613281ec856f0b7417542ab857a08e2154c1b3069d0a9e1988c9c854b177c62340118bba0042151c4591c1d0a7e2a2863d1d62174a14ec0630caa421a14cc0550b3909fe25a8b9084f330946bc42738c5e18b434f426fa28a3b4c09a8e8484a73ce42088f1e849f0634020818a8457011c021818e84530dfc236422781d23e9a112c4ff022211d422a84571fa20bc2111c6df203a0ca20f4c3b30cfa114432e8397222e2e540f4802c811f0354020808e843f1ac472941e78cbe195a0eec4c90e25076e82b8a5283af177c79341d58056099c13682bb1ea106c62af8062835337f42ba41a78bc2097414a419f886e18920cec4c90791066e2f286b1187903be08980ee832f41ac3db8dfd1d9a315a0c9c12d19f1054e3028d7e827f0dfc2b341258c7e11aa090c559077a166a08fc047029103e66508d9281df085417840cb83a21502063c91d122210dc47b402180422d9c5a4827316c102de3298308816b25fc2d58984815b11441cd40ab8202390a054c4fb014f197c34f40a5871e427204fc4b7172102762f88ec6813706ec29040998bc209742eb406387c2363a030c6971e8101762f68e3a80ab194418340538bd6083479a402f8826069c3a4402385823a2a010c021180e09dc5fc402184f209d45fb401589f6102a007c60f0c2e109c2eb400d87b600162ef8dbc80070ff43824001802a2c4401182f7001e2c6400a8b1115f6000c000800501860034017823b162e00d48c88ccf16361b0c0f386e700421b9489b402f8006036c0024023801e2c6400a8b1115f6000c0008005018600340118b1d05360a7c58d8b1f03ce345401086c31a5a2c4a011c00f1632000400a8b11000a008c58d9191231d008e0118b1f001e2c6400a8b1115f6000c00280c3001a079c0108b130e32346a011c005164e003c58c801516222bec00080a9014a030c1568719165e333c3618f431e5500867488e5f09fa453a007c001000a02c401182a905462c7c58d800f227a2c4a007c0151622001457d80c30351000e000800501b22c7414f8b1f05362c6c1508b2f053a2c6405480a5002a2c440018b2300a61b0c8bd847d00c2122459480cb1655000e000829f163e0a6c58d82a1165e0a7458c80a9014a001406180b315f6003454f859714aa0bfc768847d22ce45ec36140018002029c00a8b11000a030c57d8b2722e631a45918afb082610545958b2f0b2e026a000c0151622000c090800300a61b2c38f86c30e5a1c4400a8b11034a2cac0ce8b130042015458c800101322c740028e7d005e0bfc02e8b2300c62c5c04e8b1b03ce0c9c72f800f1a01027600280c31cca076c2da861b0c4239a45974063800a39f400a8b11015a2bec0068a9f04fe2c841af8879074e2ca423e8d1101962cba02ec0051cfa005458881a5165606745898afb153e026c2738282805f001473e81bf0006014c36687450d961c0c3618711002a2c440ce8b13034a008402a8b190002026458e80b1004633cc58d802f162e18442bd8b2d0c463c346ae852e805f076412740038042015458c800101322c7400a8b11000a030c57d804f198a00bc0018037006a10145908b1705e602d2000c0151622001406180b115f6008c0358069013e00040058b1b1626333c19386c30dce34ac08e4055802a2c4402a8b1703ae01743618cbd05f2088a02ec055162e2bec01a806280ab02ac58e8021002a2c4400280b115f6008c02e8055033a06940cb8b1316562c5473e80530d8632f405b8b2322b62cbc42182f3069a32a404e40b7800a00545888197162a39f40d28b2b033a2c4c05980ad15f6003454f84e7016e2c8408f822a816f012c1b3802d03aa317c112849f0af61b5202ac0550009017600a8b11000a030c57d806b00d2027c58d8b131e920172055c015162200140618afb01b22c540cb8d5081330054588800501b22c540cb805581862bec0278ca680430054588800501862bec58f81a300423cb458c4021802a2c4457d800500422c7406c8b15163e030c11d8b17006a331c667800b2035008600280c315f6013c00a8b11163e068c04c8ce30e121d24361802116320bec0a94021804200545888b1f03462bec0278005018602643a486c300aa2c84055802f006a2c5c05ac1e1000a02c40568afb001a08e42bd802d203e0d9c5928ceb164502ae00a8b11163e068c57d804f000a030c04c8cc480ab2bec01b805481332c7c00a8b110002002c80d8055800a030c68f4021963e008402a8b1880c70264002405580aa002c00082f3002a2c440d180050186201457d4055802a2c440d18afb05e601543748b1c80ab001457d8235016d008600a821f0609005600a80ab16310056002801501b2008403180550e5a2c9c010847d0822458c1d640ab802a2bec11d8b17006a001457d8015016e15ec59380d9004211f469a8063829a125c59140558d86014e8be8004802b008400a8b2309422cac24b8b2915f62c740298743164e104c29281b0802b) (ReplayFast.packedGroup 6 0x15c647876e80af00641048313062a1ec402b84d302222dca02bc209062600643ee8dbb0032082418984d909921f0473387de8033082402c8057060a375c198805b1b7612cc26c87c1003241dc17686631c462072104cf2300b2015c424885d04121f5c18787e9060a0cc4185867b103d016e02d805709924152104cf2300b60824837882884133c8c424885d00ae214c25984d3102e111449e820910ca2532104c05905860b1c11e82090f59214e791884910ba016402b814b037e24f4833835b0f5a0b0c104823c90933c8c42988491051214e2648dba90933c8c02d8059109219b449e88531d62168a4a6c74102852196079846a90933c8c02d8865109225343f4907b10363c8440b837b088a436c234494d80b20c3c83e87d690cb151c43249499db2387a432c05b00b2090c0f788650ad524f602c805706620c1419d87e8903f3cfc429481d903e08445cd881c925b075c32a8e0e920f12045d348fb89fe449247cc265065d1a36024868c91db1a742e885d705764252470c65d1fe211c425048cb91f2241c25b88fa90fb3404148487b8bd23cd243cc06700da2ce242bcf330905210e2f38bba890739b485d4481890612242408c188907306c2418c2088ef1adc23b483b9a020a4a411c657100f1184403445b83ba116c7c1480788be00b2402c1ad03a5110620a8621088103a60748f6a8ffb12dc7bd47e18132109c6f147cb945a29ec53484b514991efe537850d14b91eee18a896e8f7317842af825b0ba51e5612e8d268ebf0594397475d8aba157c35b475b82c2147c406475981f606223abc45909551d2648e8f3f12311d0e2ae83e70bb11cfe60b834889cf0e0c27347398d3a1a54411473780d6019c5ab47358d62140431d840701ae1caa384c5eb0e121704766473388fe12045d1472b880e347420041ed84b607b2394c3e10009029626980a48c5710dc31547238722160238fc4511faa13042dc86b706ce11ca38cc13122991c5e016855f18211c4e1c880108e131c242b8470f84ae175208cc029003e0462386c60d1b791c266fe82190af11386270886c8e0f0ce46a2470583fa082c01646fd8cfa32bc71c46f986721aa432090268def1bdc5ef861f17dd1bde311861d17c91bd64b681c110ed1bce18a89488ddf11646e081d30a3e13ba376c51700991bae8418e9c8dd31cc414746e594f6070446746e3986e08e415f87788dbb215c4bd46db867233f2369cf5b151a14ea0b3c16709e50d061a08cf68d930d0464046bb862626ca35bc0ff021e00b224ac2a50929077633c81dc8c5b1974894461387ba445229ac0270a6910662698418815317b405441218cf20482308c4f7221917fe2f28d968be7436486f45b9898242ca2c8c4d92195163e1598cd48b1b19e47a5458b884e1efa2c1c0591075060e27c8df6811f060c04745818bba36322bfc5db214d15f60338bfa8a7f176c80245358036401a295c0e71ff1143e00d8d3689cf13ec80b44d789f6307a252c5d10bae10ac7c644a388a2201a250c04719090c0e1818d98883f14047a08542883b178c30383b91e990d2e280834a809b1ac402643a79b56230205ac41d130e02d44b8841f074e14342508966874f10741d3898689430c4c6b8892c893b324c7ab449b8a0e042c2698e3688bb19947ab441d88ba1eec356841c892f179c6ce4495a2460022249c65b1d6d121e0f18d2088bb1a3c4b3441f8a160e9e33183a687b70f3436a83ca874f02d44b883a707b6107c25984b90e02261a21fc6ad0f75107e3548355016a14bc4b843db930a10fc20e8987083e0f6c4a6441d883a261221fc985016a25c425c841d130d0f6e7bd868707b625fa20fc985016a3aec4b8441d816a25c43b3886912fd105e2298eb2874f259c1d388ed082e261a20cc10f072e11da20bc967062624b41538c90877b3bf484f43a7930a340c4bf896707761a942f88f9b074d02d605a8691130d0e9e7a386a8816b0e9c4c280b50a160ef44b38313125a204c20b43bd862624b41d38985016a142c7c08c830bee0ef220bcd0312fd103e1c28472881b042c0a643d589b2053205ac3d50d5e261c05a831306a624b41d380b5081a08d41618244881b261479f897e816b0f543578987062624b41d38985081a0cc431b897f016a243a206c4d90da60d6a202c3530c4d0fb610690aa87b716b4454897887ab13dc69d43d3839a3b921e0c5ed0d3d0eb632d8f1c8757131425443a78d22261c1d683a70d621f2c1e08bbb0c62342c25983ab09ee14fc06c80c1084e20dc27643c18d620e9c29d8bbb0c62342c06c87cb226203041dfc42b07950ef6198863712fd0ebe10081a8875b179c47085e5129a178c4bc869d0cc60eb44b883af115a25fc6ff83130a1a1e5449643af896612ec25c895b12ce24047158c7d06f603cc43d80751daa14ac0bb43ad8d3a1a541d38d3a87570eac4ad84ff074e1ac40e4853e875702f41d383ad075e25340e483aa875f0dec358837f12f2178c3cf89b6875b0e9c0e4853b09863c6c4b343ab8d62140429f43a78d620e9c31885f1075636a44c343ab89ae357c1d386b10c6210b44db43a7874e0eac4b385e5129a178c4bc8e2f096613345c8895a87570e9c34e87fc874f145c0df85e711c217944a6850b12ce19b43548331067224f4195814f02ba3e7c43d439b855630dc194422181ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c11a868300aa236c43a8961068e1114354846b0a2a0d6c01c828080ab0154160c85b10e507ee33d81fb0326002406085db175107ee1a6812d061500ee16081fb08e200ea3d4c4bd08a216e463e8e05222e106484083b7076600b45d18aff045a0912238c3151d2a43e409884c906c20cd460383b310ad0b0640981fb807616b40fd85a905821ea4522822508e110360e6840c8f5300ec2d485ad03f6298c22284b70582123e26c863908d110d608d83a5091d07ee16081fb086a0b02181c22d005a0e1418183c8858300ec2d485ad058229d453187a9118e12e40e083151d2a0d84603852f107e142c52284d314aa13e43b58b1509d920fe2d485ad0782298a3dfd089078d1ea66478471862a3a52160c67b046a33fc82f8fc704860a6458b8705189a0b0432e84d3029a0f3423884a0858300ec2d682c1062a25ca160c03b0b5a3bd401d85ad046a0c544ae8055888a143425c82c110c60152160c66320920e94245403b80760b043acc4c3210207440e4875904622e523acc4c321ae0302397c5171efd0cd66038361066a1cbc01642c1858200ec52e831512f608941e08a3e8e5f03f40a442c18b560b0452c8685007616ac18a8977044a28ec37fc4451c2115361c286b682d705ac13e42998cf60a62160c2c1007610d667f82350cf613647e38243086a417c58b87051ed60534626829985660ad414c44358cba114c76580ff09410b061608435191e2f5a21ac5ab191e2fea160c03b03f7073411a867b19fe13640a6814b0486041c07d812d16b600b4183859d03c60b042a6815d1b0900ee21a81fb191e00ea370c15b0e5d07ee5eb803b191e07ea2c7c65d0f52359a2a6c23519fe3f1c2c7824283f715342d58bfb03f6204c18a8aba8b1f3284159858f1a120b647b287590e0915362d5803b0d062fec33d82350c6e33fc1858331048604a438280090aae3ac42ce443d862a258a01dc03b086b29bc2d58a6b086a3f2201dc68500761efc725403b8b5600ec45e8435066f0c5443b403b80760cdc83282ed041e07fc21a85ab05de03cc176865f18f603f451d843d103e120c1e08a58887b32ec636443585da083c832865f0cf608d4185850f0fd22d6c6cc9048866f16ac5fd863706623f1c161885a81f304d458b403b81f200ea19ac361183507ee18a893881f308d433d830706163f1c0db870a807727d42d5868501f229f4535883f0f0a22f44f98bfb062a070477690650c46187421a843d12260d6c1269033066a0cdc13e85bd0dc200ec2a686ff03f530861b0830b1837301c094802c97af0c544bd40f981f227d460d855717ae307e2648131193a420437e8cd49837306c32f836117fe301c2418bd6983716ac3418bfb18220c5449c896318330ce467a4c11846a3802607c42901812f5e2d586830d0a29642868bd68f7f142c6b887be93eb27d4341831512f60d8460383390d52142c3df88071c11301e11681ff04852ffe32f867b0aae08d467f900f162e090a07cca6f0b5629ac11a867b0aae1674305860d061603e41834bfb862a25da3c3c2270f0d2fe634e847297ef10dc76a4bf582ba385c3e081bb182d089626782248eaf145c3ab4bef8d6214042a14be787ce17425f2c5e717bf0b4c1484bad8c1618340604ba98c163c242118dbc8f5b3a841364497892e197428387ac974f0dec2b642cb85960b440604ba38162313a41dc247048a131c41d4b9b829a05240e2813896e708b40164b67845a0872470c08d0805024e06b8092803300644704b6180323e3a412c0191049215e00c88569047006441148078032201a241c019090511de00c847688b7006422d475d80321d7238fc0190e3d1c5e00c871689430064250470580321c1235bc0190d6d1c2600c8708894b0064252435f80320d7a1bac01906e90bde00c82f691d300644744279803209e20f4c01903d1089600c8224835300640d442278032089a5adc0191ab509be00c826e82a700640a94b57803239c25a4c01917cd008e00c8022967300648894b2f80324442596c019221d2cae00c8dfc9653006462e4b278032428a592c0191c652c8e00c8c4a964300647ae41978032065a58fc01920812c7600c8f9c820700640814b1b8032407a58cc01918912c5e00c8fd0962b00646a64b1380323b32588c0191dc51b6600c86d895ff00647444afb803239ca564c019181d2a7e00c8cd0951f00646e341cf8032073a543c01918b5030600c80c0805b00640164a55803230ea529c65f03350f0622284b71c210a961e082a5038d286e2a48ea8930f337c278498586fe3d5c31e856687eb18741fa497f803215441f08d8f04ca25fc403839f0b0125fe00c83e10aa2363c132897918de0e7c1c5910e92f3006484381651c1e0f842ed832704f2175462d897180fa1bea4b3c5cf065d256e812894d81ae0b6249ec853064e421a42ec42d1aad214e2ef83e100c617542ab8d6c9093383c85c865509f60f84031909309e120a600c880717fe00b240fc0191849207626087e4902f03f43f447c181de1f023f4c0191f591f7e27d8d608fbb00640ff8fd10aba208a3ebc5e10d3d0ebe00c83ae8f8300647248dfb04b2201a1c4c38905e91ec600c811320051eb672980088edf17842e9448189ee087a104c4f91c8d016e1088f6e80b312045d44057811617b414b401984120c4c18a80190f62) (ReplayFast.packedGroup 6 0x14d2451c65b0aa22b0a43bc75f0072178c0cb801b109604a407d90d1028605240e281cb012221dc004815902a624247f6487799aa02dc47a47bb841a278c14b475f8072379c51980390bc6065c00d87b70cb61eec2a884830ebe12cc1ed80bd14511d7e01c85e3032e006c32d87b70f76154424181290052282c43b8635048a46541e581410ebe00e42f181970036196c3db87bb0aa2120c2c0837b14762c8c4259019079e228c18a8933149e236446989ed11b5293e5458469088a21ca499c933128a27b44a34a0b949e1eec33180390bc6065c094814301ce006c2a8884b012a282c61f86350ba2414c1f28342949f1eec01c85e3032e04a40a180e70036198c4258095007215442f190d10f6e099c2e98a0b8be2178c35386a50662142c82981bd01b6054a4edc4bb096e282a451c31513b51eee51d80390bc6065c0948a331096293c3dd88a302851eee43b87ba9147039c63690d10052178c45185e320a618d45a086190d2e10b48544a4f972a1c6411d87ba947700e486885e3032e04a44258a3300521edc2b98f6f048e414443b81430e32039c3be88a3869a02f44db83e90d2e228a519c0390bc628c60cb801b0f6e196c33d854f104528a61ed83cb01660f942524a2784d20abc4074a0f96262cac2b8438d872a134c1c649e5899243ca4f1c73101ae40aa3ddc7bb0c69276e43889431516235a0a2c0fb0289228e04d8cc309e11d8e3b188a29097178c425819692ef178c00a49098d2e42da425c2fb0aa619448558391079a212c82f84c90476465431a48f582b603c245ec08d19ca40aa453d08908051eee5d18f070f76186223bc4c705250e361c685710caa155423b48778bc6414c16b880489af135c29040ad898202b241fc0b30f7702f40e947a9a22e00b239ac83f0bca1ea439a40558eb21b5201dcec9079900e601d805500721eec36ac6b109b20f2c1e686d5085210ac88047bb8eb201520fbc6b1107e17940fb87348f5317c477946ff81ee11aa181cc751585046e1b58faa80ab0154181811b13ca3f2237ac4d30fca15362a688408607046c20b811b0f5231ec02a8303097210f2181cc7b087a143418a86f50a5d046e02a811b060628c418a896d0782293a08dc7bb00aa0c0c7eb811b144e1bfc6478fba8dff143455b88a48237015408d8c8f062a258c70c8cf68237015418a811b0a1a0f0455b88768237046c02a803b115e258c17682ef20ca0d8460390d103de03f41ba8909114e0cc47538a5b0bb61bfc1f38a0d04f209247e948a7921207bc4578329049237647e985db0dfe28323ddc05506063f5c02a811b06060c5433287bb13b633d451347bb80aa1eec6478abe8f77046c332805500761eec19c8cf706722aec45747bb8236199402a82f3023a278a37fc8071c1e13ec1f0849792261caa181c30300722af401d43038076434453a411b8236015401c8c7b17f5046e02a80390cc629ac51d831512ee0bb410781ff100e323c08d88bd1cce296208dc67d0cbe0dd464e8d9906623df471e40558d0a00ec01c86ff157a16a402a8a51023628cc63d87ba8237111418a8e1112dd015637f803b00722af408d8c8f114e19742698497021623d47598149029a1a541cb86530caa115c09683030396091418383cb00aa422425248a78b5200e417988b1062a20b44ac411b8dfe198c01d8039157a16a445384d318f6046c458c31512c9229e2d48039116214345078ab7114d283e179882c916316a401c88b114520c544b282ed05de0d848328c0701e6201c23789d906fe053c507908718d92af63d484c920c62e5464e822d07960f341db83b300920d0c1d18227187e25e4783411b8a1a20440df814b02360f2a37fc685062a00ec8688a750b5200e437f8c8f12de24ec4f68964905b198c08e46ff8b5200e44168a5112de279437f8a32905b198c2d48039105a279449d8c1912c92796269833582220cd41c28f0a905b198c2d4803900760bcc4f2882d023a229a4f2c9e511620ce455dc1c106b60b0c546c3f70d4d29f63f2876b09f242a46d88a8d029529d6264908119aa3272537c5e7153e18ea531c4d3079529163b5842513eb114c27c89f382ce039c27949398caa13b2489c0af1d89231e26c885183a2214208ec50d0d5214bc0cc811d11fd122e276869b0cad07ee35884d903f5047671084451e363c5c245848d023a31948a141fb83f6181c88048759f2628c20fdc6b109b2032c880913103f5216e12c829086870d0c1a280c09087179439a439d8a0a115452a86b7073a11ea2adc55b0caa156435b847480fb13ec37d84ed00fa201a41fc6b1192918ce3d882ee8b1f07240a542f7a15e11d2160c6b1009b179402682f717dd04de34e86970c6500e601d8039046a0b0409b851f11d23f1a09bcc110caa08d416083bb157a04dc59388e90482012c1e341fb8c12030201cc03b03f600e2248c2d310850b0630383b90b4507ee82e84d90c6e0f2c7e383b905ae2b246c9814a807333fc18a8039007619ec11a905f0c6e0cc48688fc704860b0c16982d703de2c5c0fd8ce5058221d44aa88db068e163c4a342c199221434160411b874a046c248458f8bca0e3c629447188a6163a01cc0390075015616980090e1500e62318cff046a19ec82f90d11f8e090c16982d703de2c5c31b833103f63dac01c84b3100a053201cc31505a6)) (q (ReplayFast.packedGroup 6 0xb4c2f38297052607f482246ff80ee41b4838830c82bf0ca4195825502be0302377c2151d250b468a48244840f341443a413b840e283c0148b1880ef0b4409d85e300ee065c29ac0290a6901de168813b00ee196c2f18391183a0bec32883cd099223ca168c13b191e0b42254c4c91fb104ee03b813b0d6212a42f18ac10d0726dc21585af89b20f2a254c13b05a2089409d807703ee0b4426c83cd0796353c1b38b171d260e8a168c077061904ee09d82d100ee0f4409d856506190f467838c3e861b005c18643bb9b060e3c3df89ee827704ec03b801707760a6c47e8ed687770aa417682cf03fe0e6c122430d9f8616a414dc313062a24aa07ac0f512b107ee0b2877c82771a1400b8077027607ec18985e30f6e065c00b802900360c5414d8e8f0bf22c8405a429b86722c8c48f41fb87760c341898eed111504ee09d801700ee198c14d81fb061b198c4ca83bb0d521a9c29485f11bf10a6e00b8663053616a44c986a70bf222fc7768a6c8537260418989c711d626a41e8888a827701dc09d90ab072204744bb413b802e198c09d81fb8b52264c35385f91f5d04ee00b834900ee198c4ca801700ee0eec67b830d0bca04ec34b829b03f50eee18989be861b0c4c4da429b9dfe13ec30986a70be218d4474875b0fd107ee34081db0d5233dc28586a70be230fc45884c90dde28d208ec043117901de08e8077002e042e63e810b09a63acc22b8b9a836f0bb40ff8632823b01dc7c2811c82431ec4178411d824201dc0048683023a005c17681ff0c660ed474185f10d4e305447f912a824301dc08e83bb0cf20c3409085f10d061a94285845915290486090863282d706ec0db84a8823b1a0400b86850d0607940ed90710626005c08e875e80ef01dc0b58df30f3e0e1c1cc8207164105ae0fd816b00ee005c3428313053622244468861110e220472589ed206a09342858885029e372c1e7911a82d705ac0fdc077002e0c4c14d822520e213640fd82c11326305419c898b013e26320b5c077002e05ac14dc2ed05de0aa463680e70c1208cc5488b1682d716bc342801702d60d4c14d45af802e01dc16782a905861a140b545658222134c0a681490356074a0b5c3130aca0d6c0e089911382239c81a824d02d515961aa833922562044838898e85530bb420d82a918d9106e5be82ec87a30dfc76a41fb9c4e07ea188c01f01190a6e3318a8c80ef005c2b288a90f3e0dec6f981ef0af6186c2b185af0e961d3439d8077016a0c4c490886d0f661ebc46880750cc60fec54583471fa6034c1e8841b05363ca401786a680ef005c18885651be622e40f780170d021a1403b81e48acb0c5400b8aaf0aca1bfc18a8313002e2484468801709a61a144948edb11f61f1c3c3905d07960ee457f49298f8a392c0a7882d8a161daa188c681062213823c3c7c71bca18d239ac11f04391bfe37f805f802e017a37fc0170aca0c5418989211252027c838892480ef03dc03b86fe8acb3ed400b868103ca0c4c2b280170e6a0dec18a80b51d0224a239ac017079a0f1c25983bb062a02d449489250a9220b439a89268acb005c2b2831511a1159600b856510da07cc4444565802e159418a80b51252152439a912d097641c43c34565802e15947e14981862626723ddc5e705a61eec6be447788ee0a42499c9f50fc92426079817691eb1a040d248d38982114428283890f9f1adc7ea41b3865231b40d9884e8f0f11a4237844501ee24923afc3151249123e27b81668757201c0b08dc487171ac45dc437d8cbe0bb417781ff041e03f45ad878686372d6c2ce42d18bc60e320efc38b143106a616882468323020c2034185963a064201cc1310755005e01c8055002d03861ca84cd1732107422a8457103501561ca8132807b0e544254017862a00e400b8f6f042200f42d580550ebe256202ac017121200f42d58039002e16041bd8f6f04220c540c2913f12c900f601c80170b020dec7b7821100aa0c540c2803d12b9005e18a80550072234c00b80e10b5637a44ac40e19bd2257200bc0391bd20c5446980170b56061433182f312ca12dc222811d091e25ba00bc01700aa00e418a818506f637a401ed13f12d1005e01c8055062a06140d48969096e0c5405a8055030a25a422288d3172e00e4499866305e6005c47a811d12e5005e05a854b0f9e1f4c4a7846b0c9216f42348ea7007a0c6c0ef80e106fa005a0d4c21106c20bc407e81a8926737a44c0490980721d7e2ee85510b02196c33d82351e2a0d9c807875e8dc303ec37048f586960e443df48f3878e422476883f11a72100a469c05500721d5e33d823511e63c5421590970c6d1cbe45184c30e5e19f42f48197026a1d5a397cda510161cba451c67d0cb617747b7858111461edc5ab41858072196c0c284c91dd6064e2b783cc830b04c433e80550072196c340875920c61324123824302961acc1188c4d01b229d42f5869f032606140e948778a9e304240dc213040200b23afcf350f6e084c016457594aa206a20ec5750af219545fc413389a60f3202ac0390ebe178c5dd86b11a16015416b85e3032e19ec20e82350266030240dc6b720d104ce099830a8ebf00e42f18197025200e43af881b0ca20e5426885e3032e22e4014884b061608ec31a9193078d212e27c89008ebf00e42f181970052212c3af88770f1e) (ReplayFast.packedGroup 6 0xc4c309804d138e152c2fc85bd1d4e092419883291325184e309811089b7199c42d41119f8602b402f8ee701b30dec55140ad815a37a4056805f01b2136c773837b078202b406c84db00be0444056805f01b2136c773837b114a1a1c1e0c4b307990446755868703de18fc43282f081b302b408880d8815b036402f8681015a22bc0ed87bb03ca1a1c1e0866506f60a6c2a78a18915f02b4189805f0d023f0c0ed81e51dce3d5c1bd86650cce0a6c757875e85eb0dec75740ad81b20c4c02f868105ea02b40ed875f1143199c440c4b90d0d0bd606c83130d02076c17a84b911010bd67e180d90626017c773868706f6199c17a875e9103360c3af40d99102228406c8de90f7522960268c509143220402f8ee1096641d2440c8811142229426dc31300be136c0268eef138d22963098880914331ec44044db89b6269a440c05f1102017c7e18ee7111b0dec09948818d02076c8418fc3130a0792088c111014921e62b3864308d9216e25b8686898312cc31c42f58982114417a46ed898a1bb241dc50b17e11eee34081db097607923d8ca01097227fa1a5c4d911520e441a5908907891d8e02987ba8e771ec44a984b912a91bfe2678f67029a052422b81c902711aee01582d30e0a179c42d466988a640543b5461380be3eca2d5c8390b332ff43c64565842242aa11cc2b1047102ae05587088883295412c8f1085330ac414c440d899e1032152c5090549034e069844086ef19541bb44c389fa38fa24ec4fb0c25126e0598b2883bf154c0ef443580d221e21e0c4bb09390d7e22c835e86ef0ddc2cc43a38bc2441a1c6c29b17110b563b184bb097222820cec38303390a0e44584d9076a08961c183c8832b27d41f480bd0f922912024c049074501de0e7818a809b41946f481b300ee065411286b109b22a8c1e583b506c201341d140d980be3b8203bc1b301b201dc83882d5044a19a402f8687050612dc44042d58cd2017c34383130e750a0e35d89ac80ef01dc0d9c67b046a33fc61040d9902e03641764077832a01dc02f8aa320e20dec331868706261bfc84d89aa832b01dc02f90710cc61a1c18982d480ef045c03b410585da041458b40d9876a0aa40d98233032901de112811109a605240a681ab0cbe159406c8fc7048a41c4531908d0505017e00b80770b56130c02f8de90535017e02f84c3071a10d40afc4d90781017e03b85ab002e017c24d829a80bf005c1c683130986126c0af907105aa014c004807700be3b5c00b831500a62344492891f1e3609341bd8e451869126e6f484c2871b130c24d838d1076057a261c31300ee005c2d685ab138e130c21a8c8f1f85130e03b8017062616b463d8fbe894f130c253483b89a6044434e8e3687831e4c07d8739032d01de03b80170d02069464780770626223441d8c7b0781223603b80170d0237a40d2488b9642009c3f448898992435a443c695052122161e684a907451e9626c88848f2707341ea46bb9492240c76089de85170a2c72b443582be37a43d29071110e136403b90710f2616b400b8685086a1aea443c7a509b2221a40bc81705dd221e3428077002e22043c984359c423c6c079837b029210d41e44881862626e23d2c15f1bd241c41e080770f2616b40af8017062626f44d987a51bdd0f0603b879302be41c41898077002e0f044dc47938626103a0afc15f002e1e4c2d5829a82bf22040af831501c2005c551907106f60c4c491913f1249129e22c8517094d22063c985ab002e0a6c4408793062a005c3428aaf0626005c4938921086e3bb2442c39107990b5644282d51349221625d84b913452206454815e90fb256425b896490eb0b1c1a3486d81e60f52430c9270976248a41dc017139616a44e847b189761e7e25b89608f27005c03b88f48f0f0dec420475b914a3884457473b938612e44dc46ff934e12dc4d946df947e12dc52e46698cce19a44dc4475829a03940a5440f802e26b42d689a682bf01dc00b8681034a16b47e1407780ee0b4c2f3863b0d2e057c123820b03fa0c3652a822389a611d4269840f0d6d057e03b8223061a057c02e82d31d9e18d47dc86de82bf0c34111807716ca0e0c00b815e8c670bb4101863282bf0174045850905a6015c31a8fb903fa1c140af873a861b0c34647822282bf00a400d8b1f125e057c0ac873f065e06b4143818c861b01dc00b86ff05a6179c029820d06191bfe03b82d30dfe091a3a5c96d0976255a186c23f186e0a4216ac4b71361088e03b85e7002e088c05880af01660b5453786350d2e0d3c186879301060a5c149840b03c634841c18b2e861b01dc832830c8c0f0f2c1e683b507450c3603b874d04460b542f3830d0dfe1d2a186c22300ee02bc16a80b10c6a1d3400b85f1069e0ca4124875a844701dc11182d30e9a18d4303906d0619088e03b82230e9b014c1f687ba844701dc2f382d3044611dc124906d002e1d342f8875b9f863ba476b474d8fea01da37fc1ef0dfd0ff60b188b309e10eae0b184f2844701dc1d582d30c6a088c03b90e90d2e0eac83685e720ba03041fe835711660a1c1d08406875701dc1d582d30bce20ea37fc0170d023f0c0f290831ed23b5a1fecc8b00ed0eae03b906d061a1bfc82e80c100ee43a416986350e7602242f3874b03fa1a5c309870507560ff41e3919504891d2e43e82408e77))) (q (q (ReplayFast.packedGroup 6 0xd842ca84b3100e1c0458b849d05aa123c5a4880b07911c0625980fd0252052233fc1ff05d919864738f51023602341c18402878b205c2ae82ed03fe083c40383e7078a177c70785a31ea10f161e282ed041e07fc2ca865f0026323c40b855d090615741f382ed03de0b5417780fd09ee20a428c82f90d2a142c2598f290be2214414842d5840e0b5451688cb058e2c1c1a389db1409182640f8482878b165417681ff06c2323c25983c506e9181e0ff8807134e2c5a2d7cf4f13e5168e21682f88b2b156400945938bee2cfa2acc0171dc1113e1f081ff11720d8432f87dd100e04a48288e0f2122214a1b1c363089d1406300846f8aae381a217c50907c241641af440f919a276453c4269817609a41ab43d787260f321d5c32906ae0d3a0f6c557045e07b2120c2cb04810ea64bb888486fb409416c4379a00223021b8c33b0672262a15dc9f7049a245a154ca4b1d4e291a119c45f07ce13ca112ca4b0bf2291a0eac46f1dbe11a20cec1d51251046e05880b30c2d004e6478012812b0ad416c40298b9a09b2009c65f06c200a483288170026025408d836700c206742808d61055202c4470419d8052197c40b811b1b320dc404a801320ca08947a882a90176067427d849f09d9089683280950026205c08d83670cbe0d840308d990b26100c04687df1e0d046e0098817023608920a0c1d10295046e26c8095002600a440b9065023605040cec4fb08be13b429080bf085a3d44154414180520254009881720ca02ec154855d0282194c1bc4141902e4194009809505de329432f836b0805046e009819d102d025600983dd102d004e40b865f00261a4404a85af0027419438088170cbe004c04ac3b306e223d2009c3cb102e197c26480130cfe0dac1e340138052004c17690651d06180430482a88027419438088170026197c254867f0235004e83287010052205c01583610ab2229433083b51bd231ec1be9065012a0bbc07982ed06ba181c1e384b3028204f41bd836900260eac15d824501b608cc2ca82a9052210bc28587bc857715ec4d1823b109e168c19482bb142a0b642da80c312260ea21d5c46f081e26ba1d4cebd173e308c1eb873d19c21b1c1d48d1510c9004e0148817076a0f1c1b4837b05de37a41b08c7b0c0e0504259802b0ab22294832809501e63b84009824501b608cc2ca82a9052210bc285846f10aa26ba009c02918f641946f482ef01e6205c1da83c706f60bb41b0860709663b8409e837d012a268c11d884f0b460ca415d82d91226004c2378a39149a10dc504429188be1d0c2e882630d3a0eac0604029a0ca00a20cdd105052100a66f480290e1a197c0cd83610e1a31ec0148993110b136444286d48507176c3008ac080531c3401488ed12c200a43868361050500a66f48028935727dc5418fe714fd25de26c860680531c344c9802912c31a4405680c51fe63a3c4bb402986c21c3417681ff1116201c01489609327264c63d83610c0d264e26c870d8e1a1c0643484dd0d1e1c044d688c111e720fc1ed4239848e08e4121470d85da07fc10789c30e1923b6176820f03fe239c45c855d16411c3663d82ed0422083c0ff870d11e62c840568ff311da07bc25489b316d21aa430389ab0a8e17e42b58993149525de05680c51f42274a479c2ed042231ec38680ad1fe623b410781ef096613244d989bd0bea3a042fc88f31ec225dc44549bd9496288c5c88a6692ef0ed40ff820f100e26cc5b485f10d52168c285823b05de04dc07984ef029e26f4323846b147226bc4f08341145d23b64fb89cd15020b7c4df470d85da083c0ff8b2111da0bb410781ff005215744e382ed03fe083c47683c58aba00a41f388070e1a059c34e83c50ba20aec4bb48ed85da083c0ff865f09922c842ae802907ce201c386867f11d9271e29f8b1b06de0f22386c0290aae0f9c40381670d3a1c324e1c49d164122e62ef8d8f117217424e0c9e920722432476c8ed02cd26fe4fb8ea5122d26f619089f113b2225a4dcc4f7116d26d627b8e7a93672da435346f189de13d434e8f870de126c633086a6935b02ec4d182d0935729dc2868a648e1b175c38682668a7f176c29f85d0935300a427c89a787ce059a4d1c0bb015e0b624ceca150d6a09124cac7cb149a2a0c7128a2493270dfc511498d9e7e1e9c4c6498f9d5615b450f8e1f06fe290a4c6ca730976290a4c0c69d12550f162ae85d706de0da41e2497784ce22f24b0c3e7091d255e5b486a89293434c06048eb91d63f1c1e8492b8e8635b4414492987be363a491cbe909dd24861f28db2923f3cfc5108fd31191240e1bf8a4c91eb0ed41b98ff491e7247454489fd1d82275a009cc01161a2e145d58c27002630c2129c03104a523ae2ed863a91cf0f7c44548bf819e345245ec00f0ba522e615d8266915f0a1c19748a58cbe208a432ca3d16051eee05f8ce68ebf151c09f45898a9617e435f847f0b111a0e50684b7140519a60e7824e8b07114c334836909e5049609286868223418c098867d172a0cbc1168583044e2792056c1111bd202b418981111392017c0268949139d044676b80ad8f7602b402f8681034a198c2fa84050f4d02b605681110ebe178c2628e5d15821ac4341475f8ebe1eee6f481108ebf1eec189805f0d021d7c26d81e48f7702b407081108c2733242a141118222) (ReplayFast.packedGroup 6 0x42248c985d4836f317c6cf41b393e2278425a89e8827b08ac64d413780860a2a086c44d0701016e02d8a1681f303e44d741058caa174207cc0f9137503f65338a79096a292a07cc4b51389016e25a8a128027016c0d98012811b28e41bf8a1680b7041400982ed041e07fc32f805b09060bbc113867d1bd203e4009848f00b703f400982ef20ca016c0468a530bca04340db80091ea20f7c3018eb502fe0204309410d81fa4194046805b0bca294c176820f03fe0bbc0868c6d09f6201c07387e907ba09a2086c01301fa023402d8a5305da083c0ff88171ea2180c30488070a42383a046cc8f009a03f46f4906505da07bc17780f3026e31b40a78c7b021a03f400982ed03fe0bbc832813700b631b407387e907ba083c403865f0c2202341a181d103ee04f4180836b083d07de26c8140811b03f400982ef20ca0bb409b8c6d01ce1fa4107805b083602c4118808d060a04f41e14137a0ca0bb4107805b0cc2205a086c4ab0522276453d8b0714ed03f602d80fd009a41941778de905da044c08081ef03fe067408685e5036e201c1ee8dc502fe3ad2086c0c5021a27f448e8a8314362a22086c0c5021a04dc5838ee9150904de15483390e923cfc1268a84821b27dc48b90c3150103f600980fd0422087c18540fd821a03f40099065009a016c10882ef01e607dc1b0827f026e0ce42358e8d0c8e2702108d06511da016a086c2bb01fb165402680fd05da07bc10880c505522cc489040fd80b6419416a80fd021a19fc0ce42d58026419402d82f103fe0f8445c8651089d0aee1dd805a855327e44fb8b0713f90a4645588b51bde22ea13fc9e113d237bc4f8421f8aca016a103c39f0aed016e647805a829710241ed4137a0220aa202dc65f05da07fc108820f100e004c0a5867d0906016c07cc5611b320dca02dc05b00260bb4107865f03fe052c241867d05de03cc83281ef009a03e43ee855d047605945968db7065e0cc412487a30b9e355434b81371d721d2448f82068297004c02d82ef01e60bb41089065009a0a44636814f18f6052c10f8831081e23f413f84aa843f31ec0a5805b05da419414882ef002603cc10881ef009a3d7c062821f166226620a5c6d5009a0a4402d82ed00261a448328c6d05de059458b814f01e607fc32f84d9133a0ca41988749057606fc0a583011b320f2a15dc1711ea6233a148c05b00261824176820f03fe0bbc32f82910bb6120407e83350c06054c474852110521a5c47542918026016c176820f03fe201c32f8291057619dc3a787dd0aba059459683451d721a5c49142bb852231ec02d82ef01e60bb4107821103fe07bc832804d102e03f415d8249043d0aee1f3855d065226042eb429180b60bb410781ff100e0bbc27b881701fa15741f3882909e6146416a82f906521a542e288c70521081e4678a25040e247210fc21f132a450458384aa843f125c50e88c31fa6245a02dc1050b2a016a082cf5f0025016e02682ef01e6016c27c84f71bd20bb40f781ff0a8612ac24b837b020a0dd41e386970d3a0ec44db410585de0bb4107865f020a03f43ee4105809a419402d8de909f20bbc07982ed03de150c10781ff0ca214fc1f3888a80b70bbc32f805b020a0bb40ff8211041e16ba082c04d20ca016c17780f30ca619444f983cf01360da41768e6f03de31ec08286d50a85041615d827f1422292c4668a231f9a246a04dc9f307d239d405e87c909dd016e17780f3009a004c832865f00b6041434182ed03de07fc1078543043e201c30389f30a1e42a41f2809b06111a0e177865313e60f9c40b45af900e16bc411410588a626a408242bb950229fc15d8f888b2b307c009441d872a10722a1c9ab092e4504583849c84ff29945238a2104fe29da255ca5f148237bc538449d9206289224bc56b0c86151c2368a4685770aec54043a994ca291c25a8a76840f1b94778408f811e150a072c39704110136832804c80c300b411380e5095501061d18041034d01366f48061040e013400983838cf608d46024373899242c2134c49709d9081e0098061040e127417681ff04d20bbc63680e7041e00b400b83d121a203041d886830795081e103849d0616004a103c061040e004c2ca86d506c312cc6478361079a301c1ed8383107e11d4630420798f6004c103849d06170bb40ff865f193a2e54098823119aa050c181830a840f004c00b849d05da07bc103820f07520182103c6630d0e081c7558e1f14c22284539430b8cfa197c1b08c9d026241342418227005a0dcc25840f9841e07fc32f867d09060c2c2ae80f8893b004c24e848f9c06123a24ec2ef01fa0bb40098061093a180c1ed80170d0712cc770461386860caa304c3452265127610781ff00c2176c19a419d903e0674016448f86c2197c5ca822d0c110f16661904d09dd09e601683e704f10cd640f8be700590b56193892a80c3004c030859509660cd2030c01300c22ffc02640618b2a12cc009865f06c20bb440b81ff100e018433e8d99216101861e28013091e0bb40ff826906c2323c177880718da053c07981ef102e1654259801705aa13dc24e83dd0706018430983c2893b198c4c786df0d061d6c0b8817506aa01d43d3891485ab198c17681ef145a0b544c683dd09f60cc42768c7f08350f0e1c188a70785123e1e282ed03fe07bc0098c1f191e)) (q (ReplayFast.packedGroup 6 0x2aa220dc21d03c635aa040c5df18b217446c7808116c10e4e2d185d0833f0af432a819e87030e040c58392880b08bc0e143c989fa333441443bd90be15a20c5c15901f6062a1cfce7700b90e4e7a8846704ca00b21c0c1071f290af61f08dcc833f14241f081d7217205741fe885c80e70af458f405f8026067c02f85a90b5a01cc34081a507020e32038c0711d7d067e03980ad033e004c056866300e61a040f28f5703b6395426d841c8703155c30081d6833f1ffc266819e82e306440b841a784ba31c40d3832906c31b3c1cf434587c213ec2ef84591dfe355470781b5080e020c06081530e1d0b3e12e83aa83231ac40c842bd84ca0ca2141c089052d06462f684fb07c21f7c327864d09da37140eb81b50322054a134c95d096e25a20f4c089072631020d0c3e10132377432a83b0833f0f842ef84531b060e3c0c19087036a135a0b8c3e1108501ce0098072827f097405c860d075503d62868eba80e7420c18a80ad0b6a1a0418987af0f6603d42d685a90d0a069414d82830a0201ca07ac313015a00e40f786811b0212cc07a81db10c212e420e8451222e106440f813f034a067c2f88e07059d04fe05685011c3e0a6a07ac03903de03642b6407383b61074286881111fe324429682ad08620ef201cc01300e600e40a2813f01ea050618a801712c622844b6413f828a00e407a8073062a005c10f86d517f625ec092c5f7080a3cfa04fc3cf0492175a039c2ed062a01cc056809f0072051405a8e051026142c35f8bfa80e7027c03980f5828a00e47e1409f807205147e18315002e027c3a58ee0813f051401c87591f85024e1168b9480e716e4228906308320ecc07f871680730bb401c809300e6027c10f8315128e25144a584b91159027e04981e90072024c83180f300e6005c18a8943128e12ec09240738072024c00b8073043e1b5418a894b129e17dc2028c9e80e71d64049407185ca15a201cc2ed0072024c00b831500e601c404f80f50972087c4b284b30c723cba07ac315002e087c4b7888d1e5d027e04f89850972254a04fc79f12a901ce04981e9012600e438c881320c603cc0df8071062a005c07a875f068a21c41348177048e01d4169838080e31564049403985da024c01c8071002e3b842598315016a1e1c773403980e2198c04980171dc2106c10f8039062a02d404f89530b12256201cc0171dc212cc0988c9d02820cc4648850b007101c604980171dc212cc038844f10820dec1cb83850ace151415e857480730d8401c40718126005c0a2844f079204fc18a821f00e2027c36a88d712b2164c4ae407188fa04c438c9063193a06fc079811900920cc41ad817702e2327c64882a100ce01cc03880750342108474d8d4111ae0dfc580444f8126087c20d8093002e3b84259831510820dec797893b1e4a142c53e441f8cba114c42286f48837024c00b821f183e0c5436a809f12b225747f38934813f1d7c04f8964827f005c18a887106fe1d7c09f809f0ada1b042a28c1110e50f260d38ddd18e20e7c27b87e10a320f9449c43a58aae39aa04ec249063d024e3408013013a076c04985ad0b521a140d2829b015a1a04009831309c22adc28685010839024e18a80130d0202740ed86eb130a079418984e10382134c04981a51eee12e420e8e5d059f0e941c640938026091c16b82cf05a6024c4688075168a20fc6a589090291027620d86810026027426781a5074a0a6c27f8243045e088c22884550d6e1bfa1d2c5ad0a8e3cbc6d6837b074a0f2204ec0130d0206942d686eb03ca3b8425b809d083b0c5420e409d8b5a004c056875f0536091c04e846e883b0c4c492441b802602b420d85a905060a6a20dc0ad05061a04009838d15460dec79741e983d2212a207c1f3068d0f7e681847f1b590f0e3108720875f00741d743bf88fa2da21bbc42706ed0eee2ae8928871311541c441e983d216e203bc50300ed0ec64bc893d10910e8e07386d2873f035c59c438191b623544c288d680830aa4020820886eb22cc290410182020bc21a2c54711be04fc21b895485632eb445e426992e626144ae424d92960dfc4ac4145828a093410fc235048505161a284b3079a09a40a2824d1ede17ac85e85c10caa087c68381970a56351a10fc655207a1c220a2c269049a0e1c1cc821f068a12cc158814516e6090a1b9c3050d0d087e1cc8f6f04d240b48218651043d0b5618a8958843f196c29a821e84d309a416a834486d713e40b28582857b08b415e426984d20bb47b7836b217a15147f183990bd6066c1248315016a2e5c2de436b9ede1d8c1344361876e0d0a19acc930d0d0c163338665116109a67b782ed049a09a419a836b068a0d844658a2d062a0b1c18280b486d70cd41268269205a134482185530732198c34384b3005a091c094847520a220fc56443359ede0bb426c83350562053423a913907990d8638c82b1848e090c1588c4c868b09a4770433589b2178c3588ac1077e26da185c9330fca21041b48194860b17d4313430187320e1c58f42f984ca040a16ac4b308390aee1f081d709f6026417c842d017a261a154c3a3008a069a0d5c14d029206ac09c429187c2075c08d872a85172eb419a427f825a3302134cf6f00bd09367b780ac8463282403a8904843f2cac41142118d2e35ba107d02105e107fe0218c4083ef) (q (ReplayFast.packedGroup 6 0x15241bd83c102dd04b603083df01ea004c418814d025a0c441b983d71c9a25aa188c83106f60dfc1dc85e507e20f1c844840108061a5c5dc863105ae0c448c943b980c209ea1b9c01308de151c209856a825b01841ef80f5002620c40a682351f8e087c1c181ef01fa0dec1e383b911d204b455a427b80b6115a07ece8101fa07520a6c061145e257c51c89050a1a19b40f986a9066240441a98e5904f503d67af80f4824b17dc31240f5829a0dec70580f4821b1cd41e140f587be03d4009806106e60434092897514ee295c2d384450ce201c62a38070824b0dcc0928061077904360308a39145e1d9c523403f8b4e151c3388569007e07c41728ebf08960432209c1f305d21152092c5a702490ef653283a91c990dce0308a7b14d20a663e58e4c82df11142fe8e8c81eb3d7c0a6837b1d5e19ec11a905f029a0dec07a83df002601840528fc7043e33fc1618299189a3d9416c80c3079a12cc1b9816f1ed60ef445d897514ae03dc74643bd846a15ec03080131c9a20ac4b588b5038203dc297853306b62e4c20985131ea905be201871502de1a6485a84eb09410dce0308a391c9a28ba0a6cf5f00260f7c1b98061029a11c41de446f912a0ea40ea414d814a3f1c10f8299189a07bc409846f0026075425983d7029a03cc7d1446f902628e451788630c6d0dce1ef801300c20dcc2378471a0c603cc1e181ef092d11be0308a4d0f9601847d2898886e70f7c0308a4d0026262440987cb1f4903d61ef8f5f06e60294030846f1ec2127407a856308e103d6030808d08f60dfc02d80f488f701843b38a2e88df3d7c1ef8373014a004c2b1846f077a11c683184c908cd0ef66d7806107520ef2237c0611ebe004c2b183bd09661f2c8318467879a12a402443d792ea386c4af43bd877a36bc23743bd93123e94526437380c2004c7af83df08ce0f5c24e8f61011a169c1b9809320c61c6418280f3107e0ef40e590fe86e703d42d385470ad20dcc0f982e9120a11566f7890c87af0f7c233806100263d7c1eb809320c61c6418280f3107e072c87f849687af0f5c1d48daf0f950f5e1eb84551df2169c237ca471f4a260a233c56300c221a410f8cff03de44ec40983cd0966115424e808d01eb115c1bf80f488af3934509445583aa28e45048a4d01eb03d45174431823602520e8c4cf0f8e23ec20f81d121a2303c1e5441f825a163a116c4cf09fe41a423d845708aa0e5c382822d0ae90f7e03083df083e3b2c17080f3086107f60fe8f8a88833a840cd427f8d7600b2116c22d088209fa0dace0f03ae018c8438913036a2d8211ed06304790f7e47883de88b7134c7c5854c87bf018420b83df01e6107c21843bd9c3e0ef44c1443180261bd4099822d06f6090c0f7856b0c8a151c175898287bf134c831814d02922e8c41f84851f8e08f21ebc3d71e5e246213fc22d1e22429413f8dd687af1da4875439d846a2ad2134c9db0f6109360f983bc846f011c10e41dd86f631ba088c13103ba116c11b8dd680c3004c088875904d2158c03081110126093438c84c9107e072c12383d704390c16098867d20c6132407d8107005a089c1d984ac849b01842b18111049a04c400b8269007207bc6c084b3023e2d9c1ce4269816e0442126cd8318fa31ec33e84710071044600983150222093418286d504d215621b9c5f707be2cfc46c42d5862a0b5446b85931f950c1600b824d07120dcc088c061049a044400b8563060a0c6e7e382990cf608d482f821f09b22a8c16083cb07ae3db41dc831b03c606c430a430587123b82126cfb50221082e5d684668223004c030820b0222158c12680391a922a8a126c017041604442b1824d1f0a3b8418a8268849b33fc10f913b154504460098110847b23cc0a6420b847a07bc105423d802e134c5d383cc8417105c01c4061802601820e2c25b079105e61168cdc80c30184052c67b046a417c67f8705043d0186030875900c2029408cc4d902962faa052c0a500c22a8c1bd8431002e11bc77040a58072082c0fe8061049a13fc1864061814a02dc05280170ac605e40e28061047a0b4c33e84c911121c64831824721d22bdc08c80e91ed61a5c31a8e09036e039c56185c9035e355a11ec0a50786005c052856302f207141f5813111121c64831823d0dfa185c18243c391121c64060c1cb048d01860e285ed014a05e4098867d0966222438c9063047a2e8c08c822d0396091c1058f6b1c7201840dd80c1151e0a4c1e190fd0c6a0f442e58ff08787158c052817920c6046433e84b3038a222411e822d0e32072c123820b00c204c471c8ba3002e0fac6b6830584e2082c7b5823b154238e466a8e2906062b745798af9054210541e141cb959232720e2c563014a05e400b803903de36042599063023201241e641799b0600e40fe84f90e3d04461c48558814b02941828017089d029620b80a5007207f437a40b7a0c61c640838179038a072c09886fd0cfa044406089e5069a02da134c26910fa17dc8818353193d08f638c839d1a262b2411e4269862a09a2237c017062a3cbc43e444f87121a1a126c013007207bc00b85690ada151c18a824c873b19f4009906320be3daa1c4c3150e7502962f68505071e134c0528473071203fc32a839d0e0a08b411e908b081510c61c78aa2870314241c043f18f7e0fc2210c509010e) (ReplayFast.packedGroup 6 0x64116810f03fa0c32086cfbb1481018600c803f1ebe00e402a8aa306f60e3c08f80f5002e018207ac97d1186290406ec0f71f8100e601f8f5f00320294060803f00aa00e43b386dc81832fec53f4055887a297a01ccfc914e1006602a875900aa006426c86d51f8e107c86882d71291006600c80550072037406081450402084c26c84f7100e0f2c0a583db01c3108c27640398182015400c8017007e10f43338039081a216c7dd4039803200fc379803903de00fc00c8337191221d45eb40c180aa006400b803f0f4a10f4551837b071e01867dd84b7066900be35885e30cb627aa00cc02f00aa1cbc00c402f803200bc2f18a31005e1b5402a402f8032196c18d82f300c20c5c392805500320b844c4898312d619c447187d50fb217dc3d289510d4e1a94410833d087600ba030c0e100aa006417084d9018229a433680610a06073423a81970d2a177429e80c51c5901865268a69088a1e0403040c180aa006417080e109b2057c060812d14ca03d452340c18f4a1364086890d145e284c45a8b310bee1a9403a80c10a1637ac22189b4821b19b43d2810d088a13642fb80c10d4a1a9c285833909ee14e444b86951372065a09ac3f302ed043648288ab141208c416385f7068e1a9c174835502ed03d6222806081db0d544f340e18032038402a401980aa1d6402a80ed0032043407a803f14be29fc3388f85150617dc41d86a4821b1a4402a40ed80aa00fc348897d14be230c26c801914821114060c0f700c318e42364019807e015434884d903a213fc54180610cf62a8c10f8cff1d96156c00c406194be29fc33885f70d4a142c1e590890305015601f8061018203b402a82251f9103b6076865b0326015603080ed0182015406e8017071207c434340ed8182018401f8fc88183030408685e30f6e03b413d81cb035d0436030866301da030400b80dd1eae00f416a40ed80c20304331801700aa113a06ec65b0cf633fc45482350a9e03b40a240c180c20304049813109920432060c03f0cc6005c18a888112c501867af803f00c229c406085e30f6e065c0d9867d0582072c09a830907a203720d9cf5f007e018453880c10bc6065c3db897514ae19b402a812914720e7453b81b314f226747538339221227c20d9c5e31ede16040f7837b1f7a12cc64b8fa281833d7c030803f14e229ec0608877114629dc53c866b1fba3272060c0611ebe29ec488803f14e20b1c02a80c114f6295c53c85f50cda00fc53886a70eae0ce40d988fd13e103062c08f6f0bba0e440f78197142e04a41a386e1117501860308227018208962f1827b03961edc0d7c19707a204d471c80dd8e320c1440240c180c21c64049813109920c1439a883f018101867af803f00c225f411385e3032e03744b5861b05e604a418b87250e4e33dc373874706620d4c5ee85b320a62e82030c2271ebe08f42f1819700aa04a41ce8061036606bc0fa88fd14cd06be47f80e904490186094839d166216041c8837b1ede07bc868801b0bc61edc03081af145e3e8c07b80f3067e22d20d7c5e311fe33dc2f8833120a618d2030c267035e01843bc423d9ebe00fc52f866d0a1a08f444186a8847b00fc7af8a7f044e297c286866d1c9a03a435286a9096629042fc8331158a2a042ed83cd07960d9c1cb908900e6106c22d823c844f0a647af82a70cb6064e33e8719012604c42649063060a2e8c62682470426215c11383b30942064c56142a7807e2a0c409803f14fe0c942fb82a70d4d0c6e33d8cff046a087c2a780ed873a0c1c40d80ed1af50a6618d834d06363d7c14c8a69121a299433585f70d4e1a9441083390a1610dc4f48a130bd213ec45b819685330c6c02a8f5f1c9a0ea43b38298869b19ec10f8cff046a417c40d431b9ebe00fc5418a5f007e143433687670d52220c53f41cb8bc61edc32d85510395077e2f187b720b6077c01643118aa222f2160cf5f007e29c413dcdf3046a1634830881a84df152c2de41f594ca27a48058a668053310c2e58029202507c6333866514a1072e2b885730096120a0d9c3bd14ed06be4f881b31c9a27a20b7c5e107ce0e4c1e4414d89b20b0208fc4d90a06047a096ca4701ee232208ac67b205e1e8460240e9896a3932072c5df085d023628381150d1a11e2038c11501c901862f89120807f023417083df002601842b180f50eb21b5401f807101fa0464551837b21aa03dc07485a71f8229a2074cfc114c901c601f801307be02342b180f505c20184551837b01d100fe00983df011a158c07a87590daa0b840308a47149a257c40a8819145e437459885f71c3e3cbc0fa81f100e2049401f86a50d4e112c226843b0866145419e86b8823f0734045805d17d613a40c640fd9312169c4c140f58026029410f8aa306363522074cf2f130615b41748878811b03d41ef80130ac6434404681310126204c831871909920c1441f81cb048e047c074873504de38e40d7834d08ce18d40d08618811b03d441883df00c203f416980a5048e07bc096814d04f60dec0b7808c84f7362453b414d829a0dec1bf827b02df43a434b87bf1ab10536169824703de07546c483a8825b28bc51c866d0a1a1a9435482250662377480840fd81ea20c41ef801300c20534096897514ae24440f9866d01fa0e0c53b854702de13042b540fd94ae004c4ba8a7901fa))))) (q (q (q (ReplayFast.packedGroup 6 0x91a0d7c713028906962a88099040a086488583e70059067634080e5802e0692043c1af07c2177c37d805d01ca021c40f819d04c2018a07ed0f701f903360668e65006a348a0ecc017134a0c3c009895483a7300c2c28c2883a302c415a90ee83970c9c66b40e383b2038a0e2c5cd1885032639d83d680f3032436b8078837b2b1c34f41b5802e004c0f241b3900e3ff401641af82b6118484341a9833e00220d3c59d0b4210ac56741938bc20a5c6b280850389015e02b82b5073d015e02b84871d9d056681284768203056481488af0201064612c8265038d062600b8013071905e612a829282e3046c257847682c3059413c415f8c1e0afc61b88bc8297005c0f24149911e03dc4d7405980b2241a0a1c0171f85050600b841d13ba25aa07ec0fd12f904f60358d86826f1c0c2d841358bbe1caa014c0292059049e1c984ec802315447f0825d0022018c15440eb802e0d2201fc5e31f2200fc31a84271df60fa42b9860101d6078400b86e281d7091401fc03f024e13a42f18f9101d6333440d40eb807e049c27185e31f2203ac09a8161103504d66d887c9005e196c1398c3f03a6050a075c03f024e138c27485e31f2222dc40d403fa24e178c8168efb1f223dbc3ba880b0aaa19446f9812709d600bc27481451ede15e41bd839916262cb407584b103ea436c78d803e824f178c09a8573024e04d62f18f910caa154473a82110de1049e09b862f0bc63e44213865b1e3204d419581ef058642fc40d88e9024e414c09e88e50e0e0d1c1b8413d8e8206f209bc5e31f2218c409b8697084a13bc230881a826f0fa42a885d306563a1a09ac4df0925016e02d8a0880e30024135404b826218042bf902f026a155c038804b0b3501c61b7807105f104d6300902f026a18d47438242826b1fd43d0404b8ca63aca023c01700bd00a60f180290bca108401c82fb0aa2289a014c0290072011c02184c303c6099c743880e8053196c2f18e31018216040f1804b06023a1c0148634809703042f181e30b022c4c2a8865b0662397c09a85f10c06012c34b863b026e2b240c489b11fe1012e2c08b130096154432d813d04e63fc40a080af035a3d620a0cd1905fe091209ac6310d2e03ec09e4131802e02b2096c0170719032e115803881830024810403983c6004c10e4005800a275c096897f139a00e4477800513ae0f842bf80cb13a500e600289d7018227141f0857f13a606841a28ff3007226ea065c547021e07742b540c187c200144eb857f13a6177c35881910bfe05c479888ef06f624c417e810d1399001630d8723000a223c060808101950306391813511de273408780c1138a31bc1bd81310ad6383c31e8e2c826b186c3918005111e04a61f0805c800b275c4e68129138a0f840b480c10262421c7078c6f0a160dec09a8daf049233cc4e98557000a06d433c814104ba09940b28a0711de18b432f810f135e44e44988f6d15710506843814f132e376c0f38930826b363c2ab8d0313a504c622c88ff137504a61f084fb026a155c2bf806313ae04a40f1813109da193c3298461100e2d5c0ff413582d205c409a86550262383a09ac4fb0bbe0aec148413182d205c44eb80c11caa2da471641298252069c096cff3132e004c49886db1aea053c124829c825323bc16385df11522734087828100de31541bd8013071e24c44d780f71f450276322809d053d046628480f587c2101a065cff30196046428580f5138a14344dd84591ffe383c1e785bb13a9046606086aa8197265c647893109fa3fcc4d080cb0a1604644e28ebb12ae1be42598459029e1aac6ba84f30be217d412483cf1be227543a889af0ef20dfc4e640cb991e24c427e8f3f0db635d44e9814f0492203427789bb16d2195467b86a70f4e27142f889d5039a032c2e990c71db90466285851713760efc7f986a8810313f41f082bd21720ff432a8080821f07cc0098930821b07cc6c440f5818213ec07a89971fe62f843558b690a163bda07ac51d16d2386435340c18be217d42fb89d50e52274a05bc49f0932317a02cc73300b1029612b829481270eac159832880c33304385829280ab1bdc5f68bf30c422f8a01fca47147228bc80880398cd633d200bc013002d00667da86f508a6007462f8440802f006400b8491007e02dc01c403f8032005c01f820d1ede1d3201fc019002e0b4c01c81310126204c26490630e32091c07a8f6b1c7201840d6824b187e035467887950605005e01c87590032030402a80c10d0200e401f8093002e418c38c8bd71f921bcc07a81bf021a12ec7bb40178072024c06080170d02006401f88d3014a2fec7e4845d0219030600c8039018204c42f5820d032e13240d4824700c2414a07ac5b907661ada060c03f018200e40988019014a38e41988a7f0dba0c946ef40c18d1e00e600c80390922030400c80f500ab083402a40f5818200fc0a040c18072006424880c10072379c00c40c1807220c401f801914e2297c06080e90219030616981790de9015685581448073006401c85eb00a608347af83ed0f1e065c0a290bf02524144198805480c311d40a481ad01f6074a02acb31018a1a9a01cc03f003200e4170810f021a015436e8061014a03043fe803f05c21b7406085f700aa19b40868a1d12fa1a9c1a98355023218a446180f501ee04d2087c03909fe) (ReplayFast.packedGroup 6 0x1ac2758b5904b6201c083818482c70ce43f8414780fe055c2f081470caa13ac25285d1175a1e14033806d00d62d640dd8162828f01fc27e9119028e007c2f08157020e049c0b7876f0ba2095c1f2818482df1784033806b0aae1e140b78295052607dc39b8b630476161c5a5416f8aae1e1427e806d00ce095c2e7818509da10a46da81bb169d049e2f0806d00ce01ac5d6816f16b2172c093416f8bc20f942c584af0525051e2f0815b02ae207c0a3802d016e096c3dc90250561051e2f0815b103e055c015828b02dd025e2298f3c811719cc250407f80fe179c7f440858fc60c3c088407f80fe05e40c1806900d6051c03f808b09fa02147f0853501e2117c04b84f2830713f4045806900da01ac0c1819f03962f445de8bcb050e0a1415c8cc1209a0f1405e81931fbd072e034806b086e384c3f6419f8116067c21b81a986721fb20cfc06900d62ef414283531789060e7f0806d00d6374c0c1417980da01ac41c80ab1fc2387441a40ab80d201ac0d4407f80da01ac0bc86950d5a02ac0ab815b00fe067c0ab815b00fe0574045819b1ba6069203fc07f010a207c2e885d704b62d841e441a580d201ac0a340ab82f21ab404580ab034a06de0cd806900d605746e981479c261fe2055c0ab02f213a40bd817f010a196466684eb0792207c62f831d0cee1a2473081468353384c01b40ab82f202ac27486ad010a0f9c0d48887036e0f220ddc017186d06de03f87b902ae0f945d684ae835305ec0c080850cb2096c14285cf005a28dc32b86770ce630dc11f40ab82f21ab4045806900da01ac0d2819b02ba374c42c87f91bb6372c3e980ab108d0696036806b033f20d470e8838833701b4035880303073874400417982fe060432c869f051a0bc4050409790160da45ce403396a22e3c2c38b788017025c005806700d62bf45ae803316a905c6033806b1ef105ae27e84f90eed058e03680671ae62d3a0a1c0170fd504b60098160822f005c647805e8097050c340801700be31f408b810f02c6005c02f86810b5216b4096804b01c9058e34088a10281050e00981430d020c54088814b02b303a40a04143802e05640a185ad00be198c6478681021e3d5c0a54159815a140402f8c8f0d02043c0a58179097622b20a1c013033904ce0a1816312f902de6868296803304cc27c80b70bc20e1463e84bd002e19740ac87cf0f72181400c82cf0796127c53e41599faa02dc1c2875d0f9e02dc2f08c7d1b06197412d87b90bae0f9400c867902e102de05b838508a210645978c7d097a067a078d0c1005902de63e84bd1b06005c05b816b01e205643dd818282b30e1425e80b702d603c40ac84bd02d60e1463e8d83002e1adc12c892f10661ba20acc451083231f46c180171faa1a740cd8cf305720d4412c903f005904ae497847681e320741c280ff0e0902de0788d8310160e1432e812b016e128a095c45108321ea2078cd8318fa05641c284510832069418686b7005a1a7409580f10396066a0d2c3b71b06202c32e84a3229609020c1cca31c6a1cc457d828e82b3360c40581bb0305046e2a8876f0622046c0ac419f88a632641854199802e1382052c5e1014905e600b829a82cb005c46e4163802e2a92040c081033d009e01383ae82c306744c4400d8c1600320a9c867074d05261248c34813b0ce404e4135879e1d42088c11112ea21a409a897312de005c79d8926826b044421f897482231a04087409f9fa6027c545410f802e076a07ac2cd02f100460d2801081b7004c0724037802e004c49b830f132100c6018803716e9035e15b8017132d02a605488ee811308c403a90e2810713fc267853c80fb05244984045802e1baa00dc08918de006c04186b1035213ec349808907c215fc06d807d04ca03d4131804516ee04d4403891307622cb41b68eeb05a1022627d80830112004c00d86b10352043c0ef85e50df61cac06b863503ba3c1a044c013011103d627d85e501e9043e01381fa8113020c358869300360e841ec84e91e06116428f83e109d23a7c33e8c1680fb13ec2f283e101b624b41fe826500fa054a041c4fb0bca022406d8083014e0e84274832e81b717941f0829d036217540b0816312e2054a054c10f1399022604183e109f6179404484e90d3e197c1d040898bca020c1f083dd07b213ec04480a90a3623a41c540a98036020c1f084fb0bca0f7404484e5155607ac35a83d9136e343c5854089906e1bc2041c5e50f16179437d864f1b9a006c27d85e50e56035c5dc401b81b6006c27d819901060ff40548089153e0ca454386348113006c27d85e5017e066404483fd002e0d3c2738b2e81b7006c0cc808901b605942f2825909ce00b206dcdc52182201a00dc0a909f613a41ec801b05a622cc195832f15f6020c0f1401b87c202a427283dd07b213a427d85e5004e006c59688b3065e2bec54f8083052e3f3c5dc80db0d6222cc00d8027165a1a4c39f8fef1dd619f42b78111036d02a605484fb09da117c0cc8089116e09fa0ccc5e50df502a627d88b7034217941d083d907ba02a40cc8163153e079410a828283cb2cbc01683270406221a0f1c5e505260a5c7e782591691066627d81a107420f7445b832f04b21bbc01640df897e219a068c66d0a1a111425a88111d1a40ec35286a90332034420a82ad01be12320eec245080a)) (q (ReplayFast.packedGroup 6 0x21618380ac8103012c099407f899201fc86b88e880ff438409740239fc2008a035c21300d501c653485a714bd001600289d480b709a402d406d93ee07cc4a0403f869200fc80c406b840e0512005c00b01a101a6005825080cf17d42fb80b500c343140c44057919e17d44664029805e0574004855100520cba02ac27d07de16fa015c95110fe01d4471400b802e00ac005831500261eca015c3130015008e12e81a10235002e005802b0046004c3cb40238056002c00b830f0f31002e033806b1bda0154009800b0eca005c1878023087e1f9a02ac691004500ae02a8bfd005500ce12e85e11c52377427183311d621752015c0550056002c0368067006606843b980571b9e1e3202bc00b005606843b980110f06008c32c806d00ce1ab479b8e5102d5015601585e10046002c02a81a10022015c3fd882f0efe01a4036806707f205d41bd837f01e608240ec405789ee3ea202ac02b0bc2008c0058e150ee200dc35784f7014e1ed403480671bd61fbc0ba80f31c9d00ce005806900d6384c3b8402b8046002c015803300aa3dd441a84f71f52004c05040559ba62ff43b940338046002c02a878910b2446427b803280ab01540118057001601a4036806700d6018488c85e709ee13e43bf81d91bd6372c7c48111105e085c3c2406180da01ac41c84f71b960eb442340578d5a1abc41c40558046002c02a86ad0b310156005805517fa1dec3c685e70871015634580228057008c27d800b0bda3ea4782802b1eea1e24019cbfd106900ae00585aa8047002c3c8806900ce05d45fe80f3107a3b2c40c80131bd61f6200fc4fd0cbe057472480ef0202096440380f11b9a167c789400b8016050c005830f00261f62005c691191e005c00f800b0012020404280a11fd2008c3ce8dd30f55008e0508fe900ce01ac6f687e7061e1f4a00fc017003e002c034806d00ce01ac1a48e150f361f6c19d8bc918122db40c080230ff20b1c60982af1299008e32c806d00d61ab42498e530fe6372c3fb401f8026005c00f850b00461ed436487b28047005c034806b061e00cc19187da803f01ac011801f0056005c1a487db06763032015c01f00d6008c19c80eb1819007e02a801f00ae00ac011817b00d6005c1a48bdb069201ac2658c0b0a4e02aa02bc02300ce01ac02a80eb16a5015619d801700670ce43ed402b815601a4035850d1c261fc2011c01f0016196403387a1038a3ec401180710176056c27587ad0cea19dc339813921121e14015803300aa1a8c5a6858716d501565b88b7b1666122460a402b801601c413681eb09fa02c4060806d00d617bc0bf80031012083c2bb81711b9602da011c01f0016008c01585c7038a173c4cf895b02f63ec41ac402b801607142e38023133e007c7d8806716de2e3c5c1808b0c3a2e32011c5c7001607144cf802b0b9e007c32c80ab09d6195c33a8673004617dc3c2402b803e00ac33a85cf0cb22312015c00b0156171c01581c50cb2019c5c385250a522e2c5a3817d0d3e2024275868900463a8c81187608057002c05585cf0b8e07143d08659030205ec4cf869f12b6008c02a85290a4e30bc3448c3303721e1484481d280471434413401f8016007c0e2800b003e1e84034802300e209b405f802b03d63a6444987852112015c0308cab00d22f34055850d02c5018665587a100d201842c386a31761018665580690d462f1a02bcbd91766161c5e74023803e173c2e3800b00d2019c0118b3b17aa267c0d2895b178a187c5e94023803e173c2e3800b00ae02ac01186310349015e35680ab034a008e21b8df503ae1e7200fc06900d62efc00f8bc3177a008c32c80ab002615f4034806b0a522ebc0508186804701a403586ad1782187400b808b06922eda00fc06900d62efc005842706ee007c3568bbd0046425c30a8bb7056a022c5da86231781008e35686950afa01a403580ab12b614a45da8baf01aa008c5e08bb70c46022a00fc57d00161964034806b003e170c0c38baf015614a45de401f884e15f4034806b177a02ac2948baf01aa061c1ff8091003e0fa2005c07f00d2019c03584fd001605742618fe1086a063459a825904aa015c29a8b1d020e0f8c630405789fa05740c683d91639002e005807f014a018402b85ed0231018627e8109031d015e27e911900ae17b40ab8061012e0f74319409780da019c5b68097170102960058129001602dc03f80a4816f01a403587f71bb602d2052c4fd2232015c2f68f99014a055c030806d00ce01ac05b8b710bea372c42340b789fa4464036806b1c3a022a052c4fd00d2019c0358435166a0f842c59047167a2cdc04bc6a30d42025c2fa808a812f3fec3fb400b89fa446403f806900ce01ac055800b166a411c59b808b035201a403384371675002e27e9119015601fc036806700d6055c04b8b5919822db4005819b1ba6022e19c87f8801701b4055809700fe019c0ab806b16b233045b683551686368c05b808b0015025e27e911909d2002c0db408b89d2019c036806b00fe2d6412b84fd12420612005c0b708b219d40ad8157012e13f488c807f0cb205a40338fff07ce022c1af8127014a095c5af84a122760004265800a816f051c489808b816602c40ad807f02de3fac1f385e109fa446432c8185020e0f2405b825b0f7212bc045829482df01fc27e806d00ce) (ReplayFast.packedGroup 6 0x179c07a83aa803f04cc2f38bdf02660cc400f902f031219ac35486a70a1617c46f1855d006622dc382401f8036007c0f780a51bce024e04880451ed2052a00fc01f0266006c2f38017012604aa099c2d304ba02946f380910a92092405283f70b7904c67da84d309f2114c42082f7070a0dac13f40cf861e02ea052c017014a033a05ac0530311029618780130169011e02380a4809f011c0274005808e0012036c04700d903e602380f88057011c015407d808e01f202bc04700ad02a602380a881af011c06b412f808e4022094c04721e9049e023849c818f011c0634121808e3fca08fc0470fa904760238a688237011c4dd4119808e27a208bc04714ad0426023896a8203011c4d040fb808e23da078c04712a103be0238a1281d7011c51240e3808e227a070c04710d50356023894081a7011c49840d1808e257a067c04713a9033602389ae8197011c48840c5808e29ea061c0471389030602389fc8177011c4cb40b7808e23ba058c047112d02be023890c815b011c47140ab808e21fa053c04711690286023888e813f011c4554095838e2274048406b97ee0dec0134061808e27542fa89d6806b00d40b0405f864e3ec2026c0cb0241012e2ab80b10176098c1054047802e02b4023868101221544026858106f617743918061035e07bc025809f00be0c4c0cc404b809a012c053405f802e02b40238681012206bc2ee805f043604ea02fc681002e011c048804b015a15442ee87230b02065c03587b700c20dec1c380fb007e03943c9810f09fa04d40d9404b802e02b402386810f1e0242023c01700be323c00b804700be012c3408f85039a13642b1819d07aa16b420681b5023e136c2338140810f096c0d840478156012c0238095014206740e685ad07aa021c079824c8157045c053c017161102861718087009502560238f850095021e34081cd081a3e140da812d0b5a021c030837f0ace190c4368228810f005c26c80ad0142021c04a40a1808e012c26c80a0807f3dbc014803e814b005c3e140a1802e147404a4097839a136404b801709b2025204bc5170a7502560e6837917e1007e27e815d1c92385c5fa87c104aa007c28c81cf1fca0d0a048c0130265001e00383a48117001c3eb4089800e242a040c007054901fe003849480f7001c2d24079800e448a034c0071c6101960038e9e80c7001c34f40618d0201460098044806b17d405a40318be217dc030402781ee0bac0f78e41004e08e200ac5e321560bec45483910aa2047400a40218abe0994031400f9456001e003800f21f9001e0078245001e091c00b81e1000e193432c8699186e41fc155839b0ba602b403f8068800f019454d800f21e20084138808100ca2bcc0188af90b2e2ba41e3857b1a2a1b0c362872d0da2423c3aa8aef06ba001c872807b156100c615086210592014438e4021845e0204032869b0cb61a4c32c865d0d32197c04580210b2e2bcc57c82a1082a188401a8ad11eda070c11b803115ca2ac420581bd161e0fcc03c819d011100d601a86590cbe18840b082a10cb619745878dbf03e61b345418a3f0e8a198c7ab80d28043003c04590f1045e0204032857b0cb6197c5798ae908920f1c20885f11eda36e456880351b7e1b0c362872d0d7a423c57790e501222b5401080cd196207e2045c06515350206032800f15b90196040800f00ca2b6c30e8adf0b2e022a048c5cd0d69022e007806515262b6c1e38ad70822033c2bd916d1a2a0d7400383650d8a2b6436890e5154e01ee007865b0cba197c11782471eda44ec13883eb00f501962bd800f0cb6197432f808b21e2024430f862315ea165c57383c7045e091c7b6827100ca1b0c362872d0da2423c576836921ca44ec3a98aac8123022c2bd865f00ca067409b86ca81172a5c3118080810b169c0c4407f8c9a196434c8c370ba60312038c1310189013e4fe85f513f5003e34d864f009e003c211842909d9003e007813100e2013a007c04f001e01c6038864d0d3243b2038c64d0c96193c1f2848a801f0214259804f0d26196434c800f084e18c422483c700fe03141bd90e5011617cc54e8af515d62acc223844504a5003e04284b3001e013c05980bf0cb61964048849b085a0b641e3844904e20dec0c480950be6022c2228070812b112454d8af315f22bbc57488bf0b0e1b0c5698711047606ec56880e315a9024634d864f09d9022e23485f2810b013c20483cb0d36193c070404f8c9a192c34c804f0b221364592808b0122268c6cd837d1a660212048c04f09b21a6c34980908117013c26c8b250b221a6c349808b01230b2c0e49001225d022e326864b0cb21a644d182d91b3602541be8d330db2074404540699fe62b8a027c069009d020632c865f01c901a60078090809f196432d865f0102025c32c800f0a422a64027801716d220cc5708ff30652305c36c8e6115e2030c56588bf03461b1c03486a4812f005c05780bb0d36193c04b8aff104a13ba04bc00f0122196c32c865f012e0504099804b19ee3fcc1ba83551599025e32c865f021d024632c865f021e196432f850d0281003e838800e81170c1c1948ff3018a2b8a03fc6590c1e031457c400f8116024432c865f002e062403f864d0d3203942fb8af9056a003c0af8ced0861024632c865f031201fc2d380e48117196c32c865f0265))) (q (q (ReplayFast.packedGroup 6 0x354677814f00660ccc22184ef0a1601b2019c0d100520354677814f187209247d08f3b0be206242ab87790bb202441e78076805300342ee8002804b0284061807d00de375200ec07f0052003200dc07104dd00360018025001a044c177400d80fe007400680090bb61a74012801b02ba023412781bf021e050428688110a621f2c21b805a803b01fc00680090bb61a7400d8091010205740468065003a1164279804b0b86381a012c07f001a002401980730006009400d815d065e171461580388067009403f8003003633fc1da80331c2e00e6367892f00be2c4476e403386521f441d5402580fe009401c8e48804b003403f8009004a176c001402580fe0bb40c4800d00360204048809301ca2c1c01280328097062402582c7160e02140f9806680970584093810c804b0b1c042862a8037003400d401d82ba08cc47c804d065d0036006807b0039003600e8c8f012201fc0e38069010210340da8063004a012c2ab800d039e04e4048807f038e3e842f8838080ef0dfc114886f07f100960b0818901fa164a00ec01d0a060574001823311f20cac19782b90b8e2dfc279851908c201dc083802c803b024403f80250966000c34a815d0a060cac197877d0572007464d808f031a42140e7408180fe004c07a407b8d2a01fc2ef809480c7005c03180810d2a000a031c1f308c60c3c080837f03aa04340c4809720e203e2001c15d09fa018c075807b000623e4119808908c20cac197802d057219a2044c4fd046623e427785370171019632a896709e5000e03f80030caa1944032400381d613f403f800309e60cbc636807f0d6a092432980690ae6069c044400381d601ec27e806300fe000c27781550a6e063419780a318e62bec195400381d601ec27e807f08be0cbc636877d07d2097c0c88c73039e02440c680030aed01ee03484fd00fe02f428c84ef16fe19541f28423084e0cbc60b8c6d0efa092403d8573011103ae27e807f0012040c07583e516fe13cc216810482072c1419740eb89fa01fc004823311f22c7405cc24f031600b2049c0c5019604440f98b06811b141c0ae845309e623e404683e7020501460288fa1020101fe04b807e8113029404880711dd101fe00d815d00fe13f40ae86b300c60cac04984fd02ba392412c8289031a063c81b81ad01122dfc2798d5708be118405c4089814a0f3c50881890cf6022473a83e9199a02e60838c60812713f40ae825d01160cb400f86b280ff007c195401b80fe006c359408383de21ec054406f816e01d4080406d9902034a033c90f02c101462fa80ea806b02442a4856b1d4a01b2015c00f015a02ac028806f0056024c0b082c704fa092408f9067037e005c069816101e23cfc7d081890be200d42ab80670ef2176434a8091079e020c0948a8a812702e408f8092817301440df854081270d6c00b82c301a60fdc7d0406f80de04e4043c1611f423cec2f880b880df0534028c0ab0222021c06a805101262e94037812f025a179427d840707c20e82097c1110156003c0e0812f0159024e0558111001e02b43e280f080a3053c04380d5015604440e0800f015a024c3b584fb01a213c427783e1088601441d0846b02c205b4833889b1bd904be833811f802e032619d80d28133215409c4093801e02ac08881c1029e03c4015876b0126116427a83cf1c1a0fe2049c111021203244084087815604440e0800f015a047c18c833913da419c1ad80170212039416280d30cde30e416f8c811f4233bc7608249025e09d438d85110a2617c409e814f02a2176c0a2809d02ee1de4078864901223b7c22c84f5079e0d8c545405188b2114c0644023991a054a007c08702c2003c0958050801f003c011808702c2179c06a80930222057c19c80910d520514286809d0212006409481430ad5024e043849102c1003e043816101aa179c052800f004602442a4809302be192416f81388127021c0b08339022233dc08480990bce008c048863f0c8e1aa4190831f0a16053c12485b71d2e1dac07881291f6e024a043c61b010e00d404cc0171f42034a043c1370bc2021c04c80d502c6021c09b8099027504de0c485f7026e3a3a043c15b0342021c0f480d5100e432470780d30a16001c681818882c700c41248c390271057e337813882b7186c2f885f7017300d439481888133186c05c809909f2114c00c81090cda23fc08884cd17320bdc1c28f73165d026630d80b901e2008c04880d102520264052815f0d3a008c04885491dd232c47b4815b04920f3c0f781091b4a0ff46d98111059610dc866828e82bf03c40688099014a008c04881290c3602e40af84a7022210dc7748f690bf60fea0afc5490212056e33681348133186c05c8099094e042409b8890817317c405c80348047379c0b0805302b617ac30d8023014a23f40c4415b81aa379c0b08fe70169055e3358188828f379c04841458a161434151810880a3379c04880a50036014409880d11ed2050e0f78c8a827703548648139802e034a09bc3310672377406a4099826e186c04c41378aae377449f81888133178404c86b300c6138c7144135a15a396c3d34133861e0662095c01f1bb903860e080e081f70c3c08040f5808e02b2020c2dd05b602ea019c0f103e603ea00fc0330262007a019c017003e3ed449780331fc2131c02040338266) (ReplayFast.packedGroup 6 0x4742858085000e0042007c00b0122007c0008453001a00dc060906917320dec1c28daf031200a40ca80070176004c187800e8053105c000400b803e000427c80190a461acc005811911fe022c027400b8a46024400f800108a613e4006801913da002c75980630446050410181ec804f02742b3401d803a00b2012c66d105a1aa200dc4cf20d22134079837b00350086000801916d2016a00ec01706320d240908001003200540a08b69003a133c010850b0ed636c402c40218002005c090801912ad00760008019028233d4087401598f60002008c00100321b2408d400d9f6a0002005c189000200640778117023a10dc0428124801313e40b340058196143405740038096030a000c00901b6000c00582e3036a0034000801f061e01ac06b4001801a000c00582e3000216d400b830f026603d41638347000a0402006c00b0002003400b830f05d20b9403380a8801b002c17180030266002c00f80010bc206d407b830f002e048405d8d75049200c4012400b8026000c02f40018012000c00681b50002002c05285f51f4200ec00183390d56142c009802a8017029400885f5001603dc00b802480230294058805701c60ce436d85bb0d56053c27d83cf00c900060528009001a005400980090022029400e8091000231dc0a0401d8026000c0da8009002200041a5803500bd00360da80a50bea003400e8fa10075007600480a50022000400e87a7002e2da200ec0130006017c00480110006011c0768132801b02942fa83390f4e16ec35586410cda0f3c2859027029e13d422c80130281000e00b8009001a0b8c072801d001a000c03d807f00022da401480a5010217d4163830f02020154353824902ba05ca00ec00d05c6052c004800d05c603940068041003a0484010830f016e3a94002801d001a01040908021061e02dc7529027029e029427e8101004e2da4080845909de13cc28b83cf0186010c3a840278d4e17c42fb8d75031209242ab87790bb202441e7837f07ea1da2010c12100120074006830f0042040404b86b300f1008602684fd1fce06240298091012e0dfc359808b00c200f41748024803b033c006cc8f01a613f40048161010e00cc078400980260034004811100be13f400e80d513da042400b80d310aa00e40344009802e00240098021004e0c3c03e82b68013004c01082dd063200bc0048017024203d40378ea501220294391803e804f008418c8121005e07bc187802701510086017800d00260084000814b006b05640b2402f803e008400482dd0bce0c7c1248de717ca02440f7856b013a00f2006c01302960024009806d001a035419c800f0d6200bc01a850b07a600aa006c00f005e0034000802b0212142c336805b0d520cc431b86d480df07cc7ed856b014a176c04e406d80da00240098339012e1b6c0a7806b08da110c31f84f71efa13ba036c0970012004c1878017033202ec06e801f0002046a005c01702410026009814b00da0dec0048013003a03547c28e0b022204241a0800a801301b400980091f2e01141bf81468013004c036800900da025c0b2400981ea148c004837b00de07bc0f984d1012101be18780d708ca005c173812101760c7c7528249014a176c04e902f02ae41e2036c1b501b20dec009806d00de382c03880e9014d01c607b8def028101be055802b0382142c1e0852e80db004c087406b81ee04ca034c50b1019018e22984f909a61f942398385013501461ca87cc80870dec1bf8581012100ee00b80ba805b0354010c017019d0026014807f0011007e009801109220084087807f001e007c016809f061e02840058c9d014d00b60e0800f003e052c6f0822080430044098812b0023005c0318051125e01fc008803b04ba1784048806918e211dc0f7804300420eec0168e29027e039c0c482ef001e2c1c091406980c60d84028406380a200ec12e879506ae20ca028cddd0077005c05280db0076006400880910a922da409a403b802e036c0088091014a152403f85f5215a0924009800f1f8a1db407b802506620cb40a783550441009674786a7031218fc5b482f508d9004600880a511fa02d200ac01700a1000600080030052002426287388003000400a86ed000200540178091002e018c171801901f60c3c03e80cd01520dfc00dc2eb0c8a15aa00ac01700c60b8c00c801b004a006403182e3002e000400d807d002a0334054899b09823e8a013cf6f1be60294753818880370c3c0314001800201340314001802e018c023801900c60b8c00d810f1f8a0c3c03e80cd058e009c3d2806f050213141728000804f0064066809101522c1c7d182f50311000617182eb03e60244022803b00ea279c0138001037e11d489c401b9f8a148c00d82db05c6052c07b80688037186c171807d058e07044ec835b029e0cc40128dd500d60bac0f780a904ee020c7b7801a80d70b940a4832c80d30bac0f781f3012201ac855804480cf3dbc0f782ea80cb142c27840638026017e015850b013100f674080a4803300f400c84bd1cb9006606f818918fa005c06f80130cd6016c27c80df00320244480837b021a011a02dc0c91efa00aa00dc18900360292026c2e301c9012e61c90c9049200c201ac0ad19021aa406986410cd6062401a8115014900ce0198c79014900e60a7815d19de0352019c2f30052)) (q (ReplayFast.packedGroup 3 0x13e402880150052001400f80030bce000422984f9001a0064269841900c61f9423980ff070a002458d87b904b618040fb801c800b000420b800108a6001c048800d0002006400b801501ea00840878141008a07cc0998cf706a60d1a001c00d0122000c014800b000a005c00a80e50dd60084163840f1f89001600680010032032c063800501c214c2005c0030052000422980078122000400b801501ea00840f9801a8007003c005800100320ce40038117018a19b47f386a70f4e06242f880a51856178400140078002114c759800108a62e641c2837b099a41a419c801f001a024400c81950bc2009c1d180250ed6) (q (ReplayFast.packedGroup 1 0x10fc347800109ba21a464383cb0ca20f341ed908906ce02fc05980bd05a2008c16c90bf00ba353c02481aa8007042c1ed80b3017a008a000c00108a6) (ReplayFast.packedGroup 0 0x2e0014000889909aa006400140058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31672 : (runProg 6 (evenMask 217) (s31672,get4 s31672 0) p31672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h84 h89 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31672 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),Z5710,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1971 u104 104),(R (R Z7625 u104 104) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2852⟩,⟨⟨Z288,Z4952,Z288,Z288⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5858,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2196,Z3071⟩,⟨⟨Z472,Z5273,Z472,Z472⟩,⟨Z1386,(R Z6756 u68 68),Z1386,Z1386⟩,(R u126 Z2388 126),Z3491⟩,⟨⟨Z687,Z5409,Z687,Z687⟩,⟨(R Z1734 u36 36),Z7026,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2620,Z4098⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5745,Z935,Z935⟩,⟨(R u7 Z1997 7),Z7791,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2888⟩,⟨⟨(R u7 Z309 7),Z5012,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z6034,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2233,(R u63 Z3229 63)⟩,⟨⟨(R Z517 u12 12),Z5316,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6893,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2452 u127 127),Z3551⟩,⟨⟨(R u7 Z720 7),Z5462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z7246 u116 116),Z1758,Z1758⟩,(R Z2663 u116 116),Z4227⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5777,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R Z2055 u36 36),(R u57 Z2941 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5044,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1175 71),Z6142,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u76 Z2272 76),Z3326⟩,⟨⟨(R u76 Z585 76),Z5338,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1566 63),Z6937,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2505 u104 104),Z3689⟩,⟨⟨(R u32 Z774 32),Z5490,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1846 100),(R Z7341 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4286⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4922,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1062,Z5807,Z1062,Z1062⟩,(R u121 (R u109 Z2128 109) 121),Z3018⟩,⟨⟨(R u1 Z395 1),Z5204,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1256,Z6590,Z1256,Z1256⟩,(R u109 Z2326 109),Z3388⟩,⟨⟨(R u109 Z638 109),Z5383,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1666 1),(R Z6980 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2556,Z3899⟩,⟨⟨(R u65 Z840 65),Z5549,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1905 109),Z7441,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2807 126),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z901 84),Z5715,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1975,Z7654,Z1975,Z1975⟩,Z2858⟩,⟨⟨Z292,Z4960,Z292,Z292⟩,⟨Z1112,Z5869,Z1112,Z1112⟩,Z2207,Z3103⟩,⟨⟨(R u76 Z478 76),Z5279,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6823 u68 68),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u126 Z2394 126),Z3501⟩,⟨⟨(R Z699 u94 94),Z5415,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,Z7031,Z1743,Z1743⟩,(R Z2634 u179 179),Z4107⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5756,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2021 71),(R Z7826 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z5017,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z6066,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2237,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z522 76),Z5321,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6897,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2463,Z3613⟩,⟨⟨(R u71 Z733 71),Z5468,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u36 36),Z7262,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2668,Z4239⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5783,Z1023,Z1023⟩,(R u57 Z2093 57),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z338 7),Z5049,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z6166,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u100 (R u76 Z2277 76) 100),Z3355⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5367,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6957 u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨(R u76 Z791 76),Z5495,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z7364,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,Z2757,Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4933,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u69 69),Z5814,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),Z5216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1302 28),(R Z6646 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u109 Z2336 109),Z3425⟩,⟨⟨Z652,Z5387,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6991,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z3959⟩,⟨⟨(R u65 Z853 65),Z5557,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u69 69),Z7457,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 Z2815 126),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z5721,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1984 7),Z7675,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2873 u127 127)⟩,⟨⟨(R Z296 u69 69),Z4972,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1124 u94 94),(R Z5978 u68 68),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2214 u171 171),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u76 Z482 76),Z5296,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1398 28),Z6884,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u63 Z2409 63),Z3517⟩,⟨⟨(R Z704 u94 94),Z5424,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1750 100),(R Z7036 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2655,Z4115⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4655,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z5768,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2032,(R (R Z7846 u104 104) u116 116),Z2032,Z2032⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u71 Z321 71),Z5024,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z6094 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2241,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z529 76),Z5325,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1553,Z6905,Z1553,Z1553⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3645⟩,⟨⟨(R u71 Z742 71),Z5474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1792 100),Z7323,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2691 u20 20) u36 36),Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4699,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5797,Z1046,Z1046⟩,(R u121 Z2112 121),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),Z5193,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R Z6394 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u100 Z2282 100),Z3373⟩,⟨⟨Z605,Z5371,Z605,Z605⟩,⟨(R Z1605 u127 127),Z6968,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2538 121),Z3799⟩,⟨⟨(R u76 Z802 76),Z5500,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1877,(R Z7383 u104 104),Z1877,Z1877⟩,(R Z2766 u125 125),Z4302⟩⟩,⟨⟨⟨Z262,Z4942,Z262,Z262⟩,⟨Z1076,Z5841,Z1076,Z1076⟩,Z2171,(R u57 Z3032 57)⟩,⟨⟨(R Z436 u89 89),Z5261,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6678 u104 104),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R u109 Z2345 109) u125 125),Z3441⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5399,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z7008,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2607 u116 116),Z4067⟩,⟨⟨Z873,Z5570,Z873,Z873⟩,⟨Z1931,Z7483,Z1931,Z1931⟩,Z2825,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4583,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5738,Z909,Z909⟩,⟨(R u7 Z1992 7),Z7778,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z304 7),Z5006,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z6018 u68 68),Z1129,Z1129⟩,Z2226,(R u126 Z3204 126)⟩,⟨⟨Z491,Z5305,Z491,Z491⟩,⟨Z1447,Z6888,Z1447,Z1447⟩,(R u109 Z2429 109),Z3545⟩,⟨⟨(R u7 Z713 7),Z5454,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1754 100),Z7112,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2659,Z4195⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5772,Z969,Z969⟩,Z2045,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u71 Z329 71),Z5038,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z6114,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2248,Z3319⟩,⟨⟨Z545,Z5334,Z545,Z545⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6926,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2501 u104 104),Z3661⟩,⟨⟨(R u71 Z749 71),Z5478,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1797 100),Z7336,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2738,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4711,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5802,Z1054,Z1054⟩,(R u121 (R u109 Z2121 109) 121),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z368 71),Z5199,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),Z6510,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u100 (R u76 Z2286 76) 100),Z3382⟩,⟨⟨Z631,Z5377,Z631,Z631⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6976,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2547 121),Z3825⟩,⟨⟨(R u1 Z817 1),Z5544,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1899 109),Z7396,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R Z2771 u125 125),Z4307⟩⟩,⟨⟨⟨Z269,Z4947,Z269,Z269⟩,⟨Z1088,Z5848,Z1088,Z1088⟩,Z2187,(R u121 Z3058 121)⟩,⟨⟨(R Z462 u12 12),Z5268,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1349 28),(R Z6710 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u109 Z2380 109) 126),Z3449⟩,⟨⟨Z679,Z5404,Z679,Z679⟩,⟨Z1706,Z7019,Z1706,Z1706⟩,(R Z2612 u116 116),Z4086⟩,⟨⟨(R Z887 u20 20),Z5579,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7520 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u63 Z2836 63),Z4411⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z5711,Z895,Z895⟩,⟨(R Z1972 u104 104),(R Z7626 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2854⟩,⟨⟨Z289,Z4956,Z289,Z289⟩,⟨Z1103,Z5860,Z1103,Z1103⟩,Z2198,(R u28 Z3080 28)⟩,⟨⟨Z473,Z5274,Z473,Z473⟩,⟨Z1387,(R Z6757 u68 68),Z1387,Z1387⟩,(R u126 Z2390 126),Z3495⟩,⟨⟨Z689,Z5410,Z689,Z689⟩,⟨(R u100 Z1739 100),(R Z7028 u104 104),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2621,Z4099⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4606,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),Z5748,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2016 71),(R Z7818 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2897⟩,⟨⟨(R u7 Z310 7),Z5014,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z6042,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2234,(R u63 Z3231 63)⟩,⟨⟨(R Z518 u12 12),Z5317,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6894,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2454,Z3559⟩,⟨⟨(R u7 Z722 7),Z5464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z7258,Z1763,Z1763⟩,(R Z2664 u116 116),Z4231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5779,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,Z2083,(R u57 Z2945 57)⟩,⟨⟨Z334,Z5045,Z334,Z334⟩,⟨Z1182,(R Z6150 u104 104),Z1182,Z1182⟩,(R u100 Z2273 100),Z3351⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z5363,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z1590,Z6940,Z1590,Z1590⟩,(R Z2506 u104 104),Z3691⟩,⟨⟨(R Z780 u12 12),Z5491,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z7342,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2748,Z4287⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4926,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1064,Z5808,Z1064,Z1064⟩,Z2136,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z398 1),Z5206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z6598,Z1288,Z1288⟩,(R u109 Z2330 109),Z3390⟩,⟨⟨(R u109 Z641 109),Z5384,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1668 1),Z6981,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2560,Z3911⟩,⟨⟨(R u65 Z843 65),Z5553,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u109 Z1908 109),(R Z7442 u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z2809 126),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4567,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z902 84),Z5718,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1976 u104 104),Z7656,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2863⟩,⟨⟨Z293,Z4961,Z293,Z293⟩,⟨Z1114,(R Z5954 u68 68),Z1114,Z1114⟩,(R Z2210 u171 171),(R Z3118 u116 116)⟩,⟨⟨(R u76 Z479 76),Z5281,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z6866 u68 68),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2401,Z3503⟩,⟨⟨(R Z701 u94 94),Z5420,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1744,Z7033,Z1744,Z1744⟩,(R Z2635 u179 179),Z4110⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5757,Z943,Z943⟩,⟨(R u71 Z2022 71),Z7827,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z317 7),Z5019,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z6074,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2238,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z523 76),Z5322,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6898,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2472,Z3632⟩,⟨⟨(R u71 Z736 71),Z5469,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1789 u36 36),(R (R Z7285 u104 104) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2671,Z4243⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4694,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5784,Z1027,Z1027⟩,(R u57 Z2097 57),(R u121 Z2949 121)⟩,⟨⟨(R u7 Z339 7),Z5051,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z6222,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u76 Z2278 76),Z3357⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5368,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6959,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u57 Z2518 57),Z3793⟩,⟨⟨(R u76 Z795 76),Z5496,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R Z7365 u104 104),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,Z2758,Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u69 69),Z5838,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z424 65),Z5217,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6650,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R u109 Z2339 109),Z3427⟩,⟨⟨Z654,Z5388,Z654,Z654⟩,⟨(R u65 Z1694 65),Z7002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4058⟩,⟨⟨(R u65 Z856 65),Z5566,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z7458,Z1924,Z1924⟩,(R u126 Z2816 126),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4578,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5723,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1986 7),Z7699,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2874⟩,⟨⟨(R Z297 u69 69),Z4973,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1126 u94 94),(R Z5986 u68 68),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2220,(R u126 Z3200 126)⟩,⟨⟨Z483,Z5298,Z483,Z483⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6885,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u63 Z2411 63),Z3519⟩,⟨⟨Z705,Z5425,Z705,Z705⟩,⟨(R u100 Z1751 100),Z7069,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2656,Z4189⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4658,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z5769,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2033,(R (R Z7848 u104 104) u116 116),Z2033,Z2033⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z322 71),Z5025,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z6098,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2242,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z531,Z5329,Z531,Z531⟩,⟨(R u32 Z1554 32),Z6916,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3647⟩,⟨⟨(R u71 Z745 71),Z5475,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1793 100),Z7329,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2692 u20 20) u36 36),Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4702,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5798,Z1049,Z1049⟩,(R u121 (R u109 Z2115 109) 121),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),Z5194,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),(R Z6442 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u100 (R u76 Z2283 76) 100),Z3375⟩,⟨⟨(R Z625 u45 45),Z5373,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6973,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u121 Z2541 121),Z3800⟩,⟨⟨(R Z808 u96 96),Z5501,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1893 u45 45),(R (R Z7390 u104 104) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2767 u125 125),Z4303⟩⟩,⟨⟨⟨Z265,Z4943,Z265,Z265⟩,⟨Z1077,Z5843,Z1077,Z1077⟩,Z2183,(R u121 Z3046 121)⟩,⟨⟨Z440,Z5263,Z440,Z440⟩,⟨Z1341,(R (R Z6682 u104 104) u116 116),Z1341,Z1341⟩,(R (R u109 Z2346 109) u125 125),Z3443⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5400,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z7010,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2608 u116 116),Z4079⟩,⟨⟨Z882,Z5572,Z882,Z882⟩,⟨Z1937,(R Z7488 u116 116),Z1937,Z1937⟩,Z2826,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,Z5739,Z910,Z910⟩,⟨(R u7 Z1993 7),Z7779,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2878⟩,⟨⟨(R u7 Z305 7),Z5007,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z6022 u68 68) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2228,(R u126 Z3205 126)⟩,⟨⟨Z493,Z5308,Z493,Z493⟩,⟨Z1458,Z6889,Z1458,Z1458⟩,(R u109 Z2431 109),Z3546⟩,⟨⟨(R u7 Z714 7),Z5458,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z7158 u104 104),Z1755,Z1755⟩,(R Z2660 u116 116),Z4199⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5774,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2046,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u71 Z330 71),Z5040,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z6118,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3322⟩,⟨⟨(R u76 Z573 76),Z5335,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z6927 u104 104),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R Z2502 u104 104),Z3663⟩,⟨⟨(R u71 Z751 71),Z5479,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1799 100),Z7337,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4275⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4714,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5803,Z1056,Z1056⟩,(R u121 Z2123 121),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5201,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u57 Z1239 57),(R Z6514 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u76 Z2287 76),Z3384⟩,⟨⟨(R u109 Z632 109),Z5378,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6977 u104 104),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨(R u1 Z819 1),Z5545,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1900,Z7425,Z1900,Z1900⟩,(R u126 Z2800 126),Z4315⟩⟩,⟨⟨⟨Z270,Z4948,Z270,Z270⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5850,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2188,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z467 76),Z5270,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R Z6713 u68 68),Z1358,Z1358⟩,(R u126 (R u109 Z2382 109) 126),Z3470⟩,⟨⟨Z680,Z5405,Z680,Z680⟩,⟨Z1712,Z7021,Z1712,Z1712⟩,Z2613,Z4087⟩,⟨⟨(R Z888 u20 20),Z5582,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7598,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u63 Z2839 63),Z4527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4554,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5712,Z897,Z897⟩,⟨(R Z1973 u104 104),Z7627,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2855⟩,⟨⟨Z290,Z4957,Z290,Z290⟩,⟨Z1105,Z5864,Z1105,Z1105⟩,Z2200,(R u28 Z3091 28)⟩,⟨⟨Z476,Z5275,Z476,Z476⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6761 u68 68),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u126 Z2391 126),Z3498⟩,⟨⟨Z691,Z5412,Z691,Z691⟩,⟨(R u100 Z1740 100),(R (R Z7029 u104 104) u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2623,Z4103⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5750,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2018 71),Z7820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z5015,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z6050,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2235,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z519,Z5318,Z519,Z519⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6895,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2459,Z3581⟩,⟨⟨(R u7 Z723 7),Z5466,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z7259,Z1765,Z1765⟩,Z2665,Z4233⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4682,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5780,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,(R u57 Z2086 57),(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),Z5047,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1196 32),Z6158,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u76 Z2275 76),Z3352⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5364,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1591,(R Z6944 u116 116),Z1591,Z1591⟩,Z2507,Z3696⟩,⟨⟨(R u76 Z785 76),Z5492,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R Z7348 u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,Z2749,Z4290⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4931,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1067,Z5809,Z1067,Z1067⟩,Z2145,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z415 65),Z5208,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1290 28),(R Z6622 u116 116),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u109 Z2332 109),Z3413⟩,⟨⟨(R u109 Z644 109),Z5385,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),Z6986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2576,Z3935⟩,⟨⟨(R u65 Z847 65),Z5554,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1911 109),Z7443,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u126 Z2812 126),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4571,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),Z5719,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1977,Z7657,Z1977,Z1977⟩,Z2864⟩,⟨⟨(R Z294 u69 69),Z4962,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1121,(R Z5958 u68 68),Z1121,Z1121⟩,(R Z2212 u171 171),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u76 Z480 76),Z5283,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1393 u89 89),(R (R (R Z6876 u68 68) u104 104) u116 116),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u63 Z2407 63),Z3505⟩,⟨⟨(R Z702 u94 94),Z5421,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,(R Z7034 u116 116),Z1746,Z1746⟩,Z2651,Z4111⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4650,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z945 84),Z5758,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),(R Z7834 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2908⟩,⟨⟨(R u71 Z319 71),Z5022,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z6082 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2239,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z525 76),Z5323,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6899 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3642⟩,⟨⟨(R u71 Z739 71),Z5470,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u36 36),Z7287,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2677,Z4246⟩⟩,⟨⟨⟨Z88,Z4695,Z88,Z88⟩,⟨Z1032,Z5786,Z1032,Z1032⟩,(R u57 Z2099 57),(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),Z5052,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z6338,Z1212,Z1212⟩,(R u100 Z2279 100),Z3359⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5369,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6962,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u57 Z2525 57),Z3794⟩,⟨⟨(R u76 Z797 76),Z5497,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z7369,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,Z2761,Z4299⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4937,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u69 69),Z5839,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z428 65),Z5218,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z6654 u104 104),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R (R u109 Z2342 109) u125 125),Z3428⟩,⟨⟨Z657,Z5397,Z657,Z657⟩,⟨(R u65 Z1695 65),Z7003,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4059⟩,⟨⟨(R Z859 u89 89),Z5568,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1925,(R (R Z7481 u104 104) u116 116),Z1925,Z1925⟩,(R u126 Z2818 126),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4581,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z5734,Z907,Z907⟩,⟨(R u7 Z1987 7),Z7702,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z298 u69 69),Z4975,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),(R Z5994 u68 68),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2222,(R u126 Z3201 126)⟩,⟨⟨Z484,Z5299,Z484,Z484⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6886,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u63 Z2420 63),Z3521⟩,⟨⟨(R u7 Z707 7),Z5426,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1752 100),(R Z7077 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2657,Z4190⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4659,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5770,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2038,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u71 Z327 71),Z5027,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z6102,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2243,Z3317⟩,⟨⟨Z535,Z5330,Z535,Z535⟩,⟨(R u32 Z1555 32),Z6920,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2487,Z3649⟩,⟨⟨(R u71 Z746 71),Z5476,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1794 100),Z7332,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2719,Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4703,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z5799,Z1051,Z1051⟩,(R u121 Z2117 121),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),Z5197,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R Z6486 u116 116),Z1224,Z1224⟩,(R u76 Z2284 76),Z3378⟩,⟨⟨Z628,Z5375,Z628,Z628⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6974,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨Z811,Z5504,Z811,Z811⟩,⟨Z1894,(R Z7391 u104 104),Z1894,Z1894⟩,(R Z2769 u125 125),Z4305⟩⟩,⟨⟨⟨Z267,Z4945,Z267,Z267⟩,⟨Z1079,Z5844,Z1079,Z1079⟩,Z2185,(R u121 Z3047 121)⟩,⟨⟨Z458,Z5264,Z458,Z458⟩,⟨(R u28 Z1346 28),(R Z6686 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R u109 Z2347 109) u125 125),Z3445⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5401,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),(R Z7014 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2610 u116 116),Z4082⟩,⟨⟨Z884,Z5574,Z884,Z884⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7506,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u63 Z2827 63),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,Z5741,Z915,Z915⟩,⟨(R u7 Z1995 7),(R Z7787 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2884⟩,⟨⟨(R u7 Z306 7),Z5008,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z6026 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2230,(R u126 Z3207 126)⟩,⟨⟨(R Z514 u12 12),Z5310,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,Z6890,Z1461,Z1461⟩,(R u109 Z2438 109),Z3547⟩,⟨⟨(R u7 Z716 7),Z5459,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z7171,Z1756,Z1756⟩,(R Z2661 u116 116),Z4211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4667,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5775,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,Z2050,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z331 71),Z5042,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z6126,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2270 100),Z3323⟩,⟨⟨(R u76 Z576 76),Z5336,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6931,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2503,Z3665⟩,⟨⟨Z754,Z5488,Z754,Z754⟩,⟨Z1805,(R Z7338 u104 104),Z1805,Z1805⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4277⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4722,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1058,Z5804,Z1058,Z1058⟩,(R u121 Z2125 121),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,Z5202,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z6526 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 (R u76 Z2288 76) 100),Z3385⟩,⟨⟨(R u109 Z635 109),Z5379,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,Z6978,Z1659,Z1659⟩,(R u121 Z2550 121),Z3866⟩,⟨⟨(R u1 Z823 1),Z5547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1902 109),Z7428,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 Z2803 126),Z4330⟩⟩,⟨⟨⟨Z286,Z4949,Z286,Z286⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5853,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2189,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z469 76),Z5271,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1384,(R Z6719 u68 68),Z1384,Z1384⟩,(R u126 (R u109 Z2384 109) 126),Z3472⟩,⟨⟨Z682,Z5406,Z682,Z682⟩,⟨Z1717,Z7024,Z1717,Z1717⟩,Z2616,Z4094⟩,⟨⟨(R u84 Z891 84),Z5584,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,Z7599,Z1957,Z1957⟩,(R u63 Z2840 63),Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4562,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z5713,Z899,Z899⟩,⟨(R Z1974 u104 104),(R Z7641 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2857⟩,⟨⟨Z291,Z4959,Z291,Z291⟩,⟨Z1108,Z5866,Z1108,Z1108⟩,Z2206,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z477 76),Z5278,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z6767 u68 68),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u126 Z2393 126),Z3500⟩,⟨⟨Z693,Z5413,Z693,Z693⟩,⟨(R u100 Z1741 100),(R Z7030 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2632,Z4106⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z5755,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z7825 u104 104) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z5016,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z6058,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2236,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z520 76),Z5320,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1487,(R Z6896 u104 104),Z1487,Z1487⟩,Z2461,Z3587⟩,⟨⟨(R u7 Z725 7),Z5467,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),Z7261,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2667,Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5781,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,(R u57 Z2091 57),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z336 7),Z5048,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1197 32),(R Z6162 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u100 Z2276 100),Z3353⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5366,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1600 u96 96),Z6945,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u57 Z2509 57),Z3701⟩,⟨⟨Z788,Z5494,Z788,Z788⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z7363,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,Z2755,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4932,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),Z5812,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2151,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),Z5215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R Z6634 u104 104),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u109 Z2334 109),Z3422⟩,⟨⟨(R Z646 u69 69),Z5386,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1689 65),(R Z6990 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3951⟩,⟨⟨(R u65 Z849 65),Z5555,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u109 Z1914 109),(R Z7456 u104 104),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 Z2813 126),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4574,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z904 84),Z5720,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1981 7),(R Z7673 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2872 u127 127)⟩,⟨⟨(R Z295 u69 69),Z4964,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1123 u94 94),(R Z5962 u68 68),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2213 u171 171),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u76 Z481 76),Z5294,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6878 u68 68),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2408,Z3506⟩,⟨⟨(R Z703 u94 94),Z5422,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1749 100),Z7035,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2652,Z4114⟩⟩,⟨⟨⟨Z35,Z4651,Z35,Z35⟩,⟨(R u84 Z947 84),Z5759,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2024 u104 104),(R Z7845 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2913⟩,⟨⟨(R u71 Z320 71),Z5023,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z6090,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2240,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z526 76),Z5324,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6900,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3644⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,Z7295,Z1791,Z1791⟩,(R (R Z2689 u20 20) u36 36),Z4253⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4698,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5796,Z1044,Z1044⟩,(R Z2105 u45 45),(R u121 Z2952 121)⟩,⟨⟨(R u7 Z341 7),Z5054,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1215 84),Z6346,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u76 Z2281 76),Z3372⟩,⟨⟨Z599,Z5370,Z599,Z599⟩,⟨(R (R Z1604 u96 96) u127 127),Z6965,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u121 Z2535 121),Z3795⟩,⟨⟨Z799,Z5499,Z799,Z799⟩,⟨Z1871,Z7380,Z1871,Z1871⟩,Z2764,Z4301⟩⟩,⟨⟨⟨Z247,Z4941,Z247,Z247⟩,⟨(R Z1075 u69 69),Z5840,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z431 65),Z5220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z6666 u116 116),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R (R u109 Z2344 109) u125 125),Z3430⟩,⟨⟨Z663,Z5398,Z663,Z663⟩,⟨(R u65 Z1698 65),Z7006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2596,Z4062⟩,⟨⟨Z864,Z5569,Z864,Z864⟩,⟨Z1928,(R Z7482 u104 104),Z1928,Z1928⟩,Z2821,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5736,Z908,Z908⟩,⟨(R u7 Z1990 7),(R Z7726 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z302 7),Z4977,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R (R Z6010 u68 68) u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2224,(R u126 Z3202 126)⟩,⟨⟨Z485,Z5301,Z485,Z485⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z6887,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,(R u109 Z2428 109),Z3524⟩,⟨⟨(R u7 Z710 7),Z5429,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1753 100),Z7079,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2658,Z4191⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4662,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5771,Z958,Z958⟩,Z2044,(R Z2928 u104 104)⟩,⟨⟨(R u71 Z328 71),Z5036,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z6110,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2245,Z3318⟩,⟨⟨Z538,Z5333,Z538,Z538⟩,⟨(R u32 Z1556 32),Z6923,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2490,Z3651⟩,⟨⟨(R u71 Z748 71),Z5477,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1796 100),Z7334,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2735,Z4269⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5800,Z1053,Z1053⟩,(R u121 Z2119 121),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u71 Z363 71),Z5198,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z6506,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u100 Z2285 100),Z3380⟩,⟨⟨(R u109 Z629 109),Z5376,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u32 Z1614 32),Z6975,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2544 121),Z3824⟩,⟨⟨(R u1 Z814 1),Z5506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1897 u45 45),Z7392,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z2770 u125 125),Z4306⟩⟩,⟨⟨⟨Z268,Z4946,Z268,Z268⟩,⟨Z1082,Z5845,Z1082,Z1082⟩,Z2186,(R u121 Z3048 121)⟩,⟨⟨Z459,Z5266,Z459,Z459⟩,⟨(R u28 Z1347 28),(R Z6694 u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 (R u109 Z2377 109) 126),Z3446⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5403,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),Z7016,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2611,Z4083⟩,⟨⟨(R Z885 u20 20),Z5575,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7510 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u63 Z2830 63),Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5743,Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z7788 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2885⟩,⟨⟨(R u7 Z308 7),Z5010,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z6030,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2232,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z515 u12 12),Z5313,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6892,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u109 Z2440 109),Z3550⟩,⟨⟨(R u7 Z719 7),Z5460,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z7221,Z1757,Z1757⟩,(R Z2662 u116 116),Z4215⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4673,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5776,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R Z2053 u36 36),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z332 71),Z5043,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z6134,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2271,Z3325⟩,⟨⟨(R u76 Z579 76),Z5337,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6934,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R Z2504 u104 104),Z3670⟩,⟨⟨Z758,Z5489,Z758,Z758⟩,⟨Z1817,Z7340,Z1817,Z1817⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4278⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4921,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1060,Z5805,Z1060,Z1060⟩,(R u121 (R u109 Z2126 109) 121),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5203,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z6530,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2323 109),Z3386⟩,⟨⟨Z637,Z5380,Z637,Z637⟩,⟨(R u1 Z1663 1),Z6979,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨(R u1 Z828 1),Z5548,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1903,(R Z7439 u104 104),Z1903,Z1903⟩,(R u126 Z2806 126),Z4334⟩⟩,⟨⟨⟨Z287,Z4950,Z287,Z287⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5855,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2194,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z470 76),Z5272,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1385,(R Z6725 u68 68),Z1385,Z1385⟩,(R u126 Z2386 126),Z3489⟩,⟨⟨Z683,Z5408,Z683,Z683⟩,⟨Z1729,(R Z7025 u116 116),Z1729,Z1729⟩,Z2619,Z4095⟩,⟨⟨(R u84 Z892 84),Z5708,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1960,Z7602,Z1960,Z1960⟩,Z2848,Z4535⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31672 ok31672)
