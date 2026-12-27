import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s21741 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412580087702768582708) (lf 155653) (lf 155653)) (node (lf 101166882259080) (lf 6051198665889813790732) (lf 101166882259080) (lf 101166882259080)) (lf 1728595) (lf 3178761)) (node (node (lf 1302673) (lf 9371900864724097204300) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 7969786155846221561878) (lf 16174686383) (lf 16174686383)) (lf 1144037465621381278) (lf 3440961)) (node (node (lf 10604437650) (lf 9372063007504822370404) (lf 10604437650) (lf 10604437650)) (node (lf 140200686117023) (lf 1071957877524906022) (lf 140200686117023) (lf 140200686117023)) (lf 15906463915) (lf 3416479)) (node (node (lf 87046201075363972919820304) (lf 1103500666968145956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13356277897) (lf 2023603) (lf 126459138850916))) (node (node (node (lf 1409359877) (lf 9150593965840568942644) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 7969732107153134878732) (lf 24741897609229) (lf 24741897609229)) (lf 119311307530389) (lf 3195157)) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 7969759136447480545306) (lf 483379) (lf 483379)) (lf 15504023779) (lf 3490125)) (node (node (lf 120409073868947) (lf 1103512759717183496) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 855785096081817648) (lf 106115288670369) (lf 106115288670369)) (lf 15906676941) (lf 139648446742556)) (node (node (lf 2885984291) (lf 1103486374122078256) (lf 2885984291) (lf 2885984291)) (lf 14698520779) (lf 8121147495) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 8855355991966666555450) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 7969885229540465754124) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16711885013) (lf 3227941)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832051750) (lf 7969849211738563002400) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 1099008066820260036) (lf 3490145)) (node (node (lf 87971467575444) (lf 134702523645972) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235342531) (lf 104465953521726) (lf 15235342531) (lf 15235342531)) (lf 132507192058031) (lf 123157785346106)) (node (node (lf 12148056227) (lf 1103500668712976446) (lf 12148056227) (lf 12148056227)) (lf 15906480269) (lf 136905708437720) (lf 7822230229749414133804))) (node (node (node (lf 112711552868493) (lf 8412670166292385923136) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 972878684514615316) (lf 11745452199) (lf 11745452199)) (lf 53332690034767) (lf 3309873)) (node (node (lf 10182981059645553156100) (lf 136355548954736) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 104466155454618) (lf 7305766427282834440228) (lf 104466155454618) (lf 104466155454618)) (lf 131407143297191) (lf 3441009)) (node (node (lf 10805829783) (lf 134700510019610) (lf 10805829783) (lf 10805829783)) (node (lf 14295867589) (lf 909831585313407038) (lf 14295867589) (lf 14295867589)) (lf 16175194349) (lf 126458065109076)) (node (node (lf 126455515504802) (lf 1103503968992739416) (lf 126455515504802) (lf 126455515504802)) (lf 14966972615) (lf 140203773386943) (lf 126455380754476)))) (node (node (node (node (lf 548883) (lf 9150503893848021368884) (lf 548883) (lf 548883)) (node (lf 1342097980676988962) (lf 828743704692031500) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14295916691) (lf 3293449)) (node (node (lf 1695903) (lf 136353133035596) (lf 1695903) (lf 1695903)) (node (lf 16174686381) (lf 972878684648833046) (lf 16174686381) (lf 16174686381)) (lf 193520556818520) (lf 3195205)) (node (node (lf 1269787) (lf 1103463281693196296) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689390) (lf 828759099868315690) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 15235375275) (lf 3539325)) (node (node (lf 123708011454623) (lf 134702523793446) (lf 123708011454623) (lf 123708011454623)) (lf 1777861) (lf 1108019663920054450) (lf 131956831289446))) (node (node (node (lf 2483134469) (lf 9371972909123995729972) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 765688909446594572) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1098997070630109332) (lf 3211543)) (node (node (lf 1187977) (lf 8412724220483030745172) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 8191210137324945391642) (lf 12550824099) (lf 12550824099)) (lf 1892579) (lf 3178841)) (node (node (lf 981886983818403986) (lf 1103472078054785036) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 869299194036617376) (lf 101166881767472) (lf 869299194036617376) (lf 869299194036617376)) (lf 69826572574823) (lf 123156845821996)) (node (node (lf 12013838499) (lf 1103500667773452336) (lf 12013838499) (lf 12013838499)) (lf 14698504387) (lf 974951) (lf 123155772080156))) (node (node (node (lf 145136608681988) (lf 125356808634426) (lf 145136608681988) (lf 145136608681988)) (node (lf 4228259887) (lf 828744804740546580) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 3260711)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 8781541979780278698016) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 3424613)) (node (node (lf 1302559) (lf 134700107366420) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1071965575314260038) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 116561118134336)) (node (node (lf 11611185285) (lf 1103503967650562116) (lf 11611185285) (lf 11611185285)) (lf 6375989323) (lf 136905573990584) (lf 8412553061706957799468))) (node (node (node (lf 774704907479523460) (lf 131954281152576) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 7453376399873705295892) (lf 16040452263) (lf 16040452263)) (lf 12913288357382577569822) (lf 3473717)) (node (node (lf 99516339626117) (lf 8486511200076538052698) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 7969903257133114802212) (lf 1564735) (lf 1564735)) (lf 1071983720075411622) (lf 3424627)) (node (node (lf 12819095707) (lf 1103486373048336416) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 8781541999571487998020) (lf 15369543813) (lf 15369543813)) (lf 958547) (lf 1785946)) (node (node (lf 12416589991) (lf 1071978764957499486) (lf 12416589991) (lf 12416589991)) (lf 15101190349) (lf 140203706269886) (lf 8855464070661142249516)))) (node (node (node (node (lf 1335429) (lf 9150539922645040398388) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 7453151215494289850380) (lf 11611234467) (lf 11611234467)) (lf 1744981) (lf 3244301)) (node (node (lf 1140957193) (lf 8486529206778466173004) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 7453376400973216923670) (lf 16174817457) (lf 16174817457)) (lf 15101321433) (lf 3211591)) (node (node (lf 10404369013426501148690) (lf 134702523547656) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1581121) (lf 972878685991010346) (lf 1581121) (lf 1581121)) (lf 129757540335786) (lf 3441023)) (node (node (lf 123708011454609) (lf 134702523826218) (lf 123708011454609) (lf 123708011454609)) (lf 118760544960648) (lf 958549) (lf 139654620758136))) (node (node (node (lf 9463472261) (lf 9150666023434607001652) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 891813890684928012) (lf 130303739125901) (lf 130303739125901)) (lf 1777753) (lf 3162395)) (node (node (lf 1204243) (lf 9371954912317672259668) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 7969903251635556663322) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1859747) (lf 3391835)) (node (node (lf 18143888236557) (lf 1103489670241091596) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 8781541988576371720240) (lf 5033730115) (lf 5033730115)) (lf 13503521126143398363182) (lf 116560312827956)) (node (node (lf 15235113123) (lf 134703463465030) (lf 15235113123) (lf 15235113123)) (lf 182524098199620) (lf 139654621749478) (lf 8855446047466539712540))) (node (node (node (lf 1122437) (lf 9371954898024021098554) (lf 1122437) (lf 1122437)) (node (lf 7449468971) (lf 828753600833699860) (lf 7449468971) (lf 7449468971)) (lf 122610245001371) (lf 3195179)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (node (lf 136352328261812) (lf 7969759141945038684196) (lf 136352328261812) (lf 136352328261812)) (lf 61029942616103) (lf 3342697)) (node (node (lf 6375612447) (lf 1103489670912180246) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 1071975470918910040) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 140203773452463) (lf 131954281152576)) (node (node (lf 15369281669) (lf 1103500669249847366) (lf 15369281669) (lf 15369281669)) (lf 7449862223) (lf 2089087) (lf 9371810775139363586092))) (node (node (node (lf 918828892453707908) (lf 8486511185782886891584) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446957) (lf 7305649325995941199894) (lf 62126769446957) (lf 62126769446957)) (lf 140202833862863) (lf 3424567)) (node (node (lf 810733704834072708) (lf 9150612004428334268512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592303) (lf 8781442903887011250214) (lf 4362592303) (lf 4362592303)) (lf 66527500755045) (lf 3424633)) (node (node (lf 14966841503) (lf 1103503965234642976) (lf 14966841503) (lf 14966841503)) (node (lf 179227241013314) (lf 8781560015069509140550) (lf 179227241013314) (lf 179227241013314)) (lf 679987) (lf 1966192)) (node (node (lf 11879620745) (lf 828753600028393480) (lf 11879620745) (lf 11879620745)) (lf 1974477) (lf 3252619) (lf 9150620983040286703660)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (node (lf 837765199746654370) (lf 7305586270103599759372) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308436063486623812) (lf 3244303)) (node (node (lf 3288473609) (lf 9150621000632472748108) (lf 3288473609) (lf 3288473609)) (node (lf 434227) (lf 8191264178321450680342) (lf 434227) (lf 434227)) (lf 123709958062240) (lf 3342663)) (node (node (lf 102814874558611) (lf 1103492968507588616) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926222913568) (lf 7969885246033140170794) (lf 175926222913568) (lf 175926222913568)) (lf 1941709) (lf 125354795368476)) (node (node (lf 1008911880453079184) (lf 134701583761450) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1486237360290619458) (lf 2007253) (lf 8855247889082935050268))) (node (node (node (lf 11074117765) (lf 8486367067296275890234) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 7305766414088694906892) (lf 792728653582860428) (lf 792728653582860428)) (lf 189124053770324) (lf 3211553)) (node (node (lf 5570207763) (lf 8855473099850629562452) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 855785095008075808) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 13134604255219359170628) (lf 3318163)) (node (node (lf 88521223397517) (lf 134699570495500) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 891817192172601406) (lf 14161584323) (lf 14161584323)) (lf 17114734831) (lf 131953475846196)) (node (node (lf 55528894341157) (lf 134705074077790) (lf 55528894341157) (lf 55528894341157)) (lf 13758980237) (lf 1693419988264583272) (lf 8855473069064303984668))) (node (node (node (lf 9887652997286160605188) (lf 9372062984415078187066) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879702699) (lf 7969786154746709934100) (lf 11879702699) (lf 11879702699)) (lf 122060489179290) (lf 3178801)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 891813892295540772) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407143526567) (lf 3309935)) (node (node (lf 4228112407) (lf 134700241584150) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 7453376422963449479230) (lf 14295802051) (lf 14295802051)) (lf 202317723713640) (lf 139651667968076)) (node (node (lf 1324114368627269666) (lf 1103500669518282826) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1958095) (lf 1720444884563509310) (lf 8486457131592242069548))) (node (node (node (lf 385055) (lf 9371981922920320254016) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 8781397859094644441110) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1144037465621479630) (lf 3522875)) (node (node (lf 7822230220957683957892) (lf 9372026976508780085344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691405487) (lf 909828290939273254) (lf 106115691405487) (lf 106115691405487)) (lf 1621361844068098150) (lf 3187075)) (node (node (lf 35736342732817) (lf 134702523777060) (lf 35736342732817) (lf 35736342732817)) (node (lf 15503777987) (lf 8191327257303536304202) (lf 15503777987) (lf 15503777987)) (lf 2007251) (lf 125359358771296)) (node (node (lf 101166882275492) (lf 855758702970912776) (lf 101166882275492) (lf 101166882275492)) (lf 1843345) (lf 3449251) (lf 9372062976718496792620))))) (node (node (node (node (node (lf 286725) (lf 8855301945472603127860) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 3211529)) (node (node (lf 1433745) (lf 123158993305676) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8781442895090918227990) (lf 132504104607919) (lf 132504104607919)) (lf 1144036915530023070) (lf 3522881)) (node (node (lf 10604437650) (lf 9372063008604333998182) (lf 10604437650) (lf 10604437650)) (node (lf 140200551866543) (lf 7305766428382346068006) (lf 140200551866543) (lf 140200551866543)) (lf 16040878283) (lf 3441021)) (node (node (lf 10625756967207516225552) (lf 134701181108260) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1777863) (lf 1859795) (lf 131956697071716))) (node (node (node (lf 2483101701) (lf 8486529193584326639668) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 738667311682322444) (lf 26941055082509) (lf 26941055082509)) (lf 117112149942421) (lf 3227925)) (node (node (lf 1187981) (lf 131955623329876) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 8781442897289941483546) (lf 12550840499) (lf 12550840499)) (lf 1876195) (lf 3424597)) (node (node (lf 837756402579759250) (lf 666609718516678668) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115624272048) (lf 891813893100847152) (lf 106115624272048) (lf 106115624272048)) (lf 15906676909) (lf 102266124582956)) (node (node (lf 2886000675) (lf 1103489672657010736) (lf 2886000675) (lf 2886000675)) (lf 120410416439491) (lf 991351) (lf 8412670146501176623132))) (node (node (node (lf 7231862348606289805445) (lf 9150503897146556252218) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 8781541968785162420236) (lf 1433647) (lf 1433647)) (lf 16711950553) (lf 3162407)) (node (node (lf 14161191059) (lf 125358956118106) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759832051734) (lf 8191210140623480274976) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 1099008066820260004) (lf 3514795)) (node (node (lf 87971467575436) (lf 1103486372243030036) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 909835988728627270) (lf 14161633475) (lf 14161633475)) (lf 140203907735759) (lf 125356808634426)) (node (node (lf 15369281699) (lf 1103503967247908926) (lf 15369281699) (lf 15369281699)) (lf 1062962225558880396) (lf 136905708437688) (lf 9150395803058917769260))) (node (node (node (lf 95118293049477) (lf 8486457142587358347328) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 999900282278887444) (lf 12819226795) (lf 12819226795)) (lf 69825498701915) (lf 3375413)) (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (node (lf 104466155389082) (lf 7969849213937586257956) (lf 104466155389082) (lf 104466155389082)) (lf 135805189808295) (lf 3457393)) (node (node (lf 12819112095) (lf 1103472079396962336) (lf 12819112095) (lf 12819112095)) (node (lf 15369609413) (lf 972881980096708670) (lf 15369609413) (lf 15369609413)) (lf 16175194289) (lf 131955623329876)) (node (node (lf 11879637157) (lf 134704670769240) (lf 11879637157) (lf 11879637157)) (lf 16040714439) (lf 140204243271902) (lf 131952938975276)))) (node (node (node (node (lf 548899) (lf 116560312827956) (lf 548899) (lf 548899)) (node (lf 1342104577880973346) (lf 7010429357724455305228) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 14698569923) (lf 3326217)) (node (node (lf 1695919) (lf 139651667968076) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 999900282413105174) (lf 106114751766673) (lf 106114751766673)) (lf 1585320401457315872) (lf 3227973)) (node (node (lf 50031738724379) (lf 1103469878763061256) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689374) (lf 7969786166841337839658) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 130857723248842) (lf 3359103)) (node (node (lf 106113677893777) (lf 1103500667102363686) (lf 106113677893777) (lf 106113677893777)) (lf 1613961) (lf 2007157) (lf 139653412798566))) (node (node (node (lf 4630618117) (lf 8855473082258443518004) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 7969786150348663422988) (lf 97318390292645) (lf 97318390292645)) (lf 9002984002601856041108) (lf 3227927)) (node (node (lf 11879587985) (lf 8486511196778003169364) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 855768598575562778) (lf 12550824083) (lf 12550824083)) (lf 15504007363) (lf 3227993)) (node (node (lf 981886983952621714) (lf 1103475376589717516) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115221553312) (lf 1071957878195994672) (lf 106115221553312) (lf 106115221553312)) (lf 69826438291535) (lf 125355869110316)) (node (node (lf 11476983971) (lf 1103503966308384816) (lf 11476983971) (lf 11476983971)) (lf 981897982156300482) (lf 17114800375) (lf 125354795368476))) (node (node (node (lf 145136608681988) (lf 131953878499386) (lf 145136608681988) (lf 145136608681988)) (node (lf 7449485359) (lf 7969669061156398088212) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275530) (lf 3309863)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184565) (lf 7969903254934091546656) (lf 136902151184565) (lf 136902151184565)) (lf 61029942616163) (lf 3457381)) (node (node (lf 2214846491) (lf 1103472078725873686) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128323) (lf 972888582535184458) (lf 46734412128323) (lf 46734412128323)) (lf 17114718415) (lf 1572928)) (node (node (lf 15369347237) (lf 134703328591940) (lf 15369347237) (lf 15369347237)) (lf 7449731147) (lf 3113076) (lf 9150422824656682041388))) (node (node (node (lf 918820095555379332) (lf 139650862661696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 8781541973183208931348) (lf 16040583343) (lf 16040583343)) (lf 123710025195727) (lf 3522869)) (node (node (lf 117108525670533) (lf 9150612001129799385178) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592315) (lf 8781650068370359042084) (lf 4362592315) (lf 4362592315)) (lf 1108012517094375590) (lf 3252619)) (node (node (lf 14966579355) (lf 1103489671583268896) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 8781650085962545086532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974947) (lf 1835104)) (node (node (lf 11879637129) (lf 134706147213416) (lf 11879637129) (lf 11879637129)) (lf 1843407) (lf 3162371) (lf 9150611975841031946284)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 8191020978444014092300) (lf 12550774955) (lf 12550774955)) (lf 48933972369477) (lf 3260685)) (node (node (lf 2214731789) (lf 8855464088253328293964) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 8191246163922941165590) (lf 16174686353) (lf 16174686353)) (lf 123710025179297) (lf 3227975)) (node (node (lf 87421711769747) (lf 1103486371437723656) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 101166479114282) (lf 35738356162593) (lf 35738356162593)) (lf 130857051963562) (lf 3506559)) (node (node (lf 864779649745649808) (lf 1103489672254357546) (lf 864779649745649808) (lf 864779649745649808)) (lf 1663051) (lf 958517) (lf 9150359765465805717532))) (node (node (node (lf 10000343173) (lf 9372026952319524274228) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 972878683977744396) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769429) (lf 3195163)) (node (node (lf 1543675923) (lf 8486529211176512684116) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 8781623041275036631066) (lf 99517816152213) (lf 99517816152213)) (lf 57731139264549) (lf 3440987)) (node (node (lf 15944730714125) (lf 1103490769752735756) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7969903263730184568880) (lf 5033746499) (lf 5033746499)) (lf 13503584177088541343790) (lf 1474612)) (node (node (lf 1351717) (lf 134703731900490) (lf 1351717) (lf 1351717)) (lf 1495237412451287052) (lf 2039929) (lf 8486529180390187106332))) (node (node (node (lf 1187977) (lf 9150611983537613340730) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 828755799856988180) (lf 4228243495) (lf 4228243495)) (lf 120410684874907) (lf 3260715)) (node (node (lf 29139004465171) (lf 139653010145376) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 765702103586127908) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 3162479)) (node (node (lf 2080595991) (lf 1103490770423824406) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 122058139566174) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9372026984762097385646) (lf 139650862661696)) (node (node (lf 125906229436549) (lf 1103503967784779846) (lf 125906229436549) (lf 125906229436549)) (lf 1695947) (lf 69826438225983) (lf 112161729380396))) (node (node (node (lf 253969) (lf 9371954901322555981888) (lf 253969) (lf 253969)) (node (lf 62126769446929) (lf 7969732112650693017622) (lf 62126769446929) (lf 62126769446929)) (lf 140202833862815) (lf 3522871)) (node (node (lf 954848892909928580) (lf 9371972933313251541088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523358271) (lf 855785095410728998) (lf 8523358271) (lf 8523358271)) (lf 66528037642343) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 134700912672800) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179227241070663) (lf 8781623065464292442182) (lf 179227241070663) (lf 179227241070663)) (lf 13651122103079349665842) (lf 2031736)) (node (node (lf 12416491657) (lf 855785093397463048) (lf 12416491657) (lf 12416491657)) (lf 1679505) (lf 3260675) (lf 9371981911925203976236)))) (node (node (node (node (lf 106663500726404) (lf 136351522422836) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 7969669056758351577100) (lf 1417261) (lf 1417261)) (lf 12544308436063486623764) (lf 3293455)) (node (node (lf 3288604689) (lf 9150666036628746534988) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8781623039076013375510) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 3162443)) (node (node (lf 120407060603027) (lf 1103500665089097736) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 8781541985277836836906) (lf 106115691389105) (lf 106115691389105)) (lf 1941677) (lf 126454307012636)) (node (node (lf 1008911880453062800) (lf 1103512761998884906) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 13893214411) (lf 2007221) (lf 9150395794262824747036))) (node (node (node (lf 13221601413) (lf 9150449853951027707962) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 7969849200743446724620) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 189124053827673) (lf 3244321)) (node (node (lf 1812127763) (lf 9150621005030519259220) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296204436) (lf 891813892027105312) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 13134604255219359170596) (lf 3342687)) (node (node (lf 86322065875085) (lf 1103472078591655956) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 909831590682116158) (lf 15235326147) (lf 15235326147)) (lf 16175194319) (lf 136351522422836)) (node (node (lf 10773348923200854310916) (lf 16443179112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 112713566560397) (lf 1693419988264583256) (lf 9150620974244193681436))) (node (node (node (lf 9887797112474236461060) (lf 112163071557696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702695) (lf 855785094202769428) (lf 11879702695) (lf 11879702695)) (lf 120410617757850) (lf 3211569)) (node (node (lf 10182836931262867980292) (lf 139653278580836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 972878685588357156) (lf 105015911211163) (lf 105015911211163)) (lf 127008828350631) (lf 3342703)) (node (node (lf 6375596055) (lf 1103478676064174106) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 891817186803892286) (lf 15369543875) (lf 15369543875)) (lf 1657386792662138928) (lf 1736788)) (node (node (lf 11745419427) (lf 1103503968053215306) (lf 11745419427) (lf 11745419427)) (lf 13893198023) (lf 140204310388959) (lf 8855392013067104190508))) (node (node (node (lf 647199) (lf 9372062987713613070400) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 7305676347593705472022) (lf 11879702701) (lf 11879702701)) (lf 1008928926708908190) (lf 3350935)) (node (node (lf 954862087519248516) (lf 9150621013826612281444) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115691405471) (lf 972878685722574886) (lf 106115691405471) (lf 106115691405471)) (lf 1621361844068098148) (lf 3219847)) (node (node (lf 53330676293661) (lf 1103489671851704356) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843527) (lf 8781623067663315697738) (lf 15503843527) (lf 15503843527)) (lf 2007219) (lf 126458870415456)) (node (node (lf 96768164659336) (lf 5534689831825006821388) (lf 96768164659336) (lf 96768164659336)) (lf 1974417) (lf 3482023) (lf 7084387492795500675124))))) (node (node (node (node (node (lf 548869) (lf 9371810779537410097204) (lf 548869) (lf 548869)) (node (lf 32438613270563) (lf 6272559594774731063308) (lf 32438613270563) (lf 32438613270563)) (lf 14698586323) (lf 3227913)) (node (node (lf 1695889) (lf 126457528238156) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 855785094336987158) (lf 12953460909) (lf 12953460909)) (lf 1843297) (lf 3547567)) (node (node (lf 1237138) (lf 9372063014101892137072) (lf 1237138) (lf 1237138)) (node (lf 140200551866527) (lf 855775195645329446) (lf 140200551866527) (lf 140200551866527)) (lf 16040878251) (lf 3473789)) (node (node (lf 106113677910173) (lf 1103512761596231716) (lf 106113677910173) (lf 106113677910173)) (lf 1630345) (lf 1859763) (lf 136354743648356))) (node (node (node (lf 4630585349) (lf 8855464075059188760628) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 828753600296828940) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 119311307415701) (lf 3326229)) (node (node (lf 10805715081) (lf 136353669906516) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 891813891624452122) (lf 12148170915) (lf 12148170915)) (lf 15369789635) (lf 3490133)) (node (node (lf 981871590655615122) (lf 1103463281961631756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115624272032) (lf 909828291610361904) (lf 106115624272032) (lf 106115624272032)) (lf 15906480301) (lf 116559775957036)) (node (node (lf 11208532131) (lf 1103490772168654896) (lf 11208532131) (lf 11208532131)) (lf 13893198019) (lf 8523800679) (lf 8855392004271011168284))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 7969903243938975268876) (lf 3288719403) (lf 3288719403)) (lf 136354476007636) (lf 3211559)) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759026647062) (lf 855771897110446112) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 1099004218327990436) (lf 3375461)) (node (node (lf 86321998758028) (lf 1103490770289606676) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 972886383511928902) (lf 15235375299) (lf 15235375299)) (lf 17114718439) (lf 131953878499386)) (node (node (lf 125906229436579) (lf 134702925938750) (lf 125906229436579) (lf 125906229436579)) (lf 1695823) (lf 1121531563521802424) (lf 7084387488397454164012))) (node (node (node (lf 112711552835717) (lf 8855392024062220468288) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 101165002719252) (lf 16040452267) (lf 16040452267)) (lf 69825498701903) (lf 3391797)) (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816283967642) (lf 7969885242734605287460) (lf 102816283967642) (lf 102816283967642)) (lf 1108016365720846534) (lf 3482023)) (node (node (lf 14966595743) (lf 1103478676466827296) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 999903577860980798) (lf 15369674949) (lf 15369674949)) (lf 16175177905) (lf 136353669906516)) (node (node (lf 12416508069) (lf 1103512765085892696) (lf 12416508069) (lf 12416508069)) (lf 16040845519) (lf 140204243271870) (lf 136350985551916)))) (node (node (node (node (lf 1161964990027153412) (lf 8265096207105371308084) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11745468587) (lf 7231790286609372577804) (lf 11745468587) (lf 11745468587)) (lf 14698569875) (lf 3178765)) (node (node (lf 113261375897744) (lf 9150593979034708475980) (lf 113261375897744) (lf 113261375897744)) (node (lf 132504104607917) (lf 8191210135125922136086) (lf 132504104607917) (lf 132504104607917)) (lf 193520556818464) (lf 3342661)) (node (node (lf 10404224882845128286226) (lf 1103472077786349576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1144019871287591070) (lf 792726999885283370) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 130857723248810) (lf 3383707)) (node (node (lf 123705863938193) (lf 134701315325990) (lf 123705863938193) (lf 123705863938193)) (lf 14564237449) (lf 991349) (lf 136355548954736))) (node (node (node (lf 4630683653) (lf 9150620987438333214772) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 792710507210866700) (lf 97318390292621) (lf 97318390292621)) (lf 1098995421161226388) (lf 3277079)) (node (node (lf 1319057) (lf 8855446078252865290324) (lf 1319057) (lf 1319057)) (node (lf 1387172460461703204) (lf 7453376403172240179226) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15504007331) (lf 3277145)) (node (node (lf 1286173) (lf 1103478675124649996) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 7453376415266868084784) (lf 1597507) (lf 1597507)) (lf 69826438291503) (lf 136350985551916)) (node (node (lf 12013854883) (lf 134701986414640) (lf 12013854883) (lf 12013854883)) (lf 1679437) (lf 16712130791) (lf 136349911810076))) (node (node (node (lf 17716813828) (lf 136351925076026) (lf 17716813828) (lf 17716813828)) (node (lf 3154468903) (lf 828750302298767380) (lf 3154468903) (lf 3154468903)) (lf 122610245066955) (lf 3326247)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 8781623044573571514400) (lf 16711622837) (lf 16711622837)) (lf 57731273482279) (lf 3506533)) (node (node (lf 2214846487) (lf 1103475377260806166) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 999917876880851032) (lf 55531042086981) (lf 55531042086981)) (lf 17114718383) (lf 123158187999296)) (node (node (lf 12148056197) (lf 1103512763743715396) (lf 12148056197) (lf 12148056197)) (lf 6375989319) (lf 2007277) (lf 9371783753541599313964))) (node (node (node (lf 918828891648401540) (lf 8486484164185122619456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 7969903248337021779988) (lf 1450033) (lf 1450033)) (lf 140202833862875) (lf 3359031)) (node (node (lf 117110136348821) (lf 8486529217773582450784) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244527) (lf 828755801064947750) (lf 35738356244527) (lf 35738356244527)) (lf 1108016365720617126) (lf 3375481)) (node (node (lf 12819095703) (lf 1103492970118201376) (lf 12819095703) (lf 12819095703)) (node (lf 179225630400578) (lf 7969903275824812474438) (lf 179225630400578) (lf 179225630400578)) (lf 974931) (lf 1867876)) (node (node (lf 12416508041) (lf 5460866824533992112136) (lf 12416508041) (lf 12416508041)) (lf 1974479) (lf 3187075) (lf 9371972904725949218860)))) (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 666609717644263436) (lf 12550791339) (lf 12550791339)) (lf 48933972369429) (lf 3162383)) (node (node (lf 3288473613) (lf 9150611993433217990732) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 8781541974282720559126) (lf 132504104607889) (lf 132504104607889)) (lf 15101321377) (lf 3260743)) (node (node (lf 102815008792731) (lf 1103489669972656136) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 7305766430581369323562) (lf 175926223028272) (lf 175926223028272)) (lf 1974509) (lf 1277980)) (node (node (lf 1008894837821505680) (lf 1103490771766001706) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 50033081294923) (lf 2040053) (lf 8264952078723155656732))) (node (node (node (lf 13221568645) (lf 8265006138411358617658) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 101164465848332) (lf 130304007577741) (lf 130304007577741)) (lf 1549304248956297300) (lf 3244315)) (node (node (lf 1812111379) (lf 8855464092651374805076) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 828753601639006240) (lf 101716973625493) (lf 101716973625493)) (lf 55531981545509) (lf 3162463)) (node (node (lf 18143888187405) (lf 1103492968776024076) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 8191327243009885143088) (lf 13356277955) (lf 13356277955)) (lf 110621361578709332299202606) (lf 125356405981236)) (node (node (lf 29140078338083) (lf 118759604789336) (lf 29140078338083) (lf 29140078338083)) (lf 13758980293) (lf 66528440295513) (lf 8855464061865049227292))) (node (node (node (lf 1155085) (lf 9371972912422530613306) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 7969759133148945661972) (lf 7449468967) (lf 7449468967)) (lf 122060489244874) (lf 3391789)) (node (node (lf 46732801122323) (lf 126459138850916) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 7969786163542802956324) (lf 34638576050203) (lf 34638576050203)) (lf 61029808136231) (lf 3244399)) (node (node (lf 4228112411) (lf 1103492969447112726) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 130854232637544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974385) (lf 1671244)) (node (node (lf 8412526040113556504708) (lf 134703462809670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695943) (lf 1720444884563640414) (lf 116559775957036))) (node (node (node (lf 385041) (lf 9150611986836148224064) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 828753600967917590) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140202699612367) (lf 3359035)) (node (node (lf 954862087519248530) (lf 9150621011627589025888) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823350956063) (lf 882806693175001126) (lf 69823350956063) (lf 69823350956063)) (lf 66528037642341) (lf 3473785)) (node (node (lf 1318945) (lf 1103475378200330276) (lf 1318945) (lf 1318945)) (node (lf 1468229558850871362) (lf 8781650087062056714310) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 2023669) (lf 2080894)) (node (node (lf 12416589961) (lf 999900281473581064) (lf 12416589961) (lf 12416589961)) (lf 16175079629) (lf 3318163) (lf 9150666019036560490540)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 7969687071156861091852) (lf 26941055131685) (lf 26941055131685)) (lf 12544308434414017740820) (lf 3326223)) (node (node (lf 9731940489) (lf 123159530176596) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 828753601236353050) (lf 3557187619) (lf 3557187619)) (lf 6913024067) (lf 3195211)) (node (node (lf 120409073885339) (lf 1103503963624030216) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 7969903260431649685546) (lf 106115691389089) (lf 106115691389089)) (lf 16175177957) (lf 131951865233436)) (node (node (lf 1335331) (lf 101166881873968) (lf 1335331) (lf 1335331)) (lf 120410282221763) (lf 2023543) (lf 9150503880653881835548))) (node (node (node (lf 11074183301) (lf 112162668904506) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 8191210129628363997196) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101272277) (lf 3277089)) (node (node (lf 10134659219) (lf 9150666041026793046100) (lf 10134659219) (lf 10134659219)) (node (lf 4228177943) (lf 972878685319921696) (lf 4228177943) (lf 4228177943)) (lf 13134604253569890156580) (lf 3408225)) (node (node (lf 88521223348365) (lf 1103475377126588436) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 972881985465417790) (lf 13624729795) (lf 13624729795)) (lf 16175194287) (lf 105565599039546)) (node (node (lf 10773348927598900822020) (lf 134706147819630) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15906480325) (lf 1693419988130267224) (lf 9371981903129110954012))) (node (node (node (lf 9887797121270329483268) (lf 9150503900445091135552) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819243183) (lf 882806691967041556) (lf 12819243183) (lf 12819243183)) (lf 999919527894007962) (lf 3244337)) (node (node (lf 10182981046450943836164) (lf 136354877866086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 101166076461092) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941383) (lf 3375473)) (node (node (lf 6375858207) (lf 1103489671180615706) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8781541996272953114686) (lf 117111747289283) (lf 117111747289283)) (lf 202317723713584) (lf 123159530176596)) (node (node (lf 15503515811) (lf 134703731245130) (lf 15503515811) (lf 15503515811)) (lf 14966972619) (lf 140204310388927) (lf 9150539918246993887276))) (node (node (node (lf 647215) (lf 116561923440716) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 7969759134248457289750) (lf 106114751783085) (lf 106114751783085)) (lf 1144037465621479582) (lf 3375425)) (node (node (lf 1237015) (lf 9371981942711529554020) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 999900283486847014) (lf 140200686117051) (lf 140200686117051)) (lf 16040960203) (lf 3375485)) (node (node (lf 10625612834976808796176) (lf 1103490771363348516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663250626) (lf 999917871512141912) (lf 126457663250626) (lf 126457663250626)) (lf 2023651) (lf 131956428636256)) (node (node (lf 101166211170440) (lf 5682263784414951669772) (lf 101166211170440) (lf 101166211170440)) (lf 16175079569) (lf 3547567) (lf 9371783757939645825076))))) (node (node (node (node (node (lf 286739) (lf 112162266251316) (lf 286739) (lf 286739)) (node (lf 10994520702001000833058) (lf 6493920523659648335884) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295916739) (lf 3260681)) (node (node (lf 1433759) (lf 131955086458956) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 891813891356016662) (lf 11879686289) (lf 11879686289)) (lf 53332690018337) (lf 3178821)) (node (node (lf 1294487) (lf 1103458883646619656) (lf 1294487) (lf 1294487)) (node (lf 864796144299262110) (lf 8781505954281794551846) (lf 864796144299262110) (lf 864796144299262110)) (lf 16040681643) (lf 3506557)) (node (node (lf 123705863954589) (lf 101166210785318) (lf 123705863954589) (lf 123705863954589)) (lf 14564253833) (lf 1728691) (lf 139653278580836))) (node (node (node (lf 1409392645) (lf 9150611980239078457396) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 7969759128750899150860) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1098997070630109380) (lf 3162391)) (node (node (lf 11879456905) (lf 139652204838996) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 972878684917268506) (lf 12148170899) (lf 12148170899)) (lf 15369789603) (lf 3539285)) (node (node (lf 981886983952629915) (lf 1103464381473275916) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115624206496) (lf 972878686393663536) (lf 106115624206496) (lf 106115624206496)) (lf 1957999) (lf 1409068)) (node (node (lf 11476967587) (lf 1103492971191943216) (lf 11476967587) (lf 11476967587)) (lf 14698537163) (lf 1040503) (lf 9150539909450900865052))) (node (node (node (lf 145136608681988) (lf 8855392020763685584954) (lf 145136608681988) (lf 145136608681988)) (node (lf 3288719399) (lf 8781623033578455236620) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 3227943)) (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759831953430) (lf 7453376406470775062560) (lf 1396180759831953430) (lf 1396180759831953430)) (lf 1099008066820014244) (lf 3391845)) (node (node (lf 87971467526284) (lf 1103492969312894996) (lf 87971467526284) (lf 87971467526284)) (node (lf 8338874188302428700867) (lf 108864000032838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040911055) (lf 136351925076026)) (node (node (lf 12148121765) (lf 1103500669115629636) (lf 12148121765) (lf 12148121765)) (lf 5302214727) (lf 1121531563521802424) (lf 102266124582956))) (node (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 1071957876316946452) (lf 12819226791) (lf 12819226791)) (lf 12913153249393756454942) (lf 3424565)) (node (node (lf 117110136283283) (lf 8412724223781565628506) (lf 117110136283283) (lf 117110136283283)) (node (lf 855786745484361882) (lf 8781541981979301953572) (lf 855786745484361882) (lf 855786745484361882)) (lf 1108016365720846502) (lf 3359091)) (node (node (lf 10671579287) (lf 134702523744288) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 1071961172301643838) (lf 14295801989) (lf 14295801989)) (lf 132507124990128) (lf 139652204838996)) (node (node (lf 11208532105) (lf 134705073422430) (lf 11208532105) (lf 11208532105)) (lf 1695949) (lf 140204243140798) (lf 8486529189186280128556)))) (node (node (node (node (lf 1204357) (lf 8412670159695316156468) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 7305577262904345001996) (lf 102815948431523) (lf 102815948431523)) (lf 981901281160872082) (lf 3195149)) (node (node (lf 1187857) (lf 9371954907919625748556) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 855766399552307222) (lf 12953460881) (lf 12953460881)) (lf 193520556769312) (lf 3162439)) (node (node (lf 10404368998033204142098) (lf 1103478674856214536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1144019321196232862) (lf 891813892698193962) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 130857723052202) (lf 3408255)) (node (node (lf 123708011454621) (lf 1103478677137915946) (lf 123708011454621) (lf 123708011454621)) (lf 1777801) (lf 958565) (lf 139654083887216))) (node (node (node (lf 4630814725) (lf 9371981916323250487348) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 855785093665898508) (lf 95119232770189) (lf 95119232770189)) (lf 1098997070629994644) (lf 3326231)) (node (node (lf 1450129) (lf 9150593983432754987092) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703188) (lf 8781541976481743814682) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1859779) (lf 3342681)) (node (node (lf 18143888236565) (lf 134702523580428) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 7969885249331675054128) (lf 4765294659) (lf 4765294659)) (lf 13503584177088541540398) (lf 139649520484396)) (node (node (lf 12013887651) (lf 134703329247300) (lf 12013887651) (lf 12013887651)) (lf 42336231399437) (lf 17114783975) (lf 8412724189696705167388))) (node (node (node (lf 17716871177) (lf 139650460008506) (lf 17716871177) (lf 17716871177)) (node (lf 4228243499) (lf 828752501322055700) (lf 4228243499) (lf 4228243499)) (lf 122610245066907) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 828753601907441700) (lf 16711688377) (lf 16711688377)) (lf 61029942616135) (lf 3309929)) (node (node (lf 4228128799) (lf 134702523662358) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702338) (lf 118759604682840) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 140203773452495) (lf 125357211287616)) (node (node (lf 15369412773) (lf 1103492972668338246) (lf 15369412773) (lf 15369412773)) (lf 7449731143) (lf 1999084) (lf 8486367059599694495788))) (node (node (node (lf 918828892453732493) (lf 8412724209487914467392) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416622125) (lf 8781623037976501747732) (lf 35737416622125) (lf 35737416622125)) (lf 123710025195679) (lf 3408183)) (node (node (lf 117110136283269) (lf 8855464099248444571744) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 828759099599880230) (lf 69823350956091) (lf 69823350956091)) (lf 62129454243941) (lf 3408249)) (node (node (lf 14966579351) (lf 1103500666699710496) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850871362) (lf 8191264204709729747014) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 974899) (lf 1884262)) (node (node (lf 12416589989) (lf 828743704423596040) (lf 12416589989) (lf 12416589989)) (lf 1843405) (lf 3195139) (lf 8855473077860397006892)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 8781316788803793485836) (lf 12550758563) (lf 12550758563)) (lf 48933972254741) (lf 3211535)) (node (node (lf 2214731785) (lf 8855473095452583051340) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 7969903249436533407766) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101272225) (lf 3293511)) (node (node (lf 120407194837147) (lf 1103490769484300296) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 7969876238833885413418) (lf 175926223028256) (lf 175926223028256)) (lf 1941733) (lf 119857237147676)) (node (node (lf 1008911880453079196) (lf 1103500667370799146) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1486230763086635074) (lf 2007269) (lf 8412526031313100505116))) (node (node (node (lf 10000375941) (lf 8412580091001303466042) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1071957875780075532) (lf 130303739076749) (lf 130303739076749)) (lf 189122443157588) (lf 3178785)) (node (node (lf 3422724115) (lf 9150611997831264501844) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 7969786161343779700768) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 57731139018789) (lf 3211615)) (node (node (lf 88521223397525) (lf 1103500665357533196) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 8781623053369664536624) (lf 13624713411) (lf 13624713411)) (lf 16175194343) (lf 126455917625396)) (node (node (lf 55528894275619) (lf 134704671424600) (lf 55528894275619) (lf 55528894275619)) (lf 15906480331) (lf 13872496543863466164312) (lf 9150611967044938924060))) (node (node (node (lf 42334217805837) (lf 9371981919621785370682) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 828759098391920660) (lf 7449600047) (lf 7449600047)) (lf 122060489244826) (lf 3457325)) (node (node (lf 46732801187861) (lf 131956697071716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 792723701350400036) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407143526599) (lf 3285391)) (node (node (lf 6375596059) (lf 1103500666028621846) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 7969876249829001691198) (lf 13758931139) (lf 13758931139)) (lf 62129856913457) (lf 125358016593996)) (node (node (lf 1368103) (lf 1103512763877933126) (lf 1368103) (lf 1368103)) (lf 1827023) (lf 1720444884563640382) (lf 8412670155297269645356))) (node (node (node (lf 647185) (lf 9371972915721065496640) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 7969741119849947774998) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 140202699612319) (lf 3391803)) (node (node (lf 954862087049461892) (lf 9371981940512506298464) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341883) (lf 891813892429758502) (lf 8523341883) (lf 8523341883)) (lf 1621357445551800420) (lf 3539321)) (node (node (lf 35736342749213) (lf 1103478676735262756) (lf 35736342749213) (lf 35736342749213)) (node (lf 13893165251) (lf 1071965570348154950) (lf 13893165251) (lf 13893165251)) (lf 2007267) (lf 126458467762266)) (node (node (lf 828759099600830600) (lf 8191210127429340741640) (lf 828759099600830600) (lf 828759099600830600)) (lf 1974497) (lf 3416479) (lf 9372026947921477763116)))) (node (node (node (node (lf 872488965) (lf 8412724202890844700724) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 7969714092754625363980) (lf 26941055131661) (lf 26941055131661)) (lf 12544308436063486509076) (lf 3178773)) (node (node (lf 10805715085) (lf 125358553464916) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 8781397861293667696666) (lf 3557187603) (lf 3557187603)) (lf 6913024035) (lf 3457357)) (node (node (lf 120409073901723) (lf 134699302060040) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 8781623050071129653290) (lf 106115691323553) (lf 106115691323553)) (lf 16175177901) (lf 136349911810076)) (node (node (lf 2617548835) (lf 134702523875376) (lf 2617548835) (lf 2617548835)) (lf 13758980291) (lf 8523817079) (lf 9371864809538799108124))) (node (node (node (lf 13221666949) (lf 8412634134196832010298) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 7969876222341210996748) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136904298930389) (lf 3195173)) (node (node (lf 10403094675) (lf 9372026969911710318676) (lf 10403094675) (lf 10403094675)) (node (lf 1396149972701069334) (lf 999900283084193824) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 13134604255219358924836) (lf 3440993)) (node (node (lf 720662262378037388) (lf 1103478675661520916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 999903583229689918) (lf 14161600707) (lf 14161600707)) (lf 140203907735783) (lf 1523770)) (node (node (lf 11611185315) (lf 1103489673596534846) (lf 11611185315) (lf 11611185315)) (lf 13758931085) (lf 136905775325369) (lf 9150666010240467468316))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 891813891221798932) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3260721)) (node (node (lf 10182981059645083369476) (lf 139653412798566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 104466155454634) (lf 1071957877390688292) (lf 104466155454634) (lf 104466155454634)) (lf 135805726941351) (lf 3408241)) (node (node (lf 10805829787) (lf 1103500666297057306) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 7969903271426765963326) (lf 125908377182403) (lf 125908377182403)) (lf 202317723664432) (lf 125358553464916)) (node (node (lf 15503581351) (lf 1103512764146368586) (lf 15503581351) (lf 15503581351)) (lf 16040714443) (lf 140204310257855) (lf 125355869110316))) (node (node (node (lf 1216014783430770704) (lf 9150539935839179931724) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12953460911) (lf 7305703369191469744150) (lf 12953460911) (lf 12953460911)) (lf 9371954918371161129118) (lf 3408193)) (node (node (lf 152834129715218) (lf 9150666049822886068324) (lf 152834129715218) (lf 152834129715218)) (node (lf 140200686117039) (lf 101166210678822) (lf 140200686117039) (lf 140200686117039)) (lf 16040960171) (lf 3391869)) (node (node (lf 10625756950164884652048) (lf 1103492970386636836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630405) (lf 8781650096957661364312) (lf 1630405) (lf 1630405)) (lf 2023635) (lf 139653010145376)) (node (node (lf 101166882275464) (lf 5903624713299868942348) (lf 101166882275464) (lf 101166882275464)) (lf 1080987069697327248) (lf 3383707) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p21741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188e37586228d871be43e845eb8df217aa34dc6f90da51a1637c869a8d071a1434146798d0a19e2335c6850cd51b0636186c08d4b1b0c35246a18d861a8234fc6e50d3d1b2e37286ca8ae71c342b9467b8cf61b6a368c67b0da11aee33d86ba8d5f19ec357468d8cf61a3235cc6b90db11b3e35c86ce8d5b1b5c356463d8dae18f22f7c6fb0bdd1a2637d86888c7f1bec31f45cb8e12172a373c7070b9517ce38285ca8ae71b9c2b9400d8be600322f7c5ef001917ae2f5800c808f025c0234c818296320232cc5930cb117062d685c08b8f16542e344c38b2e130a214c599085113062cb84c0898f165c26344c58b2e1312217c599085d10ae2cc842a884f1664213442d8b3210b215cc59b05710aee2cd82ba856f166c15b45c58b2a1712641c5ad179d2f062cd8bc0986b09ac613464f8c9e0822023cc35008d2fe60b08bf8990302d4097810c98ff12bc00d4c7d817a041232bc6e50cad31ee1e085ce9897092404d831304e9194e0b081068c6718f431c86d70df6194c3198c4a976312545d846278df2189c07f4c79892e065a63bc165090131d65e3848098e714e42f44c718afe179a318c6f90c6131be04a822300520162636c01706d531ae0b58c5e98d302fc00d410182c20402633c1610119319600c836a98c702bc630c3d50119317e0578c5d87ae023262dc28101193166045830e98af09741874c55862605f2629c68f0c0131465ff8690989f02bc046469d815e1852349c6910c331bec34e461584b2023203fc07f0c2a1be4300804b00062fc2002c07f0c2a186437c86eb0c021a4c002836c989b096c0464005800a012a625c20b000e0432624c01f00b9311e04c83c70be1187630e807e8fa3185403f47c58f8a0bdc3e84bf197e207625dcc03d17713116302865c9887025c0274c418046011a61fc025009130f61898278987704b40bf462b8c5618d261cc16f02051a2e375868a986f02f461246998cf61a6230bc61700fd30d660f817c9867024402c80490c2318143084c2f8b1a30ba33bc7010ced1a063788680986316e437fc5cb0dde1c0437f4c1d8b263072617c59f0b711ac638086b08de31bcc378461b8c3601fa32cc29b055d193e327865904e930b60c7832698570a6c156c593055930a60b4830e973b13c45ce4beb85420bdc16c4ba3813e2faa385c70d0e162e8a310c6210df6180a613c3d90119302e605832a8bdb02742f64c2582da040260ec29b1839308e37c864e98430c4413c46478dd6191a60fc63b0c0b1bac3024c1d855a2f7c16c46758e1a19d260dc0ad092e06625f0c089061d196e2c982ad17c216e2328c6510cb609da307c6fb0c1d2e862b985cb17421b9a60cc5ff0bb1305e2c68be68d8b2e3c362464b977e12ea322c1a31822082432286438df619422fac18f065517b6018806886df190c32585ed0bea180434b836e982b186403f45f180fe185430c85ed0be21804349836f86de012a609c6eb0d2530460d181d8981f05b40834c0d86660dd2605c163061d302602c82750c1e196e37d865a980f0f4c046462b8dd618aa330c5f50cc10dbe002836e97d704f45f54c058df2189a601c04717db01fc5f6860098031be43214bff8df618ca347c6f90d1d2ff603f861917f717c431580fe97f302f4080462d8c5a1b5c3244bf78c722fd637d862097e717d43254bf18c9601fc2fa861a97df03140954bed8df218525f5c03700d11b8e041830e8bf717ec3714b938bfe175a185c59f17250c26185808706112fa629f85e48ce716641b084268bfb17f43394bdf97be19d2244c6bd0911170e2ca82cf0b8517062ca84410b812f9e2ff8ba38b3e17622fbc5f70dfe2e8a5f0c6ef0ccb1c0433245f98de217e43408314891b172c2468be10dfd17fe38585ff0dfb1bf42e546bd97ae1af25f2c5950b852f8e2d385d88cfb19f4336c70d0cd91a8e35185f90e071c0c2e54be18e021af25efc70d0cc52ef615786678b962ef43334bdd82f62f6e18b8bd98cfe2f5e2fb86ff0b9516ee2c685ba8dd31ba42b94bd58de61a8a5e9c5ab0bc92f46056832a979f16542e04bcd8de6199a5d3c2950506023244dc5770b9d22661318218912f15f42bb843f0b811b76385870d0db91afe37886f30d7d22562d382f3058106a60d481a705c9224e17e82e091230cf45d348438b360b2415b48419082210c27784f51131210e44d84f1112d210644a889309e6224241fc83f108613d44204bcb84ee190c32cc6f90cb12f261f0816f08f52f1e042808903292f1634a8bc38dae18b25e0c2a3056d12fe2c784bf177f172c3648bbd8de61c0a5ddc5ab08f12ee615a80f0976f17042d6837c976b05840c94bb387ca02325d8c3d7175f059423d45c78b5a171a35ac1610329066e37c86b4832f066c04081968b93110c2e44bad8b2a17225d5c5950b5617125d4c25f0aa52e9e1ed83aa88fb0cdc5d3447988fa022423c4ba7876a2e961e983aa83a7172c18a86ff0e0219fa0e2c1d3038a006a5d1c58d0b952e8638686fc973f06ac10c4b9d8b1a16e425d86ef0d8f1c043634225844a2e6e2e586570dca1c125ccc5250b9d2e5e2708b82972b0fac1fc808c972716e45c8c5d70dda2e3e386870a971b03340924b8b919e10cc4514b898b1a168c2dd4b87880e102400d4b8585420bac16b4b83835609840f04b8184e208922dbc58d0b6d) (ReplayFast.packedGroup 6 0x109c07b4dd9811202140cc4dd78a8e12a42724dd58776374e19b83aa9ba302d4099810e9b9f11240884dcd863a0b7a6e5c3450b11372622888909b4f369c29847358e6a1c6406b875e9b8f16ac5e74dc58a7e370e2d785e28adf32441c8441b8ada15bc20d4dc182c6359a6dfc143028200dc03643c387420f0a6dec4a109810d6e1ad8369003531b60078c6c8de30c8c136855a8dc3164c37846c98d921b826ddc1c7057536e628c8cee97d316bc5f44db78b562f926dac5ad17c9122e35e848a9b6713d46184db1869a12e26d7c58d1a2d36b62dd8d999b321bba6d5c43d084d19a636586689b530a641574da78d72186a6d2c58d0b9530ae2c682f706151bc63338c2a8d4f163421986e70e061a94378441b88360abc33586a69b4717cc2fd85589b43007c685c3c71a151bde37b82c29b3b19ac6ce46f78bfa1bda6cfc59b0b9d312614d8bbc8d47007c02486111891106635184188b6f16342db4d9d8dee16e26cdc03b00d936662c98bd6835f06bc0d885888d27120404083fe87330f1c19983750d260e626cbc0af07fd36561e5833309aa0dd26c9c3c90d853646129815d1829363e19f837c9b1b0284116806c9b1716942eb4d898156361e0b1808c9b0b115c23e4d83815636060b2808c8457096411581a7043135fe0b1825d063e0c1a385c70b0dd935f65c181fa9af716346bcc6ff171135de13881d29aeb17ec37a4d738a2614641d5443b88760b1e357860a857f0afc2b782c69ae308741034d6f807a03da6b6c4e103c135ae0a980bb021929e60f48a789ad3184402c4c9f805a327a6b3c2630119359628c850c9ac7105c21b4621882e18840244d61816602ec4fe46218c4203726afc3c100da147c1ff45ef8bde180a315c0b30266054c086862b01fd3576020801a9ab709140d0821d041135661e784cf06e9355e0b38d55818a040a16dc16905b6098c1834d5385b622626a8c0a100d91c4e662832a8977126c25d46c189161b043894d4f850a0caa6a6c2cf1759352e0e382b681f702fc09140f581f6003c07a4d4984c60c326a3c405084d351628a85ce9a87028c1ff4d418b2217ca69fc5910d46106a69ec6a3083d34ee2c985f29a73028c03646eb880a10a21d9c6eb076517de2fb86ef1a4934de202842c9a6b0a442b34d33839e0aea698c29905e60b0a697c21305c934b6251850a9a5715ec2e74d29831e0c92693c11d08ad1afe24786bf0b751ace3598bd5083534962cf85ba9a470a4419546f18de2106c2b685ba894b129c252801a9a43101422a4d1f8afe11520c6c18d030e023268ec1cf056d346e109850c8b6f1bfc2db4d198b3a345e37f85ba8bbf177c1704d1587ae0ff40464d1384c60b6c6144d1198263052687c3cb0d85343601d806a9a170ccc67d4d0982ca02b462e4d07826a0162682c0251a0702640254d018952142a67fc095075e00ac02e4cfd804a33ee1ba8cf998a601225c6c03100d5040606281008a4b14941e1444f889e2e3231cc0590c7205fa67bc313029e011a67ac0bf02be04dc0914cbb8a2e32ea093c123024e033422a4651843a06843284cf38aea173a678c163033131fe54b8a99079a31fa65cccb90aa531fe1c18a90974712c463f44dd87ae120226bc0170182030c1be84d709ba162211acba3027a00dc11a8233198633be2cc85ce99db097414b4ceb86820cfc2c44ce9877a173a37dc2350df5150e2a185e299cf15f45f24ce58c02013a671c163060d33860b6808c99bf12540cc4cdd8c22016a66dc5190a2133662a585e299af0c6c1834cd58a2a14e42874cd3810e064a668c563052d12f624d84bc999f094460a45658aca173a666c171060d332e16a824f0c62308c66580070415332e16a8155021933260b18192998f0bec0464cc584ba05c462f4bb382e22eca661c0f301f6030415b4cc18aa612a42884cbf865e0db229dc53b011930d60b68c348c73183c31c4cb387ca32ca1f0c3e106f932f612384d10aae14c25d9c26b176532ee2518510997312a42754cb78a2a144265acc1f02fd2de65bd83d116f132ce2f08ca4996318c40874caf85360b5a656c0ff001b2f0c0064cab88b6120a654c2a105b219d633a86fc994f16542e74bcb848e13442ab8bcb03b106ee25b81ba994b09ac2a94ca3802a0752650c0e30382006a64fc41701b9327607f862b021d324e64983069937199c1564c998a22128c25881d4992f0b4c1834c958c4e013a331c59b0b2a0b422b9c5730cc5324e13585e299230f541be4c8f82a602ec07f4c8d84d6322e1f1808c9913146c11d4651848a19441044c878a32173a642c5e104d60c3261ecbbf0979303600a80c705720752604c3630a42226e44d84c0976f0b4c18883068fa3052c0978021008d1c3605183bf00d91c26160870797ae19ba382c51b0479193e10e81a10c9d1c0619d83390b111bee28c806c8c4f189c30046f9858219b43314237846e173a379c0950052088c60446eb8d421b9a374c0bd1771193e122864e8dcb092461e46db8792303236cc595176d1b5e0a680fe8c8b093432245c98b2a172225ec58f09790abe2c982ae8563164c158441f8b22107a20ec5910839106e2c8841a8b7316342dc45bd8b1a16f220cc591083112e62c784b88977163c25d46d38de61ba2338c6f30ce11b2637986c88cab1c0432a46ab8dd61aaa320c6eb0c81)) (q (ReplayFast.packedGroup 6 0x3c3678688c89a4b045c22b46f78b3e1bdc692483b85e620ea7a0cb2715b608745884f3f8a2214f410c4f3d81c6006a79dc2a5054e006a68bc58d1d52345a386c03b0e192e462cf8b909e7309a40f0483b85ee20ea79bc0ed05753cd65c3801b01ca10a2799cb3d164e0c4c55e4ef59dea1daa798c5b10b113cbe06080c30b110bbe1778d8a9e5b103422b47fb85ee1fea795cc230c6d3ca62cb8f26998f0be46634f278a36173a792c587084d20ae27884f510553c8e08e845a9e4315fc2134f1f830e04dc6a44f1d810602041864f1b8592348a78cc25d06193c5e78482b69e2b0bcc18a4f138b3e238a788c7f5037220c2787c2cb06493a3e2d68e8e8bff0bcc2ff8d8a9e1b100c4524df38b1a37cc46d4ef985323be47264f0b8b1e122a77cc4311df210a2256c4ab09591c2e2cf870a9e1307040e6801a9e0f0dec2754f059d561fda781c30d04d6099c27446d38532169c3694f018b4636ce2c78db28bf313d42fc4dc58a7e371466285669dff11046e34efd88be3062360c6c10bb1328e01e8ca29aef0ba46bb4efb859a1712463c463118d3be60688bbc9def163c5eb4ef588c61da2244c59109113bce1ee847a87e70f9c1f94ef1859a36da777c141028600dc07b4eed9d92116a775c57f17c93ba60e9827111c12e465c885ba9dcf03240824ee58b5e1792771c0ad03323b8604483fe9dbf073c2624c2f8b1a30ba76ecbf50d213b6e008801501ed3b6601d81449daf06cc74c4ed58b022f926a4c2e51a920b822adc2710ab5103e00c840e993706cc64d4ed384b20b7a75ac1091d693b4627581e707213b3e0a08145013e01b2766c1d1098d17e613885f8894f0a642d182c0881f005420784a69d973afc16f4ea98b3e3aa2764c3dd09013b1e19281ef064d3b160b181409be316346f84ec39d7e0b82760c29917793afe15482ab00353af61898aca9d770bf41924eb98282051404f819897ef03745fb817e9cc30bf42f344a78b2e0aa425385888bab17fc2ea451d8a3a393a290c5211cc13ade0f384e89d6b05d40a04e4d8b4636b25ecc4a109890c665ec83189c6b393471a4eb3826e0492758c52109813abe2318c189d5b0a040fb48c388c6230a5dec59317793aae0dc8e9891a3118c4684ea98b42237a340c17b0d013a9e25381c309853a9617981d28bf317e42dc4ea3861a0b7a34bc6b90d2d3a861a684189d3f100c20c4e9d8aea15dc2724e9b8b0216142724e9985323a5e2c98c9a9c6b0bf471a46cd8d9e1a5a20fc41f0d992e7624d85a1173919a61488322856319a415844198b22106262dc29318b53a562d585e29d2716a42c784f118613a462d58e8f88862f3a746c03900e13a2e2198dac9d1306e4743c29905593a161a18dca9d072f940f48566844f015c11343b380ae0eca740c03900d539fe1798bda8d4b028c035441f8d4a107a73ec201171a0902723c40d0242115a20ece47083939ee0e5823a9c6b38d42f34e798806230a73bc4e90b6139d60bd87789ce7039400d4e7181120c32634c42708520cdc6344e6f817e03c2736c58d0b1e209a735c01502550fce1f9808c9cd3169c17985d69ccf005c00980f69ccb04540a14e638ad616e25efcbdf195d31262c98c489cbb107435286cc868b0d1472e4e6186c636f272fc167018a049272ec3370981393617e8e4c9cb7126c70e4e598b5a1392340c3190d0216e272bc08703311c2e38585ba90970bbc4254b89850a0902353c0d70d4d19963328b889cab16342c888109b1714a46c54e5382be0232617cbd70dde30ba333c667056139460e584c69c9f165c2e74e4d8a0e17a2725c38309d139262d585e69c8f15c41574e4588661cea31cc0930c7132860e68ca0981b02f46064e1f812e05fa349c3d70d25135e1f184d69c1b146c70f405d816a3832014c02900b9373e0ab8dce9abf028c6af4d8984ba3622683c0271a0d1b9604d86e486171634185447f82d611fa70cc16b1c31383e0138e0e9c8713bc25d4d6d84d235b2720c2f317c532160b88c849a670b2469946fb81461bea696c5171a59113e0b5844e973f09845cf42279736089a71fc03903a938f608e84589c770f9471cc265011938de00c81e09c6b160416f4e338b5a170a718c58509d538be2518517098535ce6b9850c9c5b0a8c1704371865e0dc2715c0a300dd33ee10e8c4a86df33ec1b74e2989421392619c01f18652e3604e8b8c9c4f101422b40fb82d603ea256c4ad00353896172830e88ff0f74228847e9c471464257839f0a1538860d281e09c3f084c11d4e1d85322e826eec4d51bb91af609c806a891f1af42474e1b8a6e13a270cc4510249385e0a6809b17f938560a68e13816603fa708c15b01fd32d60a680971969383e09a809300b53836013813301b9382e2bf8428996b32d4024405d84460172704c099048e1b0c5fe860100020122703c1a317e130461268c109c0b147c2e74e038b4636746d44e018a8a1792332c6ef0cca36a26ffc4a1098513b63338da889d313b42be84e89bfb007c6014dfb8aca07fa6fccb0f043e2c8a6fbc59f0ba937d60cf8de09be7167c68b4df18dfe16f267dc00b000633ea6f7c51d098137b61a98deb8d12180a6f4c28d065533f61978cfc9bcf311413b43b7876e173a6f2c11d0281378e283850909c937861238bf086df0dbc0ec4ddf833e377612a81d89bb7) (q (ReplayFast.packedGroup 6 0x28141318f8713da012c304866118420c32368c55709a2091c49181d90c9a1b445f384f8a053134481441f383e6282281cc10713f540de15e89faa06b0794504494b8292041a43bcd5713f921be2ab8a0704ba318a430c4d5065e0f3c1ba465f98960c4c0a7865e90af21bc2198860907320e4175885690ab21dc1758854906f0bcc17b88368f9b0bcc41c47c58f8a0bcc17587cc90b33884100483b9076216241ac2f71069249e4a58221124d40ce04b817ca0631bc43964e3789c20f8c1348e3706f940be4c084b9127540b61978d588a8711c42a1404180820daa351c0910d450eee01d85970b320eea815c03f01f10eee19b83ba98cb165c2cc801118c940a612a807e928b274425c8944a04f047c7164f978b5a14dc7cb502580120db2811c2e502d20b7a810c5951a891ace20186b30895213e42782eb10d5407e28a8f4f0a7a159a80ec2910401406e1388318a033167c5c950178b32351280ac43d085115b62b68dae9fe30b346da4fef8b26074a6fccdf9146138c62c08e309fb70e3c5d64fab940212dc5064c51826205fa36dc6db18a2373a731c5af055f12a47ed429f88b63eac22a40d3853e034c1574bbf977e390a412c82b104613cc4124baf88a22eba626cc4d09cd36762d18d9d1d0d34ee34786a88b171a5c1b944b99fde3fc420b9015202e165c2c5876d1a762f5c36586ef1cc612e280bc5950ee5314e6298f82a02b166c3995013831e1262808c19f048e0762807cc530099403624283fe87770eec1b5500b8722343605183bf1a1940261bf89ca904f165c2ca859b104e035c3db500782b2384a801c5970b2a16647fd50018b2e400480183f71ffb3ff43c0900589e61e0a801c4331ffe13c43bc50018b2e166445084f1113d3ffe219877a9ffb13d427887889ff722dc45dc8bd09de22ea7fcc5970b323fe4459c4f309ea22ca7fcc5970b323fde45a84f111713fc62ca87730b2e3fc47fac76d1fe713d43b84ff19fde10cc1fb876a9fdf16643ad4ef59dea1dd27f6c51b095214327f5c2c90cd13fa62548fe78a8a14327f2c58f18613f8e797801a9fc3151425485af09cd3f7e17e83229fbb116c07d8454841f083c1724fdb8a8a13927ecc09918813f5e0e585230985360e1f28d829fab0b440fc4ad182d62b42578c251049a09145784fd3862609243794c45988a31023d9c4f50f6537de2318df697ef02cc0a68bf6813b00c404e4fd1807234e27e7c03f084d1cc62c885930e61149625485249f9b0ee401b8d389f9702fc06184569f9314dc6804fc784ca3d8241cc87905ee20e26f6c02506620ebc6f68fc58122012a7e1cf5d0bcd3f0605684989f7f10fc5e7484b90d2212c4714d758aae1fd22afcd750abd3ef615a832a8cbf060431e865e9f7700540784059803e01627dcc26b1c493ede05d810e835f06bc10c4fb5829a011a7d9c01f19693ec622381249f5f06bc44c4c45988a09d27d6c333078e0dd216cc2a105b13eae0b581229f5305bc0834fa78cc21b92327ca071402193c5024fa5941627ec15e8a02994f146c6534fa382c206627d0c03301ed3de647688b3086623ea6efc3db067a0df2688c4d11bbe193436884f697e334441ba800b17e11d4e3a5817b0e291c863a9877f02f61c8234bc6970a610b1628b8f78801b00341624f9f8742116a7cec46d08ad11ae23583d308a93e6e04c8de700953e661348e2098573b5415b472989d20e140ff42c585820b140ac80fe8e4b0f741d546f18e5210cc39246b788ce043c5ff86b68d9314a42798c2a8d8f146465344bb8a5212ec36286c705d21b7c37845598ab21b2425c4f978952139a7cacb87084d32be1018cae9b170ea422a46c59b161b147214f9389c20e427c8ce33059e2e0c0fc4f8f808223426a1c3b91a852d1e26a84d1168d3e360af80ad180d3d6601080b5025e025c0878f5900913e2e0ad8e129f130f3465f40df8c522fd406f4f8781523e160b88c5c9f070f1c199836c9f0302d40a5810e836308640d8850a9eff121c0a88e1e9efb031470c4621804218827bdc0a307a60ee4035801307553de6251850c9eef14e42b34f758a7214327b9cafb057a2cf27b8c4a91a35177e2c0857f023a177c6934f6f983e01227b6c0d71779000600080fe9aeb35d42dc45ef8bde012a7b5c2a105d60b02796c51f051a159a68dc51b1a35149628a8f2c80cf019c2924e518a463942014c09500510f0e28c83c29a0f024c6834e6d8b2639b270ec5931c393da667c836c8c93192430380490006076269ec5911a7909f6145827d01193d9e21e84989ecb16bc2a885e49ec71304753835a9ec302b46134f5f83223d726c1c25f1b053d7618082ff011918ae5448a33154e18ac5304f5b8afe1604067409d813a01b27accbff0c053d5e26f85889eab063c0a34f53815207fa72bc0831cad3d460af812a90f700fc07b485990b221ea761c01b02323b0a51acadd146a08845894f2d8a6e1432735ce6b04312c2e5888b27043e28ca56ac12b02852b460b882e0944328845858a2b04422b52510ca21043a088c5134a219442087c56843198b1a0c6208dc11b1e593d3e12c825f0a193d3612c82189e972b6c5198223164d3d2602084c09e8f0a8c15c4f4582d204aa468c33700350d0e1a183aa919323444644e558b2639527a1c113028205840674d318b4e34c242cc2eb10b1) (ReplayFast.packedGroup 6 0x46431346b984ba2eda313c0cf140e02ac7ab89fb0da20af45058a090636064a30ec0cf140e097c8288f5713f6056c2f8c07901622ff20fac1f513d911a626a8bf0819f35847ab89fb02b601fc507807918422fc2005c0cf0016285c368825f189e002c1ec8a16819f002c50b83d9140e35847ab89fb02a601e435c861d0d76033c50182bd141617c40058a170212005c00786d10db6284c43786271eae27ec0058a1702a624942e88469089228445f9c4fd0b9d21be7ab89fb0da204240058a17140e17c40678a03057a282c36d8a131ac2054c03c86b90c3a1aec30b8bff016221bc2e8846908924132437c6d1061e141c1698dce8db7005c00785e1061e3afc65582e48d733d5c4fd80cf14060af450585f10016285c084807f141e005c00786d1079a0f1c5098a110bc2141c313c30f1d7e38922f8c00b142e033c298cfab14050c761358bb68017033c5018f5713f6054c03f8a0f00f213541e7800b057a381c505400b80fe283c0678a0309aa3d5c4fd80b10da2002c0478d61011a281c15e83d707a6282c5048a1314220c6c64b86da801701fc50783cf019e280c26a8f5713f6054c03c861b0c3a2fcc34c8ddd00160dd2067c015019e0c746b08a0709b7096c0f0431d819e0c747ab89fb02a601fc507807909b6285c50481ed142a27b426785f089b7033c00a8f38863b01fc5078015079e3ce450b40cf82123d5c03f80cf02120c7413384db1eae27ec0a980b10da20f64046862720a9136e03f8f5720a2033a18ec10900fe3d5c36880cf04d20c741e2808d015a02bc054904713fd0c767ab807f0212033c134905109923d5c4fd815300fe283c03c8a0903da17c44f640cf9eb63a6c2728583019d01fe7ab89fb00f2249464884c920ba01fc50184e1142e285418e89fd02a6136c30d86610d7214c45058c8d140e155c33d82f30a6914c67ab89fb20ba2494648807f14060c744fe815300f2136c30d86b9142a138450b84c90da221bc29844db992201fc50181df0da2023c630431d8196033426d407f9bc227b464884c91eae27ec15e807f14162824039814d02a627fc4fe831d05b633965028c111802339203fcf5713f60af450580791922132482e8e070da201fc6318a0680ff37844f6905d1922132403c8d6100fd381e12e8263140e28146b08e069bc33d5c4fd905f0da2324482e8f5713f634444ff814d2092132412e81df04c6281c5018a051ac2378282fca0b057a3e967d28a02a0bb41741c289eca0bb417403b804ea0bb02c403d8f570c4e27ea648c0171921416e03c8c02a0af32345015029a0522852828c6d1011e309a7abc6d1020d136e26d84e30b1101e600a8925048641447ab8a1703c201e44fd80c70192136203cc0790162415c07f5059815a27fa82bc2430da23d5c50b801520a207842a3808d00ea2f0c30390558152414e02789ec9eaf3d5c8285049815231827abc24b2091373e6e78a1089b313647ab5051849a280a655c5e119561034241424d84aa285c36883d90499413e2f1857d0a15412e12f8c269b23025c0244cbd84a20822368ccbd140e364436889ec997b28546c889ed1a2227fc65e8a030292091c04d8385141e134c82b8bf09b2332f45018d91012e27fc0b08163209d364665e8a0320a6284c825804f0c0218146028d9120a2282a825d055142e01dc8298a13079a283c8258ce4a0a732f48298a02a0ab32f450183d120a9415e65e8a03079a4156509905382de05c4827cbb713f5412e6008c0500fa32f4501904b099230440ec8a05000e413c4fd82bd1416058c36b89fea09f05bc50983c9209b141c508504b997a280c8268a0b2096284c0b79036a09b05c4509904b8792377c5084cbda09232f46b0c09b013227fc68889ec997b412c0a48a0903da07944f68a151402413c8268609142619848298a0b0492364c5088cbd13f605844ff831319f619ec5028507142d32f650481ed20a628548268a132096301465e89ff02be35847085053a0963014828c14902da05a44fd8d6101fd412e300904f209519ee125867aa09f412404c804ea09b05c40b28cbd13fd412e7d289eca09332345034cbd991a32f450b9047940e31164f68a0b0626092404b90351402008c622821d140a2e5c5c18a0f0992141c6858a10997b27b404b8a0b191a281c2ab86e50cba40d43028c41140132360f48a088cf7155c13c41a3811a359c121826704ba28145018a07034632340ec864d0cf632f2822c4cf201e0dca821c4e120830f8c1be4f6980fa01d41218333208213247108a0100463da2820c0751a16008c81d50398156319a366ca0d065e1b32688cd111f4b07b45044d11940634440528fa51f57021c1358a0b057a40e27d2c3d91ec2319c0b18fa49a230e2c50a8a03142e3eac0f98d109f5728542ab89229a2328047d58d10991b134c2688a0f191a285a6f0c1a31bc140fe12d825d207b280c5dbc2bd1415081e122821d188a2edc1034cab82e217842838caa99af335c504503b94120794500469d83e62802053c0a701190936123824d140e1a745024f8787b2178424884809abb1c046ae4d55829205340a589fb1aaa27f2610c4d3142921de0ad815710ee27ea5f3c3211411248e50386d183ea282213bc21d04ed1b362678fab1ab21b3427b400385d2155c2688247197a14bc1e885d1142605c436880030346)))) (q (q (ReplayFast.packedGroup 6 0x2282313c3dd1b01067e0cf8a2d1446087451445f18be21dca30ec16b1de517c63b585db88661d6a2acc28d064514d6277849b0ab114c629382c48a5f146c28544938532326c717447f81763272234c429071210b21cccd271e462b44764436f82e2120218ec3a119b50bd60af8e6b1e8e02fc759425984d6361a126c38d1e6907ce04d81f2840f213c17982f70e79068e09a8fd2833f067c586822115ad067e111821f15a5032e12f8cd0811f154c1ef851080f30ee4037400b87361464680400380f2280c64680791406067c4f68003140e092c122800b142e28145078b831ed2137c6f18a1080f30934001400b80060914502824b142e091c5cb8a028007032c056800b033e27fc03c8a0f000640ec0cf89ed0346281c065808f01061b4462086010c12308c3308259140a33ec1038a0a84b3182433086010d36068c503800b00f2283c065808f17062e5c2648a17142a155c33d86e50622282c78e85d10a5d01e67ab89fb0196067c1e783cd015a285c03c8a1280170c7400542078342081a005c2591406068c50380cb011e067c4f68c03003a0094011800b141909667ab89fb01960bd412c431d81963d5c4fd82f5829a416212cc1a3140e3d5c4fd819f1c1227b20d1c0af0195002e50081a50196020c0cf89ed00160784264801b11a20cd45088c47141d056624986b881970e641b78a0f02b209645018247033e27b46b080cb182a1814682837f1419032e0d1836f141e0f54368808d04d6032c50541a3942e0dbc50783d50732056412c8a03048e067c4f68d610da20c748148a150cba1b542ab84d1034619ec29a82f514150e661b78a0f02b20964501819f13da358436883c51eae40dc5058d67140a0e6450b837f141a00940248601142a30042688c1087330e64509825914063d5c81b8bb314150e6612c8a031eae40dc50586d107a20f2450b8a1104d6301a1b7c36f00f60e621b7c19f13da05646b082591406091c610836e8733056412c8a03048e35841cc8a17079e11a21ccc15904b2280c123819f13da358450a84d3188e28442838ce484ef008c02586011846356a12cc25904c228141348a1702b2358450a8557206a194450042598da2301c508827704b2283a13bc6d118c10966368825918ba284a12cca1502b2067c4f686d1011a0f6450b84cf049621dc6234255848a09da0acca07142a415c0ac86d109a2134c50b8a0f04be322a0acd0570732285c36882550c2a0234502815918223004300819f20a5095612a819f13da1b4404583c504b20dbc6318a0e84b3067c12c89ec87331b4403f41f3849630520cfc92303e611fc50b80a90da20e641ea808d14023e9450a85570486358468889ff09a2067c0ec8bcb0c8e087432e8a050dca098c505447f81521b441cc83d5011a35841368d1113fe09941358a0b062607cc3274399815234444ff86d1141e0e6423f8a1707b20234134826504d6280c5028a0b1822191c32e8cfb0d3911fe5078a150aae07cc1c586cc873302a450a86d109a6133c5018a1704d2309a18ecd610c0a013a12cc6d102b2025c4ff808f04b22e540cc42599ac2281c04b8be713fd05667ab89fb1ac240fc50340cd8a360902001c37f141a27b43688a03049a000c50880cd142e01fc5038d050c020564505800b0da2040c81b41598da201fc5038d6107aa09ac7b0808d07e62e544ff83fb019e284c2f08692819f05446c940cd8006284450189ed06fe28341ea86d107960334046808f015a40a46aa89fe819b285450184d1079627b401286d10106068c50580cf140a09645038d612052032e0ac894b13f5000e501824d13da0dfc5068025142a032c50b84d1000603345038259140a033e6088c010c020132066ca15140613444f68d611a0a155c300860918021a6c3308c110cf628141318a0b05e614ba001c37f141a009450a83d50da20234631808f015a281c02589ff0aae1804304869b0cc2000c3728a0a81970cf41bf8a0d13da1b4403f8a071a0a18046008507140a304426490408163410c0fd407f815e412a03cc6d100f2097c62f407993fe27b4503807f140631141e286d100f2178424086d1172901fe03c807700f601f436882bd14163214188807f090a34540c18cb30c7a1324324407f8bc20f14240407984d209ac81e400b924a005c03f8a0f001627f406580cd00f20f141e783cd078e285c5098a1108a20eac28185890bb60fbc23f4079801627f47ab89fb00f202c436880cf14260c741cc8a1707ca02340568c6b13fe385c503439980fe283c2f88a0309aa033c509831d0c3a3d5c4fd807917e2053468489fe863b17c4501807f141e3d5c4fd831d0732285c26a82bd1416098c5028c110c9a1a646ca8861142211f450643998be214c218ec5f114063d5c4fd8399063a285a1ccc00b13fa033c50984511422111c2f88a0300fe283c26a83988be3189c12d8a071ac23d5c4fd8267141605642f846b987ba2eba313c0cf142618747ab89fb0da234241eb89ff011a053405489ed00fe283c03c80048c3b1b440478c5c83eb13240f040cf819e280c7ab89fb02b632345038a091ac207b40f289ed1402008c82d40cf8c4e27fc0678a0700fe283c30e8a1709aa3d5c4fd807914121ae404b81f48d73056c5f84627819e281c35c8f5713f61b4431382bd19ae282a35ccf570d7227ea313c00b13fa) (q (ReplayFast.packedGroup 6 0x11ea7d7c43310253be62008ef89f571bf45c78e4105e6121c5ed4f139e2636ba7d2c16b09010b5e17982d69f0f03d40014f81810a0a5a7bbc2c51976152c1d54f759e5e03ca7b9c1d10386006a7b8c325198a12627b5c0c310f513162628583084d3cb6041808b07fd2f466cb8bd107fd220e2198882942f3bd45a645599e5a285c2ac4111816a04427b4c2891c191de63bc84330ebd3d8e1ac8f349ec3003c0364f1b830a045c6df4efd812e33f2634c3ed07f6023237bcdd718d103be07786f69c6b05ac22d4dd79f9e10a24fec0bf02511bde073801a8ddb06444fe46e3817e03ca33bc5371a69167e7f58f1b094f058c371819485af2f6c0ba8efd09310a8617b82a10b3e16ec37b86ef0dda19dc33682d7094d1c4e0c78713202534062a38549011933562a38dd707b634020d8c5390a2a193c0d88cd485fb38d417e4f5b970e10a2669ccd30bc52e5e7e58b9684f709ec143808c99c7338c2f44e0b9c1605127acc0ed1e8d3d5e2cc8f26942b097c50a4ec582d23b1275dc3d70bd10bf617e82c905ea3f7c75d9027051e065271ac2f5192f11b471a42f585fa38b464b82a305923f7c75d8d4b04fe0bd27a8c0a100dd3cfe5d18d1a9d9b14e463985e30afe15f422b82db1819347e68f8eb09cf7166c6a2456d8a7211b47588ecd18e615fc60682db1f39049e0938458883315b420c42638a323f9a0d8c263036233647d74cd599aa39ec6064f3d8a2a14e4730904f0a1633142be864e9e730a247304f239cc63f844488a0e99b315fc1a1844d19b13bce28085ce90ab349c14788549db312a42a285129dab13fc2e74e018b5e38026c5ccd71b16006a766c46d0b0615f422a85031d613b265d185889d6715147b84eb188da178a753c3030a9a179273dc4af0e4914c610185309cc314547bb4e359cc215fc71a84549cd711b424c4e398a8a370a705cf51028d38260af813703250d761ae84268ce71aec09e80f101ea030c3394e0781d23cf225dc4ef097537f619783509bd714646cf4de78a36143264bc2a3192d37867df843f1c1537762cb85170b9d373e22383aa9b8b161c2164da580da04fa5b3c1cf1c5d2c1e5b38b0709a62d726d1c66b1b49365624d8e1c9b273dcc5444d8781da10b46c1c587057136061b2889a9adf13cc5014d61842e0b926aac03f1db1350e28d8d2b1a5d349e7ae89fa835f142c2888265035d0d8e1b18eb09a2b015c0014d118bc60c3a226c44d07ba0d0a54cc58f0b2222da549c3791d352a4654c8a9107922a4a54cc3cd078e2a6267cc4171245339620b802d06a9337e2c48cd7881a102c00d44838bca120a669c5e7142e1262668c081010611b418385e8920b2e2c47048f991f2241441986a7117d333628d84b104221432659cb830a1932ae0258c310042000a64ec2130e09326e04c8de71a09325e17e82de992700cc7f14c918a2a159a52ccb55168e2bfa52ac00314aa087c52c4c8d8e3a035c39c490392062414277890099171fc43fa84ef0fd531d62f28d830bcd31865e28c8e97d700846c84881997e0094807485586463d7c195441f869a107c6d84837810a02240c9467d85d619f418b481f8a8a340233ac3df0755042e08586748a4b080c292473b85323db238fc7650e3e035c39d47fd85d61ff233ac67517d51e7e447879f0d4e22023cbc81f0f2e05ec400462d84a6093c57642d9906e215216bc2d905ae323c3168c109737052c5cd4a0f8952283a50bc0ad142d317e0a58f5890df00944374c5d82e23e1a628c14d2065313e0b28cde97d337145f440cb815e032a623c161183531167fc90029863007c7e24c2787a6350a610c12f1f01303628a8f748d7704f435d46cd826e1b3244dc51711352ff628a8fc897df059c5f74bfb81662fea5f8c5151e7d1b4e2c986d297cf02646854bb7801e30325d7c50b0a220f8c71c4ba790b207fa35ec09f0d791876228861c9737024c6284b9781e203d401f8d4680b3087c02c435f807a006c6b781d506be3e52586c1691acd0b0633882c095af14a46d14ad3851e062c1954a2d82ca31d2514c0bd019210a2389c7131a51288e27a8c2e8dbb175c36e855c942f0f6412c46458cf23dac3228b84942b09a40ff45238a460a1473d4a13940e2e0c16f4a11812237f223ac475011a11dc7e1447588ea3362114c057173608a2507c5451a02144c28d8b9e87870fdc22243a187423f7420680f3007e00dc1e14a0d8a22142c505c2650aa514d6294853494132bb416a8af2940f099c0f049fb93f6179a33ec67d058128162d18a038b1a30c2500c2fd13f63982263c517098d1f2e17b87ca93ff2e9c19349fd851e0caa32dc14d02fd153e2d784710a9e178a2d0c4f10b42196a4fdc3250646360c2f249ed84ce33324a5c08319a51d8615a8d6e8e371c6c3b080d70e6d24960528dc08d5710dc35486ab0d1e18ec1b6807b00ee05fa491c3cd090e0db469d843691a3324c2f34877896e01346f5835490df3dfc60f8d908c4302d43104861828600dc0a0484f807a00e40a246db99f23e0a123c24718051b5628f8cee8da302fc09246a5806e1a92366c0bf02be049235dc09f0d7300dc035469d9daa0ae233dc46f1a49197600c821904ca388a185c4f50615129625284c48ca3146c109823e8c9f14e42f2464d9ec63a9c252835b1d99192629b8f708a7714f429d46479ffe) (ReplayFast.packedGroup 6 0x3f4c147827f059211145f2857f06ae0e9c82d808d19ea0e8c22d43a7830a34940b88f0e86af0b24066810b1fa611145f281cf1b6a40dc0f18bbb074e0d5c62b83e10a82411a1f0c8c7208d0d5e0668fd3088a071c14786c706ad0e9e0858fd3088a0b245f28bbb16a50d5e0c28f0f02d236fa085c0cd04fe0d5c78480bf074e042c36f8c6282170e9c1ab82c9021636d482b837c8217033411583a706ae3c2405f80c30592073c0e081cd11c60a3c0f880d10366166c26b810b0dfe377c1f0845c8dff0dec1d083fe821717c422286ff0ade0d2408546ff86f612a46b9422990821bfc3dd8d790fd608a43db47bb89de13d43dd82290fe11bfe68b87bf04521fd236fc2fb1c590e9e06683570592073c0e081cd11c607c42cd83a7072212fe674836a874f03341d38a2d198a3b1a1d3c0cd03820b240e6835711c6111478480bf0186073c14784bf1c5a0ba466386df074e117236fcbe50b3a36d45a987710a821db42c784ef18321e2a2a0c5410d6213bc46188da8d63231446f45418a8213bc4654541918a23da25fc2c9019a07040e6835711c611145f2857d1b6a415c5d4822b20c1042e54c86ff097e15044818d3d1176042a2a0cea90b7512fe2db8d3d097e22da1abc0cd03e20acc0e6859b002e03cc204835906ae353429f839086af03340e6801701e61104204859b05660d5c29fc37906823cc21abc01701e60d640f1828f06ae16c46e584af068d112e47086df0ab90d5e00b84ad09d240d41ec80e9873e0ffa066c2c90b362f0415d82b70b02161415280e9192603341488feb03f2281c2a0853f1525033616482bb056e160415280e900a62f041ab844b13f6349c1958d83027a033444c905c8ad32324472444b85920d5c0fc844b056e03a4152903f05922f040fc859b05760adc2c08585054a324c0298a0f030a0caa225c2c906ae2f04253435785920adc2c082a501d2014c5e0827f050a08642b4844b1fa60b2415b80e90b360aec2c08585054a324c1ab8bc104fe0a1410c81eb00a62f940478519206e11142f886b10a262ea45f08d928d630e941ff444b85922f0415b82a504fe0a1410c858101d2014c2258569a0ba349a225c2c901d2014415b82bb19863f242c3842705920adc2c08be501d2014415d8cc31f920a142f6859b0b0a0a946498357178209fc10c88550b0e10c41c383470726023c1d484fd08f228d46bd890311c2169c464844b05d20c940ba88f513d22dac57584b70215112e5f18c190e1e163c2b486b1089623aa51acdf1146a1f921abc379209d03a6164901d0592080416482b704fe417c7e980e906ae416250bc479142d0d5e2c08be506f23a6c222839106ae0f646cb48f5919214a447d8f0b11e9417e16482b70b022f9416481fd04fe41645e082b7054a0a1410c858520be111473a839106f61384830cd651b2d417e164827f20b20adc15282a70b0a161c80a8fc906f23a6c1a383d9073e365a82ec5850b02152c2f183dd0a251b7e36f8ef711b1416e82d82ca82171edc475810b10a5416e62b8f0ea0b30adc0fe82a503c1415e5f08bc71e1d415605d8c9481bf02cc06f8e12a0a7159410050518d9a38b27dccfb90a25302e60583229bd3062419545598ab237a20cac1950651360e5e3832a91c73cec471442b9b0610aa5a9cef516a5413e0f58e3091831124460504da09a13442698b48a09b2bdc2678b00941f077c0468323074a283c5f0408f811e1432825cba30a190b2e165832aa0932b3c512822115d9411e59f8a8b057a2bf2822ccc3057506560418087032941060ff903f940e0c8a81dc0970305129e19584a706453d0e1eb8498918f231c46748e381de0ae2463c8c711c52f860458be098b305c462c836e96ab2d2458084d316a939d681d82ba883f13bc24d841e9ca30d247284d51894235423a0c4330e810e761ce845a8b6f3aa42db4c8d991a1d8a6d2c1071aae31f404081611b491d3e0828107018e3d0a38cc7191cea1d3a02cc09100b13dae2118f6a989f02b46274a998b1a2a6243bc02310ed091e04c8246a07b0f3c822424d806a093235bc1570d6d1ea601286da8cbf026c32f47a18f5210cc3d0503b807e330a81bcc7d020a0a9c15c5035868e15fc2754ea3a0463a8a819c03f06d540a60c68140a04f3d546d5501581de3c2415d4faf860a0c0c0464f178b6617c46f844098592161c20484071e2d3d561b3835901de2e1c80a4f1b831e3d5405f81429aa316bc66f4a2981023c6a42ac585054a0a9c1ad8ede846708cc6a8454f8592153a3daca290209153e2d7854f10a91ece3da84f30f651ee65c68d7c8f6b1ee427887b49ecb3aac3f1480d9eca3ebc4064f658866202a6f9c4f51be5334e1eb83d91a21154621e85af19a611cc5ca85511eca099c79084e90b060dfc6d550038f0e0bcc3a74fff85a207fa7fcc38f03fd3c862748e4b09ce0dfc7904eb789e21f32695c8c31195234e69582de8ecf1d9c21988d290730e1475b47cd8f9a20e27f3c2d1174d3f8e278876c9fbb061463448c5918a118c4664fd385923f2a7e7c64709e21de2710c291040207fc710826706453f2e0768d8705723f261b383591e751ca607481cd03821ca2074c2b7057603a479d47299c0e3cec15c4541852219a41958163061e15040ef87289df30a642d18ba18b1a172c33582ad09663be45d04fc586f6))) (q (ReplayFast.packedGroup 6 0x20414b4125824a3522085ceaf0e2d033608582c9019a06bc1478d28835f042c16480cd035e09fc147c2ff06022e5213fc30f08e2152c2f441af835e042c16480cd0a9e166c15d88430b02161415289fb19260bfc82c41af82160b2406686ed0032005c009837701e60ae42c084af0032349c147854b074a14ba066c10b1de20b2406681c1038e06bc7e5872915a6111413f828f940227ec6938899073106be06681cd039e042c77882c90b3606bc2c085af05720a3c22280f3002e0bd425f856e85eb014c0f88d831eba0c8a147c0cd038e042c16481cd035e0bf40e0859b1a8a238c6dc828f0bba226425683a517a10a3e1928bc717a106be08582fd019a07340e781c70382166c1648d451de227ec0d78899051e111417a8f75057241741148bd085eb27ec18082ff095e12a42b783f306d50a3e0e381c10592042c4fd889905fe07342cd88e308120d6425782cb0b120acc82e8d371eba3c8c1478ba684ff09fc2ef82f484ff2b4c13f85dd11320d5c7ae427f95a60c94191827f03e208ac19d43998a960d5e1d284ac845316141658f3a835f014c0f88d831a4d06562a088c6821706541fb810a832b0b240ca810b0576073415c8d331e7606bc0d98228853f0ea414f430f8dda0c8c763827f031202320d7c5850b021bb41bc84e51c6234040f18de8832b042c0d782c90bea09fc2cd819507462e520d7c10b061e0b240d781f106460cac0b1835705f22e521abc30f0366073c164822902160b2418781af03e20c8c19586ed17c2096441c41af861e073408581c106ee03cc05f82b3035e0b9436f8215842a2e520d7c30f039a042c0e0837701e602fc0e382c9056606bc191832b1132058c712826703fd08a63b787710eea12ec3b641af82160b2413f81af06ae3dc20d7c30f021607041bb81cf038e0b240d7826d0b9210c40d983ef0ee62a6411485b6835f0c3c08582c903c609b40e784310b9206bc72543779eaa10246d5430f82160b242cd88431782161c2c08585054a409c0ca8f7500a20c3c1648200861f042c164830f06ee0c7c7b8437784fe0c941abc18917290c3e164810b1782166c42185850b0e0a948138581032a3dd4028827f04da4164164884310aa16045f2838308623a6c0d7c5271af6112a0cac6ed0bea0a1469485f5031e173c62b816902860f046df410b8592042c15c8f470b0a065469186690b3e061480f830e832b0b2406681cd02163d1c15c8585038e3cec0e0819511322f841658bd0832b0b240859037057216045f280cd038e073479d85850b0e3d1c2cd81951f960d5c19e8377035e14646cb832286af111419181e307310656164810b057203340e381cd1e7616147a381c1032a08641ab439983e20e441ac85f11b250d5e16583231d8e0a3c5e383fe832b09fc0ca432988f21b1a165c39f19b5042e2cd8d45019a0acc0e681c106ae0ca40858cd70731042e06681c106ae381c19484af08ba0acc50982c901da042c2cd839d1a9a2f941659041094e15fc09b85cf070e0d1c28082e4873b17c42228a16865303340e381c106ae381c22e810b05660734164859b083e0e7466b84d719ea0ca41658c590b623a1422a441f8b360b2406681c105660d5c085845d038e381c20f8d4d0b623a14191889917c23294256c4af0a25107e164835701da03340e08e0708ba042c06881cf036610c42228be505964104191857f0afa16740ba838d070e0ba45f08347194a0e4c71184ad083e136446d8d2b0d81136647988a911ce34ac359441f8b1e107c245858f177e1ac220fc4d91162223c20f88f689b31b1447488ab118a1aca256c4ad0b1e164445a44ad918e122c46744a7871a07fa22ec0cd06ae32840718fd302160acc0e682c90b3636d425684450be211741d183a70afe0e6423c84a71f7a05d426c88e10ad22cd45be855716fd13662ce86bf0ed5129e26c8f531a01117606681cd03820d5c071810b0592129c22e44d79dda115a253c32318b2362a22ec3571fa60b246da859b019a07340e082b301c6328422284ad0216071c1d3832317c222640748f8f1816021c7a28fb881d315fc1bc84e3068e014c07443a786f21c0476843578216033415981c1039a0b242cd835701e6030c05f83a709ae16c43688cdf094e0b94284845d145a3ef2368c47906ae0e9c06682b30216073407980bf09ae17c422282c90d8e17c46bd44d7819a070416482cb0646129c8208bc7124a0b921d3c0cd039a0d5c07980bf0216073c164859b1b6a11141d384a70dbe02fc06184a91f3e3cbc63684d6874f0d5c1648db50be2111423c83a70d8f15a45a644d789ae138e0ff84e30721135e0298d0110710e9e1ab80cd039e0b246da85f1088a2d3c6f98f1286af03340e082c90812039c80a8359084e0d5c22085b101ce033420482b3039a166c764435781ce03340e082c9202a0d64204810b039a12b41bc8347094e0d5c1d482fb019a0acc2cd86d11de60b921abc32906ae28b46c54357a0a20ca2085c0cd056607040e6859b03e209fc14781e30216038c650835717460e8c0468377074e35341c88d5d00fe39da1d3c377074a3f4c164844517ca15fc1c483468747045436f4357819a042c6508fd303c6071c164903706ae35342f88a17073a315c6c9439d8816045c1ce8a288677061404683770722301c19d807f0a250d5e066810b1942) (q (ReplayFast.packedGroup 6 0x2a64071883b0675038e12d876f0ee21dd429480e2832b0acc0e382a71c1608a4767806d010204aa029c0cd01ce019c0ca82a31e8e3c7c5e081cd1a961ca40298e2306f213a413f81df03c5014e066806701ce06545e082a31a963d1c78f8729039a0a7c1f7805306f209fa029cc7d00a50a7e2a482e903c70b8408a8b9480a70b840f1811500a634020f1c485025a0b8409d81e284ff3c74781806d1cc90656073872906f2065415b8d1d019a3fc413f81e709d2149c12d80e30ee509fe0ca82b71a9603342cd827f08562e7c25583a70722137c14f427f80ce125c13f429f866e12b213fc06701ce06542558d1d1a960adc14f80cd06121214096842b173e0b2c1038fd103c727cc55c8a851f6628ba0cac0e70e520de40ca82bb1b76019c07380cd1c62078c15d8e3103ce3a6c1348013054e0c24264854704520634814814700da081c040812b075227cc52d8b3916422cec0108be6832b0de474d85270566039c07680cd1fe238bc54c825b061e038e3b8876d06161dd2033ce7b01ce019c39482f51782073c7ac827f01c60bd423c819505fb2eb42f842f5823a102c1d4845a81c7039c39480e31c46033417a80e700ce0a8c7ac827f019a1ca40718bc11e8e0b8409b83790b8e17c427481e31e663bd43a484890e990bd60778f1d07fd0a4e25682db028509fe03380e70e5212bc0718f59088a0a4c15187291c460e3c6a580cd04fd0a4e1bc8e5881df022c73840e381c6408417a40e380ce0a8c5e080e705ea3d1c29b853d052614ec08a82e50a0e1ca407180d1039a3d642cd82fd067203ba17ec53d095e158c5d38385068e10042f88d7b1a7e1d92149c05305262e9a17ac067054603342cd82f501d2033478e859b190e151c1ff42f59daa0b7a074cca504d639c2033c0e70e52019c07380e907f6004c00b8019019a388c28a84af0a16412c1d482f51a96071c144820d152607840fc42f580da0864043845c81d3019c71180e8851f13442678b0284ff3cb41cf8ba68383020c5d340e98026005c00c806701ce033425780e90a1612b428d82190106021c045806d08ba12046c540e981ce0e941d48017184e0ffc04080ad15a9019e07380e9038209fc394833500cd09fe073872901ce03a40e08019068235b413f828f038e0a240fc427f81d200646b6827f07c60de45d481ff070e2eb213fc0e90682039c0e083e304fe146c1bb427f81d200646b6833f0026005c07381c107c6166c1bc85b105fa0e8c5d48ceb00da07e41598e0a83830cf4394406780ce1ca4257865d059503a66f580e904fe0bd45f285810afa352c15b81c1051d0bf622a845b07ca3e9217ac27f019a03a407382f508e2071c7f882fd071a2eb2238cc2b04fd0f8642882eb10e50bd66738eeb05e90e8e04180850aa50bd61a3872884ff0bd413f859b094d09fe13f83e107160e8a1f0c0cd01ce166c1c882fd0e1a0f6406583ff0856080405684df0e521c04159814687470f6423842fd942a154c7c08ba684ff039c7e5844481d30bd40738729066e361c1ef8503019a166c13f82b7039e3a1417e8bad0b62032c29b80e885fb004c6d281b3003211142d682fd0a7a07840658ff885fb0f7c1848553010e09a41d4848105fa0c2416c87cd07460f8213fc0e70e520cdc1ef859b04fe11c4253c5610b9d11c61ff8053072109fe2c080e70e520cdc6c3827e88bb066456a42c18b4e175c160871088972b44240442b89d2032c0ff441f879a3bf21cfc0af052d0dde1bc8a0c85df214c47f887512020bbc47d43579fee22f2092c20109b607f2073c1250b920bd409283f701ce073c3b987710eda288c3ba433b8e4e3ba43a5430f91ca169c5c9425b8e960bcc3ba40e7819a039c8228051024a08040fe81af04b62e52092c377024a0d5c0e681c7019a039c2cd839f067635141878bac832b2d3c0ca8b4c861f0334187440991721f645c08862873f049434e8377024a0d5c073859b1a8a073407980c30dc603340e781c7073e2eb21d1c49b09de0b221cfc30903660c3c1cf84d708f20bf2187c38f061d0e7e16c87cd09360b24277884a86ef3fc4092c357039a039c066812505463d1c19d80f315a211142f88b4d1c8e3bd2092c377019a039c103830902490e76277878c86af039c15b8e7506ad0dde073844486af161476f80cd17820c242c0819706ae3bec10385f115c62d5c5608b63096e1c621abc58104ff2f9422241258be22cf2073c357038207340738b87204d042e16c8eb7107503be5d185371e61039e73d810b06ae07340e781c1019a09fc15c80e706ee03bc5c3835d06b2351c092839981023b821bbc197061203bc1ac8d4708f2081c77a876d1dee2b0c3878be30e4109fe1598fc90855042e1c783770572109421080e7019a11041ab81c10b36042c0778c870a7e12bc1a383d307520ffc040812482170ddc15c842101ce03341ab81cd039e071c0e0859b01de321c1848c7d032e3a34764859d0d2609fc4fe82070eda3bd42c78aa9158627dc5468a3d02161c821bbcfc906ae0acc6e24357856e0d5c7e48f2486af0bd42cd838f20a6080405780cd03fa080412d829686770a8c7a386e31a910c3e04381af174d0bf65a08195167d0bd628d8d9e84530a8c79d865d04510b262c7864a853f2edc082428f8a2a2fc4285427f802e0a7a085c01f0262042c65a41af810e) (ReplayFast.packedGroup 6 0x6c60bc822909e2042c10a81b10a2a34d41d38cef0a4e14f432383a7054a0ba45c8878a8633388c6b2821700350bbe05e8eee85af071c76142cb86ee0d0409542a585223f74193429396b6135458240e783720a4a032c58f01cd018628c82130ca2019403082cb1d7e3b2c8118faf06160e6c287428984263a8a0e3c2171d95042e0858179940a0fc47f941778a8a12a4177410b80a601c476b880700e20a941448311021605dc0e3838c82ef0a24188810b09ea01c40d98b9d07ee20ac3cc817702f20e7a144c28900e20a960d982939b463a1a144c10b09ea0a2440183f7038d0a2608584f109ea20641d38736821701c40d9829280e3014c03840d38c060132038ce2f01a60a24038858d11961eac0bd8e7f11b62f7418c82eb04da21247068e610fbe406c46b407185120a9408582d71c5e034c2d180710b1a236c19f88d7140a13cc46a81b71c0235dc3ef433f853215b428a8539052a36b47608f6d08620344214889e85af38bc06988148217042c14442a581a638bc3d542958b060de2144c0711c5e034c43342838726080c28841b79d660a92085c5a31b5e10c42c682d681a7042c1ae833f0216014c502838d036e3be40388e2f09ea0e3414182990b4616cc0698eab05121cec0bd88f906ae1f6c7f08eb303ae19f442342899d161e92141c5a309ea1ec439d8283115906de03884f510d1042e0858515140a13c40db875917d222120dbc07100a616cc2c6885b100e0a6475587d305120a540eb87071129042e50284f100e20cfc71781c7036e0f840db84f10b1a1c0c3738eab179a1a8474384b707c6107408543e387c63cf2085c5b30b1a23dc3de87f317ba3da408543e180e2145475583e117d221aa1f0c8791e721f3a0dbc2990b1a17dc5eb87031d563b04337867f0e1e2f340688e87096606dc369841507c20bcc78a88951cd22f6c04d8bca87c316343818bcd1d0e12dc37386a108623aac2d184f107c210765fe83e387260ec21f0c5d10b66163443188710f9e1bac7b4886d02163aba0e3c4f10a2a014c0e383e117d2205a1f0c0531039071e2aa85f70ffe071c0bb8794867f0fdc19f835d940a13d4443433f86ba014c50285a300e20e7c14184f500e213243cc880302ee05e62a8883282ef163473f82f303a605dc0bc833f182e092c1e88da6873f13d42d1858d1032034c1cf88bf053238047f082e903ae1c221cfc73b0e39034e27a858d0bee2f5c381866f0cfe1c3c5e68bd5073e21943d28f151c8234c473480d31cfe092c1e88e16873f0d3420e84151c3a12cc743435d80a638bc2d9822909ea20943d985a30e760d5c141c2991741039e0dc822480e301c471781b101cd01c6717876d085613c427a807107c20a0c1ae83a71e090d762788eab0fe501c60388283885613d41ae877080e30f8c21584f500e20a0c1d38770850716343818bcd09e213d40298e2f0506209474487ee8507163437e8b8f0b6a10c4029839f0a2a34d429385d508be0a0c3bd8df70eed10ae617877486bb147c1d3835c87c737c427a84f10bee1e3c28a86770f150f860298833105e0e9e28a8676874b16342474071873e014c7178071074628141d284f50ef20e9a1d2cb8b191a1992038c053073e38bc1d18a050a2a34d429b835d00e23f3c1d283a78e6a19921d2c0f509e21c6c2fb80030f3e1cbc02b87bc8747014c399439f87ee28147178ff4871b13d439c438780a620621aec28517121ee411d42638b5e098a165c4af05950c06203835c852b014c7ea428d806e19ca126c359049909de04c827685072e5c37541b19e7a398429c828d05060a5460383010bca31cc2c0857518d611dc44981b081d311ac07442938526280a040c081030e04546cd814286f3336428543419ec20d021bbc18f1b7d0d060c78f1b15a90cfe2c69018867705ac0464339869a1f7a131c4a904c612a42c48e39089a3b6219ac54505890c3e1ec8eba861715342a5808c846700e411942ef8b5e370c2f284e502e23f12166c5a911b90b2647887b702f621d2091c30102450aee1f78ba4854f22bc1a6888c854b15147f68e391dca083415241e3819633b42f44053854e078c02942b98b1e30f215bcf77066e32ea0f1cef103c50ace3ee887f00ae1e9a0f1c1e30ee50a9e0f182cd0ee501c67468f510bda01bc03881fb010600440f042a588e60c1a151c50d0a1e12bc1d541e396ce078a14fc5390c9e178c6628e60852715ac164427f8b5e151425484e70a8a16bc71c89ed0bc9096e3a088448363145429c81b10afa30342858e611e9a00645d242298b463f920d8c5390362178a10acf010ee1078e2cd8d4501cd073e3bc8d7a839b07947f041c78b1a3eaa0e0c3e105e620d20cac591172503b61a68e5d1b6103a633d808c81cf1dc4780876c81c702bc6768ed3052d0336008812480cf025c82a40538b36351407182a30b36039c39480670b92014c2d88e85019a2f047a38f1f039a352c1f780e905c20b7c08a821481d33c74074806d0525038e03385c901ce065415c805301da0adc0e78a99019a06cc07186fd0be62e3c36582ef0ede390c470419581ce1ca400981e3032a0a941538d8b00a6039c3948013038e08a41598067038212540a341c1846601b404e81c083c716045f280e700a6161439481e3098e145c19b850b07b228320f1c0e700a63cdc066859b1e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f420884270186021c53a84370d521a3c60284711f06323c57e85b115f1021e09e80f90376109c061841115ea0cbc57d8bf9156a248c04341c582d22bca07cc02b06fe2bdc6868a2501f22be41c585f713e103e61c589f1066e0ed40158d0d144a00fc61886010c0e3014356823108220dac71780f9017a02fc1ce40f9838a03e2118c1bb15f6019c24284368377019c21e813d8b9200ae0158a25131231ec1a78af50056289409e8ab502762a740a58037025a019c054898900da150410d848513122bbc04d817f0c76190411b85cf159e08c40178aed15fe06840dd434f8056289409e8ab502762a740a58037025a019c1a78361871627c21a7c4851312025c0bf863b0c0a0d3c5678fd90a822bba1a7c3bf131208da015c3eb153a0d8455a834f13e200ac57a806708420e2457d4421812204b424280a91862180c303860f0c7a05fc7bf814f15fa2bcc1eb8b0d198a0166576805915dd0fae1b080550212050a1b0c02b15ea04b40338137153a108c0a9849515fa323c3148bff1f6e111c224847d15f10d3e01582fd87162bd2015c05500ce02a40158091012a024c4f88aef156a061c0f883eb15fe2b3c30a84b7209209ec717872a8057019c0158afb05fa29d41c7812d090a27c424b8ab5069e196a17ec02b15f6019c0968485017a30e457e82fd13e2125c55a815102fe0d3e1b0863a85fb10f4210402b886200ac53a82fd069e27c43da8420869f2a7403384851862181c31e8b9b17f22ad217ec5b50057019c2188713005604b421d86950c260bf402d8af7075a0ebc57c8891088e0d3c54e815308fd0d3e0968dc9026e2bf455a886f069d10ee0968067090a2f0c31e8c8f0cb62a7409b8ab485fb0cbc01584851f120db47c18afd00f60f3c57c849516022ad431c821b01962bbc10f850715d9019e4c482fd076e019a212cc3101223372033c2fd07a602a41ff8067131210941c78dfa871b20341c642fd95f210ec17e8afa887710ec57a838f070627c457b83c7110111761eb802515ee02a404b814d1f6a30fc67e8601209a18c43618c5d04862bcc04682ed02d635ac54e42fd8862019c17e404d809a27c221dc0670712109617e8afa81ff1a3c602836d001203fa211cbf914e9108605e80330b8d0e762ee8a7486c3181461f4343890e10ec6c84235846a40143c2423589e20e72033c067046a351c1a1434f870a27c21a1c34f17562bfc44d8fe10be908d60338af506862be4198823508220e3c210844113e22bfc43b8acf06c2226c57f8af91e7a3f8442081ff075e08cc5124361869e0d84690434380ce08d405483d307fe0d0c57d83830882131c57f8e1b0be90d3e23c8ef515f90d0e11a83d300ce10c46a38343084d021e61c8afc80cf08d4054842506fe2bec1c5835915fe0d3c23e83d307fe0ef4043806715fa389c729845d1569019e0a489f10a3e2a740b2816f156a019c53a43bd8aaa2bdc054808d0a76090c580904d079e162a1a7c38b13e208d4054837f15ee109457d842308222be41a78afd07ae0ffc79e847906c338d426e434f8666248c2fb8ab50d762892180cd3b087108d611a834f15ee0dfc1ea830101522bd42138d470afe160c2e2838506fa27c42908f21077a2f2461a8360877b15fc2e28a75077a179455a43bd81522ec412c836195fa179c2b4817909750d3e11a8afb075a10441de8ab506c22bd46a3832f12462bf41f3847b029205ac0b78a9d14ea02ec07f86290c5e1a24357834f02f210e22eecc8f15390ef611a85dd077a33ba2fbcc531861177657a8d4717621b345fc8afd153a29d46308f88846b0eb4208838f084a27c457a80250bba0e0c57b8dfd0d1a182c6188049144a026411a8aee8bbb2bd41c789f10bba2ad22fac76f1fc61dca2f2c3ad082200946c886010c063014344835100121b5a2eec097004a0e0c0248af70c061a246fe45d781ea03c406184268bab08cc0fe45d19b1207fa2e4c05301e9171e02980f68b6f355c54e45b59aae29d22d8ce19153902a605480af03fd167e0a8814f15fa317457945859292173a2b5c11d1a85158623581988907359c71d84828abb0ba42f385e508be149c24683130ab915462c885ca811f09a45c1808e8a9f00c42a0c6fb0b9d147e228872483cb147c0f280530a81152650382e68a3f408428f43e18b1e0f820f2c1e51c5d150640a881709de206228fc4b303ca147c0d88e2f0a1d0e6e1cd850e8a7f00447dd452f80a6206a28fc053059e206a287c053102914262d981b105a113a62238478873f0e7c3e144e795be2cac1118a36831727fc0c5808c89c734b44488e2889bf2f7c32c44db8f421eb2268c2f704b6134226cc7670f21135680f8c6889a31e4417b8746898f128c6f744bf878e305225ec147028602fc7d044bb9a56236a259c05305a108ae0d38219045614f464844af834e014c0ea44ad837212f2255c5930ccd08de11b8fd0891300e46af85ce88ef00846854471980a1a3c1e690251c2111ae0b181651c911176243876a889b0f642a9442b848a1bca20ecaf7079a2bf220ac4310e2617c21d2c43307490f8e2f68f511d1a08021f0c5910b26203a1cfc7dd01ae1e4a075c0eb1aaa10b21cdc83109de20b21c6c8211c8a20421bcc88310f90d7601e81d4868334046b2433f9ec63e52152c1d5034e3262114c611186106c60d883f70429) (q (ReplayFast.packedGroup 6 0x1a5a02ccafd0712013457c838315ee0f1c0158a5101522bd41eb838f13e22bfc04b8cfd187e4134300859f0d86090c046816b02de2a7453a812f08b90136026838300da28940338ab50056294409a805915ea00b402681c5075a0e3c21289f080db0ee40338ab5009a0e0c0e240678056294402c8af5005a0134054898900ce28941e983b9092e0e0c1ff8af7071e2bfc2538b01205a403c4f840678056013402c8a5100ce2a74099838f13e22bd4016842518660eb410d810c80cf016457a804d005629440808a750166056457e806715ee107402e40678706013202ece110c5e1a6465f405987120136033804d00b20e0457a405980de04b4026833d07b6017454e806d15fa055c0158a51016a01645128afb193e187c318810f088e0ee41d5406f80b228940338031015201ba026c059144a019c01880a9009a01be1dc806a809b01b457e8afb15ee019c0158a5100ba2a7405a812d009a0bf2033c06d15fa017454e8059144a2bec1c980a9131227c40b6809915de0f4c1dc819b04662bdc037812d00ce1594806406f80562944686807115ea105c1808f8880db01b402c83b9144901b61ee802b14a2017454e80b500b2289457d80a901f62bd409e806f00da0274096801313e2327c31083ab0c3e01cc2238cb0827b262479340fb80b2289405489891e4e366a06fc0c51871017602c8a2513120ee402e812d1e4e38aa02ec0df08a626240548059144a017457e83b915f603ec692815f171a343455a89f110de2bd207dc0df00561bac0548059144a0ee457d8a51180e03ec7158d0d1d022bd40388417194e1e9a07dc0df131202a402c8a2500ba2bf41dc8afb072604e408d8ab502a203ec09e89f1012e05b209ec2430062027400d821b041a06746668aed04123cac0dd40fb890e00ac528832d066e0cf457a8af7082e1aaa06fc98901520164512805d15fa0ee41e98afb005629447bd8dd511220eac09c8af515ee0cb467c8ab480bb0ee428f80131e4e01b202ccafb0056294402a802700b22ad40498135069e2bf402e8a9d08a211f457a841701be29d45fb84850c39037e0a38f7c80bb016455a834f15fa00ac528813515f603ec0b7805d0c4604f202ec63b0685016657d802b14a201744f880911862037c54e81330c4201640948af481bf01741c9820515fa125430e405d870a2bdc57d802b14a20e2c57a8aff082e037c53a837115fa3e243488bf500ba16da1b8cc4f175a10bc3b281b111361d7a06fcaf7065e00ac528841702ea009c054898701660dcc57e8165073a32fc1b8807b209a384c06f8cad1c7618a4317829d15da1a2435781a119ca168421c439d882e1a54356848d086d0dce7c58bc51f110d3e1c982050056294457d809302a204d4243817f071618ec57a8c131f1203ca102c9f1012205b20cdc3b9070a27c404c85d515dd05b657c845f005629444f8802101520f4c0cd820507fe0124300868f180a1a6c7c58a75069e0dfc57b841d15fe0ef41b9814902da41340028af30a0e18b21a7c3d301520ffc57d802b14a22bd420b8f8915ee2244375834f156a121c3ae434f8aaa02a463382430a7a2c041e885330ba61744579420593120eda0cdc3ef08be00ac52889f100420124300868f180a066c7c58a75040a2bd47c48af71122355c10ccee708ad081624289f108fa111c22f802b14a200840548aff06fe2bdc20e903d08ce2c040ae8c3515e505561bf8af680b300ac5288133016a180430186310c1e0164087410d8056294454e813313e2024401080b501522bd43108afb07a60e0c24b83ff15ee0cbc6198c3115fe1804301868f0c6217ac3078d59033a0164580810d0a060b4c102901f04322bb202cc02b14a204cc054815702aa2bf457983dd1b82362402c41c5838a0e3c4f841c5869e2bdc0158a51012e0e7430086070d1e18f40e2812d026a28947bd845115fa11c42da41c587a602a41c48af507420ffc57f902d1602158c2cf81bb15de301c04381c487431214248817f02a22bf21cec02b17d629421a7c02b14a20e3c4f88021012e3dbc57b838f13e2025c0158a5100422a74097838900922bd430086050d1e30141a18c8f197e29d40b7841c827b00ac528812f016a2bec09e8c9f05fa27c21a1c0a9180e0f4c0158a510c6a32041a18aef0c2a097450443438056294405a814b0c6a043c22380a9180e06ec580809b02fe0d0c57d834f07062bda1a7c14b079e07ca1a1c48507a6121c23d8afc8377097c1358aef010e2bca09ec02b14a2025c3108af508fa111c62f40fb829600ac52880b514ea03ec4f8809717f6188431a8af5021e04a6223847c81f700ac53a8a51016a0e2c57a8c9f0c3e03e66028e1481e70e1457b408781363152033c02b14a202d41e686b7088e11f457a804d9f123b7464f402b810e2bdc07c8af500560e144f88025009900ae054802b00ce0fbc35c8a250c0e18f40798a75090a2fe455a8b9b0b6d03ce07981bb01f2030c213813c81e703cc54e81bb15f600ac0338485191e18bc357843708221722079c0f9037600ac07986cd19ea351c11b40f381f62bf40dd8afb010e2bdc07c8af50056019c2428ab5070a27c401282310686181c3568437082208dc0798129074200f403840fb81f206ec015844f01f6109c11bc0f501e600f45e04231804a3642043c0f903762bec0158067090a) (ReplayFast.packedGroup 6 0x49e029807508da3b3427e8f270bd233441838ced04ce3ffa02cc059024e19ec5ca412788da179c03a812702d2047446841278af211b422c8bf31d61048e0488d69195500c603a856d08da00c42f385e90afe3e740af80ad0615043e38f810b0e6900c605680308213014c7f3403182c601d4236803104b209ac1ef812f060d00c60b182e900ea3ac42bf8f9d05b6049c13383031d6215fc7ce846d1d2a014c03a82d1021211546ef859d0afa048c0878de7027200c43b7413983ee1ccc0d98c1d0e7a1d1c3a287430bf21c8a093c46d1d6215fc7ce8075024e0232087c0750156043c6bf81631b1204e475885df032504e60b1807508da0f7c097ce3d0325043e055846d0bce17a42bf825f08aa0f7c087412380ea11b428e812301563ca40f1412380ea11b4091845908aa15fc2f382db1975048e236812300ea17a4758857f1f3a0b6c1624127811620dc08e8ce2824711b41ef854d021e3f04052844300a601d47f3410f88da394c12c8c711f3901d603a846d021e06247af85e903221534046410f80ea11b4091810f0bd1048e1fc812300ea3d74193412380ea11b40578fc30afe15d45f98454821f0fe47ae4075821e11b464b808b010a02241e983e9061e0f6403a8126821f11b464b812f021e048c22a8f270aea016475884750a0e0a2c0518704821f04bc08b810f05fe2e52091c57f081a048c2f3412f9f3a15e4793410f985a0c3c13e410d86163cfa080c4410ee6040480b8770820310c40298733020213d46c0876c820336642de40ff8886353207dc0fb07920f445b840fb96de0f2c5ba40f39e92130a074c3210965037e17d832681a7413452c40b58be22982054cc7d1dce10b2043cc7d1dce1d3a041c71f1f0d01d668882cb0afe03a2039c09d097901be00c801303a901b6412839a80d3018c11e40679dae38ba02ecd571f52086202cc46d1d6209ac2f3404d888a17c44f1403180b22d1c5aa402d8106097c626402b806201a40158a5100b227c401080d30056294402e8afb082e01644f8804d15f20cc40108aff10ee2b3c0168ab501521a245fa8351075a0ebc5128e81025a04e40378c9e80bb0e0c0184059870a00c60168ab50ca600c40268af915ee0ccc1e3805d00b218a202ec04d15f22bdc53a803100ba0ccc1e383750056294405980a91c22401c57e8af3176601d202ec04d15f20ccc1e3869100b318641cb40318056294453a80b3009a2be457b83c7005a2ad40548989075a016457a83af144a00c402e8afd07ae125468483ff09123ab2018c02b14a202cc0268af9078e00b455a8031171a1af41c7812d153a2bec0a98c9f01fe187a02ccaf700b228941b0804d0bee2be202cca75009a2be457b83c7005a2ad40158a511312343409c8a9d02a60164577838b13e2008404c804901fe180202cc03b0a8100b602c8151009a2be40158a5100ce2bd4016807300da0e3c1c189f115ee025c0248605097d01b657d804d15f2019c57a805907920544039806d13e200ac528841706620e144918af680eb413457f407380ea01cc4f8802b14a2019c57a802d009a2be402c83c900921804303868f0d5a32fc57b838315f6121c6b14073809a2be40338af5066201640158a51070a0e3c57b8cf915f5019e0338a9d00e6059c1b0804d15f201640158a510152008404b80490c021a3c0678243011a0f547c18af680e701640158a5114ea0e2c4f88021012e0124300847102a9019e02c804d15f200ac528844918be0d8202cc04d15f2019c1e38af700b201a61bf8af480b32bf402c804d15f2019c1e58b0115f600ac528806913e200846c886070c7a180c3448601184601ec1e280a9082e0cc41a883ad075e0e545128c5f153a05ac71d808d00fe2bb40dd8aef025a356c7408ace80d3013457c8067078e03ca033c0731602019c579814f00b22bec57e802b14a202a403489f10042025c6c880fb0c06181c124862d0c1e18f45778e3b020205ac5128a9d045a04bc310870d15e901a60398b0100ce2bcc02c8afb15fa013457c802b14a202a40438069049218b45778e3b03e205ac5678a9d016a04bc1c58aff15ea12dc1988c9f19ca1a3431240879312024c04d8a250a9e2bba034cafd00e62c041f2806715e6053c02c8afb0056294405486170c361b0c30786610c6e04045128031010e04b40978069153a086c0b5808d04be312c5774087829e185c30786c30c6e04045128c150d16021c577838b15fe037c57a4101829e00ac52881351a0e021c0be821b15de0c44065407380ce2bcc12b814f0056294403989f10042025c07dcbed1b2101ce17e805915f6019c579814f04ae01b44f880730126026c5128aef15fe037c343868f205a03ca06fc04d15f20cc40158a51082e00b46728351096e0eb41198ace80e7013457c814f04ae01b44f883310056294420b802d182a185c68786230d16190c31b8351075a0ebc5128031171a0274096821b010e327c57780071b1a32f4576406d812e2fb4118406795fa02a40b883d71ace2bb40338af500da27c404b82310c0a2ecc5808ccf0296053454e80df14e901b657e80a900da2ecc580406f816a2a72036c06715fa05c405483d71ace33145778aed04a22bd457f855701e640b4267869680cf2bf40b880a907ae359c576804d15f20dfc57b833315fe2ecc6628b0115e241345778d590aae))) (q (ReplayFast.packedGroup 6 0xec40bdc34b0bd504fe0a8813501262fac303863d02fe180c3078e0f17ea18046198027008e04fc136822304e209bc60180cf08ca05b42a88d410cd61a7c1d8834d069605ec06d85ef053a0ab20bdc0d506920e1c730889b11b505b606e80e1016e3a5a09fc027026a05440238c3317d6180c5fa816b0622086c065813e81f32fac07c8600827f054409a809317d6181c31e817f1efe18046028027008e0c4402a817501a205ec1e68e15027e05b46ab8193870629fa0bec151026a024c5f586070c7a05fc3008631004e011c6408c2105da1184601413f827e1d4a0bdc2f1142105b66ab8a8082a7054409a8beb0c062fd401380470c0a0f440c9816d142104f60a8813517d6180c5fa8c33004e011c09e826f02a605b612b816b862a1a0c7f7855101c1054e10d8beb026a181c31e8f7f04de054c049802702d6267459581d3049e2c242838383164a1b6c591416b84860c4410d80af01960a5c4de856482a70c444da8b2703a6032c12b8b50827b054409a809317d6181c31e817f1efe18046028027008e0c44619821b00aa300c06783d1079a118470a8c5f027a2d2c5a880cb0a0e2c2a09ec13d07062a1a09ec3831aae2a92073c00b0216121461d40e587ae0cea061c8090f36015c3e140c187b2142a01ac0e5006901a61dc8d38806734bc10982ab05c60c14086400b83621d2c2d180c1001600cc80b8db30fc500ce2d1810b0182030c2cc81790a36084c2b5803300d238143b8406989ea157c136806902f9030e060800b01863d5c3e340c3801616342d18ef70b963a4c3378644818305e40058f1709e213d406083790fa6146c442888700a62fa432488071116054c41e40c189ea13c4060800b0186211445187d50a2a0bac029816b1015030e06085b30b1a0d3406185cb083219e42198905170a149446640c3869a096c20c40c181820d342d980c3083210cc48286491199030e00586f10831030600588a1114619243ea400b81ce0e8a001c0030cd20bec17c8c6880070fdc06180c1074e0a442ac8e21071617b444d838f001605b411580f5021e295c529800314c2087c81840c395a6348c0c282910a763242060cdb51fb6388205ac79d10ba05ec4464033803200ca052c5cb140619ac74388248067146c2588211006500d600d8ebf041d00ce28686750a21002e0fc820103da030400581eb06560294191826702c6301c5fe400b818200cc0f581ed00a6079c01a81df0716002c195818907e5002e195842f17b2353405a80a5030a002c04640b5821e02d201ac0c1006607ac0f681e71a9a0774061809d027a04b43898035064605146a981a1062206c47178779164e2b6c519842b1621068604e85f11e961cb20cfc9410b9d04f60f381eb03da014c01980c103ba030c6a68323065602940b1813d07162f6209ec071013a00d4680810f0106299c5328a57149e088c6ba40c3818600d43898d4d0a3617c44db85ce8187146c73e40c183d6079c5c18c890186030409bc1b10ed903060618b8303d607b40f38d4d01820fc40e5872d15ba2ca410e8b128183030c5c181eb03da079c6a6809d026e072c0608668826f067c39640c18182076c0f68d2302c631a2061c1e71c5d03060f581ed207d00d621780351eb500ce0f581ed0656030401980d103d607b402981e71a9a0294146813d080215fc0618f6b01ee03c46a384c5080e04dc0c2801b03ba076c0d5808d05ca08e41ec8c6903422ec42f182190fc906860aa8e6d033e01b47fe884d11ba139c32c829b099615ca09ec1eb03da014c052803303ce06b466181a11f42061400a813d207d08660d887e70fda1f2436487e8827b1c4c6a681df082a023410c8fdf0b5e04f419142199a9a135c23c83291c5e06c425d8b4c835b0e2c21340c18066014c2c381ad0182376c01980c101ee0934078416d885e00cc0b6420d889e375c737842884133b9c0ab8588840b0f6450541f7808215ba0f9cd8918e907c66518bb883c70d5c4598ffa839708d43c48781038b13d446e41bb88d6306a0d0c0bf19ea04dc11b419d8b2235040e985fb0ab9066e12281a11ae1064e0a883d103e5064614c86f91b5105f6080833e82df1634249416d8bae10ba0b5c5931fde1b842e5826d036619e4657823a82732f5c387867f0e0619c41798ea5062e09cc09c4159856212b203ac53700e904f6044813c80f3028c03c4157818e04120aac5a30599002e2a3800a82a713c4150414b8b2e354209ec08b19a504e614c8e691c823a6444a83d1025f05446fa4127850a148c0e58f9080ff0a2418440758b5a3e5c28a8e8280bb2e04298855a80b3089c14183b2806300c42368e388063016401884431cd5016603a8053024e01640188e6b08da0b4402e82691f32078400880151ece0fdc5ca8389071e0e0c2528139021e045c0a0405d80a601d4168802b00620164735846d00fe3d9c1fb8389071e0e0c02e889b025e05a409c8141021d04e65328a6313de297452f8a4d046a107a097c173022e043c52482bd14b501fe029807505a2049c097807f02723d4c04641398a9a049e0188e6b00ea11b474a8eb10bd215fc2ba857d08aa3e740b482db0a1a04e4181838f024d04e623685e91d6215fc7ce8169172904be23683d307b2347a02cc0311cd6016421e85c880b300c4735838f08da01642bf85750b56177c22a867b19e6) (q (ReplayFast.packedGroup 6 0x16c46a8053102e3aac3f0405b80a6019c40b4003859e000a02bc28f0525011e13f82ab029501165b28487158900f65de85711a7d00e61f285e106dd00de7f485cd04c5009e251889b06c6374a004c0090442088c4c7400992ea087c4bb400787920f341e2821b08be00240138057000e00dc01c80e1015e086c12f80530706301c81c816715762a943e88a5f017a3f34518814301e200f456c850704422c3a01cc0af04be014c0228b451696301c19e903902ce2af455387d1208629840fe80bd1f9a00f40a180f0806f158c10d80cb064207bc0f482cf006e00e44ec89810932141c6138997044224da01cc0cb0ac607a41678037064204446ab8acb15621f4463e8a6c806f355c19080af0ac6097c1c180390afe041463e801700ca2b1c01b8aac80733f0c65c4007800e0f3422f83c900720e0c02385070a0601dc082821b001e031c064806900b6162203bc57f0b7e355c0828c7d002e01966c28457085a0aec222405b9266265410f89a4808f141c591821b161e37e410e80cf15b100e61c18105018a02f45568a690ca61f4456340378fa229a2003c3c9079a02cc0238b33078a086c01c8037148a088c57481a700aa2b2c029800714da02f41af405582c23f1a01bc4ff04ca1414051870d175e319c0b38acb15621f44536803700a602f405480f68073086c65d8b1d043e08745228ae900723f4428c80530549011e2818507079a0f240598045078a117c02a805b008e019202dc5030a0e02b40b0805b1a0222446c78d5708ad01965158a2116162adc0038a550dd2355c0a14055867a086c06780b0808f01ec22f8b0b00aa011c1da8a3f1a0a180402d8a1f00ca355c50e4065944e28843e88a55186e1ba451d812d1995016e05681610682377a023ca271442086c4488d571c4e0dfc51f889b1a0a011c3008a550c6202dc064845680ab01dc03d805b11220dfc02a4057804e00241e483cd07a20f1410d845f0126019402b807d16e62cdc06d80dd148e087c7798b1e81bb01e48098c91184d036e06e8acd015a058406d8c671cae040c19e811b0575037608280c5017a2acc3e88a6e80fb0f341e88383166232441e2807d07a20e0c1e68b491592355c557821b0fa229ac7e68a4304462b9c0a186e880fb125c05683b707fd015e1e883cd004e00241e280f916e6015c1488c47159201f463e8a6a80fb1f44557816718b5015e01383d1079a03e45a48b73015e117c1e4809300ca002403b807b00fa0f1410d80dd06420c6c56483b716ba365c1c484850886173c5bb889b1aae055c2808aaf06ee0b9c58d82d500f220fc52180570c66060206ec3d1079a2dcc0d78c1b1592037408140f987a20f3422f83c9012601941e2838316a203e407d411186420edc24c8d9681f70e0c19e85cf0a321b646cb80e9093103e61c1833d078a145436c8d350965024e5bc838301f501964f2838313ad009e1e683d1004e019454d40278792117c63f83cd004e254c5f940279bbe01dc26484e1004e00841c18a77009618046008c110125009e01383831511009e10d838314963f3450d80271502087c049c50714f9009e0f7850709fa009a023c761056a328a013c5cf124e2532004c047012600241e883cd16e60f245bd833d004e2d42004c311079a0f4403b821b08be311c1c18389159203ec5b4802500961804301868917ea31f45358007148601e41dc80cf00a6226c096873315ce06d40dc80090ead03761e6845f01f60f4400780bd00d229ac0038a428127011c1e88a9b079a0f44032c3831529011e1e483cd0436117c023806501262a0454b850714fa087c10e8a1b019e29ca049c19301260e0c54840938706024c2838a7a8127086c10f821d1432033c5384065808e0f241e6806501ba038404983831645024e283809281c30e0c5a1409381260e0c6fc40938622311c0518c350706024c55d40dd84362d2c2838b0b1e82033e01c806880cb011c1e483c500ca033c59980dd163a099407080ad01462b2c5228313000e2d7c61b8a6c81c330d46338ebd16bd03764ec821b043e08745228ae918f63f4206dc0ad1769033e1e683c901660cf4013c311078a009a05bc4471aae309450e8a3b05aa044202ac0551442087c58b8d471a0a180431880b714aa02f43b040b7888e37446ab8aa080b70154510821f003e0eb41da831d162e3414301860f00b604b472f86e9154204cc52a40b396da2cbc0598a41043e141c58c40b3843601a401c850715ca087458c4065808e0c441e483cd188e01941c18c0f0a062cb45ac8313158d024e189809316b1019618880650b7e12ca049c3130436024c51c80690072141c570821d1629024e10f8507162901963318208808f0c4410d80ca804f1b64259400782a204d45f586070c7a180c3078e0f1efe18fc5fa8601180230cc013804700ca036c0708007016602e405b85910aa23a842fe81bd012605ac13782c3057e16a40ec409382a2011c6118cf7044a0bac127820a80cb054409a809317d604f409f81530c06183c7078bf50d1218046198027008e164c38185f3179a1a7c0b6816b02fa03e4067806504423a1a032c59300ca08940da8008819f0ec4067825301ba29e46ab81e9153d03765518d571505002606e800901aa0d5206ec17b01b905b62c985f30d3e1c0c5e68093026a009c111826f02da0ab406780d5053a) (ReplayFast.packedGroup 6 0x26e4df893119ee312c096821b1c5500be04d8915005e2432043c37f003a00b448f89ad130627144ea80990046017468484951e5a012c1d683bf0c0624e4307802880bb247c011802d135a09242cb85990b9a25cc0a7805d078e27741dd8337076a24e481981a30b09017648f802d135a0264601401d810e0072020c5970b320cdc1da836a803b007448889af00ba26ec1bf89b1008213242678f99137901064d7837f136200b44cf80990b2e16642e6859b0142010419b89b308ee399c0cf40a1805a267c04c89af076a02846d089b280bb00b40ff401d803a00b42cb85990b9a166c4cf8911137a092c01281ff137606942ab8d051f36180410d868f06ba40b40cf89b1070626dc20b8762803b00b40ff80a507b2165c2bb85cd0b360694134801d014638fc046822f029214441a48c270722125c48889b100ba259a00ec269034a02941a4802d0b2e16542cc85cd0b36029c05481d50a0e0d7400e899f122224bc4c8819f043e048c1c8812d086235ec1cf40a9805a1734283823c814f0784264802d133e24444d889b3004a2f9a052c02d0b2e17342cd81ff09c20694052892f133e24444dd8d05188a180c1c1860f136e105c0cf835d04361c1467f8507136502960d285970b3638fc0df8d6c814326bc1df892e81370094011897a812b1de446c402d810e00b2049c5990b36355c17740878b2a1dcc03dc59b0b2e14243b6402d80f616542cb8967005a05240498911012e1dcc62186070c7a039c3b6405d812e165c2ca85990ee6310c01386010c0e0174043863d025a253c32d8c5101ce11c42ed831120061c2c3c34093937615dc2ba81eb00560e144d884d309d6016a016c9bb005a165c2ca81cb050231a2016c07b0b2a259c2cc802d1222025c3b9804f0c0e041c2d1805d0c7a253c096865b0bb636ba016c02d0aee15d40f58f07014d01ee03d80930aea15e4044816502be07cc4dc845700ba061c02f40938aee17347a7859500f626ec05585970aea02341f68cd5039501ee2ca80e8809b16542cc804c80cb247c351893880c306e4413405f8b2e16542b4800b097501762cb85950b3217342cd80f500b900b62bb8575011600b202ec10f033d01665eb85cb0e1e0192023c58f0b9619ac5eb870f0cde169424d8e1d1cd236a41798d3117b63a9405c852d0a56385a019c5930bfe04e2018c095044609d2013c033004e011c018800d00a6016414f805e80b3009c03d80310066042c02385a30152014c02c805d1af6024c2198857116a1e8c40786811b3a09c40d980610fad0166029807b004e00cc0238031001a0a7c0858059101e1e5c1d2405980e206cc2d980591b39017e0858813113a23bc3d788ed01ae13cc70140598f661a9c0f140279c5e06cc6bd809b004e085c019800d0946103c18e81c300e1009e251800d0a2e165c02c82c51976152c07983451d7e337c01340598b4600cc10985b30062145c251858d1c5e06cc2608363069236bc378807d00b2136a023c00d00be0cd428b854500f637fc2908dbd034e138c1b4804706b500ce018800b039e0284254836300650286019803100ba014c6048a05001620940498e4c813b213c0ea403785523582019c05f0a2e00cc00b864c8067003401880a90066029401b81a900be165c25181d1015e3a9c28b82d300f616cc7618f731d7e0c1479785890192336414a881f061602c404e80a1021102c625984450be218aa057c2f51d7e337a052ce2f00bf00c400581ce806f00dc02f81d11c5d017e0548115023a00c402e858d001a28145eb86ef00be38e423d837b055d017e00585a3012616ea01bc0a9023201742c68053174602bc0d980370632151464385970b46029201bc0af0152046408e800d006e3dcc44d85970e020b7415b40378062002c02e80a90066014c25781d5140a0aa401b805e815f02a408e8031001601747178a0502ee017e2d180931b5d00ce109851b00be08fc64e8287039200ca02fc05f00c600ce0198119022a0432054c0310016073c7178d7b0366026e018805304b61b8440640938b66024c7bc84f311dd024e2d9843303c6281202ec00d053d00c603d803100ba024c79385b3096626ea049c07b036e3ca47fe405d8062017478080531eca206202ecddd0ed900c60068543006214e428a83f50bc60a8c23983fd0905003602e800d00a616bc2ce80930a3a20646b7805a81270174049800d0b5e1674501805307ee209202ec09b001b02a402e80930062014c2d58e550b5e16743b4805b0806387414c8a051d821bf424e849f099a036406a866d001902a6054851719e502a62d5809300623c342d788dd0b3a365446c405d8b56229405780930152147401880530b5639542d7859d00f6217c0588e2f0366017444d82b704061c0c2f98bcd0cae10242798e87103102c6054857d06c501762dc86ef0dea19542fd8d9d0f82017440c40af815215f47eb40a9812600c402985ab1caa16bc2ce80a911ba3c344088e5b116d02a62ce8a03012616bc2d583f703c5024e054809300a616ac72a8d18815316ac3b9409b8b5614ba037c06f03ed024e2d585f080fb0de4444407b826e145c727813680ef016c02bc057160d019e0b18f1880b7014c40b805b194e0a6402d88dd02aa36b45de84b91e4d01967348e4107a20bcc14c86830cd617f418a83171d0e225404d812e80b7)))) (q (q (ReplayFast.packedGroup 6 0x24018801d06fe013402e80131236008400f89d8804300b44d489810b2e16642e6833707760ed40209033048224dc0388064803f0024009891b005a26a400e89810046340c300868f06fe2744026803106662f9c6ac84c901362792009c37f005a004c01d801f18ca0084014809701562592010c01d06fe00242cb8599003e31b401d80130132008401186db128a16642cd887a804302641bf85990b3625f436d802110f624ea014c01d009a017401689a512ee008c0fa8d0a803f00ec009801d00620dfc01685970b2a16641d683ef077e024400f89a512ee008c685890509de025200fc091005225f4494801f0db500a60118d030c02180c342860f005224cc1e38333072d00ee009801d005a00ec1d683b5077e25fc4d380a7126900ee009801d00620dfc026805d001200b42cb859900be028c80583bb007604b44e7897f134e0dac0118d03065a1804303868f0c7a35644ef83d907fe0234242818d0292387c4b6405f8b2e16646368013003a0dfc026805d005a16542e6859b0482017c815807100c601a44bb892d127e0acc0618061073d01a600e80710b9a00b412085950b32166c0418031003a01c4004902f00cb165c2ba85950b32166c13b8223073e322c6f1893c80c7173401682410b2a16642cd897f134e24d44a38223073d017e048802d025a01044bf89a7126a31043088c6e8083165c2cc8337008240cc0314013803a013402e85970b32004c48c833707760ed4020903300be018e6aa8f8d028d0176134806a8027004c016890f00120dfc02e80630146402c38683ff011a04b410d8485031a242c24c865f02e2244a031c01d121a00b448785cd0482241c111872680bf2434016890f120e088c2e682410b2e166463685950b3640ac038839f1211004e1bf891706660f1c00e890d005a243c1d683bf120e00a43068685072d0026218801d005a15dc2ca85cd0af20e0c1c4802f009a019404383d904d2026c2648009048208ec05181ab011a398c283821308aa0d1c009805f07de125c03f806317de01a4049814080c71734016824100f205cc0318113003501fe01685cd003a08ec02682690a0e0f6412080a3011a149c61a816900f204b40a080d105d200b42e6801d0476084c10180310b2e15ec2ca859b00fe0c4405088d917221d0c26f8828814300bc05280a112d612dc4b140a5921a12dc48a40a19f6a025c4a98d0b12a901e62ca806980e21dca004c383009a0194043809b099200741c4802f0aea15e40048de31cc61154009805f009a00245cf808704d200740168497172a037c3318200802700b448e89d313562f9c4ed4009809a021c13483d90a4e10c400e85cd014233040528009014601e46138069011a125c0098861022e0aea052c0310b2e173405280af172202a417488d2815f1fb427a87f68153165c5c887c503620bdc3e440a58b2a075c2bd859b0ff21f0c14c82c105d20b7c3e540a1810e01942ba859507b2007401682010142028c7e184b2814300242ca8599004e1f92004c02d001224b4494821d1255026e1348031003a00b42cb85770b2a16642e6844d004e2e0c0f0823b0a2200446458069001224b40528928810f0e0c02685750aee13942e68cb280d715dc2e682610a19019624885950b321112026c01d014100c6018891f003a0e24017802d135a340c300868f0b2a16640268491088901361c189d50712272c19789e7079a0db2018c5770b9a01344f1891f00620074032802d135a260c04c8023009618043018c051802183c808898d0162099c4c1802d135a17340d5806b015a028c4b982411272354c637813112c101ae6708b0d12b2323c4b04065923e00c400e802d0b9a1324032837f201226b401780990096180c3448ddf06fa2774009832d010e161420b8351075a0ebc49c80a300d634e47628d670475021e2cc859b1ccd019600e84c900620e444c1802d135a17340fd8b83140e08ec4cc8c650e1a08741d6806480bb15dc2e6804d87a60302018c91f009a021c264802d0aee15d402e8383071213ac4ea8e9d139626b4134832f0132310430086090d1e19841ba83cd13ce3424018897280bb00744c1404d803a260c48f804d13aa008c043804d099200b42bb8575015226b44e284eb1d3a0264124805d04d2012c04d80ad0c02279c34786271f5a2772054c04d0721026e0ae80ae809b007448f89e306fe40240268983004600b44d680990096182433086070c7a180c30783ef1306008c01689ad138a173425c858501521aec193809b12e502a64c1802d135a165c2cc85cd048224e4111802906721f52043c087003a15d42f3891f130600b44d680a9040a02c613b8998815f0f3460140ab805a026404886bb097224fa054c02d123e26b44c189c513ce27ac04c8023049205741e88c02814f08a401440a5920e09dc4954091805a0264048892c814300b40fd408787ae00740168087005e272c48f89ad1306026405080ad092a0ffc1d6804b0c06183c34480291272309c4ee833106a202941c187a913a902962e6859b13c6105c1468584814300b44d6891f003a260c04c8087005e25cc02586090cc207ec018c02d135a271418982490af633ec62580311332086c49c8261173e028c07282e0813702642cb85950b3209240a7831319ee060c42f8031025a1214219809b059202d420984b501d9) (q (ReplayFast.packedGroup 6 0x201c0388349069a226c40a407180c6014c40c8e3300b6018c02982cf1b6e207429a8ddd102901ae719806280c3014c02b8eda80bf36d40314059980e01f202bc06308823532026c77508c61daa020cbad00c500c66548eb517b50096036804101d601b401280371ce63b3a012c06b00e201e2011c0bf1f61001e00380630712320a003c00706920d9401280610062126c01180530042017c15c4025800e0d9401880230daa0132004c05300261cca003c0210ee2020c1bf838b07120d940468dc70aaa35346dc83991e5a0c34003874b0b26371c004805911f900266dc8dc70aaa3cb422683991a9a0c3414c87870a520bcc16081d700ad001e2aa844d0012014c003882305e6021c01281e504da2162043c05705e6001a041c3650106021c287808d89de016a043c3f7070d020e1fb81cb0b26378406884ec80ff0f4c6e7407d808200ea03dc447025501e622d876880ef047c3b4407187521da2037c1210ed101b608e876880d7102c3b440258b4a0092034c2b503e1019e748856080cb0c7c033400380a6000a018c03111b1018e018877280c300c446e405f80623c4202ec031086901560188438809b00c4470404b95562d942248b60808f046c3b44041880a1da2018c03102de0102018c0310ed901066ee80530062205201dc4550ed100e671387688063008410a402f85d20b5c16c402d9bca1da2015c271033900a60dc8158804f0c241038076800b00142e740258a521b72009c593002500860028d44803f0014643401d800a3c9a009c04700b100360028b9880170034500400980a62002003c053105100162ca877300f600142bb85750b2a0e3c1c289bb136e26c4003802b09d6134c80088dc800f00144dd838b135e165c0f3803b12f100160048575000a193c0034005800a00241fb802d0b9a00e42b3400780120fdc00283d7005a15ec2ca8599089631dc1b78327000e002c1e189c0801716642cb85950b3612e404a838d0016312442640078b2e165441d800b05b1001600485950b320f0c004801f0026001c013802d13c226a44e089d1013209240ae83cd0009004e003800907da0fec013802d0b9a159c61a82590042255c4f0896f13a2310c2388600800f009c004802d0b9a0dfc2b38007002609ac00e89511392268c0ad809918d232540b480bb12b9007601685cd0ace09ac2bc83ed07e20fdc1fd825918d205240b48457112200744d589a912ca256c4d38487118100761f8857908ae2244012802d0b9a159c00f89e113b20f241238e371315004e0048013003e2702009c00906fe004c00f89c680270024013801302ba15d42f383f107ee00b42cb85950b32009400e89e3135a025403e809904920d3402488a7113a180423286c2803b00241f883f7005a165c2ca8599003a26a404a807d069a002c452401d804e0094004801302ba15d42f38579005a17342b383f107ee15542cb85990b3602641248c9b1806086c1e4853700de377c4bf8455096e12ea009c01f13c1001e004802d0b9a159c1bf83f707f6009c2aa8c35000e26ac4e489c30132092468286090cc209e437283111f4625c2003c0090aaa009c1fd83f7005a17342b3801306fe0fb42ba85e7000e26fc4d08969013234140b086b50c1206640c586610622090c13c400780121554013802907f60fdc01685cd0ace004c07e815d005e009400e89a9013209247cd800718050076004802d0b9a159c1fb83fb005215ec2ca8599006200744b94031804e002401685cd0ace0fc41fb83fb005215ec2ca8599006200744b24031804a05742aa80990492341460186090d9e14dc2cb85950b3213647e78465054e13ea017c37f0af616542cc89c712d600760b08055033213646e684d080270dfc01680970026268c61a804f137e3e9c3044013805a004c4d48d05186a18247d389c0802700b42cc859b090e08c4437889d1026181c09680d70c7a0074009893f062630d44a140298012007c00485950b320f0c4db4027801216542cc80210786246a010c009003f16542cc83f70be100760a8903a802716642cd80f4801300b42cb801d00620024009801f121e02940fd80211f2624842ab88d68043007401680310026007c48780a503f6165c2ca802711fe155c04d8920803f00c4009801d005a007c4bb89a3096e165c3b6401f803a00b40fd801f003a004c01780990062012c30486cf00120e442cb80211f2600a42ab8985139a00ee25b876c805313242bb85990b9a15e427c84f71716077c0bc810b172a142c33d88908043007c00e8013005e00c42cb85950b3601b462280270042155c12588ff1f3606e401440278aee16642e68027011e32ca010c031003a16542cb8c450b3601b400f8013004200a64bd84170955008e27781c4804300c42ca8597188a166c036801f002600845c1802304ee264a011c4171891008600e8013005e026402586011846066c5c1809b1335007e00e8013005e0264018804b0c121b3c33080091302271c25b801f13b2013401180290aae27942838020805309545c18996804713247c984f70aae279200fc01d001226040188013138e12dc01780990096180c344839107aa00b46f68331126e0d4c1aa80a3075a0ffc4db801f03f60984010c277132d007e046801f09320624331401f8b2e34247c280e508de25bc4e0895f1cf20c4c3e88d3e8027) (ReplayFast.packedGroup 5 0x184029810100be0f84218817500b1003e0308041018e005c007801500a6017c030810107c20294218817500aa31dc7618047008601342454051818e0182021c05302020f8405e805a808301841c4800900c60144030805300be04041f0843102ea01d403580671fc2151471c81cd013e075c047845f00860ba4068848b00a610c4020881308360642035c05302020f842188059891e014c02c406380c2014c08080f71d9e057c04d405f8a3a128405183630189016e5ed807080b301c4409877d00661dfa020c08d02022272006c0c10106344c1358d651b9e144a004c03b00be016c0068775001214743b880410b2617fa020c0530012010408085a50a3a2064405852905e60652004c0590eda002401d4059801a1dd202ac0a700b1006602a87fd00d5004600c8011038d00be74880628007000c01740278006009a03ac07500c5032e0018cc88193000c63c40c7800606ec031406780c6000c03340c580063b8a061c46b00c5030600180ee817b000c0e040bb8006038a05cc003106d02de0018e08816b000c4a540b380061f32058c003040d02be00187c481573efc03140a98006313a053c0031e3902960018dd881473a3c03140a180063ae204ec0031a91026e0018c1a8133371c031409580063212049c5c100c5024644b8062811f2f4c031408d8886018a045cbcf00c5021e2d58062810b000c184408380060c3203dc003032d01ce001875080e3000c3a6406b80062012032c43f00c50186641806280b3000c678405580060bcc3fd404980920b1c02a40578112021404583d700b1013e77f80628077000c3a5400b9bc2018a001c063059e000c035800d00e2164c02d877500161db42778ad68017018c038803b00161c5406b85c30afa014c02b80f5024e0d8c39383e31a2a1d5201dc0570eb5000e0018770801b36dc031400b80c6002c0c2818f000635346da83831b6e2f9426e857f001a007c5e88f2d07a60f6401d804f00f60054039404f80c6002c6a6838f1b6a000c0c7801f1e5a2e9c18f8be517a20f642c0838305be2e0c041400d80c635345f2800b031e0e3c6da800300a633cc0278bd1001a30241e0814500c20274092404f80c635345f28cf30b020e0c6da808b07b20194170804f028a0184039c1e101050196031808b1a9a36dc1c78db5001601945d3404f80c60f9c6a68db7071e36d45f083230df608cc066400b8016353c00f8ad31b7d002e195828500c6021c03680570016355c07f801f025a014c188807309d201344fa8abf1516025c0278c1f18a1021e192832b04ba018c6db8c288107034c02d40038006018a038c0630006014c02b880b003e))) (q (ReplayFast.packedGroup 4 0x360328007084e0d646dc8dd7012200bc001800102860b5c040800d0049001600780070202109c1ac84291bae026400280010022022406082d70046040404c808b0112160404e80008023004401081010116160404c8db900020e6404e4011800e040421383590852375c04c8db9000202fc00d80110202001c6eb842706b210a405f801b01160014094857d0002085c65b4005800e0004002803900fa01bc03b8ddf020236e41c8836701321bdc5d1805709aa00461ff80a70021001602b8001000a01dc0278480800b0004002800700f2013c1b7850105c5001e2bf81010115000602780030002117c6c080b10eea169c2ec870f1dee1db2000c001010a02c4080808b002a15fc0038426801f04041c5800e802b01145b1400181620002001c101002a003a000c08502021044045857f08d2109c63e8003000e0e2c5b18a8f13f22b1402e8097029a1aa40248c050001003e0078426802b000c214800f8afe022a001c37f0005002603480088007000c05680a9016e00e2001c3591b7201fc1ac8d81007e0d2405680070152022c05b858100a6000c05c801480070264068800f003a3cd401b8085009602cc0018019005202ba00ac053016e026400780b500f614fc1fb80cb0aa607841708026801f01840648061092e0074007805107e2) (q (ReplayFast.packedGroup 3 0x600080d100a63b0439940018076000400180070e7e014c39882eb0061001e017802d00da030c0504003803e000a002c0010eb5000e3b8803b000600bc3b540038002000c04c8431010e1d6c0158e9f1ca21c9a001c001013210c43b6875b08063a843aa4001812600140558581000e01946eb842700063d0c24c802f00020fdc1ac800b001a002404a8a0b00a60b5c10682e6801b001400183f7015616040328f4309320004568827b0175002e0328007084e0d646dc8dd700160004352813b006a34e2004cd81000600140328007084e0e2c05585810122002c24c800100a6346c006820d0a7e00240fd8d7d0a91) (ReplayFast.packedGroup 1 0x108ddd00021dd40298733000600cc01d40038002014c399878f0f06004c0394001813210c402987330002001401e80d70e29))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21741 : (runProg 6 (evenMask 217) (s21741,get4 s21741 0) p21741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21741 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5346,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6887,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2083,Z3351⟩,⟨⟨(R u71 Z320 71),Z5716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z7244,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2452 u107 107),Z3616⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5862,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1589,(R Z7596 u28 28),Z1589,Z1589⟩,(R u117 Z2755 117),Z3875⟩,⟨⟨Z782,Z6386,Z782,Z782⟩,(R u100 Z1848 100),(R u121 Z2957 121),(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5401,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z6955,Z1082,Z1082⟩,Z2166,Z3413⟩,⟨⟨(R u71 Z363 71),(R (R Z5756 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7339,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u121 Z2535 121),Z3677⟩,⟨⟨Z644,Z6026,Z644,Z644⟩,⟨Z1649,(R Z7688 u28 28),Z1649,Z1649⟩,(R u126 Z2815 126),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z6498,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u117 Z1905 117),(R u57 Z3020 57),(R (R Z5012 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5539,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),Z7018,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u100 Z2282 100),Z3491⟩,⟨⟨(R u65 Z421 65),(R (R Z5789 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u27 Z1363 27) u28 28),Z7457,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,(R Z2607 u116 116),Z3762⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6130 u28 28),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z7739 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2858,(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),Z6586,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u104 Z1966 104),(R (R Z3118 u116 116) u128 128),Z5198⟩⟩,⟨⟨⟨Z289,Z5611,Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z7133 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2403,Z3550⟩,⟨⟨(R Z466 u12 12),(R (R Z5814 u43 43) u107 107),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7532,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2658,Z3828⟩,⟨⟨(R u71 Z736 71),(R Z6286 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1749 100),(R Z7785 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u104 Z2907 104),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6690,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2021 71),Z3257,(R (R Z5280 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5371,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1046 u5 5) u53 53),(R Z6891 u28 28),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u121 Z2119 121),Z3357⟩,⟨⟨(R u71 Z331 71),(R (R Z5723 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),(R Z7253 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3633⟩,⟨⟨Z599,Z5958,Z599,Z599⟩,⟨(R Z1601 u91 91),(R Z7633 u28 28),(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u117 Z2764 117),Z3879⟩,⟨⟨Z794,(R Z6410 u28 28),Z794,Z794⟩,(R u104 (R u100 Z1855 100) 104),(R (R u121 Z2964 121) u125 125),(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5407,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6980 u116 116),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2185 u110 110),Z3424⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5768,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1279 121),Z7367,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3725⟩,⟨⟨(R Z650 u69 69),Z6046,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1657 u128 128),(R (R Z7695 u28 28) u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2830,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6518,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1914 117),(R u57 (R u27 Z3033 27) 57),(R (R Z5022 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5553 u43 43) u107 107),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R u7 Z1137 7),(R Z7043 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,Z3503⟩,⟨⟨(R u65 Z428 65),(R (R Z5794 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1431 84),Z7473,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2613,Z3778⟩,⟨⟨Z705,(R Z6162 u116 116),Z705,Z705⟩,⟨Z1712,(R Z7753 u28 28),Z1712,Z1712⟩,(R u117 Z2864 117),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u84 Z902 84),Z6618,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1992 7),(R (R Z3123 u116 116) u128 128),Z5229⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5622 u43 43) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z7152,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2427 u43 43),Z3568⟩,⟨⟨Z483,Z5818,Z483,Z483⟩,⟨Z1553,Z7553,Z1553,Z1553⟩,(R Z2662 u116 116),Z3837⟩,⟨⟨(R u71 Z745 71),Z6314,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1754 100),Z7802,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2936 57),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1001 84),Z6705,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u104 Z2058 104),(R (R Z3261 u125 125) u128 128),Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z6895,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2136,Z3375⟩,⟨⟨(R u7 Z335 7),Z5738,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z7272,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u104 Z2485 104),Z3644⟩,⟨⟨(R Z625 u5 5),(R Z5990 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1606,(R Z7648 u28 28),Z1606,Z1606⟩,(R (R u117 Z2770 117) u125 125),Z3883⟩,⟨⟨Z804,(R Z6454 u28 28),Z804,Z804⟩,(R (R u100 Z1868 100) u116 116),(R u62 (R u57 Z2971 57) 62),(R (R Z4903 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5415,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,(R Z6994 u28 28),Z1112,Z1112⟩,Z2242,Z3441⟩,⟨⟨Z387,Z5773,Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),Z7384,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 (R u117 Z2551 117) 121),Z3735⟩,⟨⟨Z654,Z6070,Z654,Z654⟩,⟨(R u1 Z1666 1),Z7717,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2848 u53 53),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6542 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z3069 u91 91) u107 107),Z5039⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5571,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1145 7),(R Z7097 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2336,Z3519⟩,⟨⟨Z440,(R (R Z5800 u43 43) u107 107),Z440,Z440⟩,⟨(R (R Z1443 u76 76) u91 91),Z7508,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2620,Z3800⟩,⟨⟨(R u7 Z714 7),Z6202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),(R Z7765 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2869,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),Z6638,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1997 7),Z3211,Z5246⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5633,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1197,Z7208,Z1197,Z1197⟩,Z2435,Z3575⟩,⟨⟨(R Z487 u76 76),Z5841,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u27 Z1558 27),Z7587,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2668,Z3860⟩,⟨⟨(R u71 Z751 71),Z6338,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u43 43),Z7822,(R (R (R Z1789 u3 3) u36 36) u43 43),(R (R (R Z1789 u3 3) u36 36) u43 43)⟩,(R u57 Z2947 57),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1008 84),(R Z6808 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u104 (R u100 Z2068 100) 104),Z3322,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5387 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u69 69),Z6910,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2157 u46 46),Z3385⟩,⟨⟨(R u7 Z340 7),Z5745,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7280,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2503 u110 110) u128 128),Z3651⟩,⟨⟨Z631,Z6006,Z631,Z631⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7669,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z6486 u116 116),(R Z809 u76 76),(R Z809 u76 76)⟩,(R (R Z1897 u5 5) u53 53),(R u126 (R u121 Z2997 121) 126),Z4949⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5516,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z7002,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2266 u12 12) u36 36) u43 43),Z3470⟩,⟨⟨(R u1 Z396 1),Z5780,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1337 u94 94),(R Z7444 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2581 u54 54),Z3756⟩,⟨⟨Z680,(R Z6094 u116 116),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z7734 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2853 117),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z882,(R Z6558 u28 28),Z882,Z882⟩,(R u104 Z1954 104),(R (R Z3093 u28 28) u64 64),Z5048⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5586,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1158 71),Z7124,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2345 u110 110) u125 125),Z3545⟩,⟨⟨Z460,(R (R Z5805 u43 43) u107 107),Z460,Z460⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7524 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2652,Z3824⟩,⟨⟨(R u7 Z722 7),(R Z6226 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),Z7776,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6658,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u104 (R u71 Z2013 71) 104),(R (R Z3234 u61 61) u64 64),Z5272⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5646,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),Z7226,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2448 u107 107),Z3596⟩,⟨⟨Z491,Z5851,Z491,Z491⟩,⟨Z1581,(R Z7591 u28 28),Z1581,Z1581⟩,(R (R Z2691 u20 20) u36 36),Z3866⟩,⟨⟨Z772,(R Z6362 u28 28),Z772,Z772⟩,⟨(R u100 Z1794 100),Z7837,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2952 121),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6854 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 (R u100 Z2074 100) 104),Z3333,Z5312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5349,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z6888,Z1023,Z1023⟩,(R u57 Z2089 57),Z3352⟩,⟨⟨(R u71 Z321 71),(R (R Z5718 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z7247,Z1217,Z1217⟩,(R Z2453 u107 107),Z3619⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5868,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1594,Z7598,Z1594,Z1594⟩,(R u117 Z2757 117),Z3876⟩,⟨⟨(R Z783 u12 12),(R Z6394 u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u104 (R u100 Z1849 100) 104),(R u121 Z2961 121),(R (R Z4891 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5403,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z6957 u116 116),Z1088,Z1088⟩,Z2171,Z3415⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5758 u43 43) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1268 121),Z7352,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3710⟩,⟨⟨(R Z646 u69 69),Z6029,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7690 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u126 Z2816 126),(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6502,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1908,(R u57 (R u27 Z3022 27) 57),Z5015⟩⟩,⟨⟨⟨Z87,Z5540,Z87,Z87⟩,⟨Z1129,Z7021,Z1129,Z1129⟩,(R u100 Z2285 100),Z3498⟩,⟨⟨(R u65 Z422 65),(R (R Z5790 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u27 Z1364 27) u28 28),Z7458,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,(R Z2608 u116 116),Z3763⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6134,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z7748 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2859,(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),Z6590,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1975 u110 110),(R (R Z3119 u116 116) u128 128),Z5206⟩⟩,⟨⟨⟨Z290,Z5612,Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z7134 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2404,Z3563⟩,⟨⟨Z472,(R (R Z5815 u43 43) u107 107),Z472,Z472⟩,⟨(R (R Z1497 u94 94) u125 125),Z7535,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2659,Z3829⟩,⟨⟨(R u71 Z739 71),Z6294,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1750 100),(R Z7792 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u104 Z2914 104),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u84 Z997 84),(R Z6694 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2022 71),(R (R Z3258 u125 125) u128 128),(R (R Z5282 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5373 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1049 u5 5) u53 53),Z6892,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u121 Z2126 121),Z3359⟩,⟨⟨(R u71 Z332 71),(R (R Z5724 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z7254 u28 28),Z1222,Z1222⟩,(R (R Z2477 u46 46) u64 64),Z3635⟩,⟨⟨Z609,Z5970,Z609,Z609⟩,⟨(R Z1602 u91 91),Z7639,(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R (R u117 Z2766 117) u125 125),Z3880⟩,⟨⟨Z798,Z6434,Z798,Z798⟩,(R u104 (R u100 Z1857 100) 104),Z2965,(R (R Z4897 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5409,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z6988,Z1103,Z1103⟩,Z2186,Z3425⟩,⟨⟨(R u71 Z368 71),Z5769,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z7368 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2547 121),Z3727⟩,⟨⟨(R Z651 u69 69),Z6054,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7696 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2842,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6522,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1919 u69 69),(R u121 Z3045 121),(R (R Z5023 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5556 u43 43) u107 107),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z1139 7),Z7049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2316 u46 46) u61 61),Z3505⟩,⟨⟨(R u65 Z430 65),(R (R Z5796 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1433,Z7475,Z1433,Z1433⟩,Z2614,Z3780⟩,⟨⟨(R u7 Z707 7),Z6178,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1717,(R Z7755 u28 28),Z1717,Z1717⟩,(R u117 Z2865 117),(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z6622 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1993 7),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5233⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5624 u43 43) u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z7157,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2429,Z3570⟩,⟨⟨Z484,Z5826,Z484,Z484⟩,⟨(R u27 Z1554 27),Z7565,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2663 u116 116),Z3854⟩,⟨⟨(R u71 Z746 71),Z6318,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z7816,Z1763,Z1763⟩,(R u57 Z2939 57),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1002 84),(R Z6710 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u104 (R u100 Z2061 100) 104),Z3317,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5383 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z6898,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2138,Z3376⟩,⟨⟨(R u7 Z336 7),Z5740,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),Z7275,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2487,Z3645⟩,⟨⟨Z626,Z5994,Z626,Z626⟩,⟨Z1614,(R (R Z7650 u28 28) u116 116),Z1614,Z1614⟩,(R (R u117 Z2771 117) u125 125),Z3885⟩,⟨⟨(R Z805 u76 76),Z6462,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1871,(R u62 (R u57 Z2972 57) 62),Z4935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5416,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z6997 u28 28),Z1114,Z1114⟩,Z2254,Z3443⟩,⟨⟨(R u1 Z389 1),Z5774,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z7394,Z1322,Z1322⟩,Z2564,Z3737⟩,⟨⟨Z657,Z6074,Z657,Z657⟩,⟨(R u1 Z1672 1),Z7719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2849 u53 53),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z864,(R Z6546 u28 28),Z864,Z864⟩,(R (R Z1949 u46 46) u54 54),Z3071,Z5042⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5575,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1146 7),(R Z7108 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2339,Z3522⟩,⟨⟨Z446,(R (R Z5801 u43 43) u107 107),Z446,Z446⟩,⟨Z1447,(R Z7510 u116 116),Z1447,Z1447⟩,Z2623,Z3818⟩,⟨⟨(R u7 Z716 7),Z6206,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),(R (R Z7766 u28 28) u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2876,(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z910,Z6642,Z910,Z910⟩,(R u104 (R u71 Z2007 71) 104),Z3231,(R (R Z5259 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5637,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1202,Z7211,Z1202,Z1202⟩,Z2437,Z3579⟩,⟨⟨(R Z488 u76 76),Z5842,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u27 Z1560 27),(R Z7588 u28 28),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2671,Z3861⟩,⟨⟨Z754,(R Z6342 u116 116),Z754,Z754⟩,⟨(R (R (R Z1790 u3 3) u36 36) u43 43),Z7829,(R (R (R Z1790 u3 3) u36 36) u43 43),(R (R (R Z1790 u3 3) u36 36) u43 43)⟩,(R (R u57 Z2948 57) u61 61),(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1010 84),(R Z6839 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u104 (R u100 Z2069 100) 104),Z3323,Z5306⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5388 u43 43) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,Z6913,Z1076,Z1076⟩,(R Z2159 u46 46),Z3388⟩,⟨⟨(R u7 Z342 7),Z5750,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z7289,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),Z3661⟩,⟨⟨Z632,Z6014,Z632,Z632⟩,⟨Z1637,Z7672,Z1637,Z1637⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z6490,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u117 Z1900 117),(R u126 (R u121 Z2998 121) 126),Z4950⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),Z7005,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R Z2267 u12 12) u36 36) u43 43),Z3471⟩,⟨⟨(R u1 Z398 1),Z5781,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u94 94),(R Z7446 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2582 u54 54),Z3757⟩,⟨⟨Z683,Z6114,Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z7735 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2854 117),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R Z6562 u28 28) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1957,(R (R Z3094 u28 28) u64 64),Z5049⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5599 u43 43) u107 107),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1161 71),(R Z7128 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2346 u110 110) u125 125),Z3546⟩,⟨⟨(R Z461 u12 12),(R (R Z5806 u43 43) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,(R Z7527 u28 28),Z1487,Z1487⟩,Z2655,Z3825⟩,⟨⟨(R u7 Z723 7),Z6250,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),(R Z7780 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2900 u54 54) u64 64),(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z944 84),Z6662,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2016 71),Z3254,Z5274⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5652,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),Z7231,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2449 u107 107),Z3613⟩,⟨⟨(R Z492 u76 76),Z5855,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1582,(R Z7593 u28 28),Z1582,Z1582⟩,(R (R Z2692 u20 20) u36 36),Z3868⟩,⟨⟨Z774,Z6370,Z774,Z774⟩,⟨(R u100 Z1797 100),Z7839,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2953 121),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6884,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u104 (R u100 Z2075 100) 104),Z3335,Z5327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1028,Z6889,Z1028,Z1028⟩,(R u121 Z2115 121),Z3353⟩,⟨⟨(R u71 Z322 71),(R (R Z5720 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),(R Z7248 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2454,Z3620⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z5872,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1595,(R Z7603 u116 116),Z1595,Z1595⟩,(R u117 Z2758 117),Z3877⟩,⟨⟨Z787,Z6398,Z787,Z787⟩,(R u104 (R u100 Z1851 100) 104),(R u121 Z2962 121),(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5405,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6961 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2177,Z3420⟩,⟨⟨(R u71 Z365 71),(R (R Z5759 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z7355 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2541 121),Z3713⟩,⟨⟨(R Z647 u69 69),Z6030,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7691 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u126 Z2818 126),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6506,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1909 117),(R u57 Z3029 57),Z5018⟩⟩,⟨⟨⟨Z141,(R (R Z5542 u43 43) u107 107),Z141,Z141⟩,⟨(R u7 Z1132 7),Z7023,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2291 u76 76) u107 107),Z3500⟩,⟨⟨(R u65 Z424 65),(R (R Z5791 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z7459 u116 116),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,(R Z2610 u116 116),Z3775⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6142,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z7750 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u117 Z2862 117),(R (R Z4823 u12 12) u76 76)⟩,⟨⟨Z899,(R Z6594 u116 116),Z899,Z899⟩,Z1977,(R Z3120 u128 128),Z5222⟩⟩,⟨⟨⟨Z292,Z5614,Z292,Z292⟩,⟨(R u71 Z1171 71),(R (R Z7135 u28 28) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2409,Z3564⟩,⟨⟨Z473,(R (R Z5816 u43 43) u107 107),Z473,Z473⟩,⟨(R (R Z1498 u94 94) u125 125),Z7548,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2660 u116 116),Z3830⟩,⟨⟨(R u71 Z740 71),Z6306,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),(R Z7794 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u104 Z2920 104),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u84 Z998 84),Z6698,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2023 71),(R (R Z3259 u125 125) u128 128),(R (R Z5283 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5375,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u117 Z1053 117),Z6893,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2128 121),Z3372⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5736,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1223,Z7262,Z1223,Z1223⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3641⟩,⟨⟨(R Z620 u5 5),Z5974,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1604 u91 91),(R Z7641 u116 116),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R (R u117 Z2767 117) u125 125),Z3881⟩,⟨⟨Z799,(R Z6442 u116 116),Z799,Z799⟩,(R u100 Z1859 100),(R u62 (R u57 Z2966 57) 62),(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5410,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z6990 u116 116),Z1105,Z1105⟩,(R Z2187 u110 110),Z3427⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5771,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7377,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u121 Z2548 121),Z3729⟩,⟨⟨Z652,Z6058,Z652,Z652⟩,⟨Z1659,Z7712,Z1659,Z1659⟩,Z2843,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z6526 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1924,(R u121 Z3046 121),(R (R Z5027 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R Z5557 u43 43) u107 107),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1141 7),(R Z7072 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2332,Z3506⟩,⟨⟨(R u65 Z431 65),(R (R Z5797 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1435 84),Z7485,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2617,Z3782⟩,⟨⟨(R u7 Z710 7),Z6186,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z7763 u28 28),Z1729,Z1729⟩,(R u117 Z2866 117),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),Z6626,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1995 7),(R u126 Z3204 126),Z5234⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5627,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z7159,Z1182,Z1182⟩,Z2430,Z3572⟩,⟨⟨Z485,Z5838,Z485,Z485⟩,⟨Z1555,(R Z7568 u28 28),Z1555,Z1555⟩,(R Z2664 u116 116),Z3858⟩,⟨⟨(R u71 Z748 71),Z6326,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u43 43),Z7819,(R (R (R Z1787 u3 3) u36 36) u43 43),(R (R (R Z1787 u3 3) u36 36) u43 43)⟩,(R u57 Z2940 57),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1004 84),Z6713,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u104 (R u100 Z2062 100) 104),Z3318,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5384 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z6899 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2140,Z3382⟩,⟨⟨(R u7 Z337 7),Z5741,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,Z7277,Z1228,Z1228⟩,(R u104 Z2489 104),Z3647⟩,⟨⟨Z628,Z5998,Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 (R u117 Z2800 117) 126),(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R Z806 u76 76),Z6466,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1873,(R u126 (R u121 Z2992 121) 126),Z4945⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5514,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R (R Z6999 u28 28) u116 116),Z1118,Z1118⟩,(R (R Z2263 u36 36) u43 43),Z3445⟩,⟨⟨(R u1 Z392 1),Z5776,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z7413 u28 28),Z1328,Z1328⟩,Z2570,Z3750⟩,⟨⟨Z663,Z6078,Z663,Z663⟩,⟨(R u65 Z1689 65),Z7727,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2850,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z869,(R Z6553 u28 28),Z869,Z869⟩,(R u104 Z1951 104),Z3079,Z5044⟩⟩,⟨⟨⟨Z247,Z5576,Z247,Z247⟩,⟨(R u7 Z1148 7),Z7114,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2342 u110 110) u125 125),Z3528⟩,⟨⟨Z450,(R (R Z5802 u43 43) u107 107),Z450,Z450⟩,⟨Z1461,Z7518,Z1461,Z1461⟩,Z2632,Z3821⟩,⟨⟨(R u7 Z719 7),Z6210,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u36 36),(R (R Z7768 u28 28) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2878,(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z915,(R Z6646 u116 116),Z915,Z915⟩,(R u104 (R u71 Z2010 71) 104),(R (R Z3232 u61 61) u64 64),(R (R Z5268 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5641,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R Z7217 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2441,Z3589⟩,⟨⟨(R Z489 u76 76),Z5845,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1563,(R Z7589 u28 28),Z1563,Z1563⟩,Z2677,Z3862⟩,⟨⟨Z758,Z6354,Z758,Z758⟩,⟨(R (R Z1791 u3 3) u43 43),Z7831,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u121 Z2949 121),(R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1013 84),(R Z6845 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u104 Z2070 104),Z3326,Z5310⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5389 u43 43) u107 107),Z35,Z35⟩,⟨Z1077,Z6928,Z1077,Z1077⟩,(R Z2161 u46 46),Z3390⟩,⟨⟨(R u71 Z361 71),(R (R Z5754 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z7322 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2521 57),Z3663⟩,⟨⟨Z635,Z6018,Z635,Z635⟩,⟨Z1638,Z7674,Z1638,Z1638⟩,(R u126 Z2809 126),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z811,(R Z6493 u28 28),Z811,Z811⟩,Z1902,Z3018,Z5010⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5533 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),Z7006,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u100 Z2279 100),Z3472⟩,⟨⟨(R u65 Z415 65),Z5786,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1358 27),(R Z7449 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2585 u54 54),Z3759⟩,⟨⟨Z689,Z6122,Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z7737 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2855 117),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R Z888 u20 20),(R Z6566 u28 28),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u104 Z1962 104),(R (R Z3097 u28 28) u64 64),Z5050⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5606,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1163 71),(R Z7129 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2347 u125 125),Z3547⟩,⟨⟨(R Z462 u12 12),(R (R Z5809 u43 43) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1490,(R (R Z7529 u28 28) u116 116),Z1490,Z1490⟩,Z2656,Z3826⟩,⟨⟨(R u7 Z725 7),Z6262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z7781,Z1743,Z1743⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z6666 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2018 71),Z3255,Z5275⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5708 u43 43) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,Z7234,Z1210,Z1210⟩,(R Z2450 u107 107),Z3614⟩,⟨⟨Z493,Z5856,Z493,Z493⟩,⟨Z1583,(R Z7594 u28 28),Z1583,Z1583⟩,(R u117 Z2748 117),Z3873⟩,⟨⟨(R Z779 u12 12),Z6374,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7849 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2955 121),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6885,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u104 Z2076 104),Z3339,Z5339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5364 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u5 5),Z6890,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u121 Z2117 121),Z3355⟩,⟨⟨(R u71 Z330 71),(R (R Z5722 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1220 84),(R Z7250 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2461,Z3632⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z5954,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1600 u91 91),Z7604,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u117 Z2761 117),Z3878⟩,⟨⟨Z788,(R Z6409 u28 28),Z788,Z788⟩,(R u100 Z1853 100),(R u121 Z2963 121),(R (R Z4893 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5406,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6978,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2183 u110 110),Z3422⟩,⟨⟨(R u71 Z366 71),(R (R Z5760 u43 43) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z7358 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2542 121),Z3715⟩,⟨⟨(R Z649 u69 69),Z6034,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7693 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2825,(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6510,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1911 117),(R u57 (R u27 Z3031 27) 57),Z5019⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z5548,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z1135 7),Z7033,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,Z3501⟩,⟨⟨(R u65 Z427 65),(R (R Z5793 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u27 Z1366 27) u28 28),Z7468,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,(R Z2612 u116 116),Z3776⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6146,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1706,(R (R Z7752 u28 28) u116 116),Z1706,Z1706⟩,(R u117 Z2863 117),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R u84 Z901 84),Z6614,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1990 7),(R Z3121 u116 116),(R (R Z5226 u43 43) u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z5619 u43 43) u107 107),Z293,Z293⟩,⟨(R u71 Z1172 71),(R Z7136 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2423 u43 43),Z3566⟩,⟨⟨Z476,Z5817,Z476,Z476⟩,⟨(R Z1499 u125 125),Z7551,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2661 u116 116),Z3833⟩,⟨⟨(R u71 Z742 71),(R Z6310 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1753 100),(R Z7796 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z6702 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 (R u100 Z2057 100) 104),(R (R Z3260 u125 125) u128 128),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,Z6894,Z1054,Z1054⟩,(R Z2131 u107 107),Z3373⟩,⟨⟨Z334,Z5737,Z334,Z334⟩,⟨(R u84 Z1225 84),(R Z7263 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3642⟩,⟨⟨(R Z621 u5 5),Z5986,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1605 u91 91),(R Z7645 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R (R u117 Z2769 117) u125 125),Z3882⟩,⟨⟨Z800,Z6450,Z800,Z800⟩,(R u104 (R u100 Z1862 100) 104),(R u62 (R u57 Z2970 57) 62),(R (R Z4902 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5411,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z6992 u28 28),Z1108,Z1108⟩,(R Z2188 u110 110),Z3430⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5772,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7382,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 (R u117 Z2550 117) 121),Z3732⟩,⟨⟨Z653,(R Z6062 u28 28),Z653,Z653⟩,⟨(R u1 Z1663 1),Z7714,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2847 u53 53),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6538 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1931,(R u121 Z3055 121),Z5036⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R Z5558 u43 43) u107 107),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1143 7),(R Z7085 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2334,Z3517⟩,⟨⟨Z436,(R (R Z5799 u43 43) u107 107),Z436,Z436⟩,⟨(R u84 Z1438 84),(R Z7491 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2619,Z3799⟩,⟨⟨(R u7 Z713 7),(R Z6194 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1733 u36 36),(R (R Z7764 u28 28) u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2868,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),Z6630,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1996 7),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z5242⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5632,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1184,Z7169,Z1184,Z1184⟩,Z2431,Z3574⟩,⟨⟨Z486,Z5840,Z486,Z486⟩,⟨Z1557,(R Z7578 u28 28),Z1557,Z1557⟩,Z2667,Z3859⟩,⟨⟨(R u71 Z749 71),Z6334,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1788 u3 3) u36 36),Z7820,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u57 Z2941 57),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z6738 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u104 (R u100 Z2067 100) 104),Z3319,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5385 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z6900,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2151,Z3384⟩,⟨⟨(R u7 Z339 7),Z5744,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,Z7279,Z1232,Z1232⟩,(R u104 Z2498 104),Z3649⟩,⟨⟨Z629,Z6002,Z629,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7663,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z6478,(R Z807 u76 76),(R Z807 u76 76)⟩,(R (R Z1894 u5 5) u53 53),(R u126 (R u121 Z2996 121) 126),Z4946⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5515,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z7000 u28 28),Z1121,Z1121⟩,(R (R (R Z2264 u12 12) u36 36) u43 43),Z3469⟩,⟨⟨(R u1 Z395 1),Z5777,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1336 u94 94),Z7440,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2576,Z3752⟩,⟨⟨Z679,Z6086,Z679,Z679⟩,⟨(R u65 Z1692 65),Z7729,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2852 117),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z873,(R Z6554 u28 28),Z873,Z873⟩,(R u104 Z1953 104),(R Z3092 u64 64),Z5045⟩⟩,⟨⟨⟨Z267,Z5580,Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z7118 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2344 u110 110) u125 125),Z3531⟩,⟨⟨Z459,(R (R Z5804 u43 43) u107 107),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7520 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2651,Z3823⟩,⟨⟨(R u7 Z720 7),Z6218,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1739 100),Z7772,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2885,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z917,Z6650,Z917,Z917⟩,(R u104 (R u71 Z2012 71) 104),(R (R Z3233 u61 61) u64 64),Z5271⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5642,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),Z7223,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2443,Z3591⟩,⟨⟨(R Z490 u76 76),Z5846,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u27 Z1566 27),(R Z7590 u28 28),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2689 u20 20) u36 36),Z3864⟩,⟨⟨Z761,Z6358,Z761,Z761⟩,⟨(R u100 Z1792 100),(R Z7832 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2951 121),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R u84 Z1017 84),Z6853,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 (R u100 Z2073 100) 104),Z3331,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5397,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z6942,Z1079,Z1079⟩,(R Z2162 u46 46),Z3412⟩,⟨⟨(R u71 Z362 71),(R (R Z5755 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z7331,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2522 57),Z3675⟩,⟨⟨Z641,(R Z6022 u116 116),Z641,Z641⟩,⟨Z1640,Z7684,Z1640,Z1640⟩,(R u126 Z2813 126),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6494 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1903 117),(R u57 Z3019 57),Z5011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z7012,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2280,Z3489⟩,⟨⟨(R u65 Z418 65),Z5787,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z7450 u28 28),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,(R Z2586 u54 54),Z3760⟩,⟨⟨(R Z700 u110 110),Z6126,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),(R Z7738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2856,(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z891 84),Z6570,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u104 Z1963 104),Z3107,Z5054⟩⟩,⟨⟨⟨Z287,(R (R Z5608 u43 43) u107 107),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z7130 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3548⟩,⟨⟨(R Z464 u12 12),(R (R Z5810 u43 43) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7530 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2657,Z3827⟩,⟨⟨(R u71 Z733 71),Z6278,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z7783,Z1746,Z1746⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u84 Z950 84),Z6670,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2019 71),Z3256,(R (R Z5279 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5715,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u84 Z1213 84),Z7241,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2451,Z3615⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z5860,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1588,(R (R Z7595 u28 28) u116 116),Z1588,Z1588⟩,(R u117 Z2749 117),Z3874⟩,⟨⟨(R Z780 u12 12),Z6378,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z7850,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u121 Z2956 121),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6886,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u104 Z2080 104),Z3341,(R (R Z5343 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21741 ok21741)
