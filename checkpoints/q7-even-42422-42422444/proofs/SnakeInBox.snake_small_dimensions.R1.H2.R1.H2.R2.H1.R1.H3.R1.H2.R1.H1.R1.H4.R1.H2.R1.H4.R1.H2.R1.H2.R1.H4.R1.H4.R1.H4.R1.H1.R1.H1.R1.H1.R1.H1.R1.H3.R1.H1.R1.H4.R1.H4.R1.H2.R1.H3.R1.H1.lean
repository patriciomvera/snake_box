import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s35927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 8634085118581622439964) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561454579844) (lf 1103463281693196296) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526599) (lf 747687708029403156) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9150404810258172526636) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 882806692101259286) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 105562176667712) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 9371927874227233570870) (lf 1466515) (lf 1466515)) (node (lf 53332287348809) (lf 909817293809729544) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 8781623044573571514400) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407060603027) (lf 1117021358502264843) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 1053965465221333064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195727) (lf 5682272791614206427148) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 8191327237512327004198) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 100061329932328) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250566) (lf 1103466580496564236) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407411765419) (lf 7305703368091958116372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774704907479523466) (lf 85770967367708) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488437388) (lf 981879282807259180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206673) (lf 828743704423596040) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 8191291199919214952470) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 172051) (lf 136348502523976) (lf 172051) (lf 172051)) (node (lf 101717107957911) (lf 1116998268757803072) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 7305703361494888349704) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 936845490522816560) (lf 3227913) (lf 3227913))) (node (node (lf 10478164980977407000588) (lf 7822194192156302082076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833775) (lf 8634058127770183745620) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 792723703766319116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506485) (lf 7453367408067613327408) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 123151745351720) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 134701181517850) (lf 6107553867) (lf 6107553867)) (node (lf 110621361574202983892762670) (lf 8781532965983954173972) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 119856096297000) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 864791188845625398) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 7010438362724686807048) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 765702107344224288) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691241495) (lf 126450683002891) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 8486484164185122619456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 7674728314962298044424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326231) (lf 972885282658123844) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 8265006121918684200988) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 1117012562409111638) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709555343520) (lf 1071957875780075532) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522881) (lf 936857586492899398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 1008926169741606952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6241689613) (lf 1103489672657010736) (lf 6241689613) (lf 6241689613)) (node (lf 1958125) (lf 7969714098252183502870) (lf 1958125) (lf 1958125))) (node (node (lf 5435957257) (lf 864791193073483830) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 954863182332723254) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 738678308946051080) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 7969786161343779700768) (lf 1007723) (lf 1007723))) (node (node (lf 5972959253) (lf 1035951068658057312) (lf 5972959253) (lf 5972959253)) (node (lf 104466222563498) (lf 1035944469373550664) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321693) (lf 5534689831825006821388) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 7969786164642314584102) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8634112174264247173210) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8191029990041315360788) (lf 1892455) (lf 1892455)) (node (lf 3539277) (lf 7969930293024530235454) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1008911880453079196) (lf 9150620974244193681436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14228693124) (lf 134701181370376) (lf 14228693124) (lf 14228693124)) (node (lf 2031846) (lf 882795696850763796) (lf 2031846) (lf 2031846))) (node (node (lf 1269899) (lf 9060286475) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 954857684640268332) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 828739306377019400) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 1116998269764829248) (lf 5570224147) (lf 5570224147)) (node (lf 2523156) (lf 9371954895824997842998) (lf 2523156) (lf 2523156)) (node (lf 5973401673) (lf 828753600028393480) (lf 5973401673) (lf 5973401673)) (node (lf 140203706269886) (lf 972868789983707174) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14698111123) (lf 819740897712603164) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 1144040757645852744) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862815) (lf 7231799293808627335180) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440941) (lf 999900283755282474) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1116992771199516712) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 675621316220600340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 882806691967041556) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647185) (lf 1008892084880637963) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1144008871808516140) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 7453151213295266594824) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 765702106941571098) (lf 8523817079) (lf 8523817079))) (node (node (lf 172037) (lf 116557292945492) (lf 172037) (lf 172037)) (node (lf 135802102669479) (lf 8265096213702441074752) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644776148) (lf 882806691161735176) (lf 16644776148) (lf 16644776148)) (node (lf 3260685) (lf 108864000524358) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 8634085149367948017748) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517664) (lf 909817294078165004) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 7969930285327948841008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 116554004594728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 1103500666297057306) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 8191246162823429537812) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695879) (lf 136347495235595) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 8265006136212335362102) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 7674521149379438624776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144050661371723958) (lf 882795697656070176) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 136347495612427) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 8634085138372831739968) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 936857585150722118) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 9371810766343270563868) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305052832) (lf 1117015860944044118) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181492323) (lf 8191327223218675843084) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 972888582535184458) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 3375485) (lf 4899020805) (lf 4899020805)) (node (lf 11611234467) (lf 1144034160575987752) (lf 11611234467) (lf 11611234467)) (node (lf 1495245658788495372) (lf 134703731900490) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1958065) (lf 792723704437407766) (lf 1958065) (lf 1958065))) (node (node (lf 9731940489) (lf 100064618528822) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 8634031089679745056822) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 7305631303900850290696) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 936849888300892192) (lf 2007277) (lf 2007277))) (node (node (lf 1261056275651919880) (lf 1117015861950873696) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 104465551409306) (lf 119852807929928) (lf 104465551409306) (lf 104465551409306)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 981870486714236956) (lf 4362346525) (lf 4362346525)) (node (lf 14161600707) (lf 9371999951612480929882) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 828747003763834900) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 9372062967922403770396) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1103489669972656136) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355992209000575549482) (lf 972867689398337556) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 3020136461) (lf 85764591550475) (lf 3020136461) (lf 3020136461)) (node (lf 97318390243469) (lf 1116987273641525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7674476113383164837896) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 7969876227838769135638) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 116553870278667) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150639002936354357302) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 7674593206973476683784) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 909820594223661098) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 85767678656540) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 981901273039814740) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 828747003226963980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 7674755355251759988778) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 105558888153128) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 1103473178103300116) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 999900282278887444) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 1144000076319801372) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8634085127377715462188) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8781316786604770230280) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 972867689800990746) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670533) (lf 1053958868151468043) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 9371900858127027437632) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189267) (lf 972878683709308936) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244303) (lf 122058140057694) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 8486322014807327686684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 9150621005030519259220) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 1071946880663797772) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 972881985465417790) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1053958868151468072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 12349374587) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17114718415) (lf 8191327227616722354196) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 94562832187403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 954863182198407222) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 738675010411118600) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 999889287967916064) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 819742003734659206) (lf 1008926172627337306) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819341483) (lf 9150620994035402981440) (lf 12819341483) (lf 12819341483)) (node (lf 120410617757850) (lf 8781541966586139164680) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 999910178957279306) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 1008892084880998428) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1144040757645852758) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 6124994653782087483412) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 1071975470918910040) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 3473789) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 1117019159478976552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 1103496271069052996) (lf 5436465223) (lf 5436465223)) (node (lf 15906513073) (lf 972867689532555286) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805715081) (lf 1008906378532012043) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1008906378532274230) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 8191075019440519381000) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087))) (node (node (lf 10404098780955983101962) (lf 1144037459110920203) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 136347495612488) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001951) (lf 7010429357724455305228) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 1071957877524906022) (lf 3309863) (lf 3309863))) (node (node (lf 6510092321) (lf 1116978477548617756) (lf 6510092321) (lf 6510092321)) (node (lf 8338874188302428700867) (lf 9150639026026098540640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 7969687075554907602964) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 7969930296323065118788) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 981879282806915112) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1103500665089097736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900334283) (lf 7453232284685629177876) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 95118293049477) (lf 85766739034119) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 8486457131592242069548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 5903624711100845686792) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 123154362794056) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 105558888218688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 7305676339897124077576) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 101166882258992) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 1053928081825529884) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819292319) (lf 1117009263874195540) (lf 12819292319) (lf 12819292319)) (node (lf 1144036915530023070) (lf 828750301761896460) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375413) (lf 972878686393663536) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1144019866924613672) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095364) (lf 1103490770289606676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438291535) (lf 7453367392674450538516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 100064618266664) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 9371981911925203976236) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 6124994647185017716744) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 891813891624452122) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 119852807929867) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1053947873035206720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 7969849198544423469064) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 972881984123240510) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413179532) (lf 864776895194464284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389105) (lf 9372062998708729348180) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062288) (lf 7969759128750899150860) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375425) (lf 972885284000301124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 126450683002920) (lf 26940786663433) (lf 26940786663433)) (node (lf 5033730061) (lf 134705073913950) (lf 5033730061) (lf 5033730061)) (node (lf 140203773485263) (lf 6125039690877872898070) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681343016) (lf 1035927976699035702) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9002984002601856041108) (lf 7453178234893030866952) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 7453232291282698944544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214780937) (lf 1053962166686400523) (lf 2214780937) (lf 2214780937)) (node (lf 12819259563) (lf 9372062987713613070400) (lf 12819259563) (lf 12819259563)) (node (lf 761947) (lf 8191291192222633558024) (lf 761947) (lf 761947)) (node (lf 3440925) (lf 1071975469576732760) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 1144000075715379228) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 8486511200076538052698) (lf 6644359235) (lf 6644359235)) (node (lf 2916450) (lf 7305586274501646270484) (lf 2916450) (lf 2916450)) (node (lf 3342667) (lf 7674737351848366751806) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9664798854) (lf 3383707) (lf 9664798854) (lf 9664798854)) (node (lf 164929965760554) (lf 1144050653250650152) (lf 164929965760554) (lf 164929965760554)) (node (lf 6375989323) (lf 1103503967784779846) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1116992772206690358) (lf 14027071633) (lf 14027071633)) (node (lf 1499315) (lf 1144014369366655030) (lf 1499315) (lf 1499315)) (node (lf 53332287348821) (lf 101166076723208) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902398014) (lf 7674737335355692335136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87421711769747) (lf 1117019159478976523) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 1053962166686400584) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 7674512144379207122956) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424553) (lf 7969876236634862157862) (lf 3424553) (lf 3424553))) (node (node (lf 123705863954589) (lf 8634058096983858167836) (lf 123705863954589) (lf 123705863954589)) (node (lf 598085) (lf 9371999958209550696550) (lf 598085) (lf 598085)) (node (lf 16040911015) (lf 7231844334202947633172) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 8191291226307494019142) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 9150593952646429409308) (lf 123708011454609) (lf 123708011454609)) (node (lf 13222035588) (lf 666607519896076296) (lf 13222035588) (lf 13222035588)) (node (lf 135805726941383) (lf 765702106538917908) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 3539327) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 9371765739143089799212) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 5903588682303826657288) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 891813891356016662) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 981890280943468608) (lf 1812111379) (lf 1812111379)) (node (lf 2523186) (lf 8486511180285328752694) (lf 2523186) (lf 2523186)) (node (lf 66526963769431) (lf 936838891574001672) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271902) (lf 101166211170342) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14698127515) (lf 1117021359777448042) (lf 14698127515) (lf 14698127515)) (node (lf 11732696719620923834398) (lf 1117015860944044104) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862875) (lf 738672811656265740) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326251) (lf 909828291207708714) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 981884780365135912) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 134701181403148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 7969786154746709934100) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 774704907278172292) (lf 85767678558219) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 1035922479141011500) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 7010429355525432049672) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040053) (lf 8191327228716233981974) (lf 2040053) (lf 2040053))) (node (node (lf 1946329107) (lf 136347495497739) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091751) (lf 1144019866924679232) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007636) (lf 7674638242969750470664) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326217) (lf 972874287541846064) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875768844) (lf 8043555121041219354652) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200551833759) (lf 9150566961834990714964) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 101166076755980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 7969876242132420296752) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 126450682888232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181393995) (lf 1103475377529241626) (lf 7181393995) (lf 7181393995)) (node (lf 16040943847) (lf 7453376399873705295892) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 123154362794024) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 7822284278442500816950) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731908) (lf 7231799291609604079624) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783975) (lf 792723705108496416) (lf 17114783975) (lf 17114783975))) (node (node (lf 5838725143) (lf 126453166162006) (lf 5838725143) (lf 5838725143)) (node (lf 136902151184567) (lf 8634058116775067467840) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 7969876220142187741192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 999906880422395972) (lf 3408153) (lf 3408153))) (node (node (lf 6375612447) (lf 8486367050803601473564) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 1144034160575987798) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 7305793435686459179020) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 972886383511928902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1035947767908483112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495245659191197764) (lf 1103500667773452336) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040960209) (lf 8191075027137100775446) (lf 16040960209) (lf 16040960209))) (node (node (lf 3288604689) (lf 100064618414134) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 8043735279319965663286) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 6125039683181291503624) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 855785095008075808) (lf 1007707) (lf 1007707))) (node (node (lf 5972860937) (lf 1035951066443415563) (lf 5972860937) (lf 5972860937)) (node (lf 104466222563482) (lf 1053958868151468104) (lf 104466222563482) (lf 104466222563482)) (node (lf 761941) (lf 5682263784414951669772) (lf 761941) (lf 761941)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 8634031075386093895708) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9150621008329054142554) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 6125012668180596998164) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 8781650082664010203198) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 9371981903129110954012) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 1103473177297993736) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 891802896105521172) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 9060401163) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 94563771940908) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 7231754255613330292744) (lf 13893198023) (lf 13893198023)) (node (lf 13651140118577370775602) (lf 7305793441184017317910) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8634112154473037873206) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 7231871349203642138632) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 999890387747979302) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 864776894657396764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 1117021358502264904) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612367) (lf 7453160222693544607756) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457325) (lf 1071957877793341482) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1144014369366392872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 693635714730115092) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062978719843958954) (lf 891813891221798932) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385035) (lf 1035913683047514123) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8265123224305089069100) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 7674512142180183867400) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 101166076870682) (lf 8121147495) (lf 8121147495))) (node (node (lf 696341) (lf 981901273039798283) (lf 696341) (lf 696341)) (node (lf 105015642841255) (lf 8486457142587358347328) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644833497) (lf 891813890416492552) (lf 16644833497) (lf 16644833497)) (node (lf 3293453) (lf 111063023779914) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 819740899860201500) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 9150593983432754987092) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600452128) (lf 936838891842437132) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 8191327243009885143088) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 981901273039798312) (lf 100617059360931) (lf 100617059360931)) (node (lf 981897982089117834) (lf 1103490771094913056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 7674755343157132083220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 139647037456424) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 8633941017687197483062) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429617172) (lf 7969669054559328321544) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039929) (lf 891802896910827552) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 139647037456470) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644513974) (lf 9150593972437638709312) (lf 16644513974) (lf 16644513974)) (node (lf 122060489244874) (lf 7674737322161552801800) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195163) (lf 972886382169751622) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 954848888547246108) (lf 4228112407) (lf 4228112407)) (node (lf 869299194036617376) (lf 1144037459110920278) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 5682272796012252938260) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 972891881070067792) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 3391869) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 1053965465221333032) (lf 15772000427) (lf 15772000427)) (node (lf 1495245659191148556) (lf 134704134553680) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16040730801) (lf 101166076837910) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715085) (lf 100061329932299) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 9150539923744552026166) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 7453205256490795139080) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007229) (lf 972878685319921696) (lf 2007229) (lf 2007229))) (node (node (lf 1261056276323024904) (lf 1117015860944044043) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1581245) (lf 123151745466440) (lf 1581245) (lf 1581245)) (node (lf 53332690034775) (lf 6272559594774731063308) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 936849888703545382) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 1008892084881113116) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 9372063002007264231514) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 7010456383720266088468) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 8191246189211708604484) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 819749693805658152) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1103490769484300296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992209000575352874) (lf 1071946881200668692) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 80999653353768227677749252) (lf 774704900767711243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1144008871808401452) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 7969624018563054534664) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 8191237156723686408214) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 116557561364552) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 9371999931821271629878) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 7969741112153366380552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 936842191987933226) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 981870486713860124) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 1008922871206690900) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621479582) (lf 7231817308207136849932) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211569) (lf 8191264189316566958122) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 981890277923356712) (lf 11074289796) (lf 11074289796)) (node (lf 44535120437257) (lf 1103475377126588436) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 7231979442191768993812) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 1144000075715018763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 5682272789415183171592) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 828753601236353050) (lf 8523800663) (lf 8523800663))) (node (node (lf 85771907383428) (lf 1117009263874179083) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505322663) (lf 981890277923536960) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398212635) (lf 999900281473581064) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 130854233079918) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228692) (lf 8633895967397272535068) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421881) (lf 9371981933915436531796) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025179297) (lf 828753600296828940) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 891820490707484740) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 1144030862041055272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 134702926430270) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718383) (lf 6272586621870053474326) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 954857684640038923) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 100061330079798) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 828747002958528520) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924184) (lf 1071946882005975072) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214780949) (lf 1035947770123173978) (lf 2214780949) (lf 2214780949)) (node (lf 12819341467) (lf 9371981922920320254016) (lf 12819341467) (lf 12819341467)) (node (lf 999919527894007962) (lf 7674755336560062316552) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326235) (lf 972891879727890512) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 1035913683047874588) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1117021358502264918) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 6493929535256949604372) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 7305793463174249873470) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79174032212100) (lf 3506557) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 1144040757645852712) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1103500669115629636) (lf 6376005711) (lf 6376005711)) (node (lf 1712305) (lf 828753600967917590) (lf 1712305) (lf 1712305))) (node (node (lf 11879456905) (lf 1035927978913873974) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 1035927976699150390) (lf 450611) (lf 450611)) (node (lf 103367511432038939215052822) (lf 747687707224096776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826438225983) (lf 7674728328156437577760) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 1053968763756265483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 139646433149000) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451415) (lf 7231790286609372577804) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 7969849215037097885734) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293649) (lf 1144000075715493916) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 9371999954911015813216) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 8191048004439824875540) (lf 15504007335) (lf 15504007335)) (node (lf 3539285) (lf 8191291225207982391364) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 113263053914246) (lf 1103503963624030216) (lf 113263053914246) (lf 113263053914246)) (node (lf 130307900137643) (lf 7969741118750436147220) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 6346382602072256233604) (lf 85770967253020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8634031084182186917932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 738671711876186120) (lf 6510223433) (lf 6510223433)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 126452897726536) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 981890277923422272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 7453250292487068925960) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 882802294994272304) (lf 3547567) (lf 3547567))) (node (node (lf 85837127537679366701088780) (lf 1116978477548240924) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 1144030862041071700) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1071957878195994672) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 1409392645) (lf 1409392645)) (node (lf 56627600613411) (lf 116553870278696) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101460469257547055112) (lf 1103503964429336596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503516619794991923246) (lf 7674728321559367811092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 9060286504) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150638997438796218412) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 6272568599774962565128) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 936849887898239002) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747780) (lf 123154362794070) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651925142) (lf 1116998268757917760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 8191210127429340741640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 999903581887512638) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 7822284264148849655836) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 1008926169741606998) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958062240) (lf 882806691430170636) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408193) (lf 999906881764573252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 162730472685576) (lf 128649974693928) (lf 162730472685576) (lf 162730472685576)) (node (lf 6241738765) (lf 134702523793446) (lf 6241738765) (lf 6241738765)) (node (lf 140203773485231) (lf 828750302432985110) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957261) (lf 1035922479140667403) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1053942375476953142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098995421161226388) (lf 7674539163777948139528) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16711884985) (lf 7969741125347505913888) (lf 16711884985) (lf 16711884985))) (node (node (lf 5972959255) (lf 1117012563415990362) (lf 5972959255) (lf 5972959255)) (node (lf 12819259547) (lf 116554004594760) (lf 12819259547) (lf 12819259547)) (node (lf 6241869853) (lf 8781587002582412951560) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 1071978768111616094) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 954848888681562140) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 8634085152666482901082) (lf 6644392003) (lf 6644392003)) (node (lf 23891558468) (lf 7453160227091591118868) (lf 23891558468) (lf 23891558468)) (node (lf 3440973) (lf 7969885257028256448574) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9664798852) (lf 3408255) (lf 9664798852) (lf 9664798852)) (node (lf 1351106279510458380) (lf 819749695013699628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1103500669920936016) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1116992771199516683) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8265123229802647207990) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 855774098281185288) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 7969885240535582031904) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671595675) (lf 1117019160754192486) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956079) (lf 1117012562409111624) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658228184424664121374) (lf 7969660049559096819724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 7674737338654227218470) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454623) (lf 9150566931048665137180) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704851525) (lf 9372063008604333998182) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 7305631310497920057364) (lf 16577781959) (lf 16577781959)) (node (lf 3490135) (lf 8781587036667273412678) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 9371954881531346681884) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 116561454579844) (lf 1103464381204840456) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 792723704303190036) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 9060024331) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 8043645201829859950636) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 738667313829609480) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 936849887629803542) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1035933476472012864) (lf 1812127763) (lf 1812127763)) (node (lf 20669939732) (lf 8634085132875273601078) (lf 20669939732) (lf 20669939732)) (node (lf 6510288983) (lf 972867688593031176) (lf 6510288983) (lf 6510288983)) (node (lf 140204243271870) (lf 882796797436133414) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671579283) (lf 1144050653854679160) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608588390430) (lf 1053968763756265544) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 6124994649384040972300) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 936849888971980842) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 1008906378532012072) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1103475376589717516) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 8191147083631627206676) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 139275) (lf 85771235803164) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 1053936877918928940) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7231790284410349322248) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 828750302701420570) (lf 2007253) (lf 2007253))) (node (node (lf 237589) (lf 139647037456456) (lf 237589) (lf 237589)) (node (lf 105015777091735) (lf 954868679890862144) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034163412) (lf 7969786148149640167432) (lf 15034163412) (lf 15034163412)) (node (lf 3178765) (lf 104465954013246) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 8633850931400998748188) (lf 88521223397525) (lf 88521223397525)) (node (lf 9371810785588483047582) (lf 9371927890719907987540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332287299617) (lf 855774098549620748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 136347495497768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 101165405528090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718443) (lf 7674737328758622568468) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302663) (lf 126450682626059) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 864791189785149494) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 7305586267904576503816) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114783927) (lf 101166076919840) (lf 17114783927) (lf 17114783927))) (node (node (lf 5838921751) (lf 128651921014870) (lf 5838921751) (lf 5838921751)) (node (lf 12886417590) (lf 9150566950839874437184) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 1071964474460454980) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 8633941003393546321948) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118384) (lf 1035951066443415638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843875) (lf 7674737324360576057356) (lf 843875) (lf 843875)) (node (lf 3359043) (lf 999907981276201030) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1053962166686400552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249052440094292082700) (lf 134702926594110) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040960177) (lf 747687708163620886) (lf 16040960177) (lf 16040960177))) (node (node (lf 5436088337) (lf 954863185621057590) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 8265096208204882935862) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470535) (lf 828750301493461000) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007709) (lf 882806692772347936) (lf 1007709) (lf 1007709))) (node (node (lf 5972959241) (lf 1053965467167572064) (lf 5972959241) (lf 5972959241)) (node (lf 104466222497946) (lf 1117009263874179144) (lf 104466222497946) (lf 104466222497946)) (node (lf 6241820701) (lf 5903624713299868942348) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9371981937213971415130) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 6272586620770541846548) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 7453376426261984362564) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 1008911880453079184) (lf 9150638988642703196188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47833655337027) (lf 1103478674856214536) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 909817294615035924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 126452897726475) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 981879282807144492) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 7305541231908302716936) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 7453367393773962166294) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1144019867529101376) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 9150620988537844842550) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 101166479605802) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 85766739132444) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1144042956669141064) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 7674521151578461880332) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506477) (lf 7305793452179133595690) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 105557948629032) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 134701181468692) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 936849887495585812) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647179) (lf 1116978478555529244) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 8486484153190006341676) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 7969660047360073564168) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 882795697253416986) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704491029) (lf 1008922871206674443) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 8634031095177303195712) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 909828288926007304) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162383) (lf 114361558663248) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638229) (lf 8043600157037493141532) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 9371954912317672259668) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738332016672) (lf 972867688861466636) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211583) (lf 882809992917844030) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 127005338427555) (lf 1008922871206674472) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053955576127045770) (lf 134701584252970) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 8191264177221939052564) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 864785690750451723) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 8191029983444245594120) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 909817295420342304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100065692762246) (lf 139646433148939) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 9371954901322555981888) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244826) (lf 7969885227341442498568) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244315) (lf 999907979934023750) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 85767678918684) (lf 6375596055) (lf 6375596055)) (node (lf 869298094524989600) (lf 1053968763756265558) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 5903633724897170210836) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 999913478834339920) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899282953) (lf 3416479) (lf 4899282953) (lf 4899282953)) (node (lf 15772016811) (lf 1117015860944044072) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 122058139721822) (lf 1695823) (lf 1695823)) (node (lf 1941713) (lf 855774099220709398) (lf 1941713) (lf 1941713))) (node (node (lf 11879456909) (lf 981884783385329718) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 9371900852629469298742) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151174) (lf 7674566185375712411656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941693) (lf 999900283084193824) (lf 1941693) (lf 1941693))) (node (node (lf 1261056276323008520) (lf 1117015862219309152) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1548461) (lf 126450683002952) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 6493920523659648335884) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 972878685722574886) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 1035913683047989276) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 8634112177562782056544) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 7305604288900155785236) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 8781541999571487998020) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 864785690750451752) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 891787501265010696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992207350703931434) (lf 828753600833699860) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 86321394720901) (lf 819740903148535836) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 8043735273822407524396) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 5534689829625983565832) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 8781532967083465801750) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 9060401224) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 9372062982216054931510) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 8191102041038283653128) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 972870989006962730) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1008892084880736284) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 1035944469373567060) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 7969687071156861091852) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260721) (lf 891813893100847152) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 1008911876090232872) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 101165002874900) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 7969849205141493235732) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 94560953106443) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 9371954890327439704108) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 5903633718300100444168) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 7231889373497756303386) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747794) (lf 1144030862645379156) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802505322647) (lf 1008911876090413120) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1071957875511640072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 891817190830424126) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413228684) (lf 9150404801462079504412) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421873) (lf 9150639019429028773972) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025113761) (lf 828755799320117260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326271) (lf 909834889216999492) (lf 3326271) (lf 3326271)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 119852807929896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436432453) (lf 134703329083460) (lf 5436432453) (lf 5436432453)) (node (lf 131407411994831) (lf 7969687076654419230742) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 94563771711499) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 981884780365283382) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098997070630109380) (lf 7231817306008113594376) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130777) (lf 828753601639006240) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675913) (lf 1035947767908483083) (lf 1543675913) (lf 1543675913)) (node (lf 12685041819) (lf 9150639008433912496192) (lf 12685041819) (lf 12685041819)) (node (lf 6510321755) (lf 7969903241739952013320) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 999913477492162640) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 1053928081825792028) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1144042956669141078) (lf 5033746499) (lf 5033746499)) (node (lf 1053968771877191842) (lf 828744804740546580) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3195211) (lf 7674728344649111994430) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 1117021358502264872) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1103496271203270726) (lf 7449747535) (lf 7449747535)) (node (lf 130857723101360) (lf 7231871356900223533078) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14026940553) (lf 1035927976698888203) (lf 14026940553) (lf 14026940553)) (node (lf 417827) (lf 1053942375477067830) (lf 417827) (lf 417827)) (node (lf 103367511432038389123694614) (lf 765702105733611528) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 7969876233336327274528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10404368998033204142090) (lf 1117019159478976519) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 1008926169741606984) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 7305577262904345001996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375401) (lf 8191210143922015158310) (lf 3375401) (lf 3375401))) (node (node (lf 87046201075363972919820304) (lf 8265123215508996046876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512387) (lf 9372063005305799114848) (lf 4899512387) (lf 4899512387)) (node (lf 16577847527) (lf 738678309751357460) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 7674755370644922777670) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 100060390408232) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 7453250299084138692628) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 702640716170477700) (lf 954848891969896476) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488486540) (lf 9150539918246993887276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 6124985639985762959368) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 126450682888203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1008911876090298432) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 828759097586614280) (lf 8120967257) (lf 8120967257)) (node (lf 3383707) (lf 891809494249029680) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875818004) (lf 1144000075715117084) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17114325167) (lf 8265123246295321624660) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 747687707492532236) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424565) (lf 7969849220534656024624) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 5771952168) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101460473106039078920) (lf 1103473178237517846) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13503584176538449985582) (lf 7969876226739257507860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695889) (lf 9060401192) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 9371999926323713490988) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 6493929528659879837704) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114800375) (lf 8191327230915257237530) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 123151745466379) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1144019866924793920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 7305793433487435923464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 891820489365307460) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 864776896133988380) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1035947767908483158) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709957996704) (lf 909828289194442764) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440961) (lf 1071964475802632260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 162730942472200) (lf 136347495612456) (lf 162730942472200) (lf 162730942472200)) (node (lf 5436383245) (lf 1103490771497566246) (lf 5436383245) (lf 5436383245)) (node (lf 140203773452463) (lf 7231844335302459260950) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731785) (lf 1053936877918584843) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1116992771199664182) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070629994644) (lf 7969687068957837836296) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1121531563521802424) (lf 828755800662294560) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972877321) (lf 1117012562409111563) (lf 5972877321) (lf 5972877321)) (node (lf 12819194011) (lf 981901273039798344) (lf 12819194011) (lf 12819194011)) (node (lf 6510321749) (lf 8191327221019652587528) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 828755801064947750) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 8043735265026314502172) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 9150593986731289870426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 23891558468) (lf 7674521155976508391444) (lf 23891558468) (lf 23891558468)) (node (lf 3457357) (lf 8191246185913173721150) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 164929764409356) (lf 819749695953223724) (lf 164929764409356) (lf 164929764409356)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7969786155846221561878) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 1144014369970962486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 8634058111277509328950) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 882795696045457416) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388927) (lf 8191246169420499304480) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 1144040758250029158) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956063) (lf 1144034160575987784) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424395685918) (lf 8191020978444014092300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 7969885243834116915238) (lf 3522857) (lf 3522857))) (node (node (lf 106113677893777) (lf 9371927859933582409756) (lf 106113677893777) (lf 106113677893777)) (node (lf 696389) (lf 9372063010803357253738) (lf 696389) (lf 696389)) (node (lf 16577781927) (lf 7674566191972782178324) (lf 16577781927) (lf 16577781927)) (node (lf 3539287) (lf 8191327255104513048646) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 8634112140179386712092) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 116561454579844) (lf 675614719150833672) (lf 116561454579844) (lf 116561454579844)) (node (lf 2040039) (lf 101166076821524) (lf 2040039) (lf 2040039))) (node (node (lf 1155211) (lf 100064618266635) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8633941012189639344172) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 6272523563778688778248) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 1035933474257109003) (lf 3422740499) (lf 3422740499)) (node (lf 20669939732) (lf 9150593966940080570422) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882121) (lf 999889286357303304) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243140798) (lf 891803996690890790) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14698143899) (lf 1144050653250650123) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 1117019159478976584) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 6272568601973985820684) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391789) (lf 972878685991010346) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1035927976698888232) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 134702523580428) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 855785094202769428) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253969) (lf 981870489734168604) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1116987273641639980) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 7305577260705321746440) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 139646433034251) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 8043735284817523802176) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 855785093397463048) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 107764488896580) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 891802895568650252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 7969885249331675054128) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 139646433034280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314800843) (lf 1103492969715548186) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7969885233938512265236) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8043645207327418089526) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 7453160220494521352200) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 855774099891798048) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 136348502523990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 9371927879724791709760) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 8781532959386884407304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 909835987386449990) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118368) (lf 1053965465221333078) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876643) (lf 7969930265536739541004) (lf 876643) (lf 876643)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2751537157) (lf 3219847) (lf 2751537157) (lf 2751537157)) (node (lf 11745468587) (lf 1117012562409111592) (lf 11745468587) (lf 11745468587)) (node (lf 1495245659191197708) (lf 134703329247300) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1958097) (lf 765702106673135638) (lf 1958097) (lf 1958097))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 8486457137089800208438) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 7231844327605877866504) (lf 47834326425623) (lf 47834326425623)) (node (lf 25502367836) (lf 891813892027105312) (lf 25502367836) (lf 25502367836))) (node (node (lf 1261056276323024916) (lf 1053965467436007520) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 103366039781530) (lf 1144030862041055304) (lf 103366039781530) (lf 103366039781530)) (node (lf 761885) (lf 738671712144621580) (lf 761885) (lf 761885)) (node (lf 3326241) (lf 891813892429758502) (lf 3326241) (lf 3326241))) (node (node (lf 2214846493) (lf 9371900838335818137628) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 9150639022727563657306) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 6493947549655459119124) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 1008911880453062800) (lf 9371999917527620468764) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 134702523547656) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992209000575549514) (lf 936838892379308052) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1155085) (lf 85764591550471) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1053936877918814252) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 7453115184498247565320) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 7674728322658879438870) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 116557292929096) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 9371981917422762115126) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 7453232278088559411208) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 891806195714146346) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 954848888546983964) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 1144050653250650184) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479630) (lf 738675010679554060) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522861) (lf 7674737340853250474026) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 11544076450) (lf 954868679756480552) (lf 11544076450) (lf 11544076450)) (node (lf 48933166964745) (lf 90169886597140) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941739) (lf 972878684514615316) (lf 1941739) (lf 1941739))) (node (node (lf 647199) (lf 1116978477548142603) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 9150566939844758159404) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8191020976244990836744) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 909817295017689114) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 1035944469373550603) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 9150539929242110165056) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 936849886690279432) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 118759605174360) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 8264961085922410414108) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 8634112170965712289876) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944727638820388896) (lf 999889286625738764) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244351) (lf 891817192172601406) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 1035944469373550632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173398212746) (lf 16443179172) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911023) (lf 7969930269934786052116) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 94567060275244) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 9371810780636921724982) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307530389) (lf 5903651732698609958920) (lf 119311307530389) (lf 119311307530389)) (node (lf 25233924214) (lf 972867690203643936) (lf 25233924214) (lf 25233924214))) (node (node (lf 100066162565254) (lf 1008926169741606923) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644571321) (lf 8634112159970596012096) (lf 16644571321) (lf 16644571321)) (node (lf 122060489179290) (lf 8191246156226359771144) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277083) (lf 972888581193007178) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 981870486714122268) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 1117019159478976598) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 738672812193136660) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15771984035) (lf 1144037459110920232) (lf 15771984035) (lf 15771984035)) (node (lf 5436465227) (lf 1103490773510832196) (lf 5436465227) (lf 5436465227)) (node (lf 1941681) (lf 891802896239738902) (lf 1941681) (lf 1941681))) (node (node (lf 14026940557) (lf 981884780365135883) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 981884780365398070) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 7969714090555602108424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16376496316) (lf 1071957877122252832) (lf 16376496316) (lf 16376496316))) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 128649974693960) (lf 1548445) (lf 1548445)) (node (lf 69825498701911) (lf 828743704692031500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 999900283486847014) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 1053928081825906716) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 7674539170375017906196) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 7674755369545411149892) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 94563771711528) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 1103496267042521096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407546245291) (lf 7305658332095684329492) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 95118293082253) (lf 819740897712504843) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 8265096202707324796972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 5682263782215928414216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 119852807815179) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 954868679756546112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901717) (lf 7231889363602151653384) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 999892586771234858) (lf 3449251) (lf 3449251))) (node (node (lf 51129505521677) (lf 1035913683047612444) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819292335) (lf 1053958868151484500) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621381278) (lf 6272613637970259607564) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309873) (lf 936849889374634032) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 11544076420) (lf 1035933474257109032) (lf 11544076420) (lf 11544076420)) (node (lf 48933703852041) (lf 1103486372243030036) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 7305793440084505690132) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 94567328481320) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 738672811387830280) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 882806692369694746) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 119855827861590) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 1035933474257289280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 7305766411889671651336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 936853187104211006) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 9371765730346996776988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421857) (lf 9371999948313946046548) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 7453250294686092181516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 123151745466408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436432397) (lf 134704134389840) (lf 5436432397) (lf 5436432397)) (node (lf 131407411994799) (lf 738678309885575190) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 981879282806915083) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 1008906378532159542) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109332) (lf 7305604282303086018568) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130745) (lf 7305658338692754096160) (lf 16712130745) (lf 16712130745))) (node (node (lf 5972877333) (lf 1053962168632688730) (lf 5972877333) (lf 5972877333)) (node (lf 12684976283) (lf 9371999937318829768768) (lf 12684976283) (lf 12684976283)) (node (lf 6241869909) (lf 7969930263337716285448) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 1071971071530221648) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 1116978477548503068) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 1144050653250650198) (lf 5570617411) (lf 5570617411)) (node (lf 23891558468) (lf 7231799298206673846292) (lf 23891558468) (lf 23891558468)) (node (lf 3260747) (lf 7969876249829001691198) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9195012228) (lf 3359103) (lf 9195012228) (lf 9195012228)) (node (lf 1351106279510458380) (lf 1144042956669141032) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1103500669249847366) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 7305658333195195957270) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1053942377423388726) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 1116992771199778870) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 792723703497883656) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 8191237162221244547104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404368998033136959498) (lf 1117019160485757030) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1035947767908483144) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 7453151215494289850380) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408169) (lf 7305793449980110340134) (lf 3408169) (lf 3408169))) (node (node (lf 106113677910173) (lf 8486484144393913319452) (lf 106113677910173) (lf 106113677910173)) (node (lf 5704851525) (lf 9150639029324633423974) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 828750302298767380) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 7969930297422576746566) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 954863182198259752) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 666609718919331852) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411962027) (lf 828759098391920660) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774698310208405636) (lf 954848888546885643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 9371900847131911159852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 6493920521460625080328) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 7969930271034297679894) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 128649974579211) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1053947873035092032) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 7231916385199915925512) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 909823892758544432) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875817996) (lf 774704902646890524) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325151) (lf 8486484175180238897236) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 765702106002046988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 7305793455477668479024) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 119852807815208) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1103490770423824406) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 8191237155624174780436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302667) (lf 119855827861544) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 9372062976718496792620) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 828744803935240200) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 747687708834709536) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 126452897726550) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 8265123235300205346880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 7453367386077380771848) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 909834887874822212) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 8043645193033766928412) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 1053962166686400598) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976446263456) (lf 936849886958714892) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506497) (lf 909835988728627270) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 139646433148968) (lf 1400875) (lf 1400875)) (node (lf 6241787917) (lf 1103500667102363686) (lf 6241787917) (lf 6241787917)) (node (lf 9372022478413690945710) (lf 7305631311597431685142) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473609) (lf 1116987273641295883) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1144014369366540342) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 8191047997842755108872) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 7453250305681208459296) (lf 1040507) (lf 1040507))) (node (node (lf 2214764553) (lf 1144034161180262490) (lf 2214764553) (lf 2214764553)) (node (lf 12013887643) (lf 1008922871206674504) (lf 12013887643) (lf 12013887643)) (node (lf 794717) (lf 8781623031379431981064) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 8265096193911231774748) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9371954915616207143002) (lf 13356277955) (lf 13356277955)) (node (lf 2916420) (lf 7969669061156398088212) (lf 2916420) (lf 2916420)) (node (lf 3490125) (lf 8781541996272953114686) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 164929965760524) (lf 8633895976193365557292) (lf 164929965760524) (lf 164929965760524)) (node (lf 7449731143) (lf 5534653800828964536328) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 855785094336987158) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 105562176553024) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9150566945342316298294) (lf 1466531) (lf 1466531)) (node (lf 5973401685) (lf 891802895300214792) (lf 5973401685) (lf 5973401685)) (node (lf 140204310257855) (lf 8191327234213792120864) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10537361555) (lf 1144040757645852683) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672815) (lf 1035951066443415624) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658223678075989245982) (lf 8781316788803793485836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 7969930279830390702118) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 8486511165991677591580) (lf 123705863938193) (lf 123705863938193)) (node (lf 14228693186) (lf 134700107522068) (lf 14228693186) (lf 14228693186)) (node (lf 15503777959) (lf 7969714097152671875092) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 8781623070961850581072) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3428c0c0f7040d45fe028840288a70234229517d80c20aec0685177838e02048bb517b890e16628bcc4950b3145de0829175862243ea227c483089d45be8b784528e6b02cc39a880f108a18fa82fc25920bd45c6237805507aa45c28b9c05522e310b420a505fa0be437a398c731016545be01280d0a2db0234247844e8e631cc4390806ea2d717fc21047378e6e02ca8b4c6f3070d459e303834ea2cb18342225163817202fc04e50358b4640d28b0c72d0165457e11b8244a0bf417c16f515d8db60d22426c86d109a1a2a8adcb090ad62be28acc04d0265455e17483c8a2ab0ea416f51538b4612723b8c771048d454637983848f63210c3d850eb802602cc875870ca29f203c3c0514d8216452a0a6c05f0299452e02f81e1029544fe0e38081227d450e02f810b2285452610d829ca28f042c870514580be450e0e9814a8fa31edc3e851418356418a89fc38102e21ecc4078750850f0a1c89ec21b04591cbe39780b2a06b02cc24e90350e5944ee10c90f28293017c0ef8148a2731554255856b0a7509860418260a26f0b441d851358db60d3a20dc063090a0f7c20d51338f02203c395513190b61ef2897c859224544b6092812b13c544ae15d824ea2531b3c893c6e710b221b4435477b90921dea892c05f02160532865c4a90a2e155c86547198e321fc283ad0750b51448e35486cea24321ec400c86d1001447e35786cea18343042d4485b90ba216a88ec73501651fae43687eaa237054c182511984020f2237cc6b30ade1be288bc5c52045436e07590da90ef21e443b90c4a22b122406850e180be077c8705113816643ac3bf5111808601da887c05d01ea01e2886c2130bce09223b6c8550ed91c8642a8720829f017c0a750fb80ae02cc87d8146a21703e42db820ca2070234227409f810e027a86ec04120791c9e433872685b7437416d50278d161b9c813884aa1f31c7437c50f590ce1dfa3b8d0f90ed91da610083cc8e2b016488147138fa202cc38a87368e171da43b8870b0e261c7c3e790f4a2131cc405950f5a1ea01ba883c3d10166105439887cb90aa1f2a882c771101e1f3a881c213048944061ea84e9083143fe0219036a1fb023424180d08e77215439d50fb8e7643e642a8730a1ef02cc39a82dd0f2f1c4c3cb50f5800a105286dc0870356436a879c2c700c20c8c127474f90861d3a878c0870139439e8738768a1df21943b4474b90ce1d2a876c48d0b311f1e43287c6a1d7219c39750e981720bba038c0e900e11dbe08581488e7b1cf4421876ea1cf219438f5047811a411a872c7130ee1438e43d883390da20ca870c325029108de3b880b30e261cd2117c22f003608da86fc21304854376059879110ca1cb286dc047013543662698136a1af1aa437b90d5a0261b32869c06307be107a868c01d006208b2867c04500e51c7643b871d10d321a437350158d5240523d5c64b0e091c6e38d87aa844b088c11286a0a19b08fc73d50cb898a1fc436887198e322182852c55f214943262b081eb0b51431e35586cca18b1aa4855479b90da1e6a861c8590da1430640b87178e2e216c36650bf90b61c5c3de83aaa15f1b9c2d590af10d542f636086a306861b7285dc8190e321efc1d650b9843642de0248230a16b1ad437c47b98f7242ce0f883ac8f4b21e43d250b18c5e1bba857c86d102942b60f783aca1571b7c37c479d8f3a0eb438b87bca15321dc43c8798a14f0c14825c6e720961e72852c49b0b4d428e0a28318a1430bcc11f8316909f213c345509f8eb21fb642e87eca13b1af4382509b8b0e421284cc7a102da1d1e38c8746a12f0eec36d85c0a12b1fa43ffc8790ffd424e10085c0a1231c5c3d48318a11f1fa43fac8790fe942361b1836505fe09c2845d0810d4142263ac908790ba1e72842c2ed05ca0342841c6610ddd4206016802f0ba941fe11482c504e141f635d850520f70514277507986e61bba83bc2c104e141d642d885d102d41ce27d9071894e130a837c019005e1002836c04f0811087610e821b06cd41ae1b183670116086c1618270a0d30e3c1b1407780ba01da833c10f026540ce1f39032a0cb023424583e708a5418e0858132a0c304cc0168232a0bf1da44328790a0bb0db41b3505b817202f42c8505986e21bba82bc0bd019a081a82ac06308351f363e688430e79107620e90538be217ec350505181860324019504f8bbe4136373882120972174437421f843a087c350504980c6122c20d5047891a114a296c6db0a59411624a80d0a087044425b50419ca237842718e48a07f075c2c8503d81e240da405c8651015083e05b80c50415082610780b9041140ee35186bd0db940e602e80f300e940de02e8074a06b21943f15033811a122c225502f811a0f848175031890a164e03183df0839163e2c980cd0b1d01ce02e80f500e540be241844aa05b1b9c1d5886b10da1eea815c5590dc6110c29c90298dce1ffc813c87910d1409637184430c25408e36790218bb2407e42c881f90da207a80ec27920371b9c3c5884910e140663718559088614fa80bc5550a75405636786f72027215c808c87910ed403e356850b0da1403608d818aa0171abc3685009895e12c40194fe38da23f7633e83029eeb3f8c7ee85e71ee9401e11082c104ad40162aa86e30ad612ac29c50038a02126c800c40f0871) (ReplayFast.packedGroup 6 0x200a934c36b0ddd499e24384a101a1184e04280830c6a19143095265810a020c317897324c7171c30a46138c2625ca930c4a90a7d497e02c87cf0f96439488480090489497604380eb01a1496e00c822ca4b3013411947c7882a1f1c037525783ae03e48cb47cd80ae13a443387cd028d49562e58624a4a70aa41d49251a23a1ecc1c04fa39f463e9c21a8f9e9f4710a42178fa2a49f1514806524d81e601ea925c04b013d49260ea820ca48f1994377524583be052a8dfc5d3237d490e29785908c07121c2cb46018c02180c35052418de2166291fc5d50d4148f63628702a4770fac1f486a0a227020c1579112a1cf439c1225239890a108a91bc6510e0548d68738242a467462c13c523180be077c068522f8b6a0832916c02d026548ae1df86eea4530c2c0a752278fce1272912c66f0ddd488e023809ea44318bc90fc6450c5148461d2836f2421487606582048ce319c4377521b8b8a177290cc0cf094514b62db852ca42f071c0b8521583aa0812909c3a524230be41b3520f871a0342906c2bd03c64662822c1e32089482e32380d0a413052c903c02f20a948162488422a08b0b2c822520389221082900c62f0c5547fe1ef91fd892241528fdd029200947e62429054a3ef0c0c3cd87bb075547d633686ee85270a5414986eea3e70f7c82a51f18062100a8f7c81b0e6e1c7c3e8806f000b001420951ed8d461bba8f5c4e9028d47a60c68138a3cf063409951e5804608b216bc0df054a020c13a803505ad478e02490f0a3c3087c11a51df8e221e628eec3d10829476e1dd8344a3b300fc878429b8f821b9a14bc29b0dda0a5a8ebc1af0135475638082cb0749474e82685dca3a303ac04f47fb8ff61f128e7c7ff0a7147360ef814ea39701248e4c0ef21e14676077809ea31f0f7c2025177808e028a8b9c6310539459637387c1075945860d786eea2bf0f941f186a0a2ab072440d51538092454a04ec0490139454e14a809ea21b156441e5101808240da87cc0f90945435e3ef886aa16b042c0a550618216456219fc0470356027219bc3370d320cfa82fc05922bd1dc602c8770a02f1b7c87c441d80c6107280ac477231d21e6153905e8e17016c385487588e6454a439c2a922a921c6042916490df0acc8bb486d80b64432433c4792201219636f901490bb0134830407580c601d242ac0632339214e2389172909f013411648498dbe435a423c6df216901be02a806e8c271b8430946158dc21852308c6e10c21183e370860e8a831b8c2a0453d8dc614f229cc6e30a7105c604081708487016412142638106098a0b9c08102e505de0408176882b016c20a409380fe024a209c05b0825106602d8418882f016c20b4175810205d2124c0590491091602c8244848f0164123414780ae051a132c08304c9111604284448deb1b7c37a453f8dc614fa29dc6e30a75211637190168def1b7c37b484390ba213a416c85d10591fe642e87f88f5321743d4477990ba1de23a2c85d0e89208642e8820907b21b4429478790da1e1a3abc86d0ead1c3e42a870e903721948b047c390ca20f23e0c7c30f811e8e3e187a28f1f1f0c3c7477d8f861df23afc7c30ebd1d263e187489033206c40c48079036201a3fdc81b0ff51fc640d87f08fbf206c3ef47d390361f4a3aec81b0eb920de4248836905f212441747dd90921f72411c84910451c4643c871087bb21e41ee483190f220c2414c87910511ede3db884690231edc40847e78f6e1f9a407c80f10892036421880c8e1b219c38646e790ea1b9a435c8730dcd214e43586e690a321c4373484b90de1b9a345c8530d151f16428868a8e23212c34543dd8f8a0f72009c71100251c3e38780128e1b1c3400951c7838e0abc1c050df80b2437a8e0c1bd238145ae242916aa257018489551398dc644e237cc6df0df141fe045907ea0ef022c83b444b811a112a051c0870145093e030824e889b02342264451811a114212bc06104ad094e030825284a30184128425580c20952138c08b04e1135e35284d682a3017c0a8407980ba01e204dc0870135028604380a08297017c0a544dd8d4a137226cc6a509b1135635284d489b71a9426d46dd8d461b72806c0892019062e044818a883f018c20f442180c61082824c3e72091471607a90fea387011481e500780c2401a3b7c05f0edd47060408103031e05c28dfc5d10065462e3cf878b90921e2a3c0c25922a91dfe0e9814e85af098c3bf878110ce203c3c9872b05ae024c1d3918a813b021c075809ca37b16dc10451bb83ae16cc10351b98b660822211c063084546de0eb8598a36b1b6c29551b38b66075c2cb51b18c8a1c223d9c80f0f6546be2b78aa08fb31edc3ec51ad846e09228d5c08903ba46628d4c10d0065469e164919580c246528d2c0b9234702f42cc5113a2260992399c2c50cbd14ce29b8533204d02ce39980b280e300fc02e8070a343010c81e519f808640e28cec0fb090a03428cdc4ab2055466607d9197890e034203dc04500f546562fc8250a3270e9c1065191810643ea3e3c7c70e3d463e02a80850e2645c28c6c74b0f91462e0c68204a0bf015482f444f811a113a8b5c06122d545961ea91648ee31dc405950df855a437a8c4c0fb2309461e3e487d590ce1f528c2c08b05720342396c05501661cb4432871f00de000c8af518385d6)) (q (ReplayFast.packedGroup 6 0x342984c54d205d4c1e07b930583ae0342981ce2d086638a2980c49308414bfe1d687bb0f7a1e6c42d8fe290ef21dc42b52fd8b8e408a97dc5c70bb94be697280d101120d9a97bc45708aa35ca7f7c3f908863fba97ad12720154bce6bd815d1ac14486890853aa5e3112c31652ef868a1b72976c0f901d635e2899c27522654bae0268136a267024c8998260a5d307140828170a5cf206443552e581160b0c06852e3858e093a970c101020a358a96fc633013d4b760288232a5b7014401952d98b9a1b1c35052d783b2044c0a852b589164ad295cc61106ee097c1b052b78dda06cc2d9854ca027421c3de497987120be41b04963a02642aa497c3cd241a170246dc23f1ec522ae2e285d88813129c27c84c4827720a440e41358276006409a43b7876e102495b875d00fe236c4558081033e068449781eb12c524be46d88ab257225e4290812d125d4b561bb86f892ff1d5c40a43b7a56e0edc4bf86df10d54ade46d92b6a5a70b0c1d252c98b021132962c4ad09a9236e1b788daa4cb148496048dba57225e435186ef0c66499446d883b0f1e4b1a95ac3e708454a7e3af81a0923b0db49644409923a102446d491da53e4ae44bc87798d464b22204c91d08121de408f92b5258a24ba95ac4d5256a20143c592c6a58b0fec962529f88121de408f891d253e0fec49784d5256a200c968d08706114a7e3bc811f258a4a7a967c82110694b1603f808304fa1e24843882112ab0c1c34385dc88131de420484d1258a15642b3895511564b3c027808500fe100c01883e1046a15440d48da8a59f4ae44bc92cd8d464b2e1ba92c98c661bba963c07f010609f2962c3f300fe021423487dd076e25fc94cc6df10a11026836877887ff0ffc00e84089283014420448f585e61e8c18148c58fe221aa440c1e50b751de648e8779125e02142b1807f07ee4a642344779a58225541db897f09ae129495a89411006201c35985730ef21fe4440850909de42ac09e869f0d2e0ddc0a288f50682231411c806d04b54b0625684d6a5734ae442c92c0a5730edc4bf86df107a20cc93292b706de1bbc35292b8a56b0edc4bf8081010a129425692b512a94b0e25684daa5830edc891897ea57f0bcc1bc8318a57b214441b8614a57720c43c252b98ac624ba95bc56711554ad62a0857312814ace40192b190b61b3a957c68906094ab6135905ca55715a42a652a98d261bba953c201078d4a562b6853ca4e7020404292610952200c624c7ed098925ce35486d08c2715849394465895a152a1dbc3b71892258c4b989550b061194309854d0e061c243468906876f0edc402883724c9460e34b854a9b6f0b8c8c14973876e1b8c2ac90288c270edc40288370c2522361b686ee88cb0edc40288370d2e184c38143b79892258c0409295076e129434b87030c8a25cc232901912a911966248963252a0edc34b87030c8a1944446807d010a01fc04184b308ca11342a744658d2e1c0c32886530e0e15240ed80d109420d742de925d1b6d0ede0408085076e24bc930846512a94a9694e8708a4c3155c930446588ca22ac6248963252a4a860c1854ca53b194c32880d1253649c625085bc88cb0edc497808500fe15949388499123a0fdc23292998fb61fb48398940a4f7194c06852719892258c94a83b7125e1594040807f0b7a16e40f284f724f64a640cf92710eb21c1c42d86c50d7a23d48058978a4f731244b19295010201fc34687030c8a067c4b9875b106e49f2938cc4912c64a541db892f0aca49c44aa854d120f0d4c37743b79892258c94a86a524f61c1c1bb929d11564a6437792a10b7a16e40f283b709ee1484483894112f21ab436892a3a2620eb2950d29d115631244b1929524f61c0c32886530e0e223403e84a101a2076c2b3854d24e2255294ecc4912c64a54352927b0e061944329888d00fa4a6c2de866325114a6e0ff81f901a149ee35e89790d8a23d44a086a51892258c94a927b11564a64377929d0c261c24950929b123a1f6c283885b20154a862de867503aa0edc07b8204a53f0db446d529d8d7a25e436288f5128220d442d891d0a0e402a94dc08500fe12642b38466a5330204042807f24ca20ec41c85670ebe1f7c233819f09324a5e0f285bca4f71a9403f808306de1bbc319926524f6236a94ac081010a15a42c18955128212ac2a0528f825a0682946c4fd24ed49fe41b8850a4e30204042853f09562502936c26b0c4d312693f8c490ac2157494688aa989331244b986e110d220c493e4c49a4fe166c040928f12aa49b448392710dde1a94351892f12f2143c94992731156060c2938c48a5271d643af885b25231b9c33b86d0a4e301fc041927106da1d6c46d878b04f94a3e93f928f11561b8c040808525221bbc3528869125e1ffc93052918dc61b9c3af927306d6241a947c6e324fe0204042902924c24a36497928b8d4a4a261b786eea50f09ac1b0526da4da4a161c79280a5070ba433a52818c8a1c1293fc55f24ca18bc41889730dc221a293ec0850106498a93dc83b24f31e3c13e5277a24e1b42936d26d12821af44bc85030d4e1b4442c883324c949d637f8362a4e7020403f926ea4db250435e89790a061b1447a868d24da241c80588590eae1bbc938c36f24e215844555271810201fc1b788ab24df07bc0cf526d8d1a49a2935d1390e2e) (q (ReplayFast.packedGroup 6 0xcda9f3c9050db63e5ca0c941d27ce10b4219806300be3a0c7d9815509a638aa9f3c9050db61a8c031805f002a008c4718915028a3a0ca1983730dde181c330866f04664f9aa19c919018a02dc02f8207113607ac72d541d920a1b6c030805d1a12507447194331229507648286db00c60174a0e94330c0e23cc2078d2aa867051448286db00be017465f54198a4a2412a0ac42d08663eca9fbc31111e52416482941927ee50a40308015004650541198f0904b250cc1e18f22920b241445d54258256132aa0cd429018a02dc1068015004608cca1953f7a852017400a80232849241602e94291f2e0054011944128322414a1290bd00c6018402f842d287e3a647be83bb1fb601b445cc3111171241606280b7041a50fc06280b7041a017467780631a9a4fdc20789050c0e2582482c1f10c0e2412a20c06300ba35742168ffca87f018c02f842d1d3250f60ac8efaa3ef0bcc8fb543b89c63992a1cd35f060550de031805d1abe179c6a6543586ee0d02a19c05f00ba50c67388d0502b23b3aa17c157196d50b612c81631c0950ae030805f00ba50ac65c81631ba150ae030805d02ba055c64e4f979f2e50a6a13893b0a362452a13c5050a122462a0bc0c9018a505aa12c2331a093e5e7cb93df002a008c1198f52a84719cca10c2591e45507e031805f00ba357466684e31a9d34ee02f805d199a0d0c474815b1a760eec678541d917a23a411f8607127d506e49f88e9047e22f2a0cc0c9018a5062a0ac0c9018a017ca0a941b02ba5064744541b819203147e794198dba505e35e8596a82b0324062805d0dba1af42cb8d32a80f34c40ad8cbe9f2f03240628f970b2e501aa08d40f2822328402f805d2827054c65f541180be503c02e8ce4a81f503c0ac815f1ba9503e6fb81551cb55036124873d028d502e0108015026d50260aa8e84a80f1b6c06480b709463f32a02c1591dd9500e06280b7041a0dcc1034d3b80be017466683111a75423e2ae908ea80304ac49453ff8f82220a9fec18303654fee3cd8304a7f324640f888fe9bbb05640af8ddca7ef24ec0f889009f2f1b6c7cb53f586ee42729f9c38f27e30dac1e453ef80c2017c1cd93eb85f20d027cbc0c9016e128c7cb53e780ba22ec48d93eb0bce4fa469a53e180c6017c02e8e831a5605647734f97818a02dc7cb820d27cd3e5e02e8d2f00c23dac02f8e85002a008c9f093ed04b23e5c79682e904614fb645e814511714fae0308f02a7d3096478c53e780be01747428d2f02b23ba29f2c2591f294f8e00a802304654f86030805f07260cda9efc0c927bb02dc251508f894e4f6c847907ca7b704ac20453398dd64ce2385c70b04894f6634d869f04554f5e13893d585f24f4e1b68362a7a307640a553cf856a09129e6c4d5026d4f2e0228076a7930074012802b0062402426c53c78926108a9e2c5ff26354f0e06680bd04190a1611082850c5e41da9e0c0bd01761c0432f53bf87c2112a9dec103032605ca9ddc6c50e094ee629a8176a2d3073c15b9168a2670a9489953b7838a04140a353b580ae073488e53b387760f041b053b187de1a829d7c2ad04914d5e08b81508f07072c0a3426380b6179c042860d0426098c12282d3a6ae1dca131c2d304c61e0c9abc7b70c750b4e16993570c754eb6247861d07de11329d5c851106e183a9d4c14b068125e61b58978a74f009400a8402913b0494095889ca74b382c70884e31b9d4e8e42c881f0bad4e86330909ca73f192c3618702a73b010403b539b89ae1374257840292ab0fec4aa84c70d0a1a249ccc5dd26be0c124aac7ef0fe6208c3d18954a68b19ec33e9344a72f1b141c98706a72b0fe42eb51198dda4462911c6ed036a488c0d953938b8a175c23193918fbe20929c7c8510fba11aa9c6c5550ada14e29c5c2d104fd4e261bc83aca70f012c05153859096421c18150e7a1ce01ba9c1c4551ec94e063f4937f8fea13ba9bec565024e4d223d5c6c30f554dee04680890a9d36369bd8d8d08aa36229bdc45708b23a3a9bcc1451d114dde2829375a5ce16a29b9d02922714a36356928ca6e31564894536f90b21b3a90fc62f243d4db63f884c2a6d7021c013801701124da609b81b6a6cf110c80253658b221c226f4cdf71bd206446b75363860a1e8c43186d0a6c317649afc8230f3d4cde1b8808701160ba499b535d85e60494182535b85e60c129a8c373010e02249a85359823e06da9abc80f22394a7e94f86e6a6ab171c2ec5353811a02242c1854ea6a308040da534f8a2212a4262534d811a022499e534b8d76428a9a4c4a709fe13129a3c4430c294d162629343860a4d063d187f2a67f021c04481b4a67b12b42a8533b802e00a411645ef8bde1a8299cc233053d4cde319829ca66b208c2eb5333906e1842998c017005208ca93fd27f0c214cb699686cea43f0234045921ea65f1abc9975091a12221f2997c3190da24cb638d8862a65715b429d5329908621f2624cc4910954c9e46284c2a64b191433a53238326366a990c2c104420942114c3f91475089e11382290d414c7e350822906cd200640088150b514c7604182a522394c6e10c8250a63346741ba90f0a30f11dc1ea8419230e111298bc0f707860bba98ac47b07aa179c20c53138bce105a641c0d901c6320a988c5a10b4a3562987c6b10ded4c3607b930b83aa) (ReplayFast.packedGroup 6 0x306e02e806300be109c662815b19d117a606485b500c6018402f805d00a600946a68c191996344c67781bf062a324c03f80d7274e350c33986671a4a50dc6af82a708fe1cdc3db863b0c16113422c8d54862b02dc00a83148bc7018c02e8c191826109c6084405804a005435284048bb70174699805d00c6353c6ae842b1ab2507c0308d151836031405b85bb0a3e251c69d8205035a47d2084c519001e01742ed81090b6234cc02e8c1b226a098e33694608213176c007805d0212098c6ac84250bd23512131c00f0a32176c08485b30bc6109402e8e9b04c617a46944e9b80c201742f48d0a84c7098c6a3ce930042005437786db2845098e238805f00ba17a46618ce7037e098a68bc47100ba098e74d8d17055a198468e866f1a8e34fc1318d1e9d37031c01186330c5e09c2749c021002a1a9409b44ed89da354a710c18305f20d8a2f1c5db00ba003ca0584d307f23502276c459192104262ed806300ba352c2f181090bb601740318d2b0db6353c02f8cc509ee0324062859909da051460ac96911f113b635686cd10ae1fd427684ab028a25a447645e38212176c02e80631a561b6c6a780611a1a017c66280c9018a178c18583111a6e16641c783488bc7178c47489698d8a4fba2f1c0c9018a1662084c5db00ba018c69586db0a32353c2d98ce901ca017c66281bf00c2343460a80530b0625a4710894712961aa4891885910ae404485586f505660c4423a90fb2212003408381090eda21342f182489c4301742ed806300be33140078d2b0a321b6c0a28e2111f20d3c02e80631826008400a813306e61bbc33783892231388602e85db00c613dc28c8d4f0b6633a435686cd10b2215c3cd87f528920174031805f223633124b4c06300ba02140408d490a8e335a2edc51900c6017c2ed8433085225a47fc8e970b66056477c496980c6017c2d885b71d36056477e45db801e176c28c49618dde230e1b781328bd3134ca2545db8042005486c806300be176c2168feb1d1616cca2345db8bb63fcc74785b302b23bca2edc5b10b6e3a4c0ac8ef68a333e5c2ed8519001e17a4216842f118517a62ed85190e2625a406480c500be01742f48d5d19963884a2a89611276165c27593f70d9a018c0308859103e518c3258604a8ab103c49d4e21819202dc02e8d43084a51722edcf9700c601742ed85e91a99176e2ed80c9016e018c2f48fe90866516a2edc5190e2625a42ed800e9187018401192591f4e230a6fec67d060917a628c87130bd225a2432c79b26b5176e2ed85e98a0e24ea2edc0c9016e128c01280150802134c031805d004635341ebd259061f3d2c21b8f48801f003c031830f1c8a4e9ca0c430f80ba018c0078ca71c92017c6ec830f0b6205747234315a63247d2187c519001e01740318ca700c2385c33983d71c41003e007830f27be0c521ebc25911850c562169454861f003c214842f085a017c18783151c9e16cc6fe431580be16c42da8ddf02b237fa187d3a71c7d003e02e8caf001e1c4ca14852b1959003e02e8061193a017c64a8ca10192014ca328c99037e056c65685b119565064238842501ca1b6c007840f09ce13ac18a83d7061e02140408ca9192e0f662a393be87af01740308c9d056a0a9c6588669193d0c3e0df911d21ca0c3a18ac05d1806018464e8217042a20742ed430f828a092210ac217042a1c42007c05d1806018464e805f192a014c4458947061e0c541598311221243ec3e5800f020e042420c85e90bca519a18ac05d10ca32c2187c5e7056a44243e58419001e0f641eb90fb062a0c3ca33c6cd0e22215aa32c5b30b6a328e656842b1955219665188650e02252aa31c3f30b86175a28cc59b0a31518601080150dde0dcc099545f847e231a28cc49b0a32017400a802327be08cc681545d8946355aa29c43d0fa62182456c8ad03de2422a11c13306e60d3a28ccf970936146421794230da6218440c85ad019202dc2519452a8af1f543b5545380be056474f54238a3210bca2b849b0e2601840119259118e3e9e78494231ea51466389851909361c4c03180611fee3df43398fa704b2231c031805f28a63a62a2dc4a31fed51663cd8308a8af126c9ef9455a7c6383aa29c6d310c220640ac85ac9bfb37746fe5451818a02dc106544f9f8251362148fb6a897009400a8404a8931a2433e84eca88f05647784e5f80c6017c72f81551bf5146628c8501128d51161dd820ca87f13342914d1d8192009468e53f780c20174689805f19961b1437d86c30dfe50dc9fb8d38a86721649fcc79b06054f9e40f85de9f2f1c4c2954eef818a02dc10694109a3b18bc2264905856a0a9c69a86691a391c4e06280b700ba3e5c48293e70db61c4c777820d27f210b42128d2909a650429fcc6db27c13bbe031805d004a0054777943f1a553bbe02e8025002a10b421294329dc750546954713920a1b5436d806100be1c4c444c2f906791c4e06293e7016e083448286db1f2e018c030805f00ba014c44493f911c63b9c76a8ce51cb63bb4238831101c205040a28ee323aa3bbc15a871326251f1e00880030f8d4ff61b793fca8870dc417483cca88310cc745543f885a10cc2028fb2a8671014694541d80ba34a2a0cc063283210b42198e36a833018c02e8ca7084a3292a08c05f00ba50429f3c05f120a1b6c03093e70712)))) (q (q (ReplayFast.packedGroup 6 0x4e6ca25406b80ba018c0848d4b00d6003c02f8cc5020234ac609814502a6050c67485b31a9e1b6c18a86ef0c6611cc030806300ba343406d85db054e0ad469086651aa1176e2f4806100c6017468680c700a6008c05991090e9e1ec43b685db1a3209c430d86171a9235449dc916919ae0d7469b45e9818e018c02e80230106021468c8d490c3609c206dc0b700c6017400a80db013e32322edc213055a09242f08608862b0f041a74109801e0174031805f198a01ac08482d782a633a2084c05d00c6017c66285b50b6e353c2708d4c80d701740318d2b00ba018ca1491b51a99003e06480b7001e128c03593a700c601740848d2b1a521094697428980c601746738ced084a33a2084c109001e46d2116cc91084a322a007c06b274e0424007806300ba0a24116831505ae34f46748ca70b6e352c19f845d19190b5e600805f00ba0b5c6528cc319ce07342db85e91a2e350216bc05d181616dc64c8c0112c21bbc16b85da92c315a44b04c0b87a2109423e8c0100ba014c6058c1b19da073427485e9067e32443378d23120a1f4420c85e70cc2356a482c07f054e036439b4315845a01ac9d3810900c601746958d2919ca10942db8d2e845b0a2403593a7001e018c02e81c3045a303c6958d2908fa10941e88d2f187e241418a8c88920b0174029807f01ae241439b4c3f80ba018c695805f197e13a423e87d10832179c3338d34845b003c2b481e512c208b260dc05f00ba330c2128cc8845b01ac0848c01045a1bba605c05d283232aa600c05d0042005435281371801258633685bc9187017c02e8c05198610948fa8cc8845b176c37586ed002a008c36d822d20b20d3a2edc05d06de31e464d428980d64e9c031806100ba008400a8d0d193a342c2128d11118601740308c0b23e901ae084806300c2017c0358c1b08660a247b38e771ef646d42db81591dad0a2603581090512176c61f85b712c2317463a4c79804200540994c7580be018c0ac8e8298bb018c02f8d47189705646ec496180c6008400a8dfb1896258261fc0c927ba176e1448c1b086601ac9d380631c8a176c02f80631d2e056477c85e98bd21bba16bc6db00460d3c82c884e8513306c219806b00c6008c61f8c5d05ae084c3368f8f05123d2262ec0630cda391261fcc1b08664e9c031866d289d0b5e0848c1b086601ac00780630db619bc3368fa5187e096416b4c3f8ad216f429542d7818e031405b8063002a008c336862f0c66198468e8271013e3fd47fd8f8f05ae371260dc06b274e042400780631f6638dc6378c1b236a30fc77885e90dde018c0308f770cde3e7c12c8c5c85130a244274c5d80c601847bb80c7018a02dc00a80230cde18bc31986611a3a3e7c138809f1fda3f947c68dc304260b5e30682d6987f15a494b4c1ba7be4e9c035806300be3a2c08485b7288d098e42f86d280d7003c08493a7085210b460d8c3f0db614ac749847d00c2017c036806b18ba3a3c73a86670b6e098c18a8e951cba362415a85e703860d2403f830b0ee131760368c75001d30fe2168429274e042406480b700c6017ca278e81094605642db8ee49837017c71d8dd727be16dc0ac8df8927732742f38cb0917b017c02e81c3039a32d22f1c1a721e11686062802106de062a28cc7a30611137e2db93de87af3284715842d1c590c3e35686d08213003c02e802302120c3c1eb84df24b2341226fc5690b7250a21ebc4df00c6008c1eb44df804610bc21692591ea50426007856900be137c9ef8519085210bc6aa81091836377a084c00f0a3213a408484df27be10a421785e3117a168471148bd885e10a46aa85691835178e6aa856900c2306c70d4519801e4f7c2b4806300c2146470b8c5d1835146600793df0ad2018c02f8519187e306c6ec45198212137c0318519274e3e8a28cc4df04b2003c9ef85690a32018c7238c771835168612c88bc8a33138445e44dfa7be003c26f85690a323a4c8fa45198bd216ea26fc06300ba329c6568427274e3292202c6ef078216ea084c1090ce60c3e031830f080a391c21b8e44880b10bc2168e4e861f018c02e8ca3194d0426007856900ba008c20285e30b7231e42f4830f0212146426f842b12761684676430f80c2017c187842f085a3a7c7d38c7589d222f2187c063061d178e2b480c9016e17a42dd84a2880b018c91284050bc619cc63a4d3b98ee10d46374c758bb610b4214842f1fe1176e63a843318dd146602f805d19de355c66585a309d224ea084c56900c6017c02e8ce91a9a4c4466284e11275003e00781090bb6146469d842f0852017c2f493a71dea05647484efd8426417a77bc021002a0dd40994ef386123a6e9af85de9a7710a42178d5523ea34ea6aac40518e534ee2178429085a009400a84031fe1146608485db00c6017c28c8d3b086e057474b4d3b80c63fdc21993a71fd11c56156871498f30a3c42745198bb6042402f80631a763a6428c800f18f216d4a1e4d3b8bb610d428c800f021231e49d385b500c6017c77881591d1531e60318ffd18f210dc7fc8c1b8b7617a48fa45db8212018c02e85db183635346a58431274e34f260dc05d1836355c21293a71a85306e02e842b084e4e9c6a045e9804200540d681328bb7146400781090bb617a40128015080616d460d4d15884e348260dc05f00ba306c661815b19cd) (ReplayFast.packedGroup 6 0x2f4050809f1bf200742284d8f8c6618bc10e9103089a37e400e80a2843b24c4468809e807f18bc01f40a5843a42da01fc03f014a01fc0428633045e36a2493d103089a12b446ec3e109b50296319803f00fe020c05280bd12621134018801d11b9247e881844d07da4a82052c0a5007e01fc0418633045e367a46ec2351b3d029631986ed0dd223448fa80a491a3006c00e80ad84e2033c22640a5a06e0292055c7030e121a5c1ae854c814b23443198c81007e029405680ab00fe09c411a80cf058a0ae422683e71b56369c6d88c851b3a368421685e704b21c2a468c8d1007e020403f803104361134247848b1b56369c6d88c851b5e363c216835d0e1236943798926916b179c385403f91a2247c01f80ef01d616f407680bb11ba18cc042807f0106383404a88b51f263e4476f85a31aa2236245ac0bb11ba3204138821b1169383604280830146006c02482711e2100fe319809f008e012401f80a1010202147578d011c1a069c0af8ecc9bf7060c2a7491f91a237ec05e80ef22061134018801d07c20fb42a686331262028c0d484db014608d448f4dfb8c66492c050809f00360074024895908a21134067848304e2247a6fcc6ed1b13060c496c54d0d3e0d9a48fc0810106247c7548f171e26069c2de8ec10b460ff4496491f8102020c0c18eb491bb021403f808311ba09f43c687df08d20fe448f4959803a011c9618450926302ec05e827100621132468c081010a01fc041856911a2237413e87890f0a1e3484387ff0fbe14f4234895907e60ff449884ad1b11234603f80830dc21b9c93c88d0916b021403f8da90102021407480a31d5e06a445a4d0f892a0b1406848b5810a01fc04181a71a1e37e46a888b49bf3340412c8f1e9a1f386476c815f1a1d375e844830491a3021403f863324fa20e43ef846907f2234246ec63311b93716373875f033d365634c83609b13136c6adc11f0611356610085bc9aab060c6484d538432093a6a8c27d257649f26a7c2f90671352609593489a8f148436e4d459042176269dc393277534de15d82549a47096c455881f0eed348601680190465346607591d69a2f0c7c1294d118432094a686c69f06791f1e07780a08e171f1c3854d0b84264eba675c3fd25f51efe3df93231d4d339e35b86ad0d662fea66dc6c7083d33562b9919a999f0d9c140906a97130fe45c44cc387fa2ec2652c0e923b1328e140913c992312b42a645cf8d42457c2e7803298eb1aa463a4c8d874a0dac1b34c898bee4f1a640c22120ed31fe78382591e39306e0788078980b12342a3859492c303dc10292cb05dd231e4638b2909fa2d2a463c4f90a062cba461c6950d1e1a6c11288bd85760942445c4ff0a0a178e2858baa85af03cc03c428980f201dc05e822d803a415206dc6ab01b50406179902681b717149d186ce80d7179c9e7400f801e040403580db085e017c21493a71d21036e02f805d1996109c9d38cc2801f0404007806b27be08b2007c10100d6003c14480db085216dc02f815f274e397206dc28900be0174080806b180a0b5c377888b118e31fc02f805d02020a2403585b70b62333445e847d196a003c01d80d7032a036a2d0c535198d036e02e805f00c232e40298673197a0a9c3978727012632dc13980da85af1bb49d388c2851301ac080822da74e017c60d8429085a3a3a080c00f02aa4e9c16b800f020201ac08f8153236a1b6c02e85290d4a136c25685a1051216cc4b084251a8a13a449b8425019202dc02e8025002a112c69f84570a6a08b42f18cd492c316cc06480c500ba00940108d591a8213a449b844b1aa614d422c8cdb045a069c0c545a18192017401285b70b6233c4274893712c21bbc2d08ccf0a6a112c6754c798aae12a42614c75a1aa1bd262ed2e70b5d30fe2d892429817151c0c54c018d4a1a8c29148c7810201fc041805d111632041ab8c86911702dc00a93188bb718fc1dc85da8f7f06540c78d948a5b096446342d7801e0554007815705ad137e1d885af10321efa16bc05d00d6003c08f80c5016e054c67793a71a8610946ab82d7041a16d426e8d5d09d2500216bc11f27be137416b41098d2e1a7c1a04101801e01740808109062b05540ab8d3082130404035805f00ba32fc2178e868203003c08f941100ba01ac02f8101197e10b426f94088203003c0aa93a700ba003c08f941100d6507421284df1a5d01ae035800f00be018c08081551d0504069d3806b001e0404084815506291016185915c862b018c02f94411d2d0426336810885af080444e4109a7be16d403182d709be101408442d78d4a14b469d410980c6017c084816302aa3a62084c5b728a104060078101023e397c0354101801e057c03540db802a4792035c06300ba003c02f8d2b198a01ac16b806300ba036c6a6805f198a040406480b7062a04242518d4a8213514402e806300be33141dd8d370396018468683c31a420a9c188810901ce222c87d886f00fe335c0d38c8c9117500c02e8063182611bc6a485e99a3a1bba2edc6f107490c56031805d01b6353402f8cc50db604040848201069d0426030806300ba343402f8cc5018a02dc8dd8205040e353c1e183bb0b6e07346908d371a960a9c073831108e6222c87d40db80ba018c02f8157198901ae007805d00c604246a5806b1a9a10c469e811f002a)) (q (ReplayFast.packedGroup 6 0x506636f80912037406c13e4ff9825a479412f843f1d5e51027c9c4f7087e15341f6941928f61132056c02d005e02b2789c86b0fbe11a2463c00f11c51c5e38b836d1f26231c7f68ff9111a0e74348854d06ba3c4ca35c5630ace157c4ef48c79f260db438b91ed087e231ca3585631d32518489e836d0ace279c2af89df111a1a4c1b083770b8e448c42c886310661f0430783ab0c6a0b3433a8299053a12848f148c79f261c5c21f825f0ac6231c74c54618ace279289ec56713753a662b389e2918f159c2e39263106a20849ca89ca8e2f0db48f68e9906da3e4c89e9477290a4e7c6ca944928c20ddc1cf8f13118e1c5a7c7c4f71f1d231e37088c713ca2cbc5d594830dcd231e37088c7291627844ef86ab24ee140c4ed48c78dc22cac35588c724ed522e37086e70f46520c572948985e60c0aa43c1ef22c9521674c93ef176e2ed436f86a924ee513c5cb48c7918e2c92a41c7a3075e49e61788302a3ab0de48b24e9986da3e4c89e94771d323654a249461073e3c4ca3a91d5025a28344d9927927b74f6c80551d5a90647545f85483a4f24792a3cc3fd0bad3c4e0469015089a00940688db709420a7492e85bc9d3344f47c98f1328ea51e45068a0f0dbe46d474c548187fa413aa3dc4830b7151e67c9836d28ee51ec446892d0d26061c1b0812d28f22ff4a3fc3fd28fb1b7c827547b97e204b493991e4a8f3479427b84fd0a2616e424184a1122a4be2789cf931e2551de05d80cf05c6113414e801d21e151ae1748fe505320a742268049006208ca3cec3790f390ebe3af87c103de0db482e836102de0ddc93783af011e0b3414e54378d121322789d475286e2ff450686df025a0ff443587f11e26132aa1bc50f286e143ca3554758dc251ce42883fd10464beaa38c637275551be1f785d4a8db1aac367546b825a47927f2c4831fc951a625a81890a99519612f843f1d5d518e24d8e8ea8c30e3c7f6545d8d323682a23c483089944f612f8f9306da10fca23944923da4e7c757913d176a2ebca2dc5c528ab1aac811513d9d5e0ff489e8a0d162204b49ad94518f421e8c3f886e70d02132289eceaf273e510489e4b4f81b62d3a89eceaf23ca036c89e544b87fa036aa24c39b0d8a1c1aa23c25f06da10fca238eaf176e2e5ca259449289f141c5b1544b8d661b7c93b9449a3da2ed2a23c36d23da097c7c9843f1d5e50f4a208bfd141a2f4c36f812d07fa129c88d544189fa144c5b7543d9d5e50f409691e517fa1b7c9a2c3fd118b231426551e5a68a4792a1eca0d286f27bc50786ad0dbe49daa14c3fd264d4b6617c92d8a84715bc9ba541d87ce122c22654198a1e13f47578bc69f27060c7c952138316484a6cacd950e0d502617984ab204d5006571837917494fde17c839906c14fbe37093df8b8e4f7682685d8a7b70bcca1953ab8dc2171c9d553d1a13e10229e7c2050b794ee65ed8503177d4ebe84a86d0a747023480484d509ae0f840978032a73715cc29c53938d6615cc80b51d5941a2d540f791d491bb0234019813311b94d3e06683a4a353023426a84d707c246a299cc01d07c24c8e26d9319821a04ca989c00f124924860078920a623003c47f530d86f23e3a74bc6ad1d2d4b7e01792bd803a04da865c12b0a2e432a95dc12b06094a8e01292a2a1974d1486552b3869e313a958c68906054abe35a83790ded4a8e0648452a53f1fc44125297a052498294ac6c30c0949e6287927389fa2f1a927c37706f24f5c588524b867648960ec811303154796368885923b31e6c3f58eb49f2f0ddc7cb86d0a3af50cc36951d586ee0e6c588879d8f3a4d6a78bc6df1e2d46d627e89eea2272ff45f386df2225466e9588834a27b04b4503513383de068a897c7f10991446e46284c8a22740a483f50d98db6339286ac6a30d424f4c36083a4a15b1e641815095a8b2216283fc4a9271941de254938d0d524aca7fdc12d1ff53dd62b98f74a0e71af491b50698952498484a84c2a02b3fac91b4ffb83de4d6c80983b09eeb0de47ba4ff9873e3fb27fac3b122621b3a7f9c01d04653fb63838feb8d1a1bba7f2c48f0ce93e9e065820c90ef21dc3684fa5881e17aa7cfc3fb20e53e5e89890ac9f271534348888c9f23143427c8b6e8e2f2ea44f18b2d176a2e5c85686ad0a061c5c3de4f8fa546402a7c6d08706093dee0e880d09eef212c843935a9e2f20f48974f1389f22f4a788c6a92045226e007889a9e0f4d041844ef9801e243a778c1ef03393b660f785af12ff25fc0ce4ed78d7a1c1a766c50d0a1e13e45b8420b83a2082a757c6e11d5d3ad695784c49d5f171c95e4ea9825a4a7a753c6df1d3f1aa493b4e99a24e1b4a6e2c1ef1b893a5e28192769d2b071c8894e938dd24ce2748c0d922653a3e1fc93928f9b07343e64e8b855e0e1a72fc0e1202921e606f88789cbb15749ed490580b22412727c557269d391e0e493b89c8b03bc96f4e3788fe4c4a70cc2bd2619385e2aa929490eb0abc130487381ca21d2438c0e310e521b623b887085630ac4436486780b6219a68bc2231a2d328e0288ca2980b07746024c0b83ba302a706c11327a1320e06f8c829b570de44234da783c64752204c55d081136962ab92729b430dac83448c38be6230a6cfc1dd249d367630f907e92b343c40258958851b186c146821c9b1f18cc317821d1b1e) (q (ReplayFast.packedGroup 6 0x41c21f8451006200741f082330c0e13142bb83fd1e8615cc2b68bc68aef2f6c5f0946316f113165f98bf928c62e32083c0ad08c24e4483b844f219651942548557015a113c21f924f141a26042de8d590b7207945aa84f7025613143f487f30ffe1f043a487a30a720ec41d6816702da0c142b985770aea0dec1bc810701be43ea927c557015a113c92785b8a8cb432c5f386a90b7213dc09593aea1972fa45fe8557219541de056939120ed444e2ab855d17b541de21f856328ca519c83b8f1717e141dea32856320ee444aa33c5631e2e2f9aa32c56317d22ff45f986e30952143ca14544b97be2df4a318be4956b2ad454994631571493e27b8ea6a42720843de51e582de097c1b346f58c6e1ac437a51b589524c9a897c6e1205143561799466a0ff48448464e998aae15745ef4e3f89fa2f2a6fcc12b23c911866fc84611c7d39060188270986f2fa461b86e3209538fe21f912e9c6730e48814df9815a06341b6856508a200bc88180cf019a120c247928306aa118400e813903160f841f783ed006237e40968e991fca0b3483f90d506b20ff47208e3f0de638ca83fc6df16aa493c8164e99815a11842b28f171bf315945f486e3095204b41fe911a9b1f02440d147db9c02384c2f38e0a88cf2abc83f8ab2813703ac04d43558316484c1b240ad887e0d5437487db015a4e7ca2493690156363ca3289e11352119c4f24d8f975e2ba45da86b9222d119e35c92fc815b1f6c1aa8d8f0c661bb421f80ad1bf22edc74c86df13c62a6c048885110d61e2c3ee875d04fa119c12f8499125a05bc0cf81e50b7a2ea42d1822f1b5d37e61aa8633015a1f6c61d89e727be279421f948e9877159c9f7491f906a208445547db86aa18cc374843f236a4e7c9b480ab27221f6c506944b140d1f6e61d87db157502ae6fc891f091e02aa9d6cd1d0c661bb404687091b2a123c329893101a14da635e8ed720e61c0c22693ad07da15341ad86a0a687097c93151b586aa18cc21f80ad27224d0c50786df0ac646d29a1c633225d1f6e2b287daa25f44bc096856526d144be0968565225d132e9a184caa963129c38854af84be25e2a56c2f912f20e24360834319020ce2a55c01b225552a6363808d186225e42a488d1044e4b6401954a78ade1bd2056c0ad1bf152962b18850a947061c1cf854d0d2e1c1aa50caeb15ce51562e39454a93f0bcc35c8710a91f171c30385d9291e27827d2c5c90c6e3e92a4ed35f0611526e0f88c5ca9330be4363833ca92f1f0489b549589fa144c5b5547ba8f621aaa49c36f23d95246a448b06a91f20744188bfea8670bcca1986d0a90b1b4442c881f0f364bec2608308a8f71fc46a44e6da686352238bc4f724ed0d561aa939f289239b438b947b13c627844d485c92909523635e8702a8f70d5438b9449273e51ec5d78ae929171714a42d3612911520e179947fa8fe1e7c181547ba89210fca32d4650ace51eaa3fc5c710461762a3dc6e12756212c31a90870e061af4a448aeaa8cb1b842b3884b2756216c31a87030d4e1b3aa27c6b92045510635c91288e2f0d547369449273e1c5c9c88a0713660ff42e282f3283350e42ee53918ac651d2736c36f202a247a38bc35528921c5c2308e6c9e6b11a49c885dc9cdb04b42b2843f07fa51449ad936914fd30ee096856518751f6e1fe80910fb530eea2091e488c31594a3a435588c2362479a8c3b0ac6279c74c85c706aa25e41b591ed1352279435a902286ab1c5c2308d891876158c79a89e71d3250744dd93df13ca1a8c8f68c39089a00c400e83ed07de08d42a689db06a60d5435086c11cda26a29efc5c71e213cd62b38c3a9cdb4b5c1bc8e6d1e7613a479a4c3b88c2362461d941913ce278c36f93dea87b20849aa54198e2e30ec9f78a9b01222edc21f86df10d61f7c23483f916c54ec624c86350ce930ee2308d89276251d461d51b587fa46d4506884b104217742e28607140d46d636f886b10961fc441085dd0d0a46d426144bf897e4bea6c4c36f1b114ec638b9475025a10fc897936981220ff4a288469060e1f743418850a4a30fb49d8512f957a0ff436f886b0fe213242538aa49ff31b7c28cc5190dcd1f861b591ec8fb704b423487db0fc21fb43af84c9251e12940b7854c9873033c05e947697ff172431b860e9077024423444618e2e10fc12f8bff1872159c056846113c502b605688d1043a4da2230c9a124c620d441d88210f1e4bec230827c9873158c5ff469186de060c2a686910ddd2ffe5ff8c3928ca2edc4f186df06de47b45cb8bb50d5a513c93b4c3997fe1c5c12f946518713e4e048827c98732a6ca0c8bb691eb23d43734bff9f2630e45ff9465187751fc5074c39830649a4348854c97ff3e4c38b80ad11a2063409c8bfe986f4d6c5894bff825a0874640941d17fd30c61b582f907120d8a5ffc3a724d21a445ff8c39186230ec60e854d0dce016c23e807f02de0d743af87a3033a30dc9ad81c301ae0acc9284f938e2e087412f843f28f63fe47c98eaf141a2ff41b78183036e1b7c1fe854d023e21ac252912ea6d30dbc0c193689f273fe438b947b043a097c21f8f9328ca46d4a1e4f9386de060c0db8f93023e47927fcc7171ff251ec12f9465290551ee498947b089a0fb48f683570a99520e55d941917f951ee067947785de3f929e7c483279d) (ReplayFast.packedGroup 6 0x4ece91b86a727664e8c27b94c6a997051473553b38dc24ecc894507f936e11441f083ed0062440c24180cd019e02b4352808d299616f496c84db034a0dbc377863304e241faa65c9b708a20f841f6801d006252fc95180ad299653469d184f709b6047c37094d11bf953362af94cca9a3157ca6694cf8d524ebaa66c55917bd532e37093b31bf953262af8559167d531e26d94c5823e4ebaa61c6a90d5a2f0aa60c689219552fe4db845107c20fb405685670dc237f2a27c55b0ac22beca278bd8a95305bca3bc37706c937f6425908709aa136c27b811f1bfa49da96cc0cd25b13fd60f78ff486ab11440189103019e09c401780cd017a0d5437694769fc7159c8cd49b7936e02b47f18c3b0d4a49a46aa85c70c6612b42a68187275a284468e9469087e275c1fc85dd13e2209c5ff87a3141252a4a4489b4a8ab0bcc9b8c84b2197421c4108307219617726ebc2f3024a375c0d04bff8d66171c31b8bff081e20d441685ea936f3f8c4db93eea187407c3664bb39096421c354935b176649da4dbc0ad095a15340c386a524d24eb468e863328d235542b39455295226dc35494b709ee4dc486154b7895a135496094b587c252860278402936f26dc2e386af204551566aa93df28aa282aa20c55f281350244ff53ad871e4eb2a04c91f17fd5006048926e9f1b49dc425867d1f193f8e05684ad0a9a061ca348d551fc64fbc9868fde9b8b02446e24fe3815a12b42a6818728d23554a008fe2a6e312b49b85401895a4c342b384ad27654f3ea4e92faa767157c4f5900f10b24dc640f879b25f6432c1844e9f9096216c27b8e9f201e2cf28cdc86b01221d743ef919a9fc702b4370884b210e216c410937109ee3f8a9b8c4ad09aa4dbe1f992faa61b4b642268031004a007446e52d9817a4f3a941c091233711a40d090cb87e6047c26d502d85f20e5c1b04fdf8ace157c5014f0590d61d740928ef08b3b0de4805930d10ae167480888468b9f1b1c2e74bb3823e13dc26b4baf8abe159c5024315895a014402684da820f140c5cb40ad820e0c540568ba10ab211441f783ed0dc62ebc5da907711ea2ba25d7c315020e02b45d085590dc6212c42d946d175e4e7c8918bb68a630b448164315862a041c056910308a2120c2478031003a3f7c34582352206114401783ed07c2123c1f7860720ee033c018825709061a2c138836b20e60334370808d087e2ecc9f78f050b921ac45ff8e33221a20d41bb908d06c2062c1788d590a613c162ac8b9e8a63210c29890ca97672bb45b38bb314a60fe411f8f04a21b18dc5ff90e3261d3f7e0569103019e0c5483980cd08a20fb41f79077074a123c8328607020e4fbc8868559164e2e7ca008b9116ba18dc2078fdea21b15645d250778d460be436086a08f8b421ca4444c595c615545724315898a41dc08380ad20ca440c22880cf0906123c018802f003a0fbc1f0868b04e24b64241848f087e033c4bc80cd06d61b8418a8d5903160d9c178869908c21f147c7c55927090c56241848f12f202f4345809f046a443435782f30906123c3458979017a027c06680cf06d610fc7c784610d320d841b3837703164dbc3cd8305023e06e49d98527206e1b3c42b87a5062a0c62886caed15c62b942b68f439eaa3d0c6d7c45d1b5d3e3e37086cf10b244343e2cba523362e7a345c6332505131608384c51f1e2cbc083944915860bcc9cf8b2b0b921b8405686af164e10fc881848f0ab21c241bb8b2509561f143458711100e1c6c42b8539063213843664f8f898a041c0569449273e440c24792370e121a9c1bb93710dc23e3c5d18aeb1732171c2ac94089f1f120c2de85b9294207947c753718dc252d4a509371173a2e7c2af9440a17f3f9416690bea96b1b845d18bab15d62e642e38555281142fe85f86ce898b041c05684c5296e2c9a262c0ad020e131496cd4b71745131605694b5020e113c832843f22061144067848f00620fb41f794bf0d52466ca6085bd0b72079427b86d110b2218c41987c124c60ec41d6825f059a0ddc7f286e90dda4b6426254c1973e156478b519b8d52466c5ff54bfa96e2e92a5ec2f906d152ee1bc91f6a96b02b408394b517462ee45d5856d205652e62558b98a96b52d4a5bc55927dd52d65ce8ba50abe3c5a865cb9d174a2e7c2af94709c672ffc87186f4820f041c05690cb1c65523e41188aaa2270b448fb4f458d561ab45e64e33a722041c83b939f015a440c241848f246e1c2434c868d06ee247488985bd0b7213dca4781e508a200c488180cf04e210fc71986ed06ce05bc97f8be70aae3d12a47cb5507fa2d3a889c107272202b488192370d321a34353891d2226114401880cf04e210fca4786ed06ce05bca5a8bf117a62f9c27c8f44a96b444c3678859107a52ce33f9022a91f041c83b80ad220648dc3469467923a30e2a32cbf117a640145f3524f895245b62538bc0a19741cc8815077815a0e3c8b687089c830dac1c787091b2a123c3298e4108a53d161fe9068820f02b4083863308a200bc00e813708a20074018823508a20f841fe812b1c11223682692fa8e9312a4a1444c586c21a64230c24f0c09041e05684c5089e041c9c8846120ca1d2471994ad1ab2440c228848f1fca00c400e83e107fa44ac11a86071e7a3d1478285e7140d1d2608386a31119131605693912226))))) (q (q (q (ReplayFast.packedGroup 6 0x27e62af84510062440c067827112f20f841f6801d25464e8c26d84f7023e30dc36f8f8c938b2f6c58288d18dc6156447a4355889e036c22880312206033c13883e107da00bc24780cd015a27140c589f911a20d5491b87090d321a9c1bb83670dda42fc26a8b4309ee1b8c93b49f9938a11441f083ed17b6280437185671bf9271622883e107da007401892a32746136c27b811f138a157c6fe89ef8cee4eba4e2cbdb0dc615647c648d18ac215544fc45cf90d21ffca3240db815a12b406d85cf0a424994a5a84d48b9f02b4352891d095a15340c3816f1aaa113c4689269275a173c4acca0d13de275480783f927ce21622e7d4b709ee173c55e89591575173e2b38091024a173a4d9c125275d256636f86a90ace49da468c0ad01b612b42a6818728d2355498640db815a12b42a6816f1aaa113c352843f01b64da448e8959295a23445008a0f1366270636f89b18abe23d2468c9c10ac212b44d888d093832ac458285671381256605686a501b624749b48d55089e10fc256854d02de2c0c4ac8a0f134a271436f855f107a1eec4cc81f1226d25662b0895913631b7c435875d024a15840f5819c92b315845ab8125136e27ca06dc0ad089e036c256854d030e1a9493493ad0c6605bc6aa843f160625645fe8a0d15763f7c36f919a92b312b42a681870d4a49a49d68d5512b2283c36f86a90abe212c843927709ee25966ad92c092b312b42a681870d4a49a49d6863302de10fc2b0895909ee4b0426a811f07e6234436f886b0eba1f7c0ce85a508c5256635292690c6612b421f8ea711a32af404885cf023e136c1f984691e6a1f7433f88508b9f26dc0d040db815a355422786a501b6512448e939f095a15340b785cf141a2d545f88abb1fbe2fdc58894010b8a0bcc86587588b9f4e7c2e788d128b6281a468d39f095a15340b78a0b023e4b0449384db09ee123c91b83f30e121a9c7cb8b4e8b9f516c5f640db889e02b46aa84ad0a9a05bc4d8863301b62ff45068b5517e23f7c36f8f04853f04944f940db86da12b42a694691aaa1a9404680db0b9e13dc28192c109aa013c1f0844d017a41444ac8269053e0a7410f82cd13de2ce43538ff48b9f023406d85cf141e1b7c3548ab48b9f023406d85610b9e3a9c5ab45cf82de049446840db895a1a945f98a0112ca1b7c35485671bfa2ecc93b83f3160a13dc06d82f925822fb402785ce936302b42278d55095a15340b7843f160626c45fe8a0d16aa2aec7ef86df1b8926c621f80ad089e12b46aa854d02de2c0c4d884f70a064b0408f89ef141715844db89f30342024454349b78eb21d7c84386e70d060c124d8c43f015a113c2568d550a9a05bc58189b107c24e1c22680bd0906082c4db8a0f138a1aa450549b7895a15340b78561136e2a1c5ab80910dbe3a7c6e38dc90b46366a4dbc5611d4e4a4ca008abc9363136c26a811f13621b7c4db86a90ac2282c74f4b0397e6280455886df1fc5282e5058a0f0dbe2ad62af927694171b4442c87570ac249dca0086df157927ce2b08ef093db158476c49b7a99e28324d8cb5717fa283c468c1ef0ac24a4c0ce444f815a26dc46885210b72120c227844d095a0f8426a48d191a202b44db910308a20fb41f7860720ee41cc21f89b127de157c2ac8bd917762ffc5ba49b18b8e1b84a66944b13621a24179915b205526c6a66937091a326dc05686a526d226dc30380ad095a15344db8d552672113424186a51d9618cc376843f11a252b44d849c18122375a4d8c5c7095a15340c394690296355437089c113e6157c50589b128e227b44e9856f093605147504a0b8dc22ad44348eaf27560bc4179901104be18dc1b092d515e527ce61d940893832ebc4258821219617741798b891612518c56f48d1815a26dc6aa84ad0a9a5074581843f267211343528ecb0c6602f410589f30dda033c0c384030036234418a946f20ee0e944e0836105e22ad450589b106f2157c4e1946313712ad62b0812515692c0e21f941d095a4ce422686a51d9618cc05e820b13e61bb406781872646136c00d88d1023e51bc83b83a506c20bc44e0855f156b1b8485349c1960638cc61d89c093e71b845d7884b10424dbc3708baf0dce1d7c42887dd095a05bc9918315156a4a0c4f98a049d9749a4a334a0ba21a27b42b78f3a93e727244f989d9141607c42078eca9c670de488689ff0f3b04940f4879c936326c471989aa96072c0c5788bff15ad38ce2b78e32936f02b4352808d136e4a8c80a88dd889e16f48818451019e0334018802f003a0fb41f092d911ba136c1b781a50dde18cc138907f211a484434c9236a02b26dc80a94d6a9b3522457f54d7a7de53562ac855f17b9534e57f8b4506f22faaa20c6b5288153462558bcea98f15cc2b68bc89407531c5ee855b1405531e2aa856113f552fe036816ca89f32041b0544186f2405a9d9d07f0d3218142308c81058e0d9283fc36706c60b0c1385015936e4a8c056901522061144241848f006200bc00e83ed0d164b64720907ea5b3356446e507f88a200c41f083ed003a4a8ca6891030906123c34584510062033c13883ef005e03341b59065087e062c61883670d3211849f78baf0b8e513ca205015936e4a8c05694bf220611440678483006200741f683e120fe48dc34c93b30b7a4b6426d81a506de0d9c80a863304e1) (ReplayFast.packedGroup 6 0x1eeca7090a702c20eb2886d46f221a1b8443587df09360fe4a7ec44308c544362e386e106de2c5c56082f310964d0c34f90ca969f51bc5a74f9191ea2b6a5a7c4b91db215745a7910d29fa3e445bc895582562552a7ec55d0dc253f424d855d1d4153f6a7e8ad4a21b443456394fd82563dda5a7c3fd0aba14445a754fb904a1f4c21e534388861b8c4348eaf23ca14f2445c44307fa31e444587ef02de20dc9a18366a57b1af49774ecd87fa3b3276cc36f030651c4a7b92a10aa241fc2c5858d0602113495e919a93df12ac76c44b7895612da113d07f06ce00b411344b78ad627bc89c4227806212dc113453d8ffe20c429e54f9a13a0b1413854f7803600b4a6e54f5836606d40238136a703129c9c054f38a3614145ad54f18a2a13fc5b554ef830602ac2a7526b8d5a49aaa76c0cd094553ae31a856929194d9606782c526c953a608b814ca7eb18d49fa54e791ba4012a4bc1f1292e1b9aa72c48d2205538e3ff853aa9c307c49ba54df889a0074a6ec13723a1536ea448aeea8e3060c1b79470836f012c0db54d7895615ac83e453d8886406429e86850ad2183c31a948ca99f3204a63c32306c152d69ac8550a9374b4c05c81d524454b4e1b392d306c552563588b6ca75b006c01693aca8ef41440c190649cdb04ac73654718d3e12d483f801b275951be1cd8c36a8d302f42cb5051871e4142a33c6df0dc22ff2a32c48d0899516e2b48dfa9c9f04ac7274bf597ea531c8154fdd85f20d8c1bb8fdd21554bd65f692f528b537e628b8df8a8970dbca2554638ad21c1aa04c36f28112e762b18b9ca8bb14341fb849b0986118c3ee87eea8b73a9c580544b971205ec0bf944aa3a306cc8e881b6a89f006c0188400a89725e464086c51b9150265c4817b2811507637186e117b550261cd9449277650063288590973b157c2ac8b9ca7f3157c5af4bed8dc22fb284ad0bf0f464254181532b89524caa9d9c55d0aae2f729d6c137267141a616883aa9b8f02fc6e34ecd894e4c9a00fc089003e4c8a445c55720d1178e948836089f713ec766851d11162e6227dc5e3292a13ea9d4c5551745423e2b7908e8bc7178c5c953a3811200a483f44fb970613ec5e4539b9d0e34c40ac8eeaa71b4b5c0a880cb21194dbe0a58336a0cb1af41c78f75213a12542c880bf20c94da6881848d091e52329acc48d0b2d4ce61b7919b06c607540d9532386c60d940459290a61b02240458364a5b31a241799122a5ab02d405f820d267d4ae61b7929100664a8e0bf907e9fc70dbc5c4817f1fc54a4e285851f16d53f8e1b78b891fc605ec0a5529185fe0c0401952838112021c0db421d86de42341b280bb043a08340da505186ca0d8c045869920a148f62af803ea3f751747ba51b5871e0f1a8cdc1b3036e03ac106515b8dc61b845f3512395fe2bdc76c8b10a21b1b8c3708b42a17f218c94850958d0619f493b506583ba371a828c38f211a0d9480ac2c50e093fd635686af15e13f8e17c839b0d8a3e5ea2783409f1b033c2c84d9d86c236743504f75871e1c1a7aac6e115f6366c7a2c8691e2f1ffc80c4f0587c21132778d0a9060937162218dc49db315ac8154ecb8dc621a43ff93669d43146ca4d4e9f8b9218dc95c930e9c8307f41e44e338ade2cca6fec16f06c537261c482f92751371e06581e3211937162aa86e110d21ffc42888370ada385c9c6816f0d0a19ec30a901704be51da6d7c11f26c5366e2ac8afa98770bcc37b93f910f530e6255939a986f1b0417c8b0386de2c0a13dc36f0f121ef41d583b106ee07941b081b904be023c13d4bffa5a21e225f6c6df0dc62fa25e6c84b10a2421c3c5830704fa023c9ac4bb3823e07940d94baf82de2e2617c839b06c52e0617c839b06c12d3e37191b4969320f43dd83b096070d8c1b0817b02fe32049d44ab18aba15545d04a87824a0c22507c56f2191281e1818a018f361fda4f7c8030ff241f246ec7f91005173e35486af162515de4f78f8c889f448c1f7d02310b21a1c9fc43558cfa50e206dc08d015a1a9406d92a311ba036c22883ef07da00c4881848f09064194227843f06aa1a2c5008a070abe15dc21f8be70dc6173a503c0cd019e2f6c5a48bf120e6181c83b8bc717e62fb41d28b0504ae3dd2500c0db2206123c24183550d16114400e8031089e1b2c500855f140e48f491b86a704660d1c3678c51224d281e22780db0abe281c78b8be8940f113c06d855f08a20fbc1f680ad0d4a1b8c50391290d4e1abc35082f91625281e2af86a90dc644a2500cbdb0dc6156489486a70d5248dc5f949f9a12a1b4a1aac0db08a200740189103090602f4832844f015a10fc04f823506aa27e47208a070abe28042bbc6070aee1b8c8fd8bcd28c62dba503cbdb17e22fcc3038bc717da2e042b9840f1e9927e622883ef07da440c4fc855f140e41cca248be71622282e37188f4940f440c22883ed07de27e42af80cf017a007404f83e109060334046843f140230e430390770dda0e9426d908d023e05bc61b85771c2e1b7c8144a018abe2f9c5fe86e3209e15b46d78f5493f32f6c5f886e320ee156447a8b0486ab113c06d84510062440c067827107de00bc24780cd20ca02b4046843f06aa0dac7208979138a157c4fc818b211a4ecc1bb8a0117d22f84354911694031b8c43487ff200a2f547a2856d202d)) (q (ReplayFast.packedGroup 6 0x30e45888bd305e613e425383030f420ff49b64c3993621574370884b104233ac4d8c21d13623354a048c390aaa13145c886af0a0650ca66ac36f03062e242af8c39a12a140c5cb8ae117bf1b8447a49b186de2e645da86e117be2e244d88aea97bf05bc0c194f917452d1e12f82788d9b1b3480f935496132c4457b8ea115fd259e35d896695b70eb4898900e92cf05144b34ac98ca6421472080d094030fe40368f3f1f42467c69f496795b614ea280d1cf1039089e1828a0109dd08762808227043a52b458282f312ce50747c78bda92cf0dbc0c18b46843b1404113821d283a2f6c2ac884b210e5224582946f17e62f1c61b837727250876280822712ce1a8c1b78183178e4eaca3786ef160a53bc17994890d7616343cc87a5159212b42a8821d06ee428a564ced92755089e56485c70dc214041b78227295a41945848d9b19aa2bc435a82f30ab2212c8139473094a432c5c944c18ae640aa183c5c70dc2129c388881d0f324bec260830696132c245ef4bd99d322eb25bac6b3095615cc89090aa844f2b24280836f044e30e417c8c3706ee2f642ac8ac90a02089c61c8c3706ee466c5558a6116ea0b4497d921307552f668ef86e110d22144808883110463a7c5ec939325f60fe45b54bd98c0e2f628efc6e117be2f2ca6684ab10d2110c3ff91e4a33753248ef516f8ab24cf261cc5011592089c8b78d9b0ab21b8443488f50ffe2bc42218c389b371b846cd919aa67b0de49c9516fa2de2f7a951c36f005a4a8a8f2c53f23ca3aba8efcb4d167e4e4c59a516f8b8e1b84584cb0922de2f2a8cdc8f515f53d561b7949a844f089c564816f28de14047aa8d9b9b3652243cf882325f615645bac3f916e93d56370884b210e522418186891ea945be17984ab200b1aec8ef94889ea33b5c5bc85909d971aec17991de844f1a8c56486e106de089c3778f5105e24cf41b292d523360ddc1cf811f060a429c3cd87bb29920eb40f28ecb24453d46351946f06de1af498f9339099e4bba113cac9044d2d3e046916e844f1a8c1b786ef0d7a089c99e8365073e0c045a78ecb817a1644330948c969f0834a7a4ac983060dbc5648b47a0a251c2564c1830d460dbc56484ad269a51548cd86bd023e4c7c178935f06092b269d585c70dc251bc280818306de2d3c96a82f106024cf48cd94f506ca047c0f28377060a1e643cd87bb075a2ca45648b350d7652c2580c2f3257527be41e887b0d6a211c8138377168d169e2aa88f48a0327bc58094f70a02163c2af85a69b8b0bcca7d8a7f894a432a2d3c6df295a212c84385a71d9629fca448af494ff15b436f88690ffe20f443d87f706de12ac89c9005295205bca20825f0d0e2f3483e8a7e8b4f0dbc6e286df1096421ca5694db0dbe2144411883d102a15bc06d822f25f63d4422a85050b4d3b2ea448afc97ab0bcc5e64b0193de52b428094f717da533441e884b0fee2c045ea8ecb2a112f565ea94d7162554263e28af896031f1458054fb85e61aec42154f78a0251c61b7818328aa1a7c2569367a9ee41fa58dc06d29f6177a585c7d310492af696b814d005a0c0483f49ef8a0251c458d855517da0dbc4f78abd0ada371441e86e710d221ec3c787ff1b562c2c57a82f92a0e097c52d950b15492c2e2aa88690ffe20f443d836f0df240141bb9441186e17143038b0a957b15545f688690ffe542455e9367155154262aa8bed10d21ffc37387a30f1e54245ea9139291205bc58982f906ce29dc12f950b85a209e2a84c55527dd51062aa88690ffe20f443d86b30df244e49bb853293df2fb44f7855506de371441e86e710d22ce443d87a30ffe1be489c837702de49e41b1537786ee05bc5a3c2f106c52c6e280947117da2c6c5a3855f107a1eeca84944126ee30dc1bb90b2968f53349f78be896372fb42af8b4716862ccc71985c70d66214480b882306ee33ac61b910d163520062aa8505100240129bbd37715dd54262b791af292e2952a83c56d0aaa0d841b3837702de405c33d8844a95344e4a5486f893df2cf45a389ef16ad54162ae9480aa07055473e550187e61772a7fc81f25f54dde0f89376a9f315549b944c58aba13128d7c56d235d42a68549488a9c31ad48514e338ada38ca8cdc36f0366466c06581d5211951de2e38610a0270bcc8094bff97fe09f2a38c50127574eaca2a531fa63e41fa056c0ad0a9d51560c1836f254215446e39358a833177c13e93ad8f1e209a9d5c4ad28e14d7e9af9354a6c303c40dc533d85fe0d64a7c533390a2171c9995013a166404c182512f8f361d0a7c8c23f0bd93a86897913896f3427424a8ed6969f0dbc9d6907e95b723742774acb891a1642446d29f25f514061b794770abe140229ed361060514065a786a328de14f4446850116f219fc34183f928311406a378ea1165a2d0c5658adb095a355424d82f30cfe2ce42b490cb0a02205c2d34ea18dc62b6c5bcc49b1d412b6e47a8aca911b0dbc56d8f910dc61a04377948916f253bc3cc85690fea41f45b7453d8dc214f41fc888ca21b0fe497d4ad583064cf229ecb4f0a7a171c370946f1636212c8438ad5030644342568d550aa215a4a5b84f729c12b56a448ad4a21b3b645ae4b1b96362c5c56084ad28a914f688686e106de21a422193430a7a3abc178816f04be0d941bb93ab0c6a52342b486e1107a) (q (ReplayFast.packedGroup 6 0x1b3457e4bcda03e02b25e3c55d28662ba24e2c2f10dc24e12426c0ad060f0bc4a3f40ad815a0c1c4268cd517b650741b78bc7138a3f8c5f98bb38ae615644034ab18dc215647a2435586aa1762183c30727be213466a80ad06de477c18385c7015a3f8c5584307815a08744268cd517ba171c3708bc909560c1c7f18bf496eb21ec584c81f26a9201e255886b2726201c1bb8dfd0a752136056884d08ce04042278bf295633fd4811484d8b8e119c788884d020202b45ec93ee909b213423380ad030630c47fa92fc909b02b40808467109a4f7c3708bad17b212fe4259087104212fa426c1010b8e119c056836f03060d8c1b3837704be21347888e3f1759213642686a916e921365a68bcb0d5a213243bc7f5202212ac2b984ef215604f4a1a427b83060d8a056c27b0a3a02b2421c7e70ecd1b362aa8ea6815b02b413d8555212912f6354887684c7098c2ec40ad897a09ec95180ad19aa1b34354884325fa4ee2421c84312f230c4640817b1b921b1c5d98be10b8a408486348438de2157c97a46cd84f6147413d80ad19aa1b345f48c3917851b3613d84bd015a3354a2589ef0d9a50cc57e40ad84f6210c0568b09179a2ac47534bcd96122ece35486cc815b09ec421836f03060d8c1bb855f01592dd6368885910ae20cc8089263218a10fc2b4854e897b12f413d844f8d52113a584c5030a1e2e42426d2ff17664eba056c1830d52405c2b480ac897b210c66a84bd04f63f8c5f68bc30a061ab4a669276898b4dfc42b44bd84f62c245ba86f104f62f3436f884d0aba131428184bc979b0dbc0c192d31b8e02b25bac84304f62c2666a855f10992a06a1c92fa909b425428193b917be2bba422c84b0b3b208484383090606047c343950109b509ee13d85550dc6119c10e92a3109a1674a258979186232040b7817b1b921a5c540856d10d6201c42286850d124dc2540c5550dc64dcc5eb4a7f85e64012426c27b0aaa1b8c233821d06de212c43487ff109a15b4a83825f14fe05bc42284a50d0a530253fc6e3107a21ec1b7836306ee4e4c8558aa70cfa2f32426c21d04f616742aa86e3109a05bc10e85550dc614bc43487ff227250245eb484d86de2e241b18b5906ee1b9c3e090b28b3b09ec10e884d02de1672426c5550dc614bc42587c51611167613d836f06ce097c2aa86e30a5e087442590870b3a5224540459d86de4b645e6427b84f6119c10e92a306de33548ad8be71782171c426856f0b3a05ec53f8aff12f2097c6408dc90d8e2f8c31b8e990de929fe2e38dc529aa212a2cec6b318620d8c57f837705e6167437c484d843a119c66a8be70b8e2f044ad8aaf22b60dbc9d18beb1b420e3ca25817b25ae0d8457f825f19024d941798dc504e2393c41a821b03fa18440688635028a1c243828e6509221b0c73785e717c5167643d887d14fe213213dc27b0306167213dc27b08ce08741b7836316ea0ddc5e0856f0d66535480b4d9b83e22f560a28e5a84f72f546cd8467043a3e3c0c1915b155e2f9c5a28a6715fe2f042e382d11b8a09ea7c7c467043a0dbc1b18b7506ee2abc5a28a6722262bfa5eacbd51b37119c10e8fe317d633560c18b7497ab08741a7822f17aa06940c18ec503e22d125eac467023e08741b7836306ee2dd45a2901315fd2dd61b783630d4a12b46aa94550dfe4c7a55fc50324d527be35686af15dd24b60a58b3b16ea0ddc7cb459d843a2abc5a2915b14ce5354a4b44c58aaa13142ce8b269087119c08088430aba3352421cbb70abe4fba233cd9b0ac608742338bf128ea366a233c21d1b360404a338f8f125a2afc55d85c713de1a7c17c8a8128aa2abc25488431006110c23349ef843a2afc2ae946706de27bc55784a90ada3e840b7932b17aa200a421c2f30d6a210a7d0cc3106c62a041bb82f30d6a4ca442349ef843a2afc2ae946706de060c6188a8128aa2a9c252856f13dd24b66cd8101125a0874178855d28ce4e12727c25f06ba0f241669233060524b67c78d9b0aba0874080946706de24b47278ed917ce15b441e886910f61ffc995816f18620d8c5888377108d393e2ae946717d6212c5eac7ed1c9d24b62ae946706de060c618836306ce0ddc12f8bd51f4224b45884fa186de060c1b3825f06c60ddc2ae883d179a3abc43d867d087e516c8554bd597aa2c527c7c21d0202519c6cd855d10d21ffc37387a3107a21ec7d0836f1f1e2ff45f394890ada4cac588816f1fb93e8610e81011b361574a33836f0306407c1b18fa106ee2afc41e887b0df22a9a80fc1010d3e51527d0c21d0202519c6cd855d0dce1e3c0c1836f06ce097c7c78b552a1629d27c7cd9b1db31574a3a4ea18f0e1eea496c1830d6a0bcc1b78bcd202e097c2b4892c9d33438c3084d9b843a2eac2af93ef176933ae3288ac8897f0c2425f909484c7208c13149b18d5e43522d3c3030f4642fa25ecae10b4e2e42183cb071d965242080c9b1043a0dbc6758101060e3a6437084bd1b353a665e38b0509fa4f6a25ecff50977521425d84bd279d366e425928d210e52245784101843a0dbc5f88bc902022c1c183cb8903065022080c4a70b8e1b8417986bb060e0402675cba917562e4c61cc5c70d5a408a4d8c9b10aba30e466ac50f212930e64d88c39043a50242ae915b1096421ca6c84a92912448a61cc9b10aba08741b781831712) (ReplayFast.packedGroup 6 0x2d0e1b7907f0036474257ec0ad07360e7c1b793a3073a1a9437784d509ba1a5c57a92ef06922bf40d285c11242499a57ec36f20d63cba57ac5b90cc61c0a332c1a50b81173e78a8f4f0c1a3d621f8c5b90b82161c94d403d815a08741b785211fc62af449083490b9e1a7c34c82ff11162f1c138803d0f561c1c1b292030b0e16cc044910307e206e403890b712590fc634e869f0262134c1f89290807b173c34c80ad043a1484490836f06b600f49418af5036500f62e7839f05fe02b434c8bc704e21a7c445821d0d4a14847f1834912420dbc55e86ef0262134c11a89ef007a161c6d3910316ad00f60c6939f100e1c0c12b80870cca00f22e7c21d015a14847f1834912420dbc55e93a317e62bf41b092a50b9e16cc0dc8071217224b22e7c0ab0d4a02b41b793a317e64a942c391030f56480c1b083630262133c26981a90b9e1a541f892b904363cac6d184591e4d2bf65f980ab06de4e8c10e80ad0a423f8c4908abd073a2ce457e8b43036616f41ae85871b4e440c2908349045e27bc5abcf0d1e6618347954b43873a2bd42d9929b0d2e1b0c37e80db092e434c26d4afd86de02b4290892117e60e7459c86a50dde04c42678afd0b7a161c37f92f9263e06a45a1403d9e063c646d18f0d1e4e084c01e8e90968701dc33780fc9673127c25092f895fb0e745f9836f274602b457a81a5221616cc94d86c30dfa41fc06d849715d300c420f49ef9622532c5e9460f8b8e183a496ccf91cd60564762488d96722d0c25d8b5690ef06e402487498372467404f84bfa34616f225dc6b310ed119e5a28b590ab224b2183c573060d098e056820106de098c3498699111a1bba131c0ad26a208041b7838f04c60d841e4868d05ca119c011827084c702b49a8820106de2fcc1c7836107920b9433882711ab2008c84d421d84c608742b1909484c7098c17c821d09762bf425f44bb8ab24252131c21d0976098c3a48be113de158c75349ef97d242523a4cbb717c21d2475346cd8ad216f225fd3db15c512ee10e80ab164e2ba425d86cd0aae425225dcb27015612ec2ab86e1097d12ee84a89ef09752ba6593821d04c64f6c5744b278d8a0e6c5814263843a171c1314b0587361eaa4e2d1d70d0e098a4b3c39b27751d262ac8ba0860f12ac83d421d843a0c1c3a4488d871e0f2433287048e930be434f888d28ce2bf43a4488d815a222c8ad8749911a1d245f38b1107fa27123a4c5c712ce0ff43a44aed8176027a4b3cbc1094e2c12446d15b17322ed45758ba309562fd2183c0ad06de0ffc17c83010d262bb4183820129ea08bc0b7835b03063a641e48bed0ce2259c6ac8557095215a429d88030fda0ff463c430795da0bc457e8307111a2efc1fe8c790fe61e8c95d488d95da0c1c57e888d164d0c1e57e82f917b20c1c5cb8bb7165a45bc5744aed815a0dbc8f68cd5015a0dbc8f6830115da53d41ad93a095db0be434c92ef06de0c0457686990b662bd476b801506b6537257ec3010d3e02b41b78183254215442c094de95eb07e42d9880695db005c09b9282938b52249a08c78911b155c4e2488b8b064a823a4c88d18f108763a48aed28ce0dbc10e8be119d62bd4308946711162bf210ed46706de2e645dc8be119d608745d14be186de060c9b34aed9cca52b46fe816f03062fb411783ff1d323b2c4b3c96715da2b845eb8b5a95db12ac57685730ab212ac5f04aed97ea2bb25f0c53b17c2200a74ccbd907fa3c9c36d8f409ccb0dbc6fe818317da3a645df8e651d970ff463c87ef0fe6208c3d185dd0d0e4aea732cbb717662e5a4b3cbb70ab2259a5dfcbed177e39945d04e999bfa060c5f6816f164e15643738ab10f464ac2737c16f15612c9e593939117212c9e5f68b271ccb129c727c3fd0ac64c9a593ca95164e2f6461b8a4b06ee0b445ae83ab07f253fc3dd4e3fa87a200a6fec36f26cd371e1b7817b1b8d3716a71886898734eb413f4be997d2155c5db4967972e2ba42b984ab12cd1d260558749187233ae2ac8563174530e60558c3899ab08041c783c90cca427261cc5590ac651bc5ec4bf58b8e29fa5f9c36f073e05ec1b14be18b8e2084a7d910d15a12f6e1fc85de97b32e845718b5d17af0bcc5e6c3f915012f1e1ce86530e092c1657f8ecb29b127062c387088e9327043a486110dc60dbc57e85c71096222c30886e3173253ec5588baf15d52bf6a148bb48e9351bc371836f0dce1e8c9a1874929122ba24e0c0ab1382456c5d18af59d9a2f024e0c0ab28de4fbc5df8ba115fa52241fe87a10fe241c2426d29b0b81201e94e87028c2312a4a5c45cf9b3a1c122d3c39d202a0d82055c0ad0b0637ec0558690843b15cc40341018b921842056c21d015a0bc417c8101109a2fc458283030f46218c88f446786de0e3c828870502f633aa080c21d109a040428e851b17150406080884d015a0be423385cf0b4e1554366d3db15f9169e056846705e2169a2e7c2f905e21a7c0c192a10aa21234493811f26c61ab43578af488cf040442680ad0d3e0874233946728e2173a233c84d043a02b4080869f08ce456c2e7cbe70aaa2112233c21d020202b417c82ff0d3e0dbc0c192a10aa241442c589270262157c1a4823518a22112080c84d015a0be408084670b9e143c57489c1176d173e05682f908ce213408085cf178e2f345f688f51626)))) (q (q (ReplayFast.packedGroup 6 0x33ae2cb854e99ab033c66a4ce7817253b266dc0cb21d1335605e82ee951b02ec0678a8c98f319a43134c37805a496a5fac3e100652fa65f48dff195a05646ef47b58c7a1edc3da4bed85d20a825f4cbe11996057c7304be182a605546774bd98cce17021f6c3ed08952f5e19e92450671299e1688a66979b34c47cc82591ed92af66738abc977f0b1c1284bb78596197a0bcc1790366074c08e4bb38d6a4afa5d1c8050f1609da5cccfb11f9e1bcc7e84b97a8ca1542308c61122da2e8a0bec17d0a992dd6097817f26712d66522849b14d92d5e3638af50d412d0e67c93e91e052c9e28e9292962b0cf4589c1170d41258e354897306ee258a57ac2fb15e92c26025919c95fb02ec05e865e95eb0bf40194aed890e128a566c00f11752ac61648250954319ec2614a8d894619d24b7c96f12be15ac4a54935926a13e44a54a07a01200cc09784d694031444a7949ef8ade15b452a49c5809e04da46ed0a9255d233e1098e94911b29b411f8bee90ef15649c9484d812e06d23a4c34f26dd19961ba86ee8c2b0e2c90745cf8c624162283caa10a122a3224bc5070a2a125a283cb250a122c5a24bc4ff1631119e259844c843b087428a84ff16e1113e58b85071649098e25485571b8908765cc850916c900f6056836f043a1a9401e82010dde125c13183890cde0f22131c263089e119c5898b8d09830fe41798e9b0605119e2e393db15f2119c56f4497815a0874352836f007a0804131849705f225e46188389295a12fc12f817b07920b34172867104e2170400d80310e92100c22884cf09822abc5488a1b1402110c55d44c18b3a1e2413c4497807a02b410e86a506de1bbc1318201092e170425092230306185224bc263015a1484260869f05e2199424b8be716222ff45e986b50b9d125e44688cf179a125a332c36f015a080429082630d4a1bbc9a8818310ee04c4332837706061e643d2947f16222ff4a708bd2898312fc426888d119e125c5e6868905e6130457b449796e2125c56e48cf962a2f5c5c7488d95fe2f5c5bd484d97ce2c445fe8bd30d6a0bcc2e7ca07060d125e35d84ab088615642b9830711ba14e201ec9c50079119e35690c327290c062ac884a8157003c467403d843a02ac01e869f0d320bfc17c84d702624bbc11a83491e5d06ae0c18550807b00f410e80ad097e4a8c1b780ab0c2a07940fc85cf0602171c24b81ab09ae13745a1869707e605bc58185dd06ee209c3e083ad08cd06ae05681f906de06ac0d2906b06c641fc6d68397004600c459c84511ea6115c7a74497815a12fc30a84970692135c26e8f2f095e45fa2e7c03d0156087435284bf0c2a07941b786ef109a135c26e8b430d2e12bc1f986dd25de11443308c37045e0ddc1ae83230b9e177c40e88270f820eb4446484d8c0e1a9405684bf0c2a4a8c1b786ef092e06948a286c1186e41ac83f90dd0dba0c8c01891f50cc219bc228841f1e123d647a78f531d6239c46828f231e960a9c2f381c51cbd185605685bb0b82371c24f8598897f02b41b784ad030641fc018884c892f0dbc0fc81a525a502ae01e821d015a0dbc29080ab05f2125c5a1816f03060c042e384bf06c22c0c12f86970d8e136c2ce83f3106a21f454086150d122b3474f844317c512fe10e80ad01560be424b8b43072e0ddc1b7803d0a42060c180817b02de248459c84bf03721d242de804b0ad2136c2528acd15622f0435989ee959b2ac45f544bf86de02b405582f9043a125c5a1817b0a420ddc01e8183060205bc95181e5097e136c2ce83f30f7a2a0433e83ad16762d145ac857313dd12fe1bb869705f20c0423383ad16121eea24bc36f007a02b410e852101560be424b81830602047c25f4abd8d622f3a4f7cb75215512fe9af8308892f133c1b782f9274602b435286ef0a420d8c83f8367263e0e641cb80230062097c66d8b39109a0c042288497097e488a24bc5b32536125c31a94770b3a20d2426cd5525921542055c0ad043a1a941b786ef007a1484a3380ab0d3e0bc442684db07e621dc5408be70ab2211243bc183256d213605582ff05e20874056852106920dbc55e8131046a51fc4f740ab843a02b4290834906de2af401e80ab168605ec0c1884d037221dc038892c909b0dbc01e80ad043a14840558b4303060c040b781e5109a4d54a3f94d3103a1a2478b484da6aa51fc41382f30f820eb456640ab843a02b4290803d06de047c055836303060c243cf882326aa0c02055c21d015a14841a4836f0d4a1bbc01e8f5502f6060c1ae83a5019e0b2c88180ab060119961b781b515da4232331c0bb01720e92180d46717ce2ff45d98bd2815708bc5ab403d843a1a94056836f0dde00f405583010d3e1a6417f84d7178e1c1413886630cca0d92180c0ad0d4a0dbc37780ab27424e8c9518363164e4e34180869709ae13540d283490b82433c9cd430186de0d849d180ad178e1c1c38282710b0e198c011884c81571a94056836f0dde0e6c1cf92bd01561a7c34c830106b2222c57a81510b0e369c8818b9681570e7c1ce80ad0d4a0dbc9d18afd0156135c5db81a50b7617049d39266976f0e7c1ce80ad06de41fc98f80230dfe2ce42dc40ab95fa02b41cd839f25460544055836f0d4a4af43778697095e134457a84511b4e2d0c1ae8b9786923a1c7e88fc91f0e1834588814517a5) (ReplayFast.packedGroup 6 0x15da3a4c6990d2e060c950836f24e915de47c8919018a02dc02f85768db300dc012820f019203142cb87130706246405b820d03e20d3c77645ad804a083c3898946841f009448c820f128e1af44944577841a0d246cd420f8aee009448c90bf0d8a00dc36189770d2e0d1c47c89190ad6256c2b480630b5a4a84456820f1dcd16b6030805f09d2517c7394577806e00941c186c1123215bc35e88fd018a02dc02f820d03e2051472d86d91cc10e0e48c89090e261af4486856f1201009601b8025120200dc012838312321b2c353856f121a1b144708349053f0bcc6d78eee804b0e0c012829f0d4e246436888630f821b2c01b80c5016e018402f805d03e242cc10683b10692339476a8e5b04b222e214fc6c51269009601281f1123100961c186a712321b4443187c1075a1a5c2b488590eae15340b7854b0192009422685ad053e15da2d6c6970ad24a822bbc3770ad246c4458856f114107ce43187c110c220640f985ad01ce0ec2277c90106f223a21c1c03707061bc405b80c5041a1b2c064805f00ba165c2bb834909dd15de1c180c5006e1b2c0308021097a0ddc3a44383806e02dc062820d1232032402f805d07061b14486859703e2398c678815513f10e0e1c18037016e031410686cb123203241a48577121a165c37fc1f11dd915de01b80b7018a083436583490d32008400a9411026615dc37f88ed8306229e1b78362870700dc05b80c5041a246436586a7019216441c186c5069215de02f805d09df3a24a028d32870724344af86d103e2155483a40379232441401b8577070613bc4a5895f0956403c55f885702de1fd483e8c3111f913be49b8383019203142bb8597006e246488286cb09de14ac49f44ef8d960e9c353900f097a31d442b82b70fea229c36388ed060e13ba476c05f11e623b2453d00f10c2206486484bd18ea0adc36583a70d4e1a34364830b09de254c453863706e642c44ab44efa01e218440c90c910ae1fd42558abf09de04fc89f493f80c601847c08ffd1a3a24fc36388e911ee12f249bd1050dcb147448c43839232441428e80c9018a15dc2cb80371232441434b86e51296403c430881921920e0a47bc06100be3e041888ea291e70d2c9bc48bf8c421132372c0c9018a15dc2cb86970a9600dc882868d0d3200944b1836b06c2113430d92688aef44142bb86a70d861b143688859103e4f6c45588f28bd3157c41e86e10c5e23da2bbc6c31232140c2f4893e8483247405640379232441401b85770481185e096935a8bd31a9c88b45778a3a1b142b486a70aee17a430b8145112a22fc372461791d2228417986e48bd31a640628021031636822bbc6c50ad20dcc2bb85e911d215ac47645e98ad21a9c368885906e615dc419868d028a24dc1c78d9524d21c2412f86170c6a40944a245778d1a1a5c2f4854a8483090449a8569220a1a9c34b92a10aed1b9628e901e8aef228448c851d1365090688289190a0615bc49a85690d2e4a844588561024a15da01bc5691232441434b8037126a09042b784e58a060c3c430874709ca04941c144e582ce07ac1c1d2a11161090601b89350ad21a5c9508919018a02dc02f8021002a430c4504037a20a1a9c36186c5006e23a4179941b265a0c6a01bc6c30ad224642b58037219a254a01bc9190ad615c488285030de215a41d386a700be017427286d110ae21843d287f5103213c42078e7705e60c6c99785e5047e09044d886e5180e4d8c1c180370f5e1c84037815f01c216ba73bc6a70a061b1436888590f3623b418188bf8d8a1a5c34192a1112a158474b44e5923215ac2b484e5219a018c02f80611cee1b14476823f117d4336346869721d134762f38c7492fb12f418884c5898a0c3a4b7c05f06223a22465c6971232008400a87130d7a505c46586d9126a04dca0894030a9634748f64935923225bc2b7856d126d24a600790d691971af436090b90d7e01840108015119624a4a0d81370a2204ac70d48cb80c2017c2b790e3126a25f486688caa20b246400789210e261af486b50e98a96347493450e380c601842b784e909c225f4465823f1ef9435e48a856f124943561198e6aa18704cc10381eb024a373285fc9850ade251a85cc8e90ade23f285bc06100be1a7434a833ca15334242f38d2a9233003c48c50a386da4a1a84dc63124d93a2e0e38e8a9e2318bc78845338dc614ca83dc1c124a50b9e2f39315220a091a170c2e705c20342838c38f07920b9c828465d8d861974382506b8ac63e7a832c04f0801408e07c9114a0431c1416285a706ca04640c5501f824a4d8a80ac65124f5401632880d09feb161c91b4fe3878a3f7615f93069f93080c1e44fbd8b0616f27d3c36b23693e860f785610b513e5e7178d3102aa3a1a060c6970d32047200fc36f0112022c05f80c12422007a65ec15f02a632f255ec6a915793e3e1b9820103713e1e25484c89eb3158c9fc4f558906128a5bad29116ea00ca7a7c0bb1f4d3d1632486269e4b15a4440c8810759113e22784fd0a262c6278bd40f19ca504c6504f1581fa16140684f118c86189a766c6f31e493b2e044808b06cd3ac61bb90689d37158c2af8baa8d03335433a446389361574a2e84630d02435a74ccfad1f761bcc7de4bf5811a2fd274ac595180a3a460f183629ccb3c8c6d682751e2937f605a80c105dd)) (q (ReplayFast.packedGroup 6 0x254e0e181bf1bc1252e0c6819511ff38340ac81db11fe152c1f0917f1b9d24060f38717076a4f2c49b8191032a240464b49478a5e062a480c00f0112127c2508614876b24dc9e5819103ce079435284d30b76078c1da836b07160f349d389010112499a480d147120233740ac8e54876b0ed433849458b76367c26b493783ce079449b893f8ce60f2a142c2a905660abc6f38de31bca0a14915493783ca1a940f3893592324fc2494c403005e04ca48cc3bf0ce11c5e48686ed03ce079438b84d30b76134448c83c91252078c1c784870b3252dc2a849298e2e013c0c693189233079c48686ed0d4a19c2486c6a524d124060b2815b19651c5e352926903ce246426b85b109ee4f2c4868195032e064448086331d4e1c5c9cb92770d5e1ab4569491983ca4f2c0ca8191031a13342dd8d9f192e05946f8490d832a06440c693cb03ca243429090bd0b76135c47b8d9f11e519f62418f0483cf079435285c10a4219f493481e7121b18cc0488a9083cf4f2c0f285c10b7a47fc26986a524d206440ca88f91c1a035c03f83a703ce24246538cab00b611c4330866f1962327c04882ab21ed24260ac8ddd085a376238bc091152519f60f285c109a606540cb8191279624041f987170cf219f49cc4903a66a1e7a38bc7170b8124066018c2b02b2383461448ff831623f60178019080523e66f68def085a325a47bc1e1029d12ee25d8cbd193d23ce6e58159192d23a60f28f1691cb054c6b748e1a19e1702465c9af132a08fc4ff48b984420b0412746cb8d96095408b80cb02a122de12a80cb029d22c60208136841b03c410648ad8016004482f445f88be09fa44ac1f103d626f2443c887169a07ac4e4488783e207a4502486587c25192430c4810c811c662c1854c8d9f0b2412a43ef82564fea1aac3ef0cf20d521f7c3ef0d9d0c3e38c830e846b014411a48478ac24dd2417c48d08951fae80484d48f733f94323862487230e441e54731905e21fa389c37122ad1bfe0288bf48dcb1ad48488846835306a40c546d980aa1cc2365c22504a517a60458087052e22da2bbc5ff0b25149e07a805d03c6465a281c0f10b8113be23b83d50825139e08181bd02e513960e691ea8977057c0ac8dd2863319143134025804a13ba064c1591ce1014e08f93fc806f3db41888fb0804b014c01b80c9028a009438985690e0e0ddc48c86bb001e0bcc18c87a90f7a3dd485988fe87074d04204429f8c664162107c37728c507ce06f806e8193014c0a2830b00be0054011834b21a9014e01b8919018a02dc02985690e26032410681f309ee083c1a488f928221ab4a62420f92d200da0f9c50512d20d2447081f11dd5032602985690e2600dc48c896911f21414807885910c21fac40c8e5d2192239444a86a50191014e01b80251eea00dc48c805303e225a4470405380a602dc062820d006e07cc10784e9226a4f82107c053016e0314106803703e6017c89a8e5a83e700947ba89190a0a15ac06280b700be01740108015041a2fa4099813703e607c46aa890283e7018c02f8e6109d23bea029c037004a246406280b700be14140298383283e3a8c0ac8eff041a0eec38340538e2600dc2938c150d4a2464282830f10b2218440c90c912d2225402980c986e617a437740538e26246406280b70692238410686fe806f009401b84bb0a06014c36580c500c200841a78dc90695014e27b8919061e215c80886cb019203142cb805f00a615dc29381451d1224d425684e480a713dc0298919018a018401081f31b9223f20f9c30f10ae4044007806100be1be41bb833711c5014e48c830f10ae1ab406480c50b2e018c030805f00a6083c14f90b9110e23f44708c6d18ea12f47448fc51ede07cc15b847f06fa139c68e821523590a7e356829e8aef01842b785770df116b62e5909a8a0700dc25d894b0d521b7c48c84f7156912ee2778919001e12ec86b8712897712ec0a280c9018a165c48c805f217e16b474444bb897600dc012852b12321c4c85c85030db63bba281c343041d12ee48c8929006e008400a81370266047c27b80c9018a165c01289190e26261428185ad11f20314030805f004235546e482f912b624241a084bb06ee1ee22d6c30b069514b635990910df1140e02f850326f223e2281c98500c2017c19b833d06ee0bc477886f8841f018402f8888806f246401b850509dd00de9898037019203142cb820f09df003c48a420f9232018c02f856f283e3a8c0aa9040806f4c4c0108015026e03240628597004a246401b89350e26083c4a384ef11d2140c296457792de3dba296c11f218a219443d450389de23a428e88f689df018402f84ef06ee4faa277c51d0979083e01b8935019203142cb820f019203142cb941f0e26246405b806100be0e0c2828f811d46056477f820d078614b47d5438380c6017c7448fcf09c63f12107c021002a479c010801502662464281805f1d46507c0ac86b31232140c0308f8100be3a8c0318ffd09ce25f406280b71dfe08340d283a71d7a0714082820f02e61d4425e87b305660e02107c5030d6615548604037819203142cb84ad004200549508132804b246401b802509ee083c36587130d7a1b041c18935217215dc960811f0a0a252c27790128aef232c107c0250dca0094a138946804b00dc0128383041e1c4c2d686d90d8a) (q (ReplayFast.packedGroup 6 0x31e46358c6908b2319e1a78c6698d31a8c1a78c6898d71a8ca23834f18d531e6140868f0c6631e265dc047027132ce3528cb180a2101a657c2e9195d0a461748291195f1a8c9594c0f8d460d3c6074cab80620074749495392a614a463949538096254a654c6a507fd137e2b084de992b04ac4f04a358d3a187c646498b946a07c40f5898a946b28d40f489948b2b165464a80d0993f09441a04c978d6652523dfc12d286e429a22dc7bf08b5300e99b8c75015a1a7460149518ab2157c4a844f389e636aa64ac0c3017e02340448cea990b09d47024c7586d63b2a636c561290d312e0aa8e26969307bc5a44c2b8ac651ea614c0870116305667a8c8504ea33da603c08b01120e6ca5e4c03811a022c9004b4d8056005c2014b158116022455fc36b06c92ad6433918d1c8d27fe07690f082470bdc091830491874c84461862693b7158441e49cf885a31da4e4c547207d26c63438302930b060c618497da24e51b24bbc2010b7525ce135897892df04944ed49638b8a474a4afc21b0dfd256e34786e91e89254e352918e929704ac4f249458d8e0d0249fc26b04de08c249ac6b91f2124660eb81d123f523e61c78b791dae42741b588f892130d7c6cf8d9c91ff0bcc35c823f060617b4414879891f33f8c7d346658d4a1992479c339067a077c58a814a86571a843028225065523a6681842f1e9122d600d91f086570b1c195824e914b12547ee48a1892a123492a489983ba3a4242bc2f5060907d62d181f490171a943774767a91a483484e45018aae12a42e383fd0bae110c2804727809e135220dc5cb1e210f6639383d908351d9608681110a991d8e32192548e4f065420d46a988fe22d22d0c0d500dd15f6242842089e74ffc9c444c58b7203e42dd44bd8aca20f225dc01d206d116e6bd8df1032237fa20dcd99031e36421ecc1931d490a1612c8e7a846b501c0b281591d0d032611a8165019108d6682815b196d079e12a82510652089206bc90d03ca035c26985c10b76013c35286ed0ce20f240f1838b274e499c015840282eb04140b9413f86e606d206bd3cb03ca04fc0b080d70b82252c2dd40d7827e4f2c0f3815302ea08d42d8845b074e166c66480d7037a32cc1428457198d0a1624683d881af035c0fa87630e96115c663848d277e14bc2a393bd196508d6266813f01ae4f2c0f3803b0b360e9c0a9817503ca01fc35285bd083608d46668cc51e2e070c02d847d03ea1d8c3b0874b0e4e206c0498285196612f465d835d19820aa448c84ba897b0abc13a8cc1077212ea142cccd02de139c98485a0846b07942de841b099a04fc06b81e70b360e9c7069309046a06f40fa87630e96470211ac0d72796383409f81750076079c03f83a70b36337c66b8cd90386016c1ea81f50eca1d8c393809304e604843878211046a33420bac15f027f07949e581e702ea17042908285027e07942de91ff08b6242209fc6a501ae4f2c0f381e502ea16f48ff808f1f1e01fc1d3859b1956329c02d847108b632540df813f03ea2284452876111d2206c151845719520f8424694650c5e4efc9158f1488b7383461888f6827f4f2c0f381e502ea170429082850b7a166c1d380d7037e07d43b1874b195647fc09f8457195212349df852f0a8e05cc47c428583ca16f42e091ff09ee15a40478f8f01ae0e9c2cd89cd13ae0a146558ca708e2116c64a81bf03ea489c3b3445b81ae38348a58c9701fe06f40fa87630e9605cc297845719520ed624693be850b1ab444c80d700fe07942cd8159076a07d43b082850d5a12f463a8973056e215c40d87f508fe13ca1dac6ad03ca070425e828593b23ef44e784ab098905d69e5808f1f1e079c0ba8285076a116c0de81c312a638346f9445b81ae4f2c0f3808f1f1e07940ba8285006a0ed42dd89cd083613341d3815900aa01fc2cd86a503ea1d943b187610e421c9c037809308b638346489309139e15f47188e4d1232110471282cf103515f62b991fb13b1116e6f08dd911d211f448c881b059e374a1dac1590b6224040b28dde850b079449f85bb195e133420d89cd194e13a464a8e0d192e32449848935139d05d624c81e501ae4f2c0478f8f03ce0e9c1f9859b0d4a05d4706894509ee148426685b1050a254c0fa83b50ec23254657880b08fa13a42be89f10d52514c36843b591fe0ed2142ce0d0836312c65341758836079406b93cb011e3e3c0f383a70b361a9414281bd03ea1d8c3b0874b101605d447985bb1922392427b8521205e390c23c845a91e724049748dd882eb0e9c06b81e70b361a949e58285037a07d43b1874b11e605d449fc5b1120224fa0bacc91195e40bc654853502e923ce47983a701ae079c2cd86a52796079414281bd03ea1d8440587630e96023c7c7842f12be16ec6488521205e4ba44ad81bd1bc2376c23e845a92bf10bc9e581e50b62252e4808be8927f32b449bc15b192924d629a8ca8920316c40f084d70962052a479c6a507691c5e110919488b714d422d89fb1d4e15ea1dac1e5126a079449f42858836035c03f81e5074e166c64b8ded00aa10bc6f885b11be6070c23e81f50ec2206c479895b1bd60a141b583c683cf07940c68191032a079c38b83b50836240449b89451be210bc6f649379202079c1da89370322065426685b11296256c0ac8dca92b7077c4abc8fd0295) (ReplayFast.packedGroup 6 0x4652156d3d319020da2058c2a30042009c01682211ad20a9c1568d6d1ad6333c0588db704e102c66b482ad1ad60acc6b8835d199e0ad46bf82210162390e6be8ded8e02390c25a8598816335a41568d6b056a35fc3108d770c160acc6b8835d1ac6333c0108ded1af202c407f85351c8e1d4c3ec844507aa4bdc8f98d74999f35a415a8d7f091e35dc2498d7507aa12546be8021055a35ac1538d6d056635c405880ff005e0064013929106ba0d446b185351c8e1d4c3ec84450c16333c6b34ded856a35fc11084891bd93bc637e861f0d4137860e681c91bc13a5e0a58d609c93070c7244e938c1a35aa72dc2b509d2179c72d4ddd839635840e38ddc9cef08840a541f384b207ca71dc2cb00ba088407983b91c7640141d24de7884a441a6f1c36d054121be8888d668e5b439468542219fc608847ee8d7910de35d406684331f5508867ee8d79044221bc6f342219fc6378c6b282210102358c0ec8222844308846b48ef11afe3a4c7788d7f1fba35e40708f49044235a40dd872d04b239da6f1cfdd1af203847a482211ad206ec6cd81d103aa31f46b18d7101020acc39682591de2378c6b640e181c2039474b4f498bc221bc6ba8fdd1af2033421192b507be4bdc6bb486f9fba35e41108d6900b206ec4378d6103be07640f081d31ae2358c6be8d65056602040728f4918fa10b4724486f90de35940ac8fe290df3f746bc8471044235a46cd81d103ae075463e8d631afa35c407084e910dd3f767ee8fe39e9231f27eecef11e2b199c6bf40df81be3c527d5d1f31ae53e9e07180df1d2f35946cd8c7c844308840658e971add08867a482209f23360c6b84efd8bfe0942110c2211afe3bc463e42219dfa02e400d9037044231f4111c1591ac108866b281d503a2088c11083689e9302e403c4f4581c63c563398d6c9dfb032c8ca4ef19de235ec979816503a63592778cefd1de2359277ec0cb02b235846b78efd1d2e35a277ec0cd1e2205646b08d6f0db603740dd805503be35c415b81d91ac60204059880d223a203c0f08d7d0de63bf4430860b1afa358c0dd80cd0a5614a42cd8c910af614d48818d769e270fa426d4efd8bc2179c2108d749de33c4402a81d303a2075c0ea8d611ac635f46b88efd1ad23bc415b86f3010206ec066873710de1edc274863f1aea17842104e97864e3a5a788c47f08f635d48248d769dfb05646b280571dfa3bc606f80e11de235b277ec1d51ae20adc0eb8d7d0de612040e88d63010206ec06580b30e6e1ec43db863f0bc20954990830b1d1635aa778c6731af13bbe0058d6b083217849904eed8616093a76ec0e10db13af60ac8d649d4f40dc63e4ea5843208ca74bc24f005a0532749c2a71ced3a462388e898cce35e273bc6691ad9039e2f080e71af20b046b582bb1ada0b246bf805705464c74407863f019e032c37886f31afa165c2da85b11aca056c6bd40e7858235ac04182bb1ada0b246bf80570546033c06580e708ea1cdc39787b70e9618ec31f860d0de21bcc6bb8d7d0b3214bc2a38d6325c205da006c1cb00ae0c44003910921f61db40068248800f001c004940c9cc70b1c6b48cd91acd398615182bb057a35a46b882130622396e124873d276d0cc61988151162704545894e559aee4ad46ba4e4d82b23732725c4e91b99392623990349c87078c38086210aa2166271dc017016a40da712c05d01e603426f9c42d085e35e42d88d7a9be30704154881a9bdf020c15791089bdb0a9c1568d6d231235aa6f5c4890e0216c42cb4de9a5da11c46f3c46f08ea35d46bb8d7f0bee4ad26f2d15f25b5378e3348d7e9bc335846eece0d1ac5376e9e592f68e2f0a8c15282a7055635ac6b487171afd376621293cb1ae537360a88d609b97415405e9036999b11f46668d7c9b5f0d746b54d9d83aa25826cdc0f1206e010c6b34d9981c201ba660c0e7093920fe216842518fa470c6b947c3858a123c310844d00622474138441799b235a410c80e70f861f8c41f87cb101e11fc02d842d093a105c2f09321263635ac163931d1ae2072c6b082530ae30c9c6b74417885a11fc4299171082e33046bb8571198a35f26c8d4ab206d360e1918d6e9a3b020c77e4cf19ad633ae1ae8d6299bf09646b38c7d19bb33648e28d7899b3334466bd11118f9334607382b504b210b43544ccd88ee11c46bb8d79011a149a664c60b0c750b6e153805920be447416d82110426203c1398d6b0c760d441ae860b06b241fa663c0010012439a662c471198e20fc3e58415079e0f446628d72998f06ec15580e708e218ec31f860b0de2331c20a87cb0fca12742cd9465180a00bc6b181c7038a35c46b0833102a1331e1e79464998b45fc6b34cc180160aac073847100b61cdc3f3849d0abe0f541e88c1f1e2532f60dd814e8beb179c1e8847f083117be2fa85ee996732cc6a1842d1fe132ce21284291aad32c62d18edc87b30f646f44caf9dd633940ae8e5a995705740b181651b99308e62b8c5508ba308a63dcd8304ea39a263cc12502562682635d2f71c7531a66348e4b08b235e2634c45d18cf11546bb45a588e21694215849c939f273c63d4c278902206a148c29105d2309c6348291195e0a0465582e9196611743518c6698d30a44657828119561a94658829105d231a4613c6a3069e309a634c291195e0a0465586a305d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c90384911afa01646b0846d039a12146bc80e101fe02c42458d77010a43ec2708d7b00ae447487280bd0032178481b8c7d1ade17fc36d8d690a52342c12384b11ad609646b384db194635b2037c47900dd11ee12c81f308f3000c121446f8e7a342a222c0d11c4a03dc20ecebd18f90c4e15d802d1dd90c3687d80a98616094a03ac7510f66453c3a6876d04260c4443a824305a2471a02cc02f00ea35fc20e857b015201d46bf82c91ad201641628d6b003202ec15f8d6d04ca437c1858f9084cb09647534059815201d46bf82c91ad201640898d63058a35ac10982bf1ada3e9c18680cf010202c407f802f0ed61db487a874b221209940bb84770c160c4a20ec0751afe045c08a8c1d0bdd01d605480751ada044c15e82b9022a0da2189c52f08a635da03ac0751ad235bc1938f9080eb02a405d80190626096466f8c7d00ea35d219accdd1acd0c4e017831308ea11fc6bc91f91ae90c4e7d3830d0226358c04080b10152033c017822120aa35d42f392290ee10c3605480cf0176044c6b18117022a02c40178021004e029c0e481bd038e35f46b28d71208a366c70c82c71afe31f46b68d6904b20c346ba86a919a237cc5768d78861b307420e40a9822e04540178c1d061a02a423d42df9aee178495a40a985be35fc23780270042088418680d101a602a46b885711ad2044c6b180b10bce11fc1898d65037a11e2189c0d31b364bb441f86a918f90b7e2378221015235c42b88d690226045c08a80b1183a0c4c299860b05be1a8430f8a351ad60c2c10990df0ed643d413242df86260c3460e82210226045408b80a91ae214cc2e18d7708de009c01080d101a6358c05880ff066a11141d283a7210a35b416f87930e96391c72145c38c3a188422286a08a670c4c18680a91ae2045c08a802f183a2edc2f086011aea14cc2268d768a6711bc013802104420c3406880d3015235c42b88d690226358c058847708f206f46b28d9b25da20fc3858c7c88f302043b8830b23990c4e013802104420c3406880d3015235c42b88d6900b2044c6b18081022e045405880ff005e307437e87010d4235f40e485331aee11e4189446f861a045c08a802f183a11bc23dc41d1ae911be013802104420c3406880d3015235c42b88d6900b2044c6b18081016203fc017846f1afe179c66f847f1ada389470c80fb18fa35946bc81bd1ade02cc88e8e5f064a0ee43a7880f1aee198c0bb86f10a5e1904305845288df15c46b4830d015235c408b8115183a17bc2378d6b08f6197c33486670c4235b46bc8d7704b2376c63e447b822a045c2f7802f005a1bf4778923e88df00bc0898115022e0c3401380210442034460e85711ad217bc23d80d3015235c402c8d63010202c407f825f088a1a8423787011afa0724059874f1c8e35dc299c61d089911be1108c8d064a35ba222c6fd066a3232189c0b30e9e391a186c30d01bf03846bc831301be31f2189c0e11af2366c7a28d64861b02a46b8830d1ade0c9465e430d88da15c46b480590226358c04080b1016644743a7880f061a35fc189848b091a35d42f38cc901b50c4e0898d63010202c423685711ad20164059874f061a35fc88487cb017a03fc00c8d771c8e35f424884871aea35e42f391711d4d0c3607f83128153044c6b180ff015211bc3a7830d062712542478dd91af90c360548117022a30742f7802700420884068846f0e9e02a40f681131ac6071c2b88d6901fe00bc23d880d061a35dc3eb90470a5e05da186c02f015220349e38d7503da044c6b180810162071c2b88d6900b2045408b802700420884068847b0e6e1f6423787b10e9e0ddc07f802d183a0f542228ccf0cbe35ac37886fb1d161a840bb8313061a170c299444580b2088460e860b088a14bc43086a10c3e1e02430c6fb0b31203605481ed0226358c2b88d69005e009c010822101a211ec237874f01fe35f46ec8d63089a1f5e02c860b0c421e064678d6a88f711ec6be847d0af74f1c6ba447b84424f1c6ba84711af211ec23b8d7688f71284a3286450b2d11be05481ed0226358c0e385711ad201640408117022a02c460e80b308f611c42378d751aee180495a447b805e045408b80a90226358c0e38081016215c46b4805903da02cc0138021044211b4068847b1afa1e546bc92ed233203d46b28d6d0f0231f223dcc1d08fa35d430093c683db0084013822101a6038406884891af102a60898d63038e0ddc2b88d69022a02c407f8021004e00b41108d7f08f6034c07080d11af2121424384831aea35f46bb85e70de614d405488410fae2184436860b199e35aa054c0e11af2121c6be84831aee14d4054874f101a05cc2bd818d0b3607b482b8d6488f735fc7d581131ac6020405881c70ae235a402c847b223a203c872802f127e35f472a85e7083e35d272ac6f306ee15c46b48115022602c4016822110c2182c6678d6b2452342a49fc47b005e48146ba88f70ae235a42f380590226358c04080b1038e44748728377003200b41858d0b1ad64f5c49f8d6688f711fc23d8e549f5708847d586c7029d3eae0898377022e04540168c1d0d42172c1b48ccfa7a609c22b8c571199d3e46110814e9e9300b41284ccf805a093a058c0b1054600b4667824e9bb3391c6bb4ccf8162333c6bf82b71f2136de2168dd918f9333e05882a3005a) (ReplayFast.packedGroup 6 0x35fc2f3833500b235840e684e9016203fc060800721f511160548d6d08f235d40f68d7f0bce0cd42b48221061635bc1dc83a5291a0d3219ac4791aea01646b080ff05720af46b58d71062211bc27241ed815235b402c8d61039a11e46ba84e900d6358c05880ff04420afc0f680df21f60cd41888d651ae20ef407b817f0409037e0358d63005e037a19ac0a91ada0afc0f680591ac2073423c8d7509d202c407f90fb02b22394185831118fa38ec6b840a9803202a4158c07718f905c62f38cdf00e902a67d380591ac2073423c8d7509d201ac6b180b1005e096403a85e71afe02a406fc083010a35ac6bb848f0c42062422940a980b2358405881cd1ade11e46ba84e901fe43ec0ac92f306160c446b28d710776457203ad25f115a1062035c4791aea01646b08057016202040e280a91ad20cd46b680df1f4e17840358d7d09d211f439b87d1083200441e8905f1ae609649e58c7c80d701ac6bf84791aea3a440358d7f02e235c43808027066a35b403a802104423e9c15880d100b235840e2808100ae02c407f872f0e9605dc29791a482e30cd46b680a91ad201646b0831102e10cd60358d7f00b23584010802704420afc0f68445056301ac6bf80591ac2071404084791aea015c058846d091e125424487371aee35f46bc87d10561037e0358d7f00b235840e2808108f235d402b80b11ada3e9c19a87370fa2037c2478495091235dc6be8d7905630f542748db70825037e6b68fa700b235840e280b10102015c19a8737102202a46b480df1ade0c446b8830b00ea01ac6bf816f005e00640108027044213ac6be857b056211e46ba80591ac213a40e2802f0de215fc2978535089635da2bdc4791aea01646b0822102de01ac6bf8d6d00ea037c18580a91ad20c446b88d6f09d635f42748027004203447d381c50162020402b83350e6e2044397874b01fe00bc2bd86f10afe14bc29a8d770c42114a2bdcafd0c423762275c0270042034401780192782369c1d992911bda0d9a19ac0591ac202a46b480df062235c41858d6d00ea01ac6bf816f08f235d401780190042009c110846d08fa11dc0688d7d1aee1c049e0862105634a4464640df9ada01d423c8d7500b235840108027044205c46b882b108da11c466680df01a10ac66b681711ae23e9c0358d7f00b235840e2808108f235d405880ff0042009c11090fb09d2138c6be8d7b092a41143808deb236603f643780fc82e301d47d3817108f235d402c8d610042009c110846d08e2034410acd7901ea037e976841c80eb3e9c0358d7f015235a402c8d61038a11e46ba80b101fe00bc11080cf05960b146b88d6b062201d42bd817708fa11dc2978d7d1aee114c32d859880d702a46b480591ac2071423c8d750162179c23f806b01be35b47d38335042a31f4188861f1ae1037e03580cf08f235d40548d690bce01646b081c501fe088415c82bd1ad635c41098e610622396c27182b1042a35f46bd876b01c21d2c6bc8c3f02ed01ae23c8d75015235a42f380591ac203fc0108027044201ac06980e101a235e424384831afa2ad46bb406b88f235d423f80a91ad2179c02c8d61038a020402b80b1223a1cdc87287d1042a037c6b68cdf00d600440a2841881bf01646b080a91ad208546b783111ae211e46ba847f038a02c40408057223a203c06f85e70442176a10ac4791aea11fc02c8d61038a02c404080570e6e1f4488e90e5015235a42f387710492337c0088d6d082a359c036811da33e31f206fc4791aea11fc0548d690bce01640b78d61038a020402b80b101fe307c18582fd023a1294060911d0e6e43ec3b890e50fa213ac66f82490022085420a877500da0972060c4791aea01646b080ff0042009c11080d301c203446bc8487090635f43e68d76815300b406080a91f4e22f46b640a98182037c01685ef05820b1c15d8d6b1ae235b4054857a8bdf03047a444e1890e16c42c840df88f235d402c8d610042009c110846d08fe11c46bf8d790592408c06880f50839030601680c1058e360c12740c181be17842f985f909c211e46ba8d7f08fe01640b780c11ac2071404080b101fe00bc00c8021004e00b460e90fb09c635ec2f78d6d22560bf45ab833b20121b6c29445ef8bc235c42fc8d7f0be6138423c8d7508fe05c623c8d7500b2358404081c501fe02c487d84e31af613a46be8057223a1ecc397874b20f60e040b88d65074e06348dc457b88f235d402c8d610102071407f80b121f6138c6bd84e91afa015c88e87b30e5e1d2c90b91c7031a41ec1d391b91ac9138623c8d751afe11fc02c8d61038a020402b80b101fe00bc016822106160c4c6b68fa7049e22e4397911d019e35ac3a5880f02ee14bc97884531aee18347238641248235f223cc47900b235840a080591ac211e43008d691ade0c446b885ef18fa15ec27085e10616015c058802f003200840138221183a187c32f8d6d10aa0ee46bc83a501c21bc436192910be217dc3508d7f0236358c04087348cbf00bc64480b11f4e15ec27085e10bde31f412c8d1d1ad601646b08479062235c46bf82db010233aa30fc2bd058635b46b58fa704b23472300c5ff09c117be01780191b95170e05e90548af700bc23690548ae335c49728d6a8a6701646b08021004e088490680fb1ae245f41888d6889c300bc20f4479805e)) (q (ReplayFast.packedGroup 6 0x1b6ca1f411b80ea35e40308221090a034401585ff247101d6073886f18fa088460e80751aea11c408d85e10bf217f42f98d7f0556359c6b784172276354c193863f0c7635c418f8d610c161bcc35081cb1afa397c6bb848d0a862d3a08dd31b1acd01d62ff807481cf039c6b640fd861632f46b040e79ace19bc60e86ef051e08ba070c42d1b31037e7268d648163089412840a9a29635f2053c471084a4772037cd751ad2359c153805b01c211b405e8007044233646bf848f092a35dc6be808507aa36dc6f0911d10364424872871f0f96104c725830b00de43fc63e407595d23bf2035cd6f064e088a033cd7b05563e9c21780591ad2337c35440599a220c9c9794011a56a48e41f5866d0c4900361ef8c88801739dc003c02f08f235d40358d63000e11b423e8477015235f2003c0591ac200840138221000e35f4033800d1afe12540688215001601d46b2400b814e019c0068d7f01be001c6be800b0022039c6b484791aea01646b08057016200840138d9b114a20fc63e8d6d23de03f43e787d121ca1c8c0a0847a81fb11e46ba883f001a35fc0038d7d002212540358d63005e13bc054c0a91aed029e0068d7f01ce35a40038d7d0042009c03a8d651b36229463e82591ad901d602c8d6100320564158400d80b2358400c80751ada00346b28159207231f2006c067000e35f4010806b1ac601d46b691ab1af2004402c8d6101ce35a400580b108f235d42f3800d1ae2009c98383bd107e123466a8e371aee1f3c6b3880f05023a4c31d407588f235d40738d690bce001c6be80670016004402c8d61016200840138cdf00ea06fc6b28d9b24ae31f46688d7880cf00440738d6908f235d402c8d610162019c05380fd1afe179c0068d71057a0b0c6b68d6b19be398c38a8d790ee61f4498a85f51aee40bc6b940a7819e00440738d69000e35f423c8d7500b2358407f80a701c23e9c6bc8d6d0a660afc15c81471afe35ac39f85e70e5903f600880e71ad201646b080b101fe0b2c1628d711ad6072c188919080cf00440738d69000e35f40358d6300b2358405880ff0a8e35dc042806701fa35fc1658d71039645d207ec06700d6358c0038d7d0a8e35dc297801101ce35a423c8d7500b2358405885e7001a461c6b8860d058635aa033c0cf0022001c6be80591ac203fc05380e11f4e35e46b68533057e0ae40a38d7f1ad61ce43ea83348023039c6b480071afa11e46ba80591ac208842718d7b002203847d3800b1af235b406785b10a660afc15c85911afe35ac2f38d0b28ae0cd2008c4791aea01646b084e31af6039c6b480071afa01ac6b18021004e00440df81cb1aca35c46cd85b3062631f46bf806724ae35e46688d6d260e0ef49e140678b6602ec06791b3207e0e540c0820a802301646b08145002235c423c8d7500b235842718d7b000e35f401080270442046c6bf8deb0626411433480fc802311e46ba80591ac2039c6b4805701620c4408d8d7f01be442439787210eda0044207841100ce01bc66b8d6680cf039c6b480591ac2015c07f801904761c3403382b0802301646b080b100ae44243b687cb01ce35a423c8d750ee2092400884151ace01b466b411b8236039c6b480071afa01ac6b184791aea01646b08057016200842f381ed22121dc43e5876d19be09246b68011235610546b38d79085a04720f6c4791aea039c6b485e70c6a001c6be806b1ac600bc01080270442020c04283b71ad635dc246854708a603448d286232529046e0738d69000e35f40358d6308f235d40178221019e046c04180851ad635dc162854708a635fc2cc86230bce4a541db411b823635b405d80e71ad201646b0805701620064884876d03da35fc1628d6b04ca437a0f6c4791aea02c42f38cdf048d046e0738d6908f235d402c8d6100ae02c415f82b91afe35ac2f38083046e342a073c11b03da0aec6b68fa700b235841638d710396039a0f6c0071afa046c1608d6b059235fc04180b1057635b47d380591ac2015c1638d7103961cdc3ec8335223a1ecc06780ff005a08840f68d6507520c340e585990de205141c2433580d6358c23c8d750a5e151c4368d7683db046c1608d6b010602c415d8d6d1f4e01646b08057058e35c40e587370fb20b246bf80cf000e35f40358d6308f235d419a84e31af616cc0f6903f1aee14bc436433582360aec6b68fa700b235841638d7103960b046b58083016203fc016830c823701ac6b1811b005e00640108027005a307412782510be62d5a189c4950e0246ca0f6c48d1391030624680a98a8e112a005c021004e088406980e101a2121c6bc4007805a001c6b4800b058e3bb40038d6900160b1c02c8d61039a11e46ba84e900d6358c05880ff015243ec0418dae815300b4060400b800e35a40168d710152002c7d38d6d0576030606085e104a1002e6b881ed08f235d407f80591ac202a427287410fa21cec0038d69039a13a40358d630232015c058802d21f637bc0058d6b08320b042f080df04ae35fc19d86c50de625320f6c4791aea03fc02c8d61015213943a087d10e76001c6b481cd09d2015c05881ed21f637bc77741ed80d6358c08d8c1d1f4e35b415d81e70bc20302054c0071ad20c4c6b68fa7061601646b081cd005a094c073824e800f01646b08007062211146b84007815235b423c8d7503da) (q (ReplayFast.packedGroup 6 0x3532070c6c101bf383419d40af846a32ba054c0910ace406a053c27723160c0a033c36f00cd027e27e806a80eb027c0d8406b894e0ff42b184c280cf4a8403381aa80d318cc405406791324d6202cd3b327522eaa028c6e304c500e634e86950671002e23981cf10350026165930a800f04d478b4005821a06a2001c373079100060058d6110de31f475e800100b203dc38b8d6c800301640008de900163584437841c8003000c6b48001001635844378c7d02b235bc6b2832323b5000e6b380090016358402c80b710de31f400381591aca4bb401c871f015e35cc00187730eda43943e88005010602146b5895f1aed00164378c7d00b2002c6b081591aca4bb40578d7301a6015488493b5028e35f48ff8d75085a00140704003801201640058d6110de31f40ac8d6525da00e438f80af1ae6014400180011ade0eec97984050485000e4378c7d015e35cc02c80b7016a001c1088003006603841ef8d74807300044378c7d00163584004805901a601548778039103605040e290df19e100260058d6100b221bc63e8259001100e6041808119e100060058d6100b221bc63e8001001335b407b8ebc800300044378c7d0012096403a8d67043235a2004c05901a621bc63e8055001635846b881cb001244243b6881b0e3e000405e80671ae6029c6b483110ee211ec03585e100d2038401c40a78002016405d8d531acd00260008d710016358402c80bb016e001c0418085001235ac6bb8d6704361bfc6b9807500ce1c7c87780a71aa635a2053c311048501d602c80bb10de31f412c824f1ad1019e02c886f18fa001c11080af25da037a000cd71000235a403380811ac602146bb80831ad6016405e8c1d264235bc2f986c7063e1a842a483ec80cf0c2c0058d610396016406980bb10de31f402a91090f9601ac0338d731ace4f1498d8d750bc2029a035c05901a621bc63e80551af24bb407d8d6520f635b2033c059016e02d40038c1d1ade0c7c1948d670432379201cc5931ae90006185800b1ac235c40e5805901a602f44378c7d02b2359497680f71ada096401c8d7323e635d421680fd0002002491a81f2807300e405784330db21c7c00490ef048501660338d7500d601642488de11af9016603580671aea018c02c8d6901ce21bc63e8221001635840e581cd037e35c46be8d6525ca35ac0a092f310f216cc8c9406b815235e403a80671aea039c02c8d69054e21bc63e82591f4e01ac6b9803908661b64663808505bd01ae0338d7507be019c6ba905500ea019c6ba886f18fa039c02c8d6904b23e9c249848b1afe35dc042841f0bc201ac16d8d70815f00e42198d988153199c0338d75023a02a46bb8d7f00ce35d4242822100c605c405792e51ad6183402c8d6900ea039c153886f18fa0964169871482e302a46bb808500ce35d4242807500c6039c02c8d69054e21bc63e82591f4e08840b88d1d00d615c20b8c0671aea04762f0857c80d701d407380591ad20a9c4378c7d04b23e9c003822100d61dc2057cd71090a08840e781c11afa359490185b50f56165a054c067209235d203acf111afe019c6ba806f8bee4c02033c0070442019c057807480cf001c11081710616373408e817100ce35c44378c7d01ce01646b48259054e01bc6bc80a91f4e1c2c11081cd037e35f46b28d6f1be651120a0c30b000e08840a08dcc82e304740378d7910de31f40738fa700b235a415382590152199c6bf870b085235cc12387730f6e051c1738d77199219f20a3c0070442050c74b411d800e088403ac14b00e902a62f38f1480eb01bc6bc8f1500ea17844378c7d01ce01646b48d6100de35e415382591f4e0884354847f02e210bc0078d1d09d235ec6b58d7d0b62121c2cb92e50f5501d66b080e700b235a4153886f18fa09647d380751afe179c23f8171076e05143b840759d1201be20580e700b235a4153886f18fa09647d3822119a201bc21684711afe01d46b5808b058a034402f8d610152221407ec05522121b648f7876d0006051412140a9839604746b8407580b235a44378c7d01ce09646688d7f081601bc00380751ae20b2c07e811d1ac248c40448d63039202a208ecc1d038a358c08dc661120d03f602c8d690426020c238886f18fa10b407382a704b23e9c02a8007044244248f7876d0486051474b407580b235a4109808308e221bc63e80e7054e09647d38055000e08846ee91090eda090c035c3111d2d019e0e580fc80b3039c7d3886f18fa015403a82a305920b041638d7f1ad635c404180671af211d40358d75085a359c10c841700b2178431f863b0de618346be8d7725ba33146f38d7280b321bc63e8d671ade016436d860880d7019c6bc8075019e15dc2ff8d73256a319a033c06722d635d2033c11b00ce34446b3406790de31f408d8075059235fc073806b1aca359c6b780670db616dc295411b80ea0b246bf82c11ad6020c1638d710546039c126811d1aee051c6b983d10235051e20d867c823b35fc6b5808307aa046e2f0847f1f4e21bc63e8055000e08846b392dd1ae610a420a87cb029644240e58d6080eb01840738fa710de31f402a8221183a01d46bc90fd1aee021408d8d7508ee0f543338d671ade35fc98d913b1aa60c9c18f8329055617842f98d711ac21a840e591090f961054433842f085235f46bd8d731be6) (ReplayFast.packedGroup 6 0x2ac566806104b2317c4dd8e1a850b018402f82851cf90bbe0558acd00c2017c0ae82ef04b250ac61e89bb8c663bdc37742ef82ba058c02f8023046249646e942319376017c73440ab959a4c4405582d1016e031c177805f00ba0054011823119ee39a44ddc15d1e4525a660a8e6502ba0b9a492c36f1c41246e1bb88ec91c714bc2254793a622031405b805f00ba008400a879291370bcc7364793840a226c09981250f262fa2180c6e30601236e2e2824685470a8c37348498b664ff2300cdd51c5613a47184037806e3a1a1eac3d50c022484a08811f001e018402f805d015e10649f084f7122a1ab49b182f311c60cdca4c896906ee246c49285e710910f563008921001e4c440f288db11c60f549ed48db80be018419b8377001e2b6c48a48bb89a62712300c06100be22ec30090b720ed231e4dd8f2891774c4406380c5146a0e94463860711760de498948bb801e018448d88db11752a8635f86dc946b009481d86a3018a02dc2908a350cc2502ca089289040928d681d85210d7a017c02e8021002a1c0c2d981371e2d280668f8d151a4927267948f031377179c799484d83fa21324dbc26f06cd06de02781b6936318c495492ac83b3044c96b81d91b91257e1af86a0882f0dac1c7930d082d253678c86db1e45252e47b91cd1dad24fea2883050d061a2488d492f87364a02483d2fb12074b3c30748e593ea27ac2b98a048b8702247bd43df87be170a31fc475055618fa45fc36d06c112d625a84b300650c366c6830d117e362a467c0431d4922fe22e8e9c917b17040eb85b8915b134482140098e0e16ec00485b8914b128433a48859896349a43cc36d04d645ca43ac565025a1462437c48f117d21b60458d0e90cf02048aa4861871e21561b58360908f452c1a0446581b6119241fc5670ac6272a416ca8b14f611e44cf481b8ac6518230cc69b0c321542408cc850001203e593850517052036a288304846f0b4411b4801964e2dc428d8bc88fb3160c9cf47d7914216423eac0bd019a08123e8c5c527291ade20786b70dda207441288290fa614cc9d890008f9f191438145a98a3652fa107c8150f7607c4859820f0b511f3612c82288f7304ac09289e68f67009c099479383d232ac64c47818b76074c3b8477585c619d23b9c171058e18023b8c4c5040a16ea272c565025a26dc272450d824a252a25ec4bd102a0fdc24d850d118a16bc0ca938e8edb4044987476b83de211a3b1c8fd09b50abe15982af1eb91d464dc81f113a11d060b792aa829304540a44439961610e239fd30d2119002607c80088c3f073c30f44858d6212122d2c0e50b491cf635994a68e730dcc720473783ae48ba39ac62f0f711cce2b2928e8d1f158493745f58d1e17d2397c0f31b211cb69a88c028b4300d42d044e7831e139a18cc62f06311c8e3788abc803f00ac00f447d8c6611f2131c1a504c51c7e31787628e2f1b7c8ea4715873a4082386c48d1d291b662b28ea8860f1acc18346d182ae2f8200fc017003d11f61b88bec843b11f410e46af8a2253c2355c36b20a11a9e2c694a28cfb0f7c789466586d64c8a0d4c5470351197e0998135009e4b1232dc04b0c830f84201461f856e4542300c6971a19039e0738cb3085e10ac2138d4081cf039c30084350862352a300cfe7086e34f2073c0e71fd117f67718fc08bef14842dc45f58d2a1a7412445f1858e095226fc1ef09bd17be58590028bb718cc33243178f520c5a279c56f09e5151634f86971eea15146d045d786d641c22d6c63305d20fb45f644f383de13ca2c9c8ab242644da2bfc52109ad15ee290814b0216045c26b4577a6ae1dbc26b457186e624bc0a0433986720cec91282ac8013122400445498b8a41349ca45439b3e079a299c5c50bd5039e0738ff6862b0c548f044eb8b06523208ec3710239139609685650339130e7c58dc104ea3e6a242c5c90c6e17b223ec51f0a16145c5ad447b940253c45af8509172511e60a2824c88ef09bc115446f809e134c8378136888b5274455441d86760cf416380b088333b5473981591a11105e1c7832986523dd220ac77704b5104e416893482d7214437388230f4605aa208c81f0f3605ae4d885d880af015c02a816a820318dc080440b895a1672202d08500050fb611782330c6645221f5c563202d0f56285891487a3078c38083d1092a060c2cc43d186de06d21c2c125025626ea19ac5f90d9d0ca61e383c5114a1c12189cd4108ae34fa186cd8d1d190b9e63d8e6685bf09d478642dba4764152169c0bb243908a61fe8228858b049464a42c181d6028215fcaa10da10aee3228d3a8563120c22542a7836a011c0d942a38cfe175a147c733176e0d82034c37100d10a06086818a84cb011c8e44263821a07440c5424d824a059c897935a849348ec20f424792060c22121cec319c2096475f42379872176211ac58f0447078c3d54221871e2de210dc6430b590866324920a8427530c10986ad0d5e2bbc353839b0e09084e10994c2842b32044a242138d5a1aac3258bbc842300bc00e8132841704ac09289dc83e70234246930483db15ac40041cb8dda0f120e2ce851c5a055469741a983ba2b2a0c0cf97030237540b18cbe830305740ab8ca082e31a5c34f833a828f2ac4313414186e64a9a08ec2e9078903f66ae8d5f0de634e2073ccb30866)))) (q (q (ReplayFast.packedGroup 6 0x18e031809f0bb61a941b786a6924324845c1c53d11e9248629e892113ae2734356850b24ed248604f86a506de2ad427b8b830d8a301c5c48bc702f624825c1cadd0a162b4a490c92107e328d41f8447983d6141423c4b6b903a20c4a3b400980121c0a28ec9d70a3a27423b2c7650cbd2b5e5b58ad703d22f525bfc5670abe27420fbc1fd03ee40fc0078183157d03260648b7f1d9e057472b4b7f81923382276cb7f09da115c22a8dba89db3ed422e8dbc802b0054276845508ba323a5bfcdbf1f8e11647db4b69854a3d725b1c5890e0d2d7e8ce85c084f70dbc17c839b17e609ec7a84ac9a96e2b52489c56b215d23fe5bd850b16d1216e256888a905b20f410740b78d7602da357c04b0805027e04f838f162a216c35e88f906864a043578ad129062d8a357c09f06d60e3c58a885b213a3b5c48982210d7a4a0447f88f906862f1c35189c1045e1aac0ee8909118a0f240f28acd0d5e1494732882c93831a8c14f49138b120bb47e48b5a91ff0e3c58a836b159207dc3898dc68a2f162c38442ed85da145a42dc85b013d0b9617682e503f62d6c4e080d090b70e3c3d586088a2f23145ad89c0861f0e3c1878f74889f275c27e89cc80c3160c030409f813e14f47ac816a813f216c28b84f70d7a2f1c351809f1226113c1b791f507e1216e04f835516c9145e04f8b1711fe2d7c28b86bd1eb2216c10748ff8a2e1a8c55a844f813e28ec4e5844f16c6171c5bf858309d64e7ca24863516c223fc5684b7f813e272c2278b6314762c5c35e8ff516ba440c2218b7f151208bc04882d11b523c7c07680a096ff027c1b6860716c222aca3f881d29061a243ff8ad1175e4062227cb170c3a113c3038a8916c228ec2e28b05812208da28bc09f16ca2c1442c851710b714f47ac883c8a2f027c5b28b0510b62164489853d107a0c0441f851716b92c1680590c715a22c145b04b798a7a52024d8c351018d113e322826b018e523204fc09f1eb2113c29e884b10421fb44558607136121b68f6862f0481003e007886c8b87003c2e14417801e105a004c00f00111996007866491f3003c47c4571801e15c2194c00f065107ce00781f2880b003c2024219801e086237fc00f0dfd165600785948ecf003c3b347eb801e1faa2f1c00f0bc50b8600782e096eb003c8114b5b801e40525abc00f16e92d3e0078bf48c2b003c30a4a07801e281a403c00f100d2ce60078b3895eb003c57a4ac9801e2b22593c00f25212c4e00793229617003c8d44afd801e4612574c00f260d2b6e0078e18959b003c92e4acb801e4a6a55ec00f253928d600792669377003c82248c5801e4212068c00f01a100ce00780328cf7003c80445018c8a09ac55e41a98c8a426c135869d0d2a488482e81a90e05113e04f84fb1eb219ea187d4010e090afe2b28500813f0afc04f812d0aca1af41fe88c5073651243d592810b0626ec22784a7061e1322462c12d0aca1af429e92ef09ee231215fc09f057e158c4e68501825628d2227cb770a022e12187d29f24350afe35e86a306de1bbc55a84f727420e6c977409f857e2c8458c844f061e027a55ec0c70e052ad61b792cb0d4f42c401e42bf857e0dbc9b585170ac61a9c5bd812b095214f4407911a8d4f158c6fc4517801e160c3a486a7100d0afe2b1853d10d6212c3ae87f110b60afc40789d7024e07a4264819d094a12a40b7871916f50afe2b1851707fa0afa558c583289128d67838d48938b07a41d849bb96de14045b443f1801e0fc2233c5830e32119c2a74907a092181233dc3fd0a7a212c99387ed0cf649dc48349b196fe39745b64961a3060ef2490c00f0d8a1c1c1d18806813f027c58c461d8c8a160c1de861d23621a5c18c835d0e31241e5c18e5d16e122862e282f3293e42b2063d221018e0c62230c62f0b961c7c4509033089600c4230450187fa110c28094eb120d24561b689b0921f18bc405489d8c5e4a22424c0a3270e011c26d482f90924b0229ec6830cfe14f2407c3fd16c9200632287090e061a5c346854d06a642c230ec5830d361a542a5861d07791f0e6fd86910c3636223c9c6db1e2d1da625a86a08ba312b4a5b85510312197a25ac00f237d0ef62c1870280d751e494f806a862706a431240c78ba220ba031c80f100101867ba868d0d2e0e3c384836b1b2a1f0c2a5405f8b0616ea02ed0bb0b5d00960078d89254209a425a4023877a3672010cb13029500561898c8a801f0094011801500421da4007813306e647b406382010cda1702007c00f018e4e9c26e400f801e017448a84ff121d017600a80230ed2018c0108137018e0d0c01293e300be01745f48793040222746ef806127d9031e03186db0ed1018e03180c70049018e01287690a42018a3c9c02300be01740c083c317d11da61aa89208c033f0c7b685e71fa10f561b9876885df3b1479885a31e590a16337922a8487339469985a31a5d08c685880ac80c3018402e82279c02326c12c8e04818f008c00a805f00ba060401080c7015d02de0a282f3044d018e77c800f122a008c05b806300be01740108015026e0094a088181025608048dd8600818f0804099402387aa44d401140c5aa06388a055c0c90485008e01280c7018a02ac01182910ce625842e0402380ba008c60780ab25961e4a011cacd00460bbc1428155137608c492c8e229377) (ReplayFast.packedGroup 6 0x14061358cef0a01347e69b80028ff71aec3fd465d8c5e4c921cac3950cb90a6631980bb05c60b0c14c4d1d8ace15644fd4d15a39a053c0e9871292c70ff44b147fb8ff6535a553c091154d343e9398ba889f32f4c5f884f917693436506856117e1342e84f937c99e3159c504480f87f2203a54ec48f0e05279654e809113c933be34a831884cb0cfc13285c082fb16340be48119022380a32cc44b076a1962675c5670a91333e66783628cf319e49ee4c8383d2067202ec1f100b9305636f86e317d507d66778ee11e023b6c77d8ef5190610a40fa430d86c230541d2401598d200540aa830c982b0d840ed836685cf0b9c0aa8c1499cb074c2bb4181829a0602259c183096611242a84cdf819e4d3a2f5c5c50bd604ec2ec43178d6a1bdc18b887c8a6704ec2994ba58dbe1b8c5d24c49a49e312232cc6590e1118b6245862c99bb12343144cd98c360d9a66bd4b50a9922164428e7e8ce319c42e04c6b812209fa634cc6918d638e2666cccd1481334688194e5246d319e6338a28999f383419b4ccd8ade291a659ccb31a11332682b90f8998f3db40ae8e72998b3df47bc84251efd32f600e841e99673d9c2168f6a995f189c314808d0969328e89592e30791325678494211a09323e6828f53085a3d2a062cc8f04b20312647ce1b02aa39ea646c3ff01cd17ee794842d1e590b6e2fd82da99173e8c12c8f7908523df2642c0bb0196081a481c90326a930e621a842f1e7917f62fe8c39289a34ba63ed20326025232633c14514b9312e0368168987f287c0a28a48987b1acc7d24c39a82a109469447778eee097260fd0d919dd2e5e2af85590ace27d258ec4ad13f20f842a849f38ac62c722e4c5c90c6e24d24a8d34d12a11d067d0874113e5151e2a381dd21d927e62568b971921218e1f9811f09b9217e3cd94888da71b4c43187c110be1dec168913704ba057c4fc4c1d80f201c49ce9360951b34dc12a86cf1519303e1698acc96cf018c5b34075829e4b5c89280b903a601d20bcc14d029e04540bc43e987d213520c2c02703091a9e1cc86a6804b4dec012484d86e2213233bc6772965070e07281c2915b0f8c456473781f21cda0a4c32d02911efe2b287be980f1b8493f40e18686038238ac6df22c90ebe2b083ae8663077c19846a981961c52231c3f708c50ad6370933281c7038c6f841f5856a1aa20e1c1c303e9300e2b1855f14992fd60a691250962135a5f0c11f25852c4e2b38559132529de2b18be08bc71b7c53b450f85e6132a083c50f020d06161b6802f0032178c5898267030a03425f6c0db0a9d2f862b389e097b3157c2b18ae497ab0d2c1e249af8ace26ba5e4c563227926be2af89ae95bb158c56e4bbd87fa20325dbce6f06cd2ebe0488dac9583159c4cb429995820a62265c565025a132a5c9d1a50b7905061a5814097070de45234b63826a0002590d09316123e3a58ec55915c52c2e10080ac8e7b032c7c645bf8faa16fa329d3c7240a1c0a170c2e104060dc41e443a18742194c9dd471d8abe1c7439e4add8ace263a53bc6e114ed051e990814688b7383422d4ad7817643c2560d1e3053920be3628b81190220ba1d1c6c507462d8a0b8c17101612a4605c94688b5b0dc42d6421585f20e246188979244a08524e8c6a5095a1a824d9c397073203424cfc727161525f674281591a5d252e17c8d4f01be0ab2490d27101a1242624f80d08e4f1c9c26b4315895a0c52483c1e301a123fe9cb84951a75216617c8389249630c2417c2f9073651241a085891c1a052c1b4802d27ad20b617c836f17120e6c3ebce0d06811d461cd8924862b1a9418a400b8552002a22dc10b08b50cf6085833c8d57159c4cf4661905e355232bc8f71d0d14b60a2852c8cab0804001457184024d442b88976889f113c4e542318caa195c068409f920e4952031c09f00c608c41b5838f213a198440542218d7a08841d9838f25023dd4187903f03ba1c4c35543b38d4a148481d851d07660f045ec909c8a3b40ec8f691f5212e4e82118c0630d7a027c5e38231073651243d592810a3a150c35382f907361af43528f51095a41dc840814b0682079c19d46a785f207840ee82ad0681150e17c839b0d7a1a942908589207615ec1a08543055914769d0928a8463147403186bd013e08bc9778521129614ac1188209068a3b143a881ef15ad147604f82ed8d4a2472118cac113722c6423c8b1c80c7027c35280630a3a0dac1c786a705da08c418986ab17161ab4a418adc8d5b0e3c1b586c5272e1ab469d43138c8a18bc94091b10d321a5418983628a3b018c04f86a506d60e3c35382ed0a56147436293971a7630c4356c90912f11476031809f071e1eac35382ed0a562dfc5c1851c85db0e3c58a836b0d4a1bbc03090b10d561ab417691190ec740340c582810ec51ab61c7836b0b122464384924707911a9e04f806900c5147629e897d15b108c63528230846b4e7c11a87d68a1718742c1846480c7018c2b3809f00c61a9448e850b16422a440f4812506121e843ae8d8e8a17147458c850b0d5a26ca28ec53d03d220f48b2885906ee403ca3687ab16d9018e031851d16fe147404f852b8d4a176c118c36f04611476031851d06aa275a28ec09f0d4a216c55a855911fd018e490806313721474104875113a21a9c36283490a563baa353c53d1059)) (q (ReplayFast.packedGroup 6 0x272a136cc7f1929040e0c981030102016c23f82ab01661d3c47181728477121c483421985ce20420fec01b245907064dd808707a1061e297858e82b300e40564059826a2e643dc8e2e80730d540ac897904da30c41b583890c5e00e431082f9057607f402c8973045e03840e08187101604d42868e128383314c37741878c160c2c0e0818683fb31d41b58899180a231469f41c1856e12048b486f30f69061e62c86ee82b301644bc80390c4625cc3178c3107120dac07080bd019a1cd4223862d244a062c1e18019206e056202cc979007218843118973045e0aec317826d04de097c17c8c7518620e241b580e10c160e9c185898502f624340c3846d0e6a122c2468483059a0d546ac8c1500b207f411d81c11eb63d5c10c8ed284773b1c79d8f370433168c80e8ab283830adc10c88410f620e0430f81c11da1086615b863d0c761bcc2f08f4d177e179c78541fda62e313c9344187880a07f4068403985f231d46188389007205ec0c386470432231439c418786d625e413782f90e3e2efc1c485c90c5e189434a823a80730dac4bc826f05f21c7c5df8389030e1a5411d8038830f0dac4bc826f05f21c7c5df8973045e0aec317826d18ea30c41c480e10c4a18d432385eb030e202c46280d10792358c078813506aa14346178e011936381412c83b08bd70dac4bc826f05f21c7c5df862f18620e249128feb06810566117880b026a0d542868dcf1bea056464d45d98476343a2e4c38906d60be466744ef826219ea1d8ca6d14f21c7452e426984d202b2130c573032d08f60a2934b0dca1ea42b487bd1101083e2ae812b0a224764107423b86d608de17c8d4b0fad065e5b8806316e6325c5b685c5032e2dbc31b8a3d0bb22dac48185eb103a209c12f84ef10521f043be87a30f9217242f690f515a608f411d897904c22c64168830904ba057c1d8419791d228f43518c35163218bc0cb891d1515065e5b88b6d0b8a14f42c9823702d6065ca4989cc986b23a431787e096e3181c474c35516e11bfe64788e9086e10ac67f42c999ee3c742178f22843f1b7c3dc8c3482331a8410f81190dfd079e16485f903cd22c60dc81b5021a22c26c8cf9d1ee6096469c4cd38bb608ba44ec6a5113932de6968d330a6a334a65ac8990b311efe1fe87be995722d496e4c99829a053c00c80b9206d31fe6c88c7f19fe138c65b4c7f98fe0964a1d4be983aa075c76b493782c650b40ae8dd08da32fa465589370da2058465a4937995624dc64c4653a476194a6c8cf1d09c639a23b3c14d29d200640178d9084f30b4413c466b8cd61d9a6e5d251288d372682d8aec8b7f480c210857d0b7d07d664a81f4854318cc1504dc7917234dc14b4a57944a051452b42a180e20a8403c450380f203d42814dc1817648626dfc0e70dae0922367c5f10d9e42726dec23f028a374225dc421083e02f425d4af58cfa107a19ec21102662bd419e4dbb883e3f0a5eacbd51e4d0bf617e908a91e71a5c4794db79c5a38a42128e2a8d0315f421093010d011da62b48768977f4c845df83608c0b18141e34daf84224f226d6c56316c9244e37189129a8f1b046a34d67970e2f3c8358bb092ff04944bf49eb83d227aa06fc2f901be0d8a441c36d17111be613590a3075e0ddc44186f88e8313dc3a041a3a112068a591ca0d025a2ed242ccbb1025a2822316cd670d8e2162302d18107890cde0318b2286530dc419441718d821a8c0b883368463172c11880d10c5a18126d4c6df284519f6108867c9b3b04944d34d9b804242040a540e185f20e240708c309b331bb41e647698e4642aa097c12f0ed106de09881b709b535962af8bee91e71a6c34f88f299af38346b28cd69b2b158c4b145ef87f217bc3e84d91880613626c6c2f92145362e2af8563152d353e3628d4e9af30ff46bc4d8985f20e6c8514cd7895a335a484c0fb1211360e2b289909aff158c5944d4f8736353a687c3891a9d041e0838d0e953b41548fc84911ab107ce0f98a9c9afb124424987089aeb35d463b4cd980623fca330c661030612cc56a8131164e3362186c26b061935ee1a5811c9ac707ec6b1476d91561db440e447785fe11da264c3fd0991106e048938a813f18bc20d88b9013d35e61fc8b609253135c2e9c7271252135223bc5d308ed2486044892083ef12540fb451d8d461472230c64308c112f62b184bc85c302d417040e581ca3922356c6ad186120b6362882c846b18bc11a4023857a008a6bbc18d04151d963b292c09aeb10a463946798d4a173a33bc6770cf244a23e3d3870f8e0b048bb80a125862e4a6b9c66f12192d9e1fe83f916cd328e00d8ca297ab33e42148f2890e70dcc5ea4843908621ca5c0c36f170124be362892e9ae30fc44034d6fa286452c2dd47d785f21f5c1b14d6d83122c726b5cc7f19fd359e4bc8c312642359a6b4c2f906d60e244bc8c81199d359e9128336928b1544432854c83b332040ec89449acb0784648432987261b1419442a181e60a82189c36b071e0c4a6b1c203043135862b384689abf306c5a1483b8ace20ea6a5d321298d283e2828a0e9a83199c0734d3f914a034269ec087192a39942f441f5931607d2692ca67155d08ae350822b0cf52386022903d11c133be24484870e11286e4cd80911435027e32286c30b96027a13cc2791d4241a25b5cb6b26a9) (q (ReplayFast.packedGroup 6 0x3dac2d18ed5017202ec05e8acd097900361d78f6b001a36cc147c47f05170ebc7b5845d1eca0f848bf8f02850f117443783e11ec903967af80f31a1203dc76a80b906f500360068f671ede0a2c7b483af1ed63dbc22a8f651ed202140758ed501da3d7c02d83af1ed6101414380e51eb90a1e02582871e050a2e1d78f6b08e61014069849d01d603a402d83af1ed611cc06987e50fc61f2c24080ed1ebe03a468483af1ed602f462d82a905560a947b18f711eba18842268931079e494414588530dfa1784147400d88da00347b483e70916342407984e51ebd122e0068f690a763d7c07b8ed50916057c70a453b87ce139615582a51ee221bc7ae448b80ca02e4245400d875e3dac0068f5f01da12f622b8db2891742d420c400d875e3dac1558f71001a4e0a236c3af1ed63dbc239846d1b6603a407680eb1ebe122c6848055075e3dac23980d30fc6120643384810831122e20283af19823daa243c86709033834759447f88ae3da2236c3af1ed6115c8248f68880b101405e846d23e63d92236c3af1ed610cc68480e908d711746d9440b88aa3da2202c3af1ed632cc7b380e9084a36cc2028f6487a701141d783d31ed5101602283d388ae19047b443d18832057c8a68e14875f03e407a837d8172342476a837b8832057c85a8e14862b3b54684841902be1dbc70a4313a42622aa17ac6c5108e3b5a15ac2b506260bd46018b9d28d60c545ec827986de0be40c1892506ce0ddc12f8278862b0ad418982f518060b445ce946b291247dc3cf83770f160dbc0c18b4706c90c4e1aa946b06e60c4c8f68e9a862718bc15a8273015a51aa15ac2b506aa3a6a17bc18312290bd62af8d7e85ab078430142b59b164b34a35420f805e23f4961844a833b0d2c3024141824a263a047c2f927aa220c956837728ce31b201dc20f033a0ad45f7803b14120b545d88565041e05045a8885905ea2fdc6c48b0d0c2e3fec3d082cd0eba21e4047913285eb0b5401d885902822d445048bef03de2ec42b2820f0dc231b47bb84e506ee2c340b793d4856b2fec36f8141041e2d4401d8a0919e20bd45f781ef0c661b9c63687170ebe0ddc58693d505f236340b783af17ee1a3c12f8eaf056a115c37990ae85eb067410742d58d4a2474107ca71156e00ec504814116a20b444e28ab702822d44168803b14121eec3c38c6a8077083c5fd86df007635940b5420f85aa18bc944803b17de14ac5d8814116a21a3410742d580762fbc2958bb11db22fda151c4f7156909fe1cd86c5170220b49408c8080770a8c1898be30ab209fc5fd82a306262f8ca6886e302822d4443487ff06de0ddc1bc8b0d05f20d8c0b7836106fa0dec29d853f0de615d40a08b510dce1e8c3c7825f12ea0edc15a8bf704d62adc80e827d06060c2416a803b0d0e0bd417b90eb07a6474a13fc2a306262f8c371836f179e12ac13f8315171251240b785691b890c561518b0d06262f8c13f8a0a86270ddc0a08b5111da249434f8b0d11160de45fd42a386262f8c151814116a20c5436f86e117f618745fb4315a2ca1b9c0f287a31ab64ff2189c2a30dc61b9c42587a310420c0c34383150bb90a8e151855917c50a8e13f8bfb0ac60a8c5d8840b10f90a8e2ac856317c62ec43b48d5484ff15642b18be310b62ec20cec63302822d440ce837704fe18d41b6880b17620a8c5fd8379161a363417c8bf706c2097c2b182b4854718cc1b6819d06ee3fb45e7863306da202c5d884a704fe19145fb85690b0640ac5f1419d84fe0bb45d8831314121594151819d0c8a1c04a248bf7161a04b43708f76833b2fec176819c86270db431982a305da25ec9548313033a2fea189c70117e62af2151c2ed17620a8c504827f0c6a04b4a2c830910f61e7c411935517ee19145fd87230ded0a8e1ba827f0282420c1a78c6484ff18cc1b6827f093e0a8c33a427f8c660db413f82a385221bba13fc63306da202c5d8897b0cea229424c8b870ac60fdc0ce8bfb1ace1fbc3f987dd0f4611ac047829d04ce0344a4483a31619067636f8bb10ac6212c3f68d66828325ec13f82e90c660c4c0ce868b02822fbc452849f0c290506189827f170e0504504838f17f61b7c25e82a2833b0c4c31a819d161a0e3c5fd86b506ee30ea189c27f033a35ea0c2c18501a2062c1338abe854701a45d841a38ac204949ae81eb034509fe151827f0dbe1b845fd831317ed0a8e0a08a0904fe2fbc2b0904b033a5224586427f828228240ce8b0d05e60a8c5fb86e107a20a8c5fb85c7156e05045048cf1012209fc5f184431e6a0c561fc8b8684ff2adc0a08a0901220a8c5fb85c7033a2c3417984ad179e212486580610f121b247c9827f08ca0c5416688f7028a31ea1e8cbb110b2159485342a386d6067458682f30282243c504856717622164661880c81cb0a940724141979e067458682f3054652243cc87a526960ddc0a042a387a235940ce8b0d198652243cf87a310460a8a1e8c3d11aca06745868bdf17ed0f463528373216106761c48c3107a21a34202819d20f219bc32a419d82de28246788125033a111e9688758833b06740d081e501221c4c55b440580720f445e786c517f61a34618816f17de1014504856103d625fc5074405853e02b21e8c97907124c842ec43b197062872173cc8d00c50aee7bf8fa904b2355a15bc12b024a) (ReplayFast.packedGroup 6 0x34a08dc0610a1604d206dcf07098d018655885830c3a0184351907309d63b5c08d846680c3036c15581d500c218741aa93530b0619441658abd16b62b6c07883490a162fb412a800b0a1a383412c40db8c3a160c06d83bc855718742c1870701b71a5c06d854a854f0d5428642a5834e303a12cce1f1942375412c8c66853b539ca6b429b8dbe4f72149c4dd164202b2084d07707360be4084811705e90a3e2b18f9f253e1f42145c77f239a0f22143c6690e110986096893e840f0c840a641df8ac64d24a1283f7032d073e5bd8261171d07362c483a1146907267668f308387095499094bc837726cca5e41af8dea1cc424241958dd61a4c1b34193866602c20bcd12529d205e209fc373053a0d7409f4191a70235220c7c50d16c505d60da82a71c8905ce03888b082930dac133838b06c904ce4f8840f13ad046666a8cdb15f9044633791ec820f041c27c410f9a6a09647cd4103a15234d207fc0ff0d46040c48e8a96820b0ddc3eb4103856a040c33b8baa820703ac594810301c22b92081d4890f3e208c30388ab174d03ae07580ff86aa2eaa075c0ff01d62b9415a88f481ff1a8c33f86e1175218bc9448a4d160a277a075ca4d01d62ea44978bad0dbe0b4417c82b50a6220f480e83770f76097c4e2836106de277a075c60b04e602b44ef86e1056a2934168829b138903a645580e3904e1e8c181868302d5035621a84371e3640c479040d39596026e2c183bd05961c1a049c5b515d9016e43880e30f2101062978452801b1254068400b801a3b540208d0900b6003476a800b01363dac2db809319ce081a049c18d01a636cc0208d09006a035402a807f01363dac0068ed50cce19cc7b88f5f055603a404987250e561e5c16e83a722161cdc0dd8c271edd03a6139822f1e05039609a813302221352069c00d1daa03fc04d8f6b001a3b5400580711a12034c10385b71eda331c0b180eb1c29034e0388d09001a3b540e98e7302aa03a204dc00b0206003476a80d301360812069c0d300e203947b3800d1daa074c73981d71ede13a424c8cb3032d026e082810301a6003476a81fb194a342408790db0136385400c8155029639ca087cc5b01a60a4c781410581a601c40068ed50016040c10381d31ce6075410480d31a12055470a811d21b5040e069800d1daa03fe0d7800b18b61bbc8a98f0281cb034c03880e481d7011c8a040e9867e3852072cd0901ca3d94824840a81cb034c0068ed518b60cfc70a81551ce6074c0b9814f11e6414c86940d39e0611ac7b284bd1ed20f848bf40c1821622ea02dcf6d198e058c8a18e14801b00346848041801601e2006c00d00ca07940b28f6d054a057c70a84190216010402d80c1026a134c6488f65026608440238db308b211747b482b11ed503060ef88a680b701940f2837a808301940f28e0d0831003603281e502be385420c82f92249002e05a80b9001a1a640058ed5008236cc0748d0900b606340af83151c2a011c19e405b8082040c6d94041875e0a3c7b5400b817202ec05e8acd1b66002c1d78f6b08ba115c7b293bf1ed1002e1d78f6b0a5e002c0208eb300b636cc0c98e1501a6013c06040d3801a14bc00580411d66016c6d981931c2a043c07f8c9123d1016e07f800d0a5e01046488eb3001606340758ed5031e38540878cba8083003405c82f9008236cc07480eb06290106072800d001606341af8f5d01060d6c7b182af01fe3dbc0e782cd00b634240788ed5032a010470a405b875e3dac07f8f6f08e6003434e86990d3e101462d8065006a3b7422b8b431ed2117408c8f6480170ebc7b580ff1ede11cc006840501a6040c6d9807f020a3b5407880f71a123d7c02a8035029205cc73981c302ea3acc02d819101263d8c0058724838700d402a807f0e9a1d3c390872901661684167809283230d6c0064173822a45120a4c0ff1ede00340e481cd039e3acc7398f63065a4b5a082c00d03ca04147b181491ce6054c70a939d0831041607f8f6f075e3dac0f2800d017204140e183a91ebe03cc20c81150295041607f8f6f075e3dac202884282070ebc7b580ff1ede11cc00680d301d203b40758d091ebe3b5402a810302923d8c1d482a90386121c3b0410381d603a420c40ff820603fa020c04120cd040e08182871ec9040e0818d0901d20f4c6d9410380ca03fe1be800d0d3a1a6405c8c5b01e2342407f8f65004239cc66381550b663854269852481ff02f405d80b9159a040a02dc00d0d3a1a6434f8c5b04ea257c7ae400d801a342402d8f6d198e058c70a80b9216900361d78f6b01d236cc00680c188ba3d92006c00d07be3d9a006c0e91b6603c476a805b1eda00341d78f6b050e3d9422b8f6907c20ed4060852f1d6606440de828b02e603fc082914b1ce50a2e3a987e70b490a1e0748103820636ca02dc2db1b66016c7b28103875e11747b5405b879e03c476a80f31ebe0b6c6d9807f075e3dac1458f6708e2016c00680d3017a011422b8f6907c20ed406084010a5e3acc26981bd1c2a139c081874f1ee202cc1438b68879f003416d8db3075e3dac22b8f6908ba3d9443280b5017a02ec1e78ed515d219748d943cf83ca0a9216dc00d01d203ac152ced507a23422145c00d017a316c16d9202801b003405c80bb017a0ebc7b58f6f0b463b545668db3054a0a2c7b442a5875e))))) (q (q (q (ReplayFast.packedGroup 6 0xac414e87fd07b61c6c9a5831b0566085c00990e50b8a0912226c989028a2fd46ef424d800642f4149844d049a2b746a487f30f460ca4184428ba17a05343bf828b08b509361948135131e30fc50f824d1bbe07940a6814f08b600648b1444d8006106628480dc80eb053468a801900e90a5614a9160800710641b98003217a288417986a3216251fc52d4419832e000c85e8a210c0e29644c8812526b61e7c41187d08007181c00143bd877a08ba1efc6d107860f7a145c14d051600644ff4227844e094c12a830d00362b5a202c001045e383c22e8e08866b049409589a884b30ba41174161883e434c9e44157a00e345c19a4003832e101400190bd00da1064229823f04b24f2c03c84bb1932443c05d80f104aa33140b081571cb109660a090bd04b21134689816102ae338c3bf8cb888a704944d5444da00e345c42a4419888a1012205c1eb0b5110160cb90bd09822bca200d3cb273a1372001d0bd0006181c57984c1032d0fbe2b18bbc87cf32540b0822687bf0df464a43d18be2347a1dccc8924721a2a149c3730d4642c496691f5212602b2001c5e10526007403b83730d4642c49668b0b00050a4e2f08197083e0dcc35190b1183a4b341dc83ff29420a4a1dcd1f501cd000e1b991ed0cde4b3411790bd02f2000c0a090bd077217c4055418d82820eec1dc8c951a424bac87086d083030dcc85e8201212606cc88792d70da105060c686dd0d2e05040c084d508f50f261178e10877f348497541cb9fee3ffc2f38f7e82833cbc69081411c5e01340c686dd0d2e4f320c6c14107e63bca0c0c6dd0d2e06042b88928830327042b88135045e381c0a0c18102822a84162857108f60ffc6bc8fb882830efc36e8699154242f409581410302063452441818dba047c34b90bd0301050636e811f0d2e42f40c08140831b08fc1e4800a8283072c0c6812b077e1b7434c8aa1217a0f24005823f02810f2680383358be221520e5c12b0dba047c34b8aa1217a0f441e483df066a401c2f882531a6e0f4c00d802d0796072c1b88d19195e135c4d089e30c6e130a1efc3d1079204ac1df86dd023e1a5c550903b217a002c11f898f0afe4b04465858f13de14147e743c982560efc36e811f0d2e2a8485e83730ae2135c07f856f07a6002c11f8c3f0a0a0f221e8c12b077e1b7408f869720760f7c2b884d701fe294c28283d087bf04ac36e811f0d2e40ec26b89e687a717c469b83c487a32a8485e823f00160f3e6888f2e8793195c7e743bf823e1b7434b90bd077e060626c88fd279606021dfd0bd02562b445508ae715c217bc07f8571024a26a21dec071008616b21dacd11083e0ba46458ccb1aba13a46a643b18cfa41521d7c673052d0c7e27b831e86ff15ac4fe42b1896e0a7429b82b0857b2d6c0688705057a19d21bec227126e50ba1bdc1a502690d7e7678ce102c637d21adc06d14c10d26319822e86873e8c50042a5854a069c3ea433d8dbe0cb2189c31320d1039607284dc8667336420f431f83060c7a196c55f02d50ca6095814086430efc338413b84225282004c32116261564460813b0a421af40048589076635c41d092ee82770c842ac8a691626295409d889d14c904ee2ac860714c6037461e813b0fa10c8629084ad12524d3419084ad0a424b140c1894486434a2c1b78660863f2c749624315932e289c2878a4e854b0744152430d9a22371a17ac0391ad10b862b184c885bb1564a7e42db8d4a4162103c115040d024e07c80928597155c7c342bf92a20ad2158c6e30ff50abe0858d6e8533022c69e423d8cb211420fbc20103ed085618f8d4a832302e417040df8072085206ec063032e037c50e86bb028a0bcc29e8a47047a28ec0958563094e352427f83ef03221fa43a187a70fee15e4388816702d24d2c18d84f101ba0dfc2f2870a847b291c14c82b1057e037c50e82f3032e14841578a2d076208f215fc0df143a065c1588a4100c6291c847852b1475037e14c80e101be0e6c523839707320ddc17c86c105620dbc0cb853d23da21dc51f818324220afc56a8c2b14750afe158818305321a8c928861b28ca2fb206fc2990d820ac41b780df059608da158c2bf00c6065c6668a41056228b44c6853d0a0a1daa15fc2bf14760a6429082db0ba2499216dc98d147e156c4c68125059f14f428c42bf832e0afc4c642b1931a0a641588a3b0aca065c44d82da85630b3c4c682990972065c15882db81c22872167c299217a28744c6935d0f321e7c411853d0c0e290c2e2949f094a486c1f984d504510b2e3038298856328ec14c852108f2290214cc3551489076e15892cb06da076c14c90a2856309ac349895b03b50abe2908977212608041b986a324d205d40c1817b22f50aae4468b06854344441504259877617c46718d1302c2056c64e9147197107ce1a1832883b70db418640d38bf633e204dd4cf0fad018616884110eed017e3ec805f00c2199c7de405f8b060ef434b854b291a01847de80d30136017c294861d124d046e55389f081a7160c241848912c1026e2c1880101a601847de811b077a122404d846682373ef42c186970a960844a23409b80c2160c383809b0235034e3a480611f7a0ef4244809b0b061c1c069811b83b62482069c0611f7a0ef4244861d08cd01869a9858300c2046c0ff81a50e32153c34b809b03e6) (ReplayFast.packedGroup 6 0x35243f987a301c22c0447740a380d225ac070894f01460dcc06b855b1151028e4a791ed0ab200fa034c0a300d2038435180c509720ad401f907901ae03b445988a3211e225a076c08100fe07ac093819b0eb21fb420481a311d5035e040807f11e2375c45440c581c20dac06280ff11e2335c405893d007e051406b85671151035e040807f0106060c56a8e53051a3602062c0e106d61a8c062923d1015031603f82b511ce00fc0d19079113d01a60628069115e0dcc0518081010a02b40c18149109a0a7c5f68693188e22642468594818b01a4457896b0966157c01f818306e601f4040808500fe020c93486910d26310c6238c21091a091443780ed01de19d2034c96b0ac2028c4c386df010201fc03488df0dce21ac36c875f0fbe24cc0d080d717c101a605189870dbe02ac03489328157020403f86d88147028c05580c481af0fcc042883a818b0dac1c7854512920314457818303561d24950817d06ca1c1400781f70c42175a062c08100fe158401f880b126604b49e88732815748f43f040a380fa020403f896b014622a405588d903e623c405bc5671bad02ae05188a900fe020c0928bfe81471a8c1b9886c80cf0dbc25684b30306019c04ec1b7164d01d600b87b2802b047c26b40139f2a3ebc1d48ee6801b075c00640038c0e000c00982d718364fca001c013077a000c0868015024242f464c82891ce24e7403c8c1b1e962a4427481fa802700541ff8015021a004c00190bd00ea027423d8dc119ce095405180ab1a4208bc99892eb05d21b440c680c501262dd46c8909d01fa332c68983b506222b7a055d0bd0006043403a809d0afa370412a80130ce609b2051c141002a004c96f8cd907bd0276673814e80eb00540a090bd0d4602748928207029a01d468a8dbf0032028c15b8404813b043400a847b002642f4351809d1a2234841178cd904b24bac1dc82bb01ce04a436880c5052a324c22e8d42813b043400a847b056a39c47a08d0516ce05547fc40158282005405584d509ba12bc098809d07760694332409d8c0e00541b986a32162027400a80ab09aa13740988373267e1fac85e83d127b2043413440aba17a02ac45a80b68157181c9e5809d002a42f4001837302f2004c8698d7304d9027666980158156005402193cb01c900560558cab217a04340558daf026e1d9442e87670da2415c04e90f908960052055c0ab0286050409b8765021a004c85e80d709b253a40ab83df0da232140c04157821a000c038910f05124e9409281571e85035e9ce80d7217a449406440d783fa084485e9125021a035a0abc8e50ade0dfa055d0bd0156055c9e5813b17ea004c1ef814082af22d489540ab8156181c85e8157028102ae10b93cb021a004c00190bd02ea02aa10bd0bd17e905d63bf905723e609b20a1c1370d7a3dd209bc1410d460a140868929095a1cf42c784af217a050c6a9824f026e07f426e4143821a24a4256858f20b612bc0a189c1045d050e00191fd217a23dc009813704da440426e4137800642f447b8013279647f413686cf072a22d4127410d82821a8c08685b90b760f048fa410d821a42f40a081750786050c09b840100062fd400986a3125212bc25691fd053e085c117859904da033c0c0c60704a905d62e08143026e04341d98929095a45ea0a1c137028204342008003217a2fd400986a3019603340eb81e307621c4c3038321045e0954136413786e61a8c8fa9092821b086410090bd0282000c0a18373183a424c00986a303024b7c83c8321153a05d408692eb026e328c1364219a17a050c30382190512412421090d3083e15f405e801d21e204d400a4219826a004c00190bd04320b1453b824d0a06089a126cb6111362b62113c06d0a1232b210cc141044e443c09a86a30da20f043778349028204d4113910f0da20f0c1268013000642f41ef88b9061a086463c93a4849b05048878135002642f48e580ef21e2006c12983de844f050409a8013217a093403883ff01ce0adc36883c3013a089c160424d87fe050409a8013000642f412685030b82039c1ef83c3107e22e4186821904c909360a081350026000c85e91111a22039c368824d1b7a0f0c56884ff02510996544889b14f5093619a82c5047e051473a8d8508ba39e2122c61506c5085e0a083c10a3907ee7288ea302a63bfa0a1c77f11ee16ea094c2b7018a32b2090c4ff0a0a03fa06bc0130006050485e83c3190a415c127905504d902de30382528027000c20c829301ae2174094801304ca11f2009c01301ae04a412681210ace047c00190bd016e28940f58da9044228aa05bc2f308f24d6c530879909561e943fa80b726960c1c2b483771dae29ba06bc12906e2004c149828b0026000c0fd8013049a000c85e81251bbe050c10b86d11bfe01c40f5800114ae035c26e42178282004c092812904e60e9c1dd83c31c6a388c15483810f621e5416c4129802604a409283c883f705140928dde82530a4c00190bd224a07f44278129028a39c2094d0bd0526004c89281fd109e284c9ce943121b62eba090c293049a1a8c32f92c50b9e35b2009c003217a0a4c4c481450026449442e8e708027050414990bd13120bcc001824d2582264c22681290242004c4ca8bf50afe137434f84b111c21b441dd83c103f6062c1b14013828a1aec448888f29ae)) (q (ReplayFast.packedGroup 6 0x1b6c00140b780064bba055c3f70995029e36d8d4c814b34ac8888f28814314544aa409d8a42000a04cc0032579025e0318082812b2f745a48b44801f003c0ac86ac81072df4041835517d5020e3038a6900da020a042c23f10be1052041cbe5010622ac41287d307f210ec2078bc2810714245e1408184ea3c3a03fc2df1e3101f636286bd0696019a034c58b0b1a2312033c0670d861b141e9800b078e0f1407b86bd00d201f408e80a1045e0d5401d823f1436368a03ec0f7162a1a5c0be8b5b0a2e2312034c06700be1b0c36283d300160f1435e835505562bdc034866f1015019e1e283c7162a0b9403383c50ad20a1a033c6c30d8a0f4c00583c7023a019c1178f31207e1bec6be88c680d32bac09583830611019e35e86c300a70d5401d403f8d820e6ca24892f0d4e3d42007c3a31a760e4c9cb88ff0d8a0dac4bc803905f2169c0078191105d00969868184800b08bc62a400186aa00140008069004a00fc46640018002020403f81e9024a111c0cc4001804a00044498005007f01fc0418607076e09f42e28d450f1100961b68779000b01a44858001115e0204002896b0c261d543ff8025007e2572012c001115e01a4485800512d6184c3ad87dd0eba1d642b0808500fe21ac6b0867f0d060ff449984ad21950016002895d00be261c36f8001115e020c01280a911bd009601282ed12650096002895d00be261c36f8001015622ba002c06912160004457808100fe156c02988090ebe07a40cf40018102021400080250f0a1ffc418800512ba49841b789330d4a42c493e8980800b0004002805f130e00943c2836f0dbe20c43c5927d294a26044878932804b000401292c711bd0096040807f00ce060c0128c2125950096000806900ce0bdc4c0927d106e21fc002805f130e0db4485807d0132025c01285690b0216146d580d111f6099c81640678002021403f895d00ce156440287dd08d20fe449140678002014e0408085129212ac2ac853e800b00044b5800512ba15543719029010200fe89c8948800b000401f88df05ee260400287bb106649f2002c001000a23ec492837700d2242c859896a807f00044b5803f12ba01a44858273000a23ec040808500fe020c056892f130e232470b82d1174500fe00080691216001447d896b0ea224944c383770abe1b7c29888c8800b00044b5855f00020014468895c800b01a4000830b0102060c47a834d18890006034808500a6019c000894f0abe00fc945892b08c6245a000c0010102021437180050aaa00fc9458095252e239a04ac001000a15545054005810202144788559007e4a2c07f92610f8a200a000c00500020be4360836f267238341ae833b0c0e08da024c6c1046d001696680ad000209bc17c86c10d4601f400284ef026204ba002c36f016d000617c8067259a0dbc03f808306ce4fdc1b08049064a000400282631b0e365c0ad86db1b710006966822f06de0be41b092cd00ce0124191836702fe1b0405686a300fa11dc00084b5006608ac92882b5007e18aa000c36f05f20d84966806700920c9419193f7205a0d9c056807f010602540008d87013a08340aa8c86813b01fc000808302a6365a04ac6c100fa021404181a700e202540688231076e027470e8edf02be346a04ed033091e020c67a8ec102be1f6a024c2f906de0d9c5c0808500fe020c7c18db50e1a069c7c48f0d010601fc6da8049233a029c4b880a5129d019e0c192cd015a12cc1b786a300fa019c35e86ef0c3200fc15a84ad013a2742033d2cd015a0dbc03e8067016f0ad407640a799623e12052c5731279014e966805281470cfc5af405380a60dbc8f6803f0146020403f85630ab20ffc488892b07f2060c75680a51b25028e0518ac900fe020c13e8789104215645ed891681472b242ac88d680a70dbc8f6803f0a42014c2d9856323da00fc2ac892b03061f0c5f64053807e031402988d280d301a405180030a42029c05b8373259a03f446940b780d2028c05b80a701ae0dc407e40d7810201fc44988d51a161cca05bc0690146000c290808100fe02da053c0030a42020403f80a701ae02de44f80e1016e239a06bc0030a42029c1b9820123da00fc029c559125601fc041805317fd03162b1803e814f000c27b80a7018a1fcc3d18b0101ae0dcc07ec56301db00fc8f640d781c2225a062c00309ee04ac0ef40a78aca029c3ac90870fda04b475a40a7810201fc39940a38146035c4c0927d1072031446f80a705b624ca051c0a301da22ba06bc0a3115e03b41b580d681db159c01f40d781ae237c377807f01061a9449980a70f1a09f206bc0a3115e01fc04183710cf218c4499826b01ae1bbc0ca8c25031232ec0968c3281af22bc040808500fe257493088090ebe1cca053c0a3115e020403f875d0e65028e05380a300d208041b9838d07160a7c31982e90d2604fc59c80970b7a070433a40a791be029c4c080c580fe020c6a840a781460dcc0408083216208bc626835d1881028e03482010e2601a432a82cd04020dcc03e8081010a01fc04188df04ee029c3c2868905e21ffc1b1885511da05ec15c895d12121b342a04069814601a4062895d01ae24cc07681eb0a5622ba076c069014603144ae808503da252206bc12b0a223692062c0c50aaa00fc001890d0a49031649c80c5125648f448640c58aba) (q (ReplayFast.packedGroup 6 0x1a9409a417d8d461a94294414f8d461a940a7817b8d461a9410e415982b2014437486750d461a94037814f000a1a8c3528529139d05d66378c71085a30420acc4f70b721a8c35284fa82af0144606843518c1037647a8a2880a301443398291045e0374604414f8a52306206ec22f249a01c461140518ce61a94148822f00a20ffc611405198ae001435186a5085a10cc21b80510a5231da028c6a30d4a254a002c157000a0144a4980dd13a6159c0a741578c0e001206ec0dd029d050e37387a3107a1e9c9ad83791766054c8b2413fa87222aa06ec0dd00a20014351891d23da0dbc35540dd81ba001445588270f460c2402887e123da0dbc2b389b900c701840af859280a3050c028813f066e18bc0318a93171a001406e85c70d462c149aa806113b2209c55a87a302c60c22028c051029f14f40b540518ab2158c2b380dd028608bc09f80050c5e01440a785210c0e19bc33681970bee22f42e08569240615ec0f2850304da08e40ab8159163e2a3c2c98b8482b351fc0d782f1097e2dda0abc9d5035e274a0a7c13f151220fc0528b5d05a252ec13c8ad082931b6c793413f800a181c0028003027e03744e0822f0db61bb41e9866f1abe36620a1c6ed0ef200120a0c1c91e6504fe070800586aa0012028c0ad16fd00160028b7b0a7a01444eb855b0277049428c405180c600140e7836f000a2dec29e805116ca1a948588b8b0ab240ac252884480a300145bd853d0aae5202002c051027604fc40783ff000a087455a413f8d4a0a8c564413b93ae14f443a8b65095a159c4224051827604fc0c1805117d904fe29e89d70ace212c3f687bf16ca0144232413b843600ec29e82f713ae159c08dd48f10a101460cb863306da202c5b284a700c62e3c35985690a7a01443778693101e36b472783eb04c2246c227405180c62e3c319836d10162d940cb85690a7a2dec0288b8b04d64aa444c8cb522f23372028c557094e1acc2e3902727264ddc02840c587f23c9a035c06b13c603fc8968a5106121e843a3840b00c501ae15a8b7880cf0bfc4db402580d6019c012805f0d861bc4062851309fa025c07e86e30aae258a062c6c5004a017c035909527b627ca035c6bd0d8601ac01d8067051e018a035c6bd0d8600ec362948b15ed019e35e86c50d860d5401d948b15d500961aa80250d7a1b0ca45803a804b1af4361803b0b8a00943628aeb00d62bda012c6bd09f500361c78b1506d604ec02f8201040600947ba87050d520032012c13b040203141aa805f00ce0e3c101891906d61a646d082810316006401790f108a204fc286818f02360094677840718d1046e1aa915b1a3a279408d84ff189104fe02f8762827703141c7836b027e4e5c7ba813b12320e3c09f836b272e03140ce413f871e0dac033813f0d8a34ec4a587d70bf2085209fc0c5071e0dac09f81f70e0a04ee09d8872827f0e3c48c836b033901fe1fc84390fa101f603f8da280cf01f41c7836b00ce4a0203ec3bb078201f4940413b8786019a09bc2b50a3104c60378674825f04940b640fd80a61a8c48e8aa301fa2cdc52c806100da065a07ec053000613dc07e8521172a25540cb40fd978a014c07e833d17a103f600189430db623e2052c1311656171405282b501fa2b0c1aa8b2f025e0a6c598412f82622cac0978a2e81fb03f459680a5056a4fba07ec0a5056a04c459588ab10464a644978b30814b04dc5178b1700da04c45958b25092e103c05290d3083e12ec66c813a814b029407e80a682770fe467e413786aa2cba098c3550c0e2cba097c5c50d72217c3d3882b21424fd449a412da2223d2a094c2d10591016e363803918620e240ec89788003000402d40b3800202ca093c0010e1d04861fe83ef0d0e1a242ee929f05c103562b6857315e100fe01f822f0c0e035437880c5007e37f43358cdb19aa025c35e8c7d024219bc15e80f301a5048633586bd0cde1b6c15e80f30dfd035637880970242031406a81270a122952093c50900da018459940d58de2025c303803f01aa048463e822f018a253409481271e9504a601f86f1045e253404b860701aa048463e80c50db63ca4093c40f14aa0b445994121807e141c09086db0de200fc50c80c5150a08bc04b806d12aa33e454a8c1b0a423b140f88aaa82431bc401f8507143208bc04b806d12aa34142008a9481ab181c062803f0de2025c5a08aad045e298c03082d100ca3c6436d894d01aa0b22086c223273d031635e80c5082d03de0f581e9167d035e36d85fc807f03dc01f89c101ae181c63e86db01fa0bb417340fd8db6140a01fc6bd01fa0c3c01f40fd97d203f401fc0d7007e0d1207ec0c5288503de378809702420ffc0868ce701fa181c07a857d01ed043631986bd0d46047437785b106e2043497741218242088406b4121818a0d14086811d8cce5232086cdc9039a022c0439331075d03f62518aed20e503de05e84a10b2214946a0948c81af40ec06b8667213a52340f184e081af03dc1cf86f1012e181c07b850126d22fa405c8ed72406078407e85db01ad03de35180f70c8a1974a4680c7050642c207bd36901ee03f6378809707fe181c63e85fd00e213b207bc6f1012e181c35e903b0c661a8c29085db1b3631f410480d705d603dc2fe80712222378a07bc13b01db4f2c78b40d780f217f409d8f16818b) (ReplayFast.packedGroup 6 0x64e07e819302fe02942908199023e137426b84a50d2e228436e8ac511c204944de949306de012410a83250da2008c0bd834906f9066622280fc83271b7c3718b3d00be003a028c0510325065e02881e6832b0144329419180a223ca0c7c0511b95063602882fc831701446cd40b180a202c20c4c05124a10616028824883030144356417d80a20902011c05100450086028802082f7014455a417980a24b2a0b9c051083905be02890b082d30144198416180a20caa0a2c0510d95050e0289288825b0144112410180a248ea075c05123e90286028915e812f0144350405b85f2016a042d0b5029612c426d4083803600742ea403f8602003e075800f146603ac007800500da02845638097010a181c5a0400f801e00fc04b400f8142003c002808309822bea041c0050936025c00184f707f22c6c52a80050936025c00184f707f22c6c04180a10ade429440a8817103e1fe4511800520fa1a149ca400f812e003c1b980a1000605e4290820102e600140808ae314962e4403681450db632fa080c005012e05ec00140f78bfa0012050c09701c203ac00280a1167e146c07b800501d6028459f851b020204b40758a33000a01b45a080971666103c36d84011a9a04de20f90d307d102860758a33000a01b40968b41012e02842908401166614242078d4d240615f42fb40a181d6001405080a4820303ac519800500da04b45a08097026e2cfc6a380a5166604ac207810125be4e7420f8d2a826f03ac519800500da04b45a080971666103c0b4859b0de238cc2c78fc5051234ca096c607012d04a636f814281d703ac2cd812d02de1b7ca82817d0b361b7c15a9497149503ae07580970c0e05bc094813702c205fe050800482c322ac5cf413780a2003c40e8827202220c43d1830306120bc40958b9f06de3a7c8588ba08253025c096827302de1b7c2908607045e0014281816b17b6209c3d18309023e058437f867302520022047c08f291103ae096816f0dbe04dc075817d8a56003a09bc4b9025604da096c00f025a4b3404b41578a360012096c12d02de1bc40078aab0b1e46bc1b7800f045e286460e800500da341a096c12d02de1bc41178005143201b404b850702ae25546828521152905be0b4809682af443c03c8c1b1725025e1aa8096825b0144965800e812f01440078ab5000a14245e0408f86f21e643cd90110f763c946d5404d87f60012007c00500a224740268097011e003c5a281e9024a2abc18487a10eba34746c74097811e0494109851f275d0256028891c811f264c028804d13f6003c4df851f0da624744d1404d812a01344f48509001e023c30385bf13ee103c7e1899300da04b4053404d812a023c0078097009a15fc25881590c0e055a0acd14b0f01055e007804d012e025404784010da21f542bf86970dba0d1434f84dd02ae00fc8db415785a61dc40ea88b5193d013602680970422025442e80e5009e0fe47a040e588060392026c509012e0254200812514aa01b430380fd15ea055c072804d11b6109c67f4157824a0fcc46d4097826a049404a808f02ae01b404b86070a2a2e7c01f8ba519d5055e09a8125012a292c28a83fb07fe38f204bc50319590256047800f09ee148404a809703d203de4aa80a4812f023c29084f712aa277204ac00f011e148409a820b0db637dc3ea91bd012a32848e1903d045a36da04ac065260647cc1eb408f812a27d4047833d0105025600780f7012e0254092815714c20be418487a10f361d743dd83ad226e0ddc55593d3172e05bc6414157811e020c2b086df02d5023e01f808e812f023c01f80950106025c4fa89ad05e60de429689e8812f020c04b8afb02ae2bba04bc0830f3a0256007808f007e020c36f832d167d023e007808f06aa2d12047c08f06aa2f72047c35513f6003c0be915b17ce280c04a8d2513f6003c636837713b6205437387a30ebe171c0f7815904be301c75780970106534c379808f0b5605bc22b868e812f1bc43d5809719d600ea0bec35502fa2abc0bf81a9010505fe31789fb02fe2bfc2798bc082ff0be437c8bc082fb0d5450189fb001e05f4533809482fb1a0c60a8303046a1e7ca47803a82b349e445f40ab85f20ce2007c0ab06aa003a055c0e10155040665082892796443c6db400f801e037e028829e801f01444fd80ab01be00ec01c8979001e2f9c12f8083020220d48438a8681bf037c055c35501562bfc0a7c4c1000902ae001814f0a42001427b815915de27a45c882f3015505660ac8003000a05ee27b895482b3000c0a78521000a13dc4ee8ae31aee05149ae87a102f6292a0a7c159029e05a20bdc747189505a601f808282b300145778bbb13d24d740f581250f421d1c2d48a54829f0cf40a741578dbe15849738a0e829f001400184f713ea2bec092935d028a1e843a3835b02d101460a7835500a21bac35186a5222205cc286817f1859053e60d8050826310c4002405182f604c460c814f0d4a1a8c0288c13000a32a4608842502ae305a098c14f02b205d402891ff18e501460a780510dd230042d8813082eb0fe40024159800a0fe400286a507fe05640a786a302ea055e2d88522829f1a940a7800502fa055c1ff81599aea10d42178c6e82af055c0be814f02b205ec35283ff18e645ac3e68c5e82af05f400280510d4a318c1ff815682ff)))) (q (q (ReplayFast.packedGroup 6 0x3604a800d004a0dbc0b780ac801b0014006802507f213042ef89af01c501a6002822f2796034a006c00d0c12512417c839b12ce199c497809507421b140068c7d00d21b6c6a782ad1b3e02c2034c0050c1201a403b801b0106469c0844069845e1bfa015cee70db63bea00bc46f01d900363d5838f012a009400b82bf243e181c9f7800c802f459c303822f002e3c643258f330f5604349cf85e1004a1bc4015806500e2368c034865d0cea3cb400686ed08ea07ac31f93550f6e209c3be825b120a08340388da31d8a06f40df8eab1cd6044c60e8c0b08ae3caa034cdc10a4d00ae303822f002e1eac9cf864b004a00ac049800518a21b0c0348b430be617fc0b08bd507c6021c0b48f1680d306842af839b01b900ae00286071e5a034c0f585ff1685005e166939f000a005c01580690c0e0224497809e81131eac1bb8025001a0fe497d88270f82171c37091d30756157c0e0402b8c0e00940e7800f0dc605aa00bc005004a005c015808d016a030c90f84a30112003c30381c90076100c24d8fee8113030c01280b5094600ac82a8089243e27e400b8607206e148c173402580e6031c0128107250a02a2083c05f001e01cc01d8443018e077c2ac8025020e1c0c2b48e3f0a71041e039805f001e00ec31a84431205031e02f800f00e6031c31a864b0c8a014c01d8443123e183a063c073018e041c02f800f0ab21b8c00281950d861524029419580e618bc02f8cd1001e00ec2218633045e0d3c7954107820e0e3c3824107818e18bc00280730d86014c34c805f001e00ec2e387d1103a20c49a3825f10c1031e039880b018e00ec1b580a8818f025403980c70d861822063c0730c121c14305805f19a23fd4007800507f2110c1178f3f25f647cc41281991e8e1f7c20182dd008a10b468040a98152191402f892f020e00943e78705018e0e741ac826f08c2095c0ca8053045e0d1c4e441078c8a18bc02f880b020e1f3c4d88704820f18bc405805f125e191400785590d2a1b0c18c862500a610fc819834d000a3a3c24c865d05ae17f41f08351047902a602f850080d7126c002403b80760bb4054403b820e25640ce8567007606a400681d50dce1e3c20d806a820f068c00780a9001a041c01e84f70ab20c04843830910c651f20d1c0a9063e00f2054c0a9034e158c01d81a9001a041c0f681a306f205e40ce81d503e507b60bc819d03da003c006803b035207540f7892506ee07ce298806a83df158c0d341ed834e155c00681d502d503761aa80dc82670d5409941eb86aa2d620f3c3551435078e1aa8d9c83c30d5468e41df86aa18420ecc355103507561aa9466839f0d54a6a41cd86aa3f7a0e4c35512d907061aa8b4a835f0d544cd41ab86aa269a0d4c35516a9069e1aa8bb483470d5458841a186aa29b20cec355157506061aa8bb882fb0d544e3412186aa2842083c35517f902ae1aa89f0807f0d544da403b812a0d5401d8a0d1576024401f800481530d545da8b23024100fe1aa84c107f22c44a57941880770d54035822f00762fc401e84f7007e424a035c35514e900ee1aa8abb0b3602b4506803b12f2097c1aa800d28ce02a201dc35516220d542cd80ad1a1a0034a3388f4801b0d540358b55020e0e3c3d5800d00761c4ca458181162101ae1aa8107141a02ac5f881ef00d60e6c3d5803b012a2aec2c98a74815701ac1cd86c5020e017c05583a7069d01ae1aa8107141a2c440be8bb51646185c3d087f100d62fc402f800f07fa0b2a035c10702fa166c035417d86aa2c44083817d17e234341aa8107141a0d541799385291219fc8ad879f0f4212b4411875d103217741f992c3258a047c3a0417d86aa2c4402f800f020e28342ad915b11e9041e04a8355020e260c0be839f073a00f427b83f1073a0e7c1b788070d322ce42dc417d86aa05f40078bd30956456c3d5803b0b8a29fc13f8b10820f0d540be800f17e215548ad852b176a0ff42548107264d05f602f817c832f12b4007411d85f2025a07ac91b001d035e961800e81a3152c00740c59922003a04cd3fd001d022e3178142810f1344832403f800a0fe4036803f221e33f201fc00507f2177c41287d3093201b421e84f7104e1e8c41083ff0612047c960803e80db01b400240819f763ed429a8eb680e701cc0028081010e026406b80730a42022c8fe92df0b12161c90480990b661e4a04cc073010e001436d91110189022e039852107fe01cca468081000a1b6c03785fd183616f2043c0730a420ffa040c11d00e7026403983a3010215ec837814a81030e6c84e903b00e64f2c02f86bd01021b44456819727d502061cd909d00e6020405d81ff213a3b5c03986070c8a150c1ff408187462d345ad4073800a01cc0d0903b00061af41a283a30742181c7fa8c7d01ce350433984a1213a03441a180290116021c8798299033a17a4614842f086a02046e1407398361af42e0807301ea005c333909d291a2f1c11d41a1812a08ba0cfc93b194d039e0738004823b16c408e419d992a35ac61c842719f9066e05094a0833312bc2e681608327066430381930336066407e819d158a22ac41388230f464a641848b3d04f604944de419da91603f20c9c1930c0e06620cdc1990ac615642af80a5001e2cd425692650a42135408f860707e6236c07e41939462064c0ccc3551675) (q (ReplayFast.packedGroup 6 0x148400a407f8072263a035c0391351019e001819280bf000c924403d80be01ac0e2808900ce4124237803c80cf00540338ee900d6017c0e2808900fe14842d9837b029202a203fc00300ce3ba4035805f038a022429282092786133c0ca81a502d2027a035c003002a019c77481d300be34bc7069143029638b40168027003200bc08b81631f9601ac2908b57041101ae0338ee900be14942d9800f02924124837803c80cf017c697816502be25f47e58e2d0182042c07b914b2092383485a8149019a031496f905480bf306c9ce807700f238b400c80b90296054a02ec01509ee1b6c0158c1f02663b9202bc10d1f2900160018a3902fe294c52f80c700ae00d40f8855f00d6017c0028c5d133a019c2f14057802a148452f81750c0e29cc09b80c31fd232ac7a5403582ea000c01a80d714de4f9c03687430a562814443812e806b0ad45bc80fe800b158409285af00ba137c4f68815102e204c15481c70eae1e6c3a2807f26ba048c182885700ae05b40b380d9006a0e1c34386890f5e1eb43d8873b024e1d2c059878301da00141ee844102ed035e0638157179502de9e5939d01ad021600187d503ae02aa039c003068900e601c800d14a61b7c04283290a3100e600180a503d200e40928072810b000c01c80a503d2049456e8073818e01b484c83088073159c01c405b816e005201fc14f1ad500e601c80ff002a01cc5cd86df027500e619e800d1735000e00a80030db600540428003007e00e4292403f802a03840b7805b01be021409a8129000613dc0d78ca1035638ac01f80c3062905be06f8085026a04a40b741aba1a615f471481091c59016e06f8085026a04a402d81ab02de29220d5c05b01be02144b7405b80b6037c0428135025206ac15a803902df06bc0b741ab802a02140018525007206aa0d7d3cb221e01e403b8e291c5a02f400e8161084638aa02dc05b01be360a02dc00d01be021402d8015000613dc04283292689060679383f319f20604084857d1e5906ae026893e834f02b405441819e523c9c0998cf882df01b46504111884603da06fc01506e60214001852502220f5204ecca1022638aa042c01500061b6c06f8015010a19b43f04085802a181c04290d300d1021600a816f002a06bc06b860700061b6c0d3809d001a061c04280f72092108420f80cd005e251c0c04085802a02740d38cc9002a06ac00186db035e19cc1c880851e2d06ae00a80030db619cc1e591cd035506be00a81a7013a000c0d790570c0e084420f86db21f203da0d7c0e1224a06ae00a80030db6510c117892c81c3038400a41a989060102056c0ad0101069e00a809d0a55020e04188a681fb32fc695810309c603f20d1cd271f6204340838faf21a63eb20d0d44f01ed02b665b81330159067600a8607084104a630380148243289c5398129146d014e00a8003041207d200ac01500a600340b582cf0dbe04820cccd311f7204cc7e14195899e06940a480d0830708bc0ce4181829202040848cb682df000c36d8c1b05ae0dac1e6415d983e33b40a78ce882b7052465b8113015b3f1475c85351f7d028e0518d2902263eca051c161021234aa045c03f1c5102267428fcb02ba056c69790dd1dd1021e0698d2a807b3edc69781331f8100560a18095002a022201dc12b11b5005600a808b00790056006836f02de05ec01d81d509ee4e440c08175279e0054827403d812a0dbc01e84f70306020c05680870d3e003c04f9465003a4b7c8e8408781060dbc765836306ce41fc161801b23a2028c0da81f915962ce404385b8830700ec36f836f0ab2110c4258eaf210e0c0c12f868905e22eda056c197018a027c26a80871e0900562ac8014811318bc056401f8e5a007a033c36f25aa020c0cb809f00ce06dc0448b568293060c7e3409b810602a2048ccbf1d0e0434741403f994204cc715403981be00fc01c82a7000608bc15383ff02ea052201fc37301d606548494039823e00e41008195033100e604e803901be00343e3822f02ea368c79381e7279601b467c4039813a182404e80df045e0d2c0ba81e30136177c41288270fbe1e3c01c809d02ea037c00687c7007600fc048883b04fa18346d8419d9e5233e40898f2c833313742e085bb219e2404368409b81be193c32686430136080c1dd83c10b861cfa04dc11f01363e3c1b9807103663834368819589ee05ea04dc643024a00fe04e80df00760dac0ba8a8105e20bcc01f86c705ea0e2404d4121824a04820a9ce8502a63ba20c1cfcd0a6a3aea00ac197002905f60cb84d682d3075c9214005881a00120b0c4250009053e2158004826710a40024113885a0012086c42f000904262198004820f10d400240ed87ea0012071c51500090376213800481a710dc00240c78a120012061c40f000902ae2978598801f153400740a98a9e003a04fc551001d02362a9800e8113112400740878b02003a041c183001d014602885f080ff1584899405f8aaa244a02dc135043d0146163805080a7159c0f081d905da06ac2568053035e16743de814f007e1b1c02d811d069e05f42e58eb11295014e029805f03c2020c0ec8005010e18dc01d816f0ace0fe43e881ab015604cc413878f0f46259427b807f0d6e0b3422f4087800a014c02f86b10ace1f44099853280bf07340f0805f0ace0482041c2ed03b1) (ReplayFast.packedGroup 6 0x108407b8b4f02b5005600381170032005200ec007022e01e403b80bb00360064128801585f22f5a003c0071932005447b8129001a47340a688b71a42199c3398b430282001200ac007025200740038003193200f496b88f729d204a405180c102460514005877f002a011401a865b07b216f40b788cb00da090a022c03d014606c4007865b02b500ee83780f6806b056c046401d883e108401780cd02a1004e026803a800f04a40098007006a0074022852b04523c9a022c013000e14ac1ff401d806a004c00e822f19b234842ed917f045234a4740815525d638a201ac013006a05e4117404381ee4f1c33a4035800e004c00e8035168619bc0a1403584aa094c0678dc1006222d4088401d802600d4887803d279601dc00e8079017a108c79481611e4d00d60388043045e467c1ba83ec8027001c00980df025200d4038939d00f2444403b910f016e02ec05c80bd0032251c921825507b2002c17788ca806b04a40018013006a134c42e8180806b001c06f8f168027001c2928002800f04a401a8045000602240098135004a001c44281530389011600180890026011419a82c500a2002c11f832880a301c480388cf0e5e01f414b8c78808b000c0448013026a06bc0018089002604d401a8e27004a054c0e28f16806b000c0448013026a009401a81af194206ac01280030112004c01a8135035e027401e85b71e2d00d63dc833506f20652009c0250026443c60d807127964e742de81b10a8e13b2009c0130067000c04483fe8027000c019803d01ee004c82480350b66026c07b9049007a011469484551a59011600185b3007a042404081bd09d900d61b780250b7a02640d9849103ba02aa019c66d0285004e001808925be004c0518129083d004e23780038026000c01a40138ce600ca001c033000616d4281806511ee02ba001c095006619cc06b8697025215f4032816700ae004c061910f045e01441ff88b50b7603ac26b8ce504a606b41368ac10005004e0098067012a00cc33980d70d2e04a42be8065221e08bc0288b09008a023c5104057812a00cc094857d045e3ca2019c129007a021c04a805721fe4cec8688c37008603bc01940579e5e053c0988f2921a63c9a028c0dd0331004e028801301ae042c069405180260144339803c80a304a40098131029e021c079924d206e32f47d940138026042c06b401382ce004c04f800501ae1a6408b8b0f29062fe402882d1037e2ae2028c0d70d2a059c0098005022e2c3ca418bf90e6a0674a44879f0ef63e6402b825c8027059c002801300a2033c05d819d01ae045c1298d11116a006c81b80dd1e5d0146028825500cb045c06b405182ce0014009c00b047e01440328167000a443c06b8035022e2be405480c300c22a0c319867500de16e4794812f2342004a028c0510cce021c01e405182ce00145a18333006f002c08781030bce4f9201ac051006e443c01e807b029e04c406b811702ce3ecc0ce81a5006901ee9e58051806e059c09480d7010e1a5c08b803d0cce19b42be80dd151a37041ff8ce7116a23f400580ed0e4e180c0a88233169e068c068809101fa2d0c188810d000a03547e2404580ce059c5a1932100a20c3403e81a314fa0de455440378252034c01b866700de00f47e1808702c23ee403d804501de08cc79740d38ce600f404380f3249a40dc7dc801d02c236ea01bc0f1010e00f42be81990cda035c08b80d302ce2a346e083ff19ce18042bb80ed006e289a078d10f0cea0d2479740d3879e2f32043c0d301e2434c0438fc281a703ec09880d31a5103ee7dc81091a6100d60a78fb3092612447dd8e990b3e00d2078c14f022634c206ec0dd1a56041c7d940dd81ba043469440ef803601dc02c40e581ca3f6c7f081611fad03960728fd901ba3f52072c131029e3f4a02cc059006203c400d815d0a56039202cc0fb017a00c4094842301e200340ae944f01ce03bc333812106da0dbc02c80d70272054c19181c8805300b4014801b096a09bc3134139a89e02f40188129084603c4073866702ba04841b7836d017603bc07d81390386072209cc0f1017a00c40948423289e039c333800d02ba04841b7805901ae00b400d813906da08bc05d8357039a4f6412a83270da10736090836f017a00c40948423289e039c1b680f10cce00340ae805901de03ec09681c9845e11ec0294121817a00c40948423289e03ac0734059817a02e408b81270b2e054c23d805881f702f40188129084603ec090415d8942170200ac15d01a6044c00a40f1806202f482a80f901e2048645a80e6807f048401f8c94838f00e44f04121857635ac0868d02805704a409b40038006048200ac02b002905760ae801482b3000c0ac40a7814e0052024c0490029071600192148383000c7a74009801200520dfc00303b506f600182a48233000c08c41b780061a020dacd47002905c60b88014834b000c66f419580060e120c9c0030fa905de2fb801482eb000c169416f8006262a0b4c0031129059e81d801482cb000c66a41578006336a0a9c0030cc505260018bc88277000c885412f8006369a093c6d70029048e36a8014822f1b0400a410b8d7e005207fc0031385029600180a481db000c1d240e18006081206fc0030411036636d801481af1b7400a40b380062852054c003159d027e0018b528113))) (q (ReplayFast.packedGroup 6 0x60098007000204fc178800b000900060018013014a001c000800d001217840bc806b022e0db401d81050ed900360098007000601fc052800111ba287c17c800b800203a43b6855901e9001e00180130016001c0528179001a2a7c03680608017000c0068a52800f00340034009800208fc1bc92af062e21f43438412800f000c01c89e6800b000c0058016800700cc0068007000a002407c800302fa00740ff852a801300cc00380050172002400d90b5001e13542958028801f00540038005001200cc0088059003e0be401684d1009e02845038026801300cc0088007000a02e401684d70d3600843684007806600aa002c011001e4a2c0028009003219b40034019802a0be4016819a80130dbc00a82f9006600b426e81b901421aba002c00f25160dbc00a82f9001a0044019802d03ca04a401e803b06920ddc018839700be008c00c84dd014222d4201809501d618bc025803f04e2001400489690e2a02ca00cd28b006619b4001400f802a0be4016802503fa003c09481c501c205d40e98c9e801f009400a82f9002200cc0178031006e0abc706906320c20da49e9804f008e0464003866700a6031c00c800e805f009401380298962456400880330191009e01985d2804b00440198025004e074470686d0804f0054012839901960be401680270252074c0e18340804f00cc00a82f9004a0e649e9822f003e03340dd811909ae12c40088027006e05641af83e702dd009e00a839901960be401683410252070a012c03309ae12c4008814b0049007e00680110066009c05a80bf003e052c03a802581c21b4200dc025006602e405e84c50156065c00d84d4802300cc2004003825204dc9ce801b000d000600a86350bc200bc04a8001000608bc019801102c6041c0868e0b008a3cf2008c095005e18d42f08003045e18bc0218033009200d401b88c319f6032433a86f30126341a001c2f90021000604a802f000218d43178043045e00cc0368d04800318d4017862f0086025401985e105f2004400080410006015c2f383770052344a008c62f005a0044080867502ca108a000c095045e00cc0008051006a00c402a85e7026639ec7bc8155008a386a02ac22f1e950006017862f012a08bc01986390de63d2c1bb80550066178431a85e70186044c0148f81039619cc0498f6100023b6a014c029264200ec0a38629297a0dbc34d899f0016285a02bc0031a72179c01a8d1280a300cc79c4045803641b2021d10f05ae19d2020c0c3018e3532017c02f0066178404a8041008608bc2228cfb02c63ce2020c095005e18dc0168041088a049417c8b03133101063798637012a00bc01686b100da011469182f9082208e42f3813f0fee0d04344813d0081011636f806d00c20be402289a503d20494a2c874302da031c5524045810615640b5404380664f2c88784bb01c900be04a80330c6a18dc1bb8035005e00c402180450802178409b822f00da012667985e719fd01160168033008a012400980a4809317141898a9b009a04ac123404580da0db415081790bc204d4896819f0da204040c9842280871b7c6ca811b14a2157c0048a6a808313d40334003814e000a01ec049000500ee10a8002806f0c9c00140358646000a019c0d9000500c61928002805f0c74001402d822e005200ec0df010a05da00dc003024e1344a5083e5012e0be402d40178072268200ac0730005003e6708ecf020e3b22005c00b02fe01fa005c273045e003c005813505a201b470282d71935003e00580a501c6019c253804d01b5002e0ca8129058a018c1944007800603640734003801a001c00a81b50252007401780030036022c1df81808007005400381b5005e0ffc0018015000e002c094801d036a03dc2db805d0452057c694400b800e00540018129003a045c00b8e0d0036002c990832f030a03dc2d8866d0cce127c0d38189031e238c313869b001d002e005801b000e0054094801d036a2d0c1a48cd9045e107c02181790cce00dc162401b80660052005c017002a001c094801d036a19cc337800b02ae06dc01d814a8017001c00a8673002e04a400e81b5022e05e417182c500160cbc12881850341002e339803d0cd204a400e800b014617d400d400b800e002c00a8129036a434c4a088c6802f047c0178015000e000c094801d036a00b42db8016805f001c094811705f20612016c129003a3c5a00dc007022e006c08e40158252005200dc191000d0066033816913d5005e1ff80f6802b00546738015002e000c00e846f0276255c78b4017800600542be801d0a4a005c70682d5018a02b42418019029642d41074019803a000c00a857d002e0b547068525018a02b405c8f54802f005c003811705f205ca00bc019000e005433680030afa0074292869b095e12c40cb8191030e09440a380170ee5006600380150cce19b4001857d003a149408b801b005a00c417d8bd7025a4c8412584cd032e32bc0758187002e05c41a981a90159005e706814b015a03340204015800e00740018525022e005c00a802d00620bec20f8bd701ee13340584017800e007408b80cb019e070421080f7002e062c31786490eea01a200bc003002e03da00ac007022e0944444800704a200540c880030a4a007408b8e0d003200bc08a818d083e4ab40c140199c1a052c8a580cd018a) (q (ReplayFast.packedGroup 1 0x24036806102f2000c54c40098006293a003c003000204a40e38a771af20b1449f400580060294071800302f605240948003014a0134000826101fd) (ReplayFast.packedGroup 0 0x2520014000817f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35927 : (runProg 6 (evenMask 217) (s35927,get4 s35927 0) p35927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h18 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h100 h102 h107 h110 h114 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,Z5038,Z800,Z800⟩,⟨(R (R Z1760 u100 100) u102 102),Z5958,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2651,(R Z7082 u18 18),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5220,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z7249 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5487,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2247,(R Z6800 u18 18),Z2247,Z2247⟩,⟨Z3257,Z7485,Z3257,Z3257⟩⟩,⟨⟨Z632,Z4715,Z632,Z632⟩,⟨(R Z1574 u29 29),(R Z5689 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2429,Z6901,Z2429,Z2429⟩,⟨Z3524,Z7627,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z5093 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6038,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2761,Z7121,Z2761,Z2761⟩⟩,⟨⟨(R Z297 u102 102),(R Z4086 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1128,(R Z5277 u107 107),Z1128,Z1128⟩,⟨(R u120 Z2076 120),(R Z6738 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7284,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4506 u100 100),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1370,(R Z5596 u100 100),Z1370,Z1370⟩,⟨Z2280,Z6832,Z2280,Z2280⟩,⟨Z3353,(R Z7517 u18 18),Z3353,Z3353⟩⟩,⟨⟨(R Z677 u30 30),Z4927,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1597,Z5764,Z1597,Z1597⟩,⟨Z2461,(R Z6948 u18 18),Z2461,Z2461⟩,⟨Z3569,Z7706,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5131 u84 84) u100 100),Z935,Z935⟩,⟨(R u38 Z1873 38),(R Z6238 u18 18),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2851,Z7151,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5431 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,Z6755,Z2154,Z2154⟩,⟨(R u121 Z3048 121),(R Z7399 u18 18),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4603 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1393,Z5627,Z1393,Z1393⟩,⟨Z2321,Z6858,Z2321,Z2321⟩,⟨Z3430,(R Z7542 u18 18),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z4984,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R Z5794 u107 107),Z1644,Z1644⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7000 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3619,(R Z7749 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5165 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1942 38),Z6502,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7198,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4318,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5464 u107 107),Z1210,Z1210⟩,⟨Z2196,(R Z6779 u18 18),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7440,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z559 12),Z4654,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5667 u100 100),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 Z2364 62),Z6884,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5828,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7050,Z2613,Z2613⟩,⟨Z3679,Z7787,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),Z5049,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5974 u18 18),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R Z7087 u18 18),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3927 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R Z5248 u100 100),Z1109,Z1109⟩,⟨(R u71 Z2013 71),(R Z6721 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4462,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5493,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2251 12),(R Z6808 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7497 u18 18),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4906 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1580 93),(R Z5701 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2437,Z6909,Z2437,Z2437⟩,⟨Z3530,(R Z7649 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5100 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z6103,Z1822,Z1822⟩,⟨(R Z2769 u125 125),(R Z7129 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4095,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5284 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R Z7308 u18 18),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4554 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1376,Z5610,Z1376,Z1376⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6840 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3376,(R (R Z7524 u18 18) u28 28),Z3376,Z3376⟩⟩,⟨⟨Z683,Z4956,Z683,Z683⟩,⟨Z1614,Z5770,Z1614,Z1614⟩,⟨(R Z2477 u64 64),(R Z6953 u18 18),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z7723,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z5148 u84 84) u107 107),Z943,Z943⟩,⟨Z1914,Z6278,Z1914,Z1914⟩,⟨(R u120 Z2855 120),Z7155,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4183 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5436,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u58 58),Z6759,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3069 u107 107),(R Z7403 u18 18),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4615 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5634,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,Z6863,Z2339,Z2339⟩,⟨Z3439,(R Z7547 u18 18),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),Z4990,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u128 128),(R Z5800 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2518 57),Z7031,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7755 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3873,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1054 93),(R Z5171 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z6546 u28 28),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7204 u18 18),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4334 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),Z5469,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2207,Z6786,Z2207,Z2207⟩,⟨(R u126 Z3204 126),(R Z7448 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4666,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5672 u100 100) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z770 12),(R Z5021 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1700 65),Z5834,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R Z7058 u28 28),Z2633,Z2633⟩,⟨Z3707,Z7799,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5056,Z811,Z811⟩,⟨Z1779,Z5998,Z1779,Z1779⟩,⟨(R Z2741 u54 54),(R Z7091 u18 18),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4051 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1114,(R Z5256 u100 100),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6726,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4475 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5504,Z1358,Z1358⟩,⟨(R u12 Z2255 12),Z6813,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3325,(R Z7506 u18 18),Z3325,Z3325⟩⟩,⟨⟨Z654,(R (R Z4912 u84 84) u107 107),Z654,Z654⟩,⟨Z1585,(R Z5753 u107 107),Z1585,Z1585⟩,⟨(R Z2449 u107 107),(R Z6922 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,Z7673,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5118 u84 84) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1829,Z6118,Z1829,Z1829⟩,⟨(R u126 Z2807 126),(R Z7134 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4118,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5294,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7316 u18 18),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z484,Z4575,Z484,Z484⟩,⟨Z1384,Z5616,Z1384,Z1384⟩,⟨Z2296,(R Z6844 u28 28),Z2296,Z2296⟩,⟨Z3385,(R (R Z7528 u18 18) u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z700 u110 110),Z4961,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5781,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z6958 u18 18),Z2485,Z2485⟩,⟨Z3610,(R Z7737 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5153 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u102 102),(R (R Z6363 u18 18) u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2859 120),Z7167,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4207 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5444 u100 100),Z1193,Z1193⟩,⟨Z2171,(R Z6765 u18 18),Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7408 u18 18),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4624,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1475 93),Z5645,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6868,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,(R Z7554 u18 18),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),(R Z4995 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5810 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7040,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,(R Z7765 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3877,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1072,(R Z5185 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2920 120),(R Z7211 u18 18),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4343,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5474 u107 107),Z1235,Z1235⟩,⟨Z2213,Z6790,Z2213,Z2213⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨(R Z620 u29 29),Z4671,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1541 126),(R (R Z5678 u100 100) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2408,Z6892,Z2408,Z2408⟩,⟨Z3505,(R Z7596 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z777 12),(R Z5027 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1706,Z5848,Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z7064,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,Z7808,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5065 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6014,Z1791,Z1791⟩,⟨Z2751,Z7101,Z2751,Z2751⟩⟩,⟨⟨Z290,(R Z4073 u100 100),Z290,Z290⟩,⟨Z1124,Z5272,Z1124,Z1124⟩,⟨Z2030,Z6733,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4486 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R Z5589 u100 100) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6822,Z2259,Z2259⟩,⟨Z3337,(R (R Z7512 u18 18) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z673 u30 30),(R Z4917 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1591 93),(R Z5759 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2453 u107 107),(R Z6936 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3563,(R Z7693 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5126 u84 84),Z917,Z917⟩,⟨(R Z1839 u52 52),Z6142,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2842,Z7146,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R Z4130 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5306,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6751,Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z7355 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4591 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1389,(R Z5621 u107 107),Z1389,Z1389⟩,⟨Z2316,Z6852,Z2316,Z2316⟩,⟨Z3424,(R Z7535 u18 18),Z3424,Z3424⟩⟩,⟨⟨(R Z704 u110 110),(R Z4979 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1637,Z5788,Z1637,Z1637⟩,⟨(R (R Z2501 u110 110) u128 128),Z6978,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3614,(R Z7744 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5160 u84 84) u107 107),Z976,Z976⟩,⟨(R u38 Z1931 38),(R Z6390 u18 18),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2865,Z7189,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1204 u56 56),(R Z5449 u100 100),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2186,Z6773,Z2186,Z2186⟩,⟨Z3107,Z7417,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z551 12),Z4635,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6875,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3454,(R Z7563 u18 18),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R Z5001 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z5818,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58),Z7046,(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58),(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7777,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3881,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z5192 u84 84),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4362,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5480 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2243,(R (R Z6796 u18 18) u28 28),Z2243,Z2243⟩,⟨(R Z3234 u64 64),Z7469,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z626,Z4703,Z626,Z626⟩,⟨Z1560,(R Z5683 u100 100),Z1560,Z1560⟩,⟨Z2418,Z6896,Z2418,Z2418⟩,⟨Z3510,Z7608,Z3510,Z3510⟩⟩,⟨⟨Z788,Z5032,Z788,Z788⟩,⟨(R u50 (R u38 Z1724 38) 50),Z5865,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R u116 Z2646 116),Z7074,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3719,Z7824,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,Z5040,Z804,Z804⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5959,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2656,(R Z7083 u18 18),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5221,Z1104,Z1104⟩,⟨(R u71 Z2007 71),Z6716,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),(R Z7250 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4438,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5489,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,(R Z6801 u18 18),Z2248,Z2248⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7491 u18 18) u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4716,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1577 u29 29),(R Z5691 u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2430,(R Z6903 u18 18),Z2430,Z2430⟩,⟨Z3525,(R Z7646 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5094 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z6046 u18 18),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2764,Z7124,Z2764,Z2764⟩⟩,⟨⟨(R Z298 u102 102),(R Z4087 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1129,(R Z5280 u107 107),Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u102 102),Z6739,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7287,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4507 u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1372,(R Z5597 u100 100),Z1372,Z1372⟩,⟨(R (R Z2289 u100 100) u107 107),Z6834,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3359,(R Z7518 u18 18),Z3359,Z3359⟩⟩,⟨⟨(R Z678 u30 30),Z4929,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1598,Z5766,Z1598,Z1598⟩,⟨Z2463,(R (R Z6949 u18 18) u28 28),Z2463,Z2463⟩,⟨Z3570,Z7708,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R (R Z5133 u84 84) u100 100),Z938,Z938⟩,⟨(R u38 Z1879 38),Z6246,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 Z2852 120),Z7152,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5433,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u58 58),Z6756,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3055 121),(R Z7400 u18 18),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4604 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1427,Z5628,Z1427,Z1427⟩,⟨Z2332,Z6859,Z2332,Z2332⟩,⟨Z3433,(R Z7543 u18 18),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z714 7),Z4986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5795 u107 107),Z1649,Z1649⟩,⟨Z2507,Z7009,Z2507,Z2507⟩,⟨Z3620,(R Z7750 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5167 u84 84),Z1046,Z1046⟩,⟨(R (R u38 Z1945 38) u54 54),Z6518,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u120 Z2907 120),Z7199,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4322 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),Z5465,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,Z6780,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4655,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5668 u100 100),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6885,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z5017,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5830,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z7055,Z2626,Z2626⟩,⟨Z3689,Z7795,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,Z5050,Z808,Z808⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2719,(R Z7088 u18 18),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R (R Z5249 u100 100) u107 107),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z6723,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7265,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z4463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z6810,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3318,(R Z7498 u18 18),Z3318,Z3318⟩⟩,⟨⟨Z647,(R Z4908 u84 84),Z647,Z647⟩,⟨(R u93 Z1581 93),(R Z5703 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2441,Z6911,Z2441,Z2441⟩,⟨Z3531,(R Z7651 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5101 u84 84),Z859,Z859⟩,⟨Z1823,Z6107,Z1823,Z1823⟩,⟨(R Z2770 u125 125),(R Z7130 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4103,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5285,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R (R Z7310 u18 18) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4559,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1378,Z5612,Z1378,Z1378⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6841 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3378,(R (R Z7525 u18 18) u28 28),Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4957 u107 107),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5772,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R Z6954 u18 18),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3579,Z7727,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R Z5149 u84 84),Z954,Z954⟩,⟨(R Z1919 u102 102),Z6322,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2856 120),Z7158,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4186 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5439,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u58 58),Z6760,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3071,(R Z7404 u18 18),Z3071,Z3071⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4618 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5636,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6864,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3443,(R Z7548 u18 18),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4992 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u128 128),(R Z5801 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2544 121),Z7037,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,(R Z7759 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3874,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1058 93),(R Z5174 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z6550 u28 28),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u120 Z2914 120),(R (R Z7205 u18 18) u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4335 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),Z5471,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2209,Z6787,Z2209,Z2209⟩,⟨(R u126 Z3206 126),(R Z7449 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4667,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5673 u100 100) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2402,Z6889,Z2402,Z2402⟩,⟨Z3500,(R Z7592 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z771 12),(R Z5022 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),Z5837,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z7059,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7800,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5058 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z6002,Z1787,Z1787⟩,⟨(R Z2743 u54 54),(R Z7094 u18 18),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z268,Z4055,Z268,Z268⟩,⟨Z1119,(R Z5257 u100 100),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z7269,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4476 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z5505,Z1359,Z1359⟩,⟨Z2256,Z6814,Z2256,Z2256⟩,⟨Z3326,(R Z7507 u18 18),Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4913 u84 84),Z657,Z657⟩,⟨Z1586,(R Z5754 u107 107),Z1586,Z1586⟩,⟨(R Z2450 u107 107),Z6924,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3546,Z7675,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5119 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7137,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4119,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z7322 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4583,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1385,(R Z5617 u107 107),Z1385,Z1385⟩,⟨Z2304,(R Z6845 u28 28),Z2304,Z2304⟩,⟨Z3386,(R (R Z7530 u18 18) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z701 u110 110),Z4962,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1633,Z5782,Z1633,Z1633⟩,⟨Z2487,(R Z6961 u28 28),Z2487,Z2487⟩,⟨Z3611,(R Z7741 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R Z967 u84 84),(R Z5156 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z6366 u18 18),Z1923,Z1923⟩,⟨(R u120 Z2860 120),Z7176,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,Z4215,Z334,Z334⟩,⟨Z1194,(R (R Z5445 u100 100) u107 107),Z1194,Z1194⟩,⟨Z2177,(R Z6769 u28 28),Z2177,Z2177⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7410 u18 18),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4630,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1476 93),Z5646,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2347 u125 125),Z6869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3449,(R Z7557 u18 18),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),(R Z4997 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5812 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z7042,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,Z7769,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3878,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,(R Z5186 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6614,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7217 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5476 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2214,(R Z6793 u18 18),Z2214,Z2214⟩,⟨Z3231,Z7463,Z3231,Z3231⟩⟩,⟨⟨Z621,Z4695,Z621,Z621⟩,⟨(R u126 Z1542 126),(R (R Z5679 u100 100) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2413,Z6893,Z2413,Z2413⟩,⟨Z3506,Z7601,Z3506,Z3506⟩⟩,⟨⟨Z778,(R Z5028 u107 107),Z778,Z778⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z7065,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3715,Z7809,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6018,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2755,Z7103,Z2755,Z2755⟩⟩,⟨⟨Z294,(R Z4074 u100 100),Z294,Z294⟩,⟨Z1125,Z5273,Z1125,Z1125⟩,⟨(R u38 Z2041 38),(R Z6734 u18 18),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5590 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2260 12),Z6823,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3339,(R Z7514 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z674,(R Z4919 u84 84),Z674,Z674⟩,⟨(R u93 Z1592 93),(R Z5760 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,⟨Z3564,(R Z7696 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z921,(R (R Z5128 u84 84) u100 100),Z921,Z921⟩,⟨(R Z1842 u52 52),Z6158,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2848 u56 56),Z7147,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4142 u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5308,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,Z6752,Z2147,Z2147⟩,⟨(R u57 Z3034 57),(R Z7357 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4594 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1390,(R Z5623 u107 107),Z1390,Z1390⟩,⟨Z2318,Z6853,Z2318,Z2318⟩,⟨Z3425,(R Z7536 u18 18),Z3425,Z3425⟩⟩,⟨⟨Z705,Z4981,Z705,Z705⟩,⟨Z1638,(R Z5789 u107 107),Z1638,Z1638⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6993 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3615,(R Z7745 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5161 u84 84) u107 107),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z1933 38),(R Z6410 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2866,(R Z7192 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z338 7),Z4235,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z5450 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2187 u110 110),Z6774,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u116 Z3117 116),Z7419,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z553 12),Z4642,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u93 Z1485 93),(R (R Z5663 u100 100) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2358 62),Z6877,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3455,(R Z7565 u18 18),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),(R Z5012 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),Z5819,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58),Z7047,(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58),(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58)⟩,⟨Z3674,Z7778,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3882,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5210 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4363,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5481,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z6797 u18 18),Z2244,Z2244⟩,⟨Z3254,Z7470,Z3254,Z3254⟩⟩,⟨⟨(R u93 Z628 93),Z4704,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1562,(R Z5685 u100 100),Z1562,Z1562⟩,⟨Z2425,Z6897,Z2425,Z2425⟩,⟨Z3512,Z7613,Z3512,Z3512⟩⟩,⟨⟨Z794,Z5034,Z794,Z794⟩,⟨(R u50 Z1726 50),Z5868,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 Z2647 116),Z7075,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3722,Z7826,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),Z5041,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5962,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2665,(R Z7084 u18 18),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,Z5239,Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z6717 u18 18),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z7252 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4450,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5490,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2249 12),(R Z6802 u18 18),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7493 u18 18),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z637 93),Z4730,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1578,(R Z5698 u100 100),Z1578,Z1578⟩,⟨Z2431,Z6904,Z2431,Z2431⟩,⟨Z3527,(R Z7647 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5095 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z6054,Z1819,Z1819⟩,⟨(R Z2766 u125 125),Z7125,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4088 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z5281 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4510 u100 100),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1373,(R Z5608 u107 107),Z1373,Z1373⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6835,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3372,(R (R Z7522 u18 18) u28 28),Z3372,Z3372⟩⟩,⟨⟨Z679,Z4933,Z679,Z679⟩,⟨Z1604,Z5767,Z1604,Z1604⟩,⟨Z2472,(R Z6950 u18 18),Z2472,Z2472⟩,⟨Z3572,Z7713,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R (R Z5136 u84 84) u100 100),Z940,Z940⟩,⟨Z1897,(R Z6255 u28 28),Z1897,Z1897⟩,⟨(R u120 Z2853 120),Z7153,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4171 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5434 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u58 58),Z6757,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3057 121),(R (R Z7401 u18 18) u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4606 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5630,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,⟨Z3434,(R Z7545 u18 18),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),Z4987,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u128 128),(R Z5797 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7017,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3621,(R Z7751 u28 28),Z3621,Z3621⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R Z1049 u29 29),(R Z5168 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z1946 38),(R Z6534 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 Z2908 120),(R Z7202 u18 18),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4330,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),Z5466,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2200,(R Z6783 u28 28),Z2200,Z2200⟩,⟨(R u62 Z3182 62),(R Z7445 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4658,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5670 u100 100),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 Z2367 62),Z6886,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5831,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7056,Z2629,Z2629⟩,⟨Z3691,Z7797,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),Z5052,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1767,Z5986,Z1767,Z1767⟩,⟨Z2735,(R Z7089 u18 18),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5250 u100 100),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6724,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7266,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4466,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,Z5501,Z1352,Z1352⟩,⟨Z2253,Z6811,Z2253,Z2253⟩,⟨Z3319,(R (R Z7502 u18 18) u28 28),Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R Z4909 u84 84) u100 100),Z652,Z652⟩,⟨(R u93 Z1582 93),(R Z5704 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2443,Z6912,Z2443,Z2443⟩,⟨Z3533,Z7660,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5115 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z6114 u18 18),Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z7132 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4114,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5287,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6744,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7312 u18 18),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4563,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1379,Z5613,Z1379,Z1379⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6842 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3382,(R (R Z7526 u18 18) u28 28),Z3382,Z3382⟩⟩,⟨⟨Z690,Z4958,Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5773,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z6955 u18 18),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3608,(R Z7733 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z956,(R Z5150 u84 84),Z956,Z956⟩,⟨(R Z1920 u102 102),(R Z6354 u18 18),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2857 120),Z7160,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4203,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7405 u18 18),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4619 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5637,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6865,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3445,(R Z7549 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4993 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u128 128),(R Z5807 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),Z7038,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7760 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3875,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1064 93),(R Z5176 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1977,(R Z6559 u28 28),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7206 u18 18),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4338,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z5472,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2210,Z6788,Z2210,Z2210⟩,⟨(R u126 Z3208 126),(R Z7450 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4668,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5675 u100 100) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2404,Z6890,Z2404,Z2404⟩,⟨Z3501,(R Z7593 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z773,(R Z5024 u107 107),Z773,Z773⟩,⟨(R u65 Z1703 65),Z5843,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z7061,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,Z7802,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z5060 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z6003,Z1788,Z1788⟩,⟨(R Z2744 u54 54),(R Z7097 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z284,Z4062,Z284,Z284⟩,⟨Z1121,Z5269,Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6731,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7271,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4478 u100 100) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,Z5508,Z1361,Z1361⟩,⟨(R u12 Z2257 12),Z6815,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3328,(R Z7508 u18 18),Z3328,Z3328⟩⟩,⟨⟨Z663,(R Z4914 u84 84),Z663,Z663⟩,⟨Z1588,(R Z5756 u107 107),Z1588,Z1588⟩,⟨Z2451,Z6928,Z2451,Z2451⟩,⟨Z3548,(R Z7690 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5120 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1833,(R Z6131 u28 28),Z1833,Z1833⟩,⟨Z2825,Z7141,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4123 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5297,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6749,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z7335,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4586,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1386,(R Z5618 u107 107),Z1386,Z1386⟩,⟨Z2310,(R Z6847 u28 28),Z2310,Z2310⟩,⟨Z3388,(R Z7532 u18 18),Z3388,Z3388⟩⟩,⟨⟨(R Z702 u110 110),Z4964,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1634,Z5784,Z1634,Z1634⟩,⟨Z2489,(R Z6972 u28 28),Z2489,Z2489⟩,⟨Z3612,(R Z7742 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5157 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1925 38),(R Z6370 u18 18),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2863,Z7184,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),(R Z4219 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5446 u100 100),Z1196,Z1196⟩,⟨(R Z2183 u110 110),Z6771,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3105 116),(R Z7413 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z548 12),Z4631,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u93 Z1479 93),Z5648,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u62 Z2351 62),Z6870,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,(R Z7558 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R Z4998 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5813 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u114 114),(R Z7043 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3663,Z7771,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3879,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1079,(R Z5188 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6634,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7219,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4351,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5477 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2215,(R Z6794 u18 18),Z2215,Z2215⟩,⟨(R Z3232 u64 64),Z7464,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z623 u29 29),Z4701,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 Z1546 126),(R Z5680 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,Z6894,Z2415,Z2415⟩,⟨Z3508,Z7602,Z3508,Z3508⟩⟩,⟨⟨Z782,Z5029,Z782,Z782⟩,⟨(R u50 Z1715 50),Z5852,(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨(R u116 Z2644 116),(R Z7068 u18 18),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3716,Z7818,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5090 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),Z6030,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2757,Z7112,Z2757,Z2757⟩⟩,⟨⟨(R Z295 u102 102),Z4082,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1126,Z5275,Z1126,Z1126⟩,⟨(R Z2055 u56 56),Z6735,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4495 u100 100),Z436,Z436⟩,⟨Z1368,(R Z5591 u100 100),Z1368,Z1368⟩,⟨(R u12 Z2261 12),(R Z6829 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3341,(R Z7515 u18 18),Z3341,Z3341⟩⟩,⟨⟨(R Z675 u30 30),(R Z4920 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1594 93),Z5761,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2458,(R Z6946 u18 18),Z2458,Z2458⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R (R Z5129 u84 84) u100 100) u107 107),Z924,Z924⟩,⟨(R Z1844 u52 52),Z6182,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2849 u56 56),Z7148,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4154 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5309,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z6753,Z2149,Z2149⟩,⟨(R u121 Z3045 121),Z7392,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,(R Z4595 u107 107),Z493,Z493⟩,⟨Z1391,(R Z5624 u107 107),Z1391,Z1391⟩,⟨Z2319,Z6856,Z2319,Z2319⟩,⟨Z3427,(R Z7539 u18 18),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z4982 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5791 u107 107),Z1640,Z1640⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6995 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3616,(R Z7747 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5163 u84 84) u107 107),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z1937 38),Z6422,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2869,Z7194,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z339 7),Z4239,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z5452 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2188 u110 110),Z6775,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3120 u128 128),(R Z7424 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4643,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u93 Z1487 93),(R Z5664 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2360 62),Z6878,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z7568 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),Z5013,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,Z5821,Z1680,Z1680⟩,⟨(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),Z7048,(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58)⟩,⟨Z3675,Z7779,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5213 u107 107),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7244,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,Z4366,Z386,Z386⟩,⟨(R u121 Z1277 121),Z5484,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z6798 u18 18),Z2245,Z2245⟩,⟨Z3255,Z7471,Z3255,Z3255⟩⟩,⟨⟨Z629,Z4706,Z629,Z629⟩,⟨Z1563,(R Z5686 u100 100),Z1563,Z1563⟩,⟨Z2426,Z6898,Z2426,Z2426⟩,⟨Z3515,Z7614,Z3515,Z3515⟩⟩,⟨⟨Z798,Z5035,Z798,Z798⟩,⟨(R u50 (R u38 Z1729 38) 50),Z5871,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R u116 Z2648 116),Z7077,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3724,Z7827,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),Z5047,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5963,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7085 u18 18) u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3915,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5243,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6719,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4451,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5492,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2250,(R Z6803 u18 18),Z2250,Z2250⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7494 u18 18),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4731,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1579 u29 29),(R Z5700 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2435,Z6905,Z2435,Z2435⟩,⟨Z3528,(R Z7648 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5097 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z6062 u28 28),Z1820,Z1820⟩,⟨(R Z2767 u125 125),(R Z7128 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4090,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5283 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7303,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z453 12),(R Z4511 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,Z5609,Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6839 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3373,(R (R Z7523 u18 18) u28 28),Z3373,Z3373⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨(R Z2475 u64 64),(R Z6952 u18 18),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,Z7714,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R (R Z5137 u84 84) u100 100),Z942,Z942⟩,⟨Z1911,Z6270,Z1911,Z1911⟩,⟨(R u120 Z2854 120),Z7154,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5435,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),Z6758,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3059 121),(R Z7402 u18 18),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R Z4614 u107 107),Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),Z5631,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z6862,Z2336,Z2336⟩,⟨Z3437,(R Z7546 u18 18),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u128 128),(R Z5798 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7027,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3868,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1051 93),(R Z5170 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z6538 u28 28),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7203 u18 18),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5468,Z1222,Z1222⟩,⟨Z2204,Z6785,Z2204,Z2204⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z7446 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4660,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5671 u100 100),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6887 u18 18),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3475,(R Z7590 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z759 12),Z5020,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1698 65),Z5833,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7057,Z2632,Z2632⟩,⟨Z3696,Z7798,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),Z5053,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,(R Z5990 u28 28),Z1773,Z1773⟩,⟨(R Z2740 u54 54),(R Z7090 u18 18),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z247,(R Z4049 u84 84),Z247,Z247⟩,⟨Z1113,(R Z5254 u100 100),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z6725,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z7267,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4474 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z5502,Z1355,Z1355⟩,⟨Z2254,Z6812,Z2254,Z2254⟩,⟨Z3321,(R Z7505 u18 18),Z3321,Z3321⟩⟩,⟨⟨Z653,(R Z4911 u84 84),Z653,Z653⟩,⟨(R u93 Z1583 93),(R Z5707 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2448 u107 107),(R Z6918 u18 18),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3534,Z7668,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5117 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1827,(R Z6115 u18 18),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7133 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5290,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7314 u18 18),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,Z4571,Z473,Z473⟩,⟨Z1381,Z5615,Z1381,Z1381⟩,⟨Z2295,(R Z6843 u28 28),Z2295,Z2295⟩,⟨Z3384,(R (R Z7527 u18 18) u28 28),Z3384,Z3384⟩⟩,⟨⟨Z692,Z4959,Z692,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),Z5779,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z6956 u18 18),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3609,(R Z7734 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5152 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1921 u102 102),(R (R Z6362 u18 18) u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2858 120),Z7163,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4206 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,Z5442,Z1183,Z1183⟩,⟨Z2166,Z6764,Z2166,Z2166⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7407 u18 18),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4623,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5643,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6866,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3446,(R Z7553 u18 18),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4994 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5809 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7039 u18 18),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,⟨(R u93 Z1067 93),(R Z5177 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1981 7),Z6602,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7208 u18 18),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4339,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5473 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7452 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5676 u100 100) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2407,(R Z6891 u28 28),Z2407,Z2407⟩,⟨Z3503,(R Z7594 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z774,(R Z5025 u107 107),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z7063,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3712,Z7803,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R Z5064 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,Z6010,Z1790,Z1790⟩,⟨Z2749,Z7100,Z2749,Z2749⟩⟩,⟨⟨Z287,Z4063,Z287,Z287⟩,⟨Z1123,Z5270,Z1123,Z1123⟩,⟨Z2024,Z6732,Z2024,Z2024⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4483 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5588 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2258 12),Z6821,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3333,(R Z7509 u18 18),Z3333,Z3333⟩⟩,⟨⟨Z667,(R Z4916 u84 84),Z667,Z667⟩,⟨(R u93 Z1590 93),(R Z5757 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2452 u107 107),Z6934,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3550,(R Z7692 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5122 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z6134,Z1836,Z1836⟩,⟨Z2836,Z7145,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R Z4124 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R Z6750 u18 18),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),(R Z7354 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4590 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1388,(R Z5620 u107 107),Z1388,Z1388⟩,⟨Z2313,Z6849,Z2313,Z2313⟩,⟨Z3390,(R Z7534 u18 18),Z3390,Z3390⟩⟩,⟨⟨(R Z703 u110 110),Z4965,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1635,Z5785,Z1635,Z1635⟩,⟨Z2498,Z6976,Z2498,Z2498⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z5158 u84 84) u107 107),Z969,Z969⟩,⟨(R u38 Z1928 38),(R Z6382 u18 18),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2864,(R Z7188 u18 18),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),Z4223,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R Z5447 u100 100),Z1203,Z1203⟩,⟨(R Z2185 u110 110),Z6772,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u116 Z3106 116),Z7416,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z550 12),Z4634,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u93 Z1481 93),Z5649,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 Z2354 62),Z6874,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,(R Z7560 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),(R Z5000 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R Z5816 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7045,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3666,Z7772,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3880,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5189 u84 84),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u7 Z1990 7),Z6638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z7220,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4354,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5479 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2242,(R Z6795 u18 18),Z2242,Z2242⟩,⟨(R Z3233 u64 64),Z7465,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4702,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,(R Z5682 u100 100),Z1553,Z1553⟩,⟨Z2417,Z6895,Z2417,Z2417⟩,⟨Z3509,Z7605,Z3509,Z3509⟩⟩,⟨⟨Z787,Z5031,Z787,Z787⟩,⟨(R u38 Z1723 38),Z5864,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2645 116),(R Z7072 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3718,Z7823,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z5092 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6031,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2758,(R Z7118 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R Z296 u102 102),Z4083,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,Z5276,Z1127,Z1127⟩,⟨(R u120 Z2064 120),Z6737,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2963 121),Z7283,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4499 u100 100),Z440,Z440⟩,⟨Z1369,(R Z5594 u100 100),Z1369,Z1369⟩,⟨(R u12 Z2262 12),Z6831,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3351,(R Z7516 u18 18),Z3351,Z3351⟩⟩,⟨⟨(R Z676 u30 30),(R Z4925 u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1595 93),Z5763,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2459,(R Z6947 u18 18),Z2459,Z2459⟩,⟨Z3568,Z7705,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5130 u84 84) u100 100),Z926,Z926⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z7149,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4158 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5312,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R Z6754 u28 28),Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z7398 u18 18),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4602 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1392,Z5625,Z1392,Z1392⟩,⟨Z2320,Z6857,Z2320,Z2320⟩,⟨Z3428,(R Z7540 u18 18),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4983,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5792 u107 107),Z1643,Z1643⟩,⟨(R Z2505 u128 128),(R Z6996 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3618,(R Z7748 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5164 u84 84) u107 107),Z1023,Z1023⟩,⟨(R u38 Z1939 38),Z6434,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2877,Z7195,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z340 7),Z4247,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5453 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,Z6776,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7428,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4646,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u93 Z1490 93),(R Z5665 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6880,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),Z5014,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5822,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58),Z7049,(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58),(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58)⟩,⟨Z3677,Z7781,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5218,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z7248 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4422 u100 100),Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5486,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u12 Z2246 12),(R Z6799 u18 18),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3256,Z7483,Z3256,Z3256⟩⟩,⟨⟨(R u93 Z631 93),Z4707,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1571,(R Z5688 u100 100),Z1571,Z1571⟩,⟨Z2427,Z6900,Z2427,Z2427⟩,⟨Z3519,Z7623,Z3519,Z3519⟩⟩,⟨⟨Z799,Z5037,Z799,Z799⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5883,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u116 Z2649 116),Z7078,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3733,Z7845,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35927 ok35927)
