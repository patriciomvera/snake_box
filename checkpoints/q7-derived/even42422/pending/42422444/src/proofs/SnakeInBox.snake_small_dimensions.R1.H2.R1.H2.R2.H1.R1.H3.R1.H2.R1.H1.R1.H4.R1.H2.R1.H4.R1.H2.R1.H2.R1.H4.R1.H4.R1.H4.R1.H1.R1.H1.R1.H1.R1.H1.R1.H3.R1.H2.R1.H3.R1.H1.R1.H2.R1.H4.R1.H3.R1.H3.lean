import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s37090 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749693805658123) (lf 108864000032838) (lf 90117)) (node (lf 29140078338083) (lf 954865381221548084) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 1103464381204840456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 6494001586253917896712) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 1008916274136809483) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 8043645207327418089526) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695945) (lf 1130514567077117972) (lf 1695945) (lf 1695945)) (node (lf 3260675) (lf 7453205258689818394636) (lf 3260675) (lf 3260675))) (node (node (lf 14295474325) (lf 7084369465202851627036) (lf 14295474325) (lf 14295474325)) (node (lf 11363716796102272647188) (lf 1116994970223034426) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885013) (lf 137999715991588) (lf 16711885013) (lf 16711885013)) (node (lf 3391797) (lf 891794097059708948) (lf 3391797) (lf 3391797))) (node (node (lf 14832378013) (lf 7084369473998944649260) (lf 14832378013) (lf 14832378013)) (node (lf 105015911309487) (lf 8486529204579442917448) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 1130514570298343492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 855774096133701668) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 109955995041803) (lf 7969885260326791331908) (lf 1335443)) (node (lf 1368103) (lf 954873077803057204) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1130511267736879112) (lf 48933166964745) (lf 48933166964745)) (node (lf 958549) (lf 7305703361494888349704) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 119855827861590) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 8265096208204882935862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1103486372377247766) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 747674510937079820) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 8265006121918684200988) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 900825485704495168) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 134701315325990) (lf 15101304989) (lf 15101304989)) (node (lf 3244351) (lf 7969849206241004863510) (lf 3244351) (lf 3244351))) (node (node (lf 270367) (lf 8412580083304722071596) (lf 270367) (lf 270367)) (node (lf 106115691323553) (lf 8486511196778003169364) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 1130534361910591562) (lf 7047274597) (lf 7047274597)) (node (lf 3359091) (lf 101166210678822) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 954863182198259723) (lf 13221568645) (lf 13221568645)) (node (lf 3288653833) (lf 123151745466420) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 1130491476795719692) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130791) (lf 7969876220142187741192) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 1026943867054456843) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1130500274231050272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326231) (lf 7305766414088694906892) (lf 3326231) (lf 3326231))) (node (node (lf 14563942537) (lf 981870486714236956) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 8486484164185122619456) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 138001058758704) (lf 15101304993) (lf 15101304993)) (node (lf 3490121) (lf 792721502327144480) (lf 3490121) (lf 3490121))) (node (node (lf 10625756967207516225552) (lf 9150539918246993887276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1117015860944044118) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 7969624018563054534664) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 828759099868315690) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 954868679756480519) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1117018059967332404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 22280749068) (lf 134699570495500) (lf 22280749068) (lf 22280749068)) (node (lf 2056429) (lf 6493920523659648335884) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 774704903586414620) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 9150449853951027707962) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 1103475378200330276) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522857) (lf 738671709728833556) (lf 3522857) (lf 3522857))) (node (node (lf 14698143891) (lf 1035913683316555804) (lf 14698143891) (lf 14698143891)) (node (lf 12684992669) (lf 954873079279550536) (lf 12684992669) (lf 12684992669)) (node (lf 13134604255219359170596) (lf 138002266783818) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342681) (lf 8781397866791225835556) (lf 3342681) (lf 3342681))) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958065) (lf 675614717875765256) (lf 1958065) (lf 1958065)) (node (lf 85765396856843) (lf 7969885249331675054128) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 286731) (lf 954857684640038923) (lf 118759604682840) (lf 286731)) (node (lf 3557072901) (lf 1026922976333217844) (lf 3557072901) (lf 3557072901)) (node (lf 127007083520195) (lf 1103472077786349576) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 94568470151309) (lf 1035937874518523976) (lf 94568470151309) (lf 94568470151309)) (node (lf 95119232770189) (lf 864791191127326774) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 1103512760522489876) (lf 1843345) (lf 1843345)) (node (lf 3416479) (lf 6493992581253686394892) (lf 3416479) (lf 3416479))) (node (node (lf 47832446984211) (lf 8043600157037493141532) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578662) (lf 8486511182484352008250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1130500274633703462) (lf 16711885001) (lf 16711885001)) (node (lf 3522869) (lf 6125057705276382412822) (lf 3522869) (lf 3522869))) (node (node (lf 12684861581) (lf 8412535047308448284716) (lf 12684861581) (lf 12684861581)) (node (lf 864796144299327646) (lf 1117002666804592712) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 108203214782563297027211302) (lf 1130534361507938372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457383) (lf 972867686445547556) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 119852807651339) (lf 972885278631592004) (lf 1089541)) (node (lf 6912663591) (lf 1026930672914726964) (lf 6912663591) (lf 6912663591)) (node (lf 57729259970569) (lf 1130514566271811592) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 125353386082390) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 981884780365398070) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130514567211335702) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 12416458903) (lf 7822320292945868685340) (lf 12416458903) (lf 12416458903)) (node (lf 135801968320663) (lf 8265096213702441074752) (lf 135801968320663) (lf 135801968320663)) (node (lf 794715) (lf 1130500274902138922) (lf 794715) (lf 794715)) (node (lf 3440961) (lf 8781541974282720559126) (lf 3440961) (lf 3440961))) (node (node (lf 1319071) (lf 900814489246040108) (lf 1319071) (lf 1319071)) (node (lf 869299194305118384) (lf 1026937270387376212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738633) (lf 134706147213416) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 855775195645329446) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 1008906378532012043) (lf 11074183301) (lf 11074183301)) (node (lf 7046832165) (lf 136347495612468) (lf 7046832165) (lf 7046832165)) (node (lf 7181262915) (lf 1130494775330652172) (lf 7181262915) (lf 7181262915)) (node (lf 2039929) (lf 891787499989942280) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 123152416636939) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 1026920777712959542) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 1103489671583268896) (lf 48934106587159) (lf 48934106587159)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077))) (node (node (lf 972865490509791368) (lf 85769021210652) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 172627486793770) (lf 1008911876761583680) (lf 172627486793770) (lf 172627486793770)) (node (lf 6913040483) (lf 1103490772168654896) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 101165808025632) (lf 3457357) (lf 3457357))) (node (node (lf 12953329823) (lf 1035922479141011500) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 126450951569494) (lf 14161633475) (lf 14161633475)) (node (lf 7449960551) (lf 7010429355525432049672) (lf 7449960551) (lf 7449960551)) (node (lf 3539325) (lf 855785095679164458) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13490004101) (lf 981890277923356683) (lf 13490004101) (lf 13490004101)) (node (lf 837765199746654370) (lf 7379535399074901999670) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 1130491477332590612) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 7305577262904345001996) (lf 2007261) (lf 2007261))) (node (node (lf 1466515) (lf 9150359765465805717532) (lf 1466515) (lf 1466515)) (node (lf 1466419) (lf 8412616119798322495546) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867))) (node (node (lf 119857371906194) (lf 837764092583641132) (lf 119857371906194) (lf 119857371906194)) (node (lf 4362592315) (lf 1026930672914841672) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 134706147819630) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 765702103586127908) (lf 3490139) (lf 3490139))) (node (node (lf 11208532131) (lf 864791188308672564) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 9150621011627589025888) (lf 125908377182341) (lf 125908377182341)) (node (lf 958563) (lf 6493974564656153624584) (lf 958563) (lf 958563)) (node (lf 900805696441352220) (lf 1071953475720249392) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667399) (lf 882809987549134910) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 954868679756480564) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 1103475376321282056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056371) (lf 8781397851398063046664) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 116557292945492) (lf 385041) (lf 385041)) (node (lf 103915728511117) (lf 8043681236124437119030) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1130493676490096662) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 738667311682322444) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965446) (lf 9150404801462079504412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 9150611983537613340730) (lf 101717107957927) (lf 101717107957927)) (node (lf 190221619183690) (lf 1130507971215212582) (lf 190221619183690) (lf 190221619183690)) (node (lf 3473719) (lf 7305658333195195957270) (lf 3473719) (lf 3473719))) (node (node (lf 103914654638221) (lf 7379535393577343860780) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 1035944469373567060) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 138001997692998) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 7010555472807673069606) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 7113965579) (lf 972886378143219782) (lf 4630585349)) (node (lf 127005875364007) (lf 116554004594740) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 137997836943368) (lf 13490512069) (lf 13490512069)) (node (lf 8121147479) (lf 101164197412872) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 100062672371766) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 137998776467478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178773) (lf 828759097855049740) (lf 3178773) (lf 3178773))) (node (node (lf 14564139159) (lf 8486403079600620503068) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 981890277923536960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745559) (lf 1130512369530224682) (lf 745559) (lf 745559)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 1564831) (lf 900814490588217388) (lf 1564831) (lf 1564831)) (node (lf 869298094524989600) (lf 1008926169741606998) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13282196222757368004680) (lf 5903588682303826657288) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3449251) (lf 7969885243834116915238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 102263641784378) (lf 1105927) (lf 1105927)) (node (lf 1333122666856742920) (lf 119853881704500) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 119860593516738) (lf 134702523580428) (lf 119860593516738) (lf 119860593516738)) (node (lf 1693419988130267224) (lf 972852293282758664) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11879587985) (lf 125351439925259) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 7379562422871689527354) (lf 4362477615) (lf 4362477615)) (node (lf 5839151175) (lf 1130514567882424352) (lf 5839151175) (lf 5839151175)) (node (lf 3244321) (lf 8781541968785162420236) (lf 3244321) (lf 3244321))) (node (node (lf 972878685320413320) (lf 9150566931048665137180) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12819325107) (lf 9150611986836148224064) (lf 12819325107) (lf 12819325107)) (node (lf 15504023779) (lf 1130522265537675312) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 891800694129475616) (lf 3391829) (lf 3391829))) (node (node (lf 12953329821) (lf 981879283881033772) (lf 12953329821) (lf 12953329821)) (node (lf 5704818755) (lf 8486511200076538052698) (lf 5704818755) (lf 5704818755)) (node (lf 7449960495) (lf 666607518621007880) (lf 7449960495) (lf 7449960495)) (node (lf 3441023) (lf 855785096081817648) (lf 3441023) (lf 3441023)))) (node (node (node (lf 352267) (lf 1035933474257109003) (lf 352267) (lf 352267)) (node (lf 102266259726498) (lf 8264979114614571089974) (lf 102266259726498) (lf 102266259726498)) (node (lf 7449731143) (lf 1130494775867523092) (lf 7449731143) (lf 7449731143)) (node (lf 1810621) (lf 8781316788803793485836) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 954848888547082268) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 8265096210403906191418) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438565960) (lf 1103489671851704356) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3440941) (lf 7969786154746709934100) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 94563771777068) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 8265123239698251857992) (lf 4228309039) (lf 4228309039)) (node (lf 1099004218327990436) (lf 909831586185822270) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 7969786163542802956324) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 981884780365135924) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 1117019159479009382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 7453205256490795139080) (lf 974899) (lf 974899)) (node (lf 981870486713761803) (lf 972881985465417790) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1597573) (lf 100059182432267) (lf 7969903271426765963326) (lf 1597573)) (node (lf 1026915284114751620) (lf 1026926274868150324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 138001058430984) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 765686710423339016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647179) (lf 1026937269984591883) (lf 647179) (lf 647179)) (node (lf 8707709976289488486564) (lf 900819988146356278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 1103478675795738646) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 7010510422517748121612) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 8264979100320919928860) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 900825484362317888) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1130512369261789222) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 7305703369191469744150) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615890572) (lf 9150422824656682041388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441187619047604256) (lf 8412697198885266473044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 1130522267282505802) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539307) (lf 882806693175001126) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630814725) (lf 837769590141796363) (lf 1071967769371410506) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1035944469373550644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 1130484879725854732) (lf 13490512009) (lf 13490512009)) (node (lf 974903) (lf 855758702970912776) (lf 974903) (lf 974903))) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8486484158687564480566) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1130493677161185312) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 792710507210866700) (lf 3211543) (lf 3211543))) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 105560230510656) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 134701583761450) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 7010510433512864399392) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293649) (lf 8265096202707324796972) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 1117012562409111638) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 7010393326728413020168) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 909818391173873702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 1035930175722176523) (lf 581639) (lf 581639)) (node (lf 58827026571307) (lf 123152416636980) (lf 58827026571307) (lf 58827026571307)) (node (lf 119860593516738) (lf 1103490769752735756) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905573990584) (lf 5903624713299868942348) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1543675923) (lf 1117019159478976523) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 8265006138411358617658) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 137999447556128) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 1071933684510949388) (lf 3260711) (lf 3260711))) (node (node (lf 12550643859) (lf 9150593952646429409308) (lf 12550643859) (lf 12550643859)) (node (lf 12685107373) (lf 954873077937373256) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 828753601907441700) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454621) (lf 1008900881645305900) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778691653) (lf 1026940568922259546) (lf 6778691653) (lf 6778691653)) (node (lf 16040911055) (lf 6493929528659879837704) (lf 16040911055) (lf 16040911055)) (node (lf 9060401163) (lf 972878686393663536) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1946263557) (lf 954873081225707592) (lf 1946263557) (lf 1946263557)) (node (lf 24741897609229) (lf 9150422830154240180278) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 1103486372243030036) (lf 1958095) (lf 1958095)) (node (lf 909375) (lf 7453160222693544607756) (lf 909375) (lf 909375))) (node (node (lf 10537312403) (lf 1035913683047710748) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 1008908577555529786) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930389) (lf 1103492970386636836) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569))) (node (node (lf 156132597465100) (lf 1035922479140732972) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691405487) (lf 8412724213885960978504) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616135) (lf 134702925938750) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391845) (lf 882806693040783396) (lf 3391845) (lf 3391845))) (node (node (lf 15235113123) (lf 100062672109620) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1103458883646619656) (lf 47834058006599) (lf 47834058006599)) (node (lf 13651122103079349665842) (lf 828752500516749320) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 85769020735499) (lf 972885284000301124) (lf 85769020735499) (lf 85769020735499)))))) (node (node (node (node (node (lf 155653) (lf 837764092583575563) (lf 1071965575314260038) (lf 155653)) (node (lf 55528894275619) (lf 102260353220660) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007219) (lf 828753600028393480) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523460) (lf 1026930672914726919) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351106279510409228) (lf 8265006136212335362102) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1843407) (lf 1103500665894404116) (lf 1843407) (lf 1843407)) (node (lf 3285391) (lf 720652913172807692) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 7379517370382741323804) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461588500) (lf 981886980462428218) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136904298930377) (lf 1103512761596231716) (lf 136904298930377) (lf 136904298930377)) (node (lf 3424565) (lf 972858890352525332) (lf 3424565) (lf 3424565))) (node (node (lf 10537312397) (lf 7379517379178834346028) (lf 10537312397) (lf 10537312397)) (node (lf 105015911309471) (lf 1026930673317609544) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798918) (lf 1103500669115629636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 882795693897973796) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 116553870114827) (lf 891820485338775620) (lf 1597587)) (node (lf 3691307043) (lf 109956934729780) (lf 3691307043) (lf 3691307043)) (node (lf 57729259986953) (lf 1103490769484300296) (lf 57729259986953) (lf 57729259986953)) (node (lf 958517) (lf 7453277314084833198088) (lf 958517) (lf 958517))) (node (node (lf 1433745) (lf 119852807929867) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8412670160794827784246) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 828755799320117260) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 8412580074508629049372) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 9150485886046581620800) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 137999850209318) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 855766399552307222) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 864785693569187884) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 1008922871877861460) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 134704670769240) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391859) (lf 1071957877524906022) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 100064618528822) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 125351037157428) (lf 7046832167) (lf 7046832167)) (node (lf 14564270217) (lf 1103472078054785036) (lf 14564270217) (lf 14564270217)) (node (lf 16712130743) (lf 882780300735184904) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1008906379203444790) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 101165808132128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773))) (node (node (lf 14564139169) (lf 1008892084881113116) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115755) (lf 9150566950839874437184) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272225) (lf 1103486374122078256) (lf 15101272225) (lf 15101272225)) (node (lf 3162443) (lf 882806692772347936) (lf 3162443) (lf 3162443))) (node (node (lf 10805829789) (lf 981879282807259180) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 1035953265466703958) (lf 13624729795) (lf 13624729795)) (node (lf 1941677) (lf 630578721601978376) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 7453277332776530870314) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 954868679756480523) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 126450951569460) (lf 102816082665643) (lf 102816082665643)) (node (lf 182523896823820) (lf 1103512759985618956) (lf 182523896823820) (lf 182523896823820)) (node (lf 2056413) (lf 828743704692031500) (lf 2056413) (lf 2056413))) (node (node (lf 14161191059) (lf 8412490002516081475612) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 7822320309438543102010) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1130496975964553252) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 6494001592850987663380) (lf 3162411) (lf 3162411))) (node (node (lf 14698373279) (lf 9150620974244193681436) (lf 14698373279) (lf 14698373279)) (node (lf 864795044787617948) (lf 9150539933640156676168) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 107598678058756990325784612) (lf 134704671424600) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359067) (lf 828755800930730020) (lf 3359067) (lf 3359067))) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1026943867457142880) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941681) (lf 6051252706886319079432) (lf 1941681) (lf 1941681)) (node (lf 819740897712504843) (lf 891809490222497840) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 548875) (lf 94563771711499) (lf 130854232637544) (lf 548875)) (node (lf 6778429477) (lf 102261695397940) (lf 6778429477) (lf 6778429477)) (node (lf 127007486189767) (lf 1130493675550572552) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023603) (lf 7453232278088559411208) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 1035937872303685643) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739125901) (lf 9150449851752004452406) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159128375440) (lf 1103469879702585366) (lf 123159128375440) (lf 123159128375440)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 8264961085922410414108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1008908578226700346) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 101166210785318) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359031) (lf 738672809240461334) (lf 3359031) (lf 3359031))) (node (node (lf 14832345229) (lf 8486322023603420708908) (lf 14832345229) (lf 14832345229)) (node (lf 864796144299262110) (lf 981901273039814740) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526567) (lf 1130514570432561222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539303) (lf 1071946878650482724) (lf 3539303) (lf 3539303)))) (node (node (node (lf 872488965) (lf 123151745187851) (lf 1071964470836527172) (lf 872488965)) (node (lf 56628540137507) (lf 1035937872303685684) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745161) (lf 1103500665089097736) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 126452897726550) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1008906378532274230) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 1103500666028621846) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260687) (lf 7969759128750899150860) (lf 3260687) (lf 3260687))) (node (node (lf 14563942551) (lf 900805693153017884) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 8412670166292385923136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794711) (lf 134702523826218) (lf 794711) (lf 794711)) (node (lf 3473729) (lf 972859989864153110) (lf 3473729) (lf 3473729))) (node (node (lf 10805829783) (lf 8043681230626878980140) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118368) (lf 9150611997831264501844) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032805) (lf 138004682096744) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 8781505954281794551846) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 864793387331960843) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 1008926169741606964) (lf 7046733833) (lf 7046733833)) (node (lf 7181393995) (lf 1103475376589717516) (lf 7181393995) (lf 7181393995)) (node (lf 13872496543863466164312) (lf 8781541966586139164680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715081) (lf 1117015861950873696) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 5973401671) (lf 1130511269347491872) (lf 5973401671) (lf 5973401671)) (node (lf 3522845) (lf 882782499758440460) (lf 3522845) (lf 3522845))) (node (node (lf 972878685320429716) (lf 1116978477548617756) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 172627285393450) (lf 9150593972437638709312) (lf 172627285393450) (lf 172627285393450)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 855771897110446112) (lf 3490125) (lf 3490125))) (node (node (lf 15100813471) (lf 94565114232876) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 1117019159478976598) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833871) (lf 7231790284410349322248) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 909828291207708714) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490069641) (lf 1008911878707740736) (lf 13490069641) (lf 13490069641)) (node (lf 95669055742114) (lf 7822257256844736544822) (lf 95669055742114) (lf 95669055742114)) (node (lf 647243) (lf 1103472078591655956) (lf 647243) (lf 647243)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229))) (node (node (lf 1728659) (lf 819740897712701468) (lf 1728659) (lf 1728659)) (node (lf 3691421747) (lf 900822187169611834) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 138001058660388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326251) (lf 7969741118750436147220) (lf 3326251) (lf 3326251))) (node (node (lf 119859250970780) (lf 864785690750517292) (lf 119859250970780) (lf 119859250970780)) (node (lf 35738356211759) (lf 1035937872303800392) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307497435301) (lf 138004682702958) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 828759099465662500) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 900819985864507444) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276696404162) (lf 1117015860944126048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 958547) (lf 7010483398720960593928) (lf 958547) (lf 958547)) (node (lf 954848891969896476) (lf 882809992917844030) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1106053) (lf 1035922479140667403) (lf 7969885257028256448574) (lf 1106053)) (node (lf 125905692565637) (lf 105558888153140) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 1130496974085505032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 6494019600652427411464) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 116554004594699) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 8265042165009354391606) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 1103473178237517846) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 6272640659568023879692) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 7084387479601361141788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 9150620990736868098106) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853195) (lf 1103489671985922086) (lf 14832853195) (lf 14832853195)) (node (lf 3522871) (lf 7969741119849947774998) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682637) (lf 8264979109117012951084) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 116555346788436) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1103512763877933126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 7305703377987562766374) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 136348502523956) (lf 8781623065464292442182) (lf 1409392645)) (node (lf 819750800901554310) (lf 981901273039798324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 1103512759717183496) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354318982) (lf 136347495612427) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 1116992771199778870) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 1103512760656707606) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195157) (lf 7305703363693911605260) (lf 3195157) (lf 3195157))) (node (node (lf 10805747849) (lf 9150485866255372320796) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 1008911876090413120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 745503) (lf 1103492970789290026) (lf 745503) (lf 745503)) (node (lf 3162439) (lf 738678306798600224) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 9150485875051465343020) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1026940568519524438) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 6051162634893771505672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 891803992664358950) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 102260353220619) (lf 73735) (lf 73735)) (node (lf 1333122667527831560) (lf 1117012562409111604) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13826089154) (lf 1103486371706159116) (lf 13826089154) (lf 13826089154)) (node (lf 136905708437720) (lf 8781623031379431981064) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1319057) (lf 1117018059967332363) (lf 1319057) (lf 1319057)) (node (lf 4362477613) (lf 7822284280641524072506) (lf 4362477613) (lf 4362477613)) (node (lf 5839151127) (lf 1103500666699710496) (lf 5839151127) (lf 5839151127)) (node (lf 3277089) (lf 7969903243938975268876) (lf 3277089) (lf 3277089))) (node (node (lf 10671595667) (lf 8412724189696705167388) (lf 10671595667) (lf 10671595667)) (node (lf 12819325099) (lf 1035933474525855808) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 972865487422292000) (lf 3424597) (lf 3424597))) (node (node (lf 15100813469) (lf 9150566939844758159404) (lf 15100813469) (lf 15100813469)) (node (lf 5704851525) (lf 1008926170412744794) (lf 5704851525) (lf 5704851525)) (node (lf 7449927759) (lf 5903633718300100444168) (lf 7449927759) (lf 7449927759)) (node (lf 3473791) (lf 882806693846089776) (lf 3473791) (lf 3473791)))) (node (node (node (lf 614411) (lf 105560230330375) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 909391) (lf 1130496974890811412) (lf 909391) (lf 909391)) (node (lf 1126034063100707004) (lf 6124994649384040972300) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 46732801122309) (lf 85767678754844) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 8412670162993851039802) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495457864) (lf 1130511269615927332) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3457325) (lf 792714905257377812) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 981879282806980652) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309023) (lf 8412697192288196706376) (lf 4228309023) (lf 4228309023)) (node (lf 9003074083391570215076) (lf 1130514569895690302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 792723701350400036) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1008906378532012084) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 137997837049864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811091) (lf 720650714149552136) (lf 811091) (lf 811091)) (node (lf 1008892084880637963) (lf 104465953521726) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1204359) (lf 102258474123275) (lf 972881980096708670) (lf 1204359)) (node (lf 125355399856260) (lf 1035933474257109044) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 1103486371437723656) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 828759097586614280) (lf 2007157) (lf 2007157))) (node (node (lf 647199) (lf 1035944469373550603) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 9150485880549023481910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 1130500273559961622) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 9150422815860589019164) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 8265042170506912530496) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1103492970520854566) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 792716004769005590) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 7822284272944942678060) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 8486484175180238897236) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 134703731245130) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 891813892429758502) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 864791193073483830) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 116555346772020) (lf 3288653861) (lf 3288653861)) (node (lf 119310502125705) (lf 1103464381473275916) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798679) (lf 8781505937789120135176) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 119853881704459) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 981884781439172662) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1130494776672829472) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 909828289194442764) (lf 3227927) (lf 3227927))) (node (node (lf 14563844233) (lf 8486457122796149047324) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 1116998268757917760) (lf 16711622839) (lf 16711622839)) (node (lf 6510288929) (lf 138000118644778) (lf 6510288929) (lf 6510288929)) (node (lf 3293511) (lf 7305658338692754096160) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808796176) (lf 8412670155297269645356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 1026943867054456918) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 7231754255613330292744) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 8781559997477323096102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 102261695397899) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1117015860944044084) (lf 58827831877675) (lf 58827831877675)) (node (lf 5033730061) (lf 1103492968776024076) (lf 5033730061) (lf 5033730061)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 5570224147) (lf 136347495776267) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 8412580091001303466042) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 1130534359092019232) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 675621314945531924) (lf 3309863) (lf 3309863))) (node (node (lf 14698127507) (lf 8486529180390187106332) (lf 14698127507) (lf 14698127507)) (node (lf 12685107357) (lf 8265096218100487585864) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 138001461477438) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 7305658340891777351716) (lf 3178841) (lf 3178841))) (node (node (lf 12953329809) (lf 9150593961442522431532) (lf 12953329809) (lf 12953329809)) (node (lf 5704818693) (lf 9150612001129799385178) (lf 5704818693) (lf 5704818693)) (node (lf 16040911023) (lf 7231799291609604079624) (lf 16040911023) (lf 16040911023)) (node (lf 123154362793995) (lf 101166881767472) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 3020136461) (lf 109960223178824) (lf 3020136461) (lf 3020136461)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1130507970007253012) (lf 13893198023) (lf 13893198023)) (node (lf 210014640652350) (lf 675616916899020812) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408787) (lf 85769020932124) (lf 14295408787) (lf 14295408787)) (node (lf 837769598262853778) (lf 1026922976333447226) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272277) (lf 1130514568150859812) (lf 15101272277) (lf 15101272277)) (node (lf 3260721) (lf 7969876226739257507860) (lf 3260721) (lf 3260721))) (node (node (lf 1279039888305586188) (lf 94565113954348) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405471) (lf 8486511190180933402696) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616103) (lf 138001460822078) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424613) (lf 891813892295540772) (lf 3424613) (lf 3424613))) (node (node (lf 8338730055520019054755) (lf 1116992771199516724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1130480481410842632) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 7453223270889304653832) (lf 2023669) (lf 2023669)) (node (lf 1116978478555529244) (lf 107764488405060) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 548869) (lf 864785690750451723) (lf 972888582535184458) (lf 548869)) (node (lf 3557138469) (lf 981886979388424244) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 1103469878763061256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056439) (lf 7010510420318724866056) (lf 2056439) (lf 2056439))) (node (node (lf 85771571798148) (lf 1026930675263766600) (lf 85771571798148) (lf 85771571798148)) (node (lf 97318390292645) (lf 8412580088802280210486) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 134700107366420) (lf 1843401) (lf 1843401)) (node (lf 3293443) (lf 6125057699778824273932) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 7822239228152575868956) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1130534359360454692) (lf 15101272265) (lf 15101272265)) (node (lf 3473717) (lf 828750302432985110) (lf 3473717) (lf 3473717))) (node (node (lf 12684861589) (lf 7822239236948668891180) (lf 12684861589) (lf 12684861589)) (node (lf 7084410014100092207262) (lf 9150611991234194735176) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 108203214782563847118798886) (lf 134703328591940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 891802893152731172) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 9060401204) (lf 8781541999571487998020) (lf 1597603)) (node (lf 6912532515) (lf 981894675969933364) (lf 6912532515) (lf 6912532515)) (node (lf 57730333745221) (lf 1130512367248523272) (lf 57730333745221) (lf 57730333745221)) (node (lf 2040053) (lf 792708308187611144) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 123154362794070) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 8486457137089800208438) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 1103489670912180246) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162383) (lf 7010528436916257636364) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 8486367050803601473564) (lf 14563860629) (lf 14563860629)) (node (lf 105015642742935) (lf 954868679890862144) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329564) (lf 1103512761730449446) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375425) (lf 882787997316579350) (lf 3375425) (lf 3375425))) (node (node (lf 253975) (lf 9150449846254446313516) (lf 253975) (lf 253975)) (node (lf 106115557105825) (lf 9150593983432754987092) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032807) (lf 1103512765085892696) (lf 8121032807) (lf 8121032807)) (node (lf 3424627) (lf 7305766428382346068006) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 1008906378532012039) (lf 11074117765) (lf 11074117765)) (node (lf 7046750217) (lf 126450683002932) (lf 7046750217) (lf 7046750217)) (node (lf 972888033719779464) (lf 1130493675819008012) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781943) (lf 7453376393276635529224) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 1035951066443415563) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 9150593966940080570422) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 134702523744288) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440925) (lf 855760901994168332) (lf 3440925) (lf 3440925))) (node (node (lf 14564139145) (lf 1026906483659030556) (lf 14564139145) (lf 14564139145)) (node (lf 1414164371814629418) (lf 8412724209487914467392) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709823844512) (lf 1130507971886301232) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391821) (lf 891813892027105312) (lf 3391821) (lf 3391821))) (node (node (lf 106113677910173) (lf 1008900880974135340) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 125351439925334) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 6124985639985762959368) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 7969786166841337839658) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4899086345) (lf 105562176667712) (lf 4899086345) (lf 4899086345)) (node (lf 102815948431523) (lf 1117019159478976564) (lf 102815948431523) (lf 102815948431523)) (node (lf 22280699916) (lf 1130534357749841932) (lf 22280699916) (lf 22280699916)) (node (lf 2056381) (lf 7010429357724455305228) (lf 2056381) (lf 2056381))) (node (node (lf 1237139) (lf 8486276978811053899804) (lf 1237139) (lf 1237139)) (node (lf 12953460881) (lf 900822185827434554) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 1103478676735262756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 14698373267) (lf 1116978477548781596) (lf 14698373267) (lf 14698373267)) (node (lf 1564735) (lf 981894675970048072) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 16443179112) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440987) (lf 7453250307880231714852) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 1116987273641803820) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 9150612004428334268512) (lf 117111478853765) (lf 117111478853765)) (node (lf 15973843120) (lf 6125039683181291503624) (lf 15973843120) (lf 15973843120)) (node (lf 837755296490422283) (lf 7969903263730184568880) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 548883) (lf 1008900880973791243) (lf 7305793463174249873470) (lf 548883)) (node (lf 29140078338053) (lf 1116994970222805044) (lf 29140078338053) (lf 29140078338053)) (node (lf 927851487757353094) (lf 1103473177297993736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056419) (lf 7969741112153366380552) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 109960223342664) (lf 139275) (lf 139275)) (node (lf 103915728511141) (lf 7822320307239519846454) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1130491477466808342) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 8412535038512355262492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 9150593969139103825978) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 828753600967917590) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638229) (lf 9150404810258172526636) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144030826654) (lf 1008922871206690900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 828755801064947750) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 125351036878859) (lf 909835983359918150) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 109958276907060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098123534404) (lf 1130522262853320712) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 991351) (lf 891813890416492552) (lf 991351) (lf 991351))) (node (node (lf 1433759) (lf 126450683002891) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1026920777310191670) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 1130522263792844822) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293455) (lf 765688909446594572) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 8265042150715703230492) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 8486457142587358347328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794703) (lf 1130507971483648042) (lf 794703) (lf 794703)) (node (lf 3506497) (lf 8781623039076013375510) (lf 3506497) (lf 3506497))) (node (node (lf 12819112095) (lf 8412616112101741101100) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 9150621005030519259220) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258185) (lf 5460866824533992112136) (lf 7047258185) (lf 7047258185)) (node (lf 3408249) (lf 882796793409601574) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 900822189115768890) (lf 13221798021) (lf 13221798021)) (node (lf 7046832137) (lf 1026940568519524404) (lf 7046832137) (lf 7046832137)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 1693419988264583272) (lf 7969903241739952013320) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456905) (lf 1117015860944044043) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 9150620988537844842550) (lf 1450033) (lf 1450033)) (node (lf 5973401623) (lf 1130512368859136032) (lf 5973401623) (lf 5973401623)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785))) (node (node (lf 972878684649324680) (lf 8265123215508996046876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819341499) (lf 8486529200181396406336) (lf 12819341499) (lf 12819341499)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3539277) (lf 7305793446681575456800) (lf 3539277) (lf 3539277))) (node (node (lf 123708011454623) (lf 1116987273641639980) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 136347495776342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076833839) (lf 7305577260705321746440) (lf 61030076833839) (lf 61030076833839)) (node (lf 3383707) (lf 882798992432857130) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900799099506311300) (lf 1008911876090232843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102266259734699) (lf 837769592020877366) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731147) (lf 1130493676355878932) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 7969660049559096819724) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 837755296490618908) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 9150485882748046737466) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1103486373316771876) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375405) (lf 747678908983590932) (lf 3375405) (lf 3375405))) (node (node (lf 119859250954386) (lf 900814488306352172) (lf 119859250954386) (lf 119859250954386)) (node (lf 4362592311) (lf 109958277021768) (lf 4362592311) (lf 4362592311)) (node (lf 1099008066820260036) (lf 1103489673596534846) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 954863182198259764) (lf 12013838499) (lf 12013838499)) (node (lf 954873085387358340) (lf 9150621013826612281444) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974947) (lf 7231844327605877866504) (lf 974947) (lf 974947)) (node (lf 85770967367708) (lf 891817192172601406) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 891817186803892286) (lf 1204357)) (node (lf 94569074278532) (lf 981890277923356724) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 1130500272620437512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 1008922873824018516) (lf 253963) (lf 253963)) (node (lf 130303739076749) (lf 8412616117599299239990) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 1130494776001740822) (lf 5704933395) (lf 5704933395)) (node (lf 3227913) (lf 6494001588452941152268) (lf 3227913) (lf 3227913))) (node (node (lf 10671546515) (lf 7379535384781250838556) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 1116994970223198266) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569931) (lf 1130511269750145062) (lf 14698569931) (lf 14698569931)) (node (lf 3359035) (lf 747680008495218710) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 8412553061706957799468) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 1117009263874195540) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 1130534361642156102) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 792724800862027814) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 136347495333899) (lf 1071965570348154950) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1008922871206674484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 974951) (lf 7305766411889671651336) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 1008926169741606923) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 8265123229802647207990) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1130534358420930582) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 7453277316283856453644) (lf 3227925) (lf 3227925))) (node (node (lf 12416458901) (lf 954848888681562140) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 1026926274868330560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712783) (lf 1130514568553513002) (lf 712783) (lf 712783)) (node (lf 3211591) (lf 6494001599448057430048) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 954857684774584364) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1035947767908483158) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 6124949611188743929864) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 8781541983078813581350) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 1008908580172857402) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1026943867054456884) (lf 1400875) (lf 1400875)) (node (lf 14631420107) (lf 1130507969470382092) (lf 14631420107) (lf 14631420107)) (node (lf 136905708437688) (lf 1071931485487693832) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1450129) (lf 126452897759334) (lf 1450129) (lf 1450129)) (node (lf 35737416605713) (lf 864793388808405050) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 1130522264463933472) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211559) (lf 8781559983183671934988) (lf 3211559) (lf 3211559))) (node (node (lf 12550660253) (lf 8486511165991677591580) (lf 12550660253) (lf 12550660253)) (node (lf 9224227824150620029098) (lf 9150620994035402981440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 138000521297968) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 1071944679627227168) (lf 3473749) (lf 3473749))) (node (node (lf 106113677893777) (lf 8412724198492798189612) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778593349) (lf 9150593986731289870426) (lf 6778593349) (lf 6778593349)) (node (lf 7449927727) (lf 6051207670890045292552) (lf 7449927727) (lf 7449927727)) (node (lf 3539327) (lf 891813893100847152) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1155085) (lf 105560230330379) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8486340043499488362550) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 1103478675661520916) (lf 1695947) (lf 1695947)) (node (lf 974959) (lf 6272568601973985820684) (lf 974959) (lf 974959))) (node (node (lf 10182836931262867980292) (lf 1008892084880834588) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 954865382698156090) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498056) (lf 1103490771363348516) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3506477) (lf 101165002719252) (lf 3506477) (lf 3506477))) (node (node (lf 156132798865428) (lf 1008900880973856812) (lf 156132798865428) (lf 156132798865428)) (node (lf 96111964126363120197550110) (lf 8486484168583169130568) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820014244) (lf 1103500668712976446) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309923) (lf 8781442902787499622436) (lf 3309923) (lf 3309923))) (node (node (lf 15235080355) (lf 1026920777309929524) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276696404100) (lf 137999716098084) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 811059) (lf 6125057697579801018376) (lf 811059) (lf 811059)) (node (lf 1026906483658555403) (lf 1071961177267748926) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1335431) (lf 105557411659787) (lf 1071961172301643838) (lf 1335431)) (node (lf 1026915284114751620) (lf 105560230330420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1130507969201946632) (lf 40136939708425) (lf 40136939708425)) (node (lf 991349) (lf 7010555456314998652936) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 954863182332723254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 134702523662358) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 864776896133988380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 8412616123096857378880) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 101165136936982) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 8043645201829859950636) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 9150566961834990714964) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 138002266128458) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342703) (lf 909828290939273254) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 1117009263874179124) (lf 2617548809) (lf 2617548809)) (node (lf 14564270277) (lf 1130485979237498892) (lf 14564270277) (lf 14564270277)) (node (lf 7986798647) (lf 7305793433487435923464) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 1117012562409111563) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 1130496975696117792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 972878683977744396) (lf 3277079) (lf 3277079))) (node (node (lf 14564139157) (lf 954848890023739420) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 8265123235300205346880) (lf 16711688377) (lf 16711688377)) (node (lf 193520556769312) (lf 1130534359763107882) (lf 193520556769312) (lf 193520556769312)) (node (lf 3342663) (lf 747685506053357600) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884652048) (lf 8486457131592242069548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1035951066443415638) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 7305541231908302716936) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375485) (lf 972868785957175334) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 1116994970222805003) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1035953265466703924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 22280749124) (lf 1130514566540247052) (lf 22280749124) (lf 22280749124)) (node (lf 2056379) (lf 6124985642184786214924) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 8486367067296275890234) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 1103473179177041956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408169) (lf 720657311219318804) (lf 3408169) (lf 3408169))) (node (node (lf 14698373277) (lf 1026906484061798428) (lf 14698373277) (lf 14698373277)) (node (lf 12953559213) (lf 8412670170690432434248) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227993) (lf 7453232293481722200100) (lf 3227993) (lf 3227993))) (node (node (lf 15101075617) (lf 8486529189186280128556) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853827) (lf 9150621008329054142554) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407076245678) (lf 7305586267904576503816) (lf 131407076245678) (lf 131407076245678)) (node (lf 774704900767711243) (lf 7969849220534656024624) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 80999653353768227677749252) (lf 981894678989979720) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 7822284278442500816950) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 1103489670777962516) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 8781325796003048243212) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 1116978477548339228) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703204) (lf 1035930175722405946) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136903762026697) (lf 1103500666968145956) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309873) (lf 882786897804951572) (lf 3309873) (lf 3309873))) (node (node (lf 10805813397) (lf 1116987273641361452) (lf 10805813397) (lf 10805813397)) (node (lf 106115691372719) (lf 1008916274808094792) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273252903) (lf 1130534361105285182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 972878685588357156) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 864793387331960884) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1103463281693196296) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056437) (lf 738665112659066888) (lf 2056437) (lf 2056437)) (node (lf 1116978477548142603) (lf 909835988728627270) (lf 1116978477548142603) (lf 1116978477548142603)))))) (node (node (node (node (node (lf 155659) (lf 900814492534374444) (lf 111063023288394) (lf 155659)) (node (lf 6778363941) (lf 1008908577555300404) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 1130491476527284232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 94567664820356) (lf 1026930672914726923) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390292621) (lf 8486367065097252634678) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646737) (lf 137998642249748) (lf 1646737) (lf 1646737)) (node (lf 3318163) (lf 6272631652368769122316) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 819740899860201500) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 8412724206189379584058) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1130496976098770982) (lf 16711950553) (lf 16711950553)) (node (lf 3506485) (lf 720658410730946582) (lf 3506485) (lf 3506485))) (node (node (lf 14832345237) (lf 819749695953223724) (lf 14832345237) (lf 14832345237)) (node (lf 864796144299327662) (lf 9150620998433449492552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 108203214755541699262988326) (lf 1103512763743715396) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424615) (lf 909817291662245924) (lf 3424615) (lf 3424615)))) (node (node (node (lf 873787397950718084) (lf 5771788299) (lf 909834883848290372) (lf 873787397950718084)) (node (lf 6912598055) (lf 1008916274136809524) (lf 6912598055) (lf 6912598055)) (node (lf 48933166948361) (lf 1103492968507588616) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 8781442887394336833544) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 123151745466379) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9150539923744552026166) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 7305676342096147333132) (lf 3211535) (lf 3211535))) (node (node (lf 10805764233) (lf 9150449837458353291292) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322647) (lf 8043735284817523802176) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510305367) (lf 1130534359494672422) (lf 6510305367) (lf 6510305367)) (node (lf 3408193) (lf 891795196571336726) (lf 3408193) (lf 3408193))) (node (node (lf 516127) (lf 7822320301741961707564) (lf 516127) (lf 516127)) (node (lf 106115288670369) (lf 8486529211176512684116) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274569) (lf 1130534362850115672) (lf 7047274569) (lf 7047274569)) (node (lf 3506547) (lf 7969849215037097885734) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 7114244148) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 1103473177566429196) (lf 1663051) (lf 1663051)) (node (lf 136356019617974) (lf 7969885227341442498568) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 11879456909) (lf 123154362876000) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587207) (lf 1130507970812559392) (lf 48934106587207) (lf 48934106587207)) (node (lf 3473693) (lf 8781505939988143390732) (lf 3473693) (lf 3473693))) (node (node (lf 828750302433935496) (lf 1035913683047989276) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 172627486793778) (lf 8486511185782886891584) (lf 172627486793778) (lf 172627486793778)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3440973) (lf 909828290536620064) (lf 3440973) (lf 3440973))) (node (node (lf 123705863954589) (lf 1026915279752052780) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 1117018059967332438) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 6493920521460625080328) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 792726999885283370) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 105558888153099) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 136347495776308) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 1103469879568367636) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 7231790286609372577804) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 774704904928591900) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 8265042167208377647162) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1130500274499485732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 7010510426915794632724) (lf 3244331) (lf 3244331))) (node (node (lf 102265185861778) (lf 819749693805723692) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738356244535) (lf 1008916274136924232) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604255219358924836) (lf 16845832296) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3473755) (lf 7969759141945038684196) (lf 3473755) (lf 3473755))) (node (node (lf 2886000675) (lf 837769590141796404) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1035951066711900256) (lf 125907571875973) (lf 125907571875973)) (node (lf 974965) (lf 6272613635771236352008) (lf 974965) (lf 974965)) (node (lf 864776894657298443) (lf 972874283515314224) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548899) (lf 1026915279751708683) (lf 7969876249829001691198) (lf 548899)) (node (lf 55528894341157) (lf 900825483422728244) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1130494775062216712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056403) (lf 747672311913824264) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 1117002667811340360) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 900819986804178998) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1103472078725873686) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044238822162438) (lf 8486322014807327686684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091763) (lf 1026922976736215098) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586635) (lf 138001058676774) (lf 6107586635) (lf 6107586635)) (node (lf 3424567) (lf 7010510428015306260502) (lf 3424567) (lf 3424567))) (node (node (lf 121506840682645) (lf 7084387488397454164012) (lf 121506840682645) (lf 121506840682645)) (node (lf 860289795624386718) (lf 1026937269984608340) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143297191) (lf 134703462809670) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 828759099599880230) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 126450682724363) (lf 8781560015069509140550) (lf 2483101701)) (node (lf 127005875298467) (lf 1117002666804314164) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532535098123534344) (lf 134699302060040) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121147495) (lf 972878683709308936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 7114244107) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1035927976699150390) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 134700241584150) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326223) (lf 8781415867995595816972) (lf 3326223) (lf 3326223))) (node (node (lf 14563860617) (lf 8412616103305648078876) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 9150539929242110165056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794655) (lf 1103489672254357546) (lf 794655) (lf 794655)) (node (lf 3522881) (lf 1071939182069088278) (lf 3522881) (lf 3522881))) (node (node (lf 1302679) (lf 8486403088396713525292) (lf 1302679) (lf 1302679)) (node (lf 869299194036617376) (lf 1117009263874359380) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032777) (lf 5534653800828964536328) (lf 8121032777) (lf 8121032777)) (node (lf 3424633) (lf 7453376409769309945894) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7231862348606289805445) (lf 954865384644313146) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333122667527847972) (lf 1035947767908483124) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 99740291233317385788735498) (lf 1130500272888872972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583256) (lf 909801898499457032) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187977) (lf 1035953265466703883) (lf 1187977) (lf 1187977)) (node (lf 35737416622125) (lf 1116992771199942710) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 1103492970118201376) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 891789699013197836) (lf 3211553) (lf 3211553))) (node (node (lf 972878685320429704) (lf 8412697168098940895260) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685107371) (lf 1026926275271098432) (lf 12685107371) (lf 12685107371)) (node (lf 106993846205060452603936802) (lf 1103500667773452336) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375445) (lf 882793494874718240) (lf 3375445) (lf 3375445))) (node (node (lf 10805813393) (lf 8265123224305089069100) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 7449960527) (lf 7969660047360073564168) (lf 7449960527) (lf 7449960527)) (node (lf 3408255) (lf 891806191687614506) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 1026926274868150283) (lf 106507) (lf 106507)) (node (lf 102266125508770) (lf 8043618185729653817398) (lf 102266125508770) (lf 102266125508770)) (node (lf 647239) (lf 1103473178103300116) (lf 647239) (lf 647239)) (node (lf 1941693) (lf 666609717644263436) (lf 1941693) (lf 1941693))) (node (node (lf 46732801122323) (lf 900805692213329948) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 8043735281518988918842) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584173128) (lf 1130507971080994852) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3391789) (lf 7305703368091958116372) (lf 3391789) (lf 3391789))) (node (node (lf 119859250970770) (lf 954857684640104492) (lf 119859250970770) (lf 119859250970770)) (node (lf 4228341815) (lf 1117002666804428872) (lf 4228341815) (lf 4228341815)) (node (lf 1099008066820260004) (lf 1130512370872401982) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342687) (lf 7453277329477995986980) (lf 3342687) (lf 3342687))) (node (node (lf 15235063971) (lf 100061329932340) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 1117018059967381604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974931) (lf 7305631303900850290696) (lf 974931) (lf 974931)) (node (lf 85767678558219) (lf 909831590682116158) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1335429) (lf 1116987273641295883) (lf 8781541996272953114686) (lf 1335429)) (node (lf 125355869642914) (lf 1008911876090232884) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 134702523547656) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 7453250292487068925960) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 1026937272333533268) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 8486403093894271664182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 8043618171436002656284) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 7822320312737077985344) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020867820241098) (lf 1103490771497566246) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3391803) (lf 7231916392896497319958) (lf 3391803) (lf 3391803))) (node (node (lf 121506572181645) (lf 837764095804915756) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028256) (lf 8265123246295321624660) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 1103500669518282826) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 855785095410728998) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 837769595309211702) (lf 8781623067663315697738) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1026937269984591924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 1103463281961631756) (lf 14564270279) (lf 14564270279)) (node (lf 974935) (lf 7969849198544423469064) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8412697182392592056374) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 1103472079396962336) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162391) (lf 7969786150348663422988) (lf 3162391) (lf 3162391))) (node (node (lf 14563942549) (lf 8265096193911231774748) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 1035933474257289280) (lf 12953526455) (lf 12953526455)) (node (lf 12913153246644708950046) (lf 1103500667370799146) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3227975) (lf 828753601639006240) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 8043735273822407524396) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 119853881704534) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 6493884492663606050824) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539321) (lf 7969903258232626429990) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 1026922976333217803) (lf 319495) (lf 319495)) (node (lf 25841543503907) (lf 1035951066443415604) (lf 25841543503907) (lf 25841543503907)) (node (lf 14631395522) (lf 1103489670241091596) (lf 14631395522) (lf 14631395522)) (node (lf 1121531563521802424) (lf 5534689831825006821388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 126450951569419) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 8043645209526441345082) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839052823) (lf 134700912672800) (lf 5839052823) (lf 5839052823)) (node (lf 3227943) (lf 972854492306014220) (lf 3227943) (lf 3227943))) (node (node (lf 14698143901) (lf 1008892085552283676) (lf 14698143901) (lf 14698143901)) (node (lf 12953559227) (lf 1116998268758081600) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 6494001601647080685604) (lf 3490133) (lf 3490133))) (node (node (lf 123705863938193) (lf 8486511174787770613804) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 8486529214475047567450) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 6124994647185017716744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 116557292929035) (lf 909828291610361904) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 24740957921293) (lf 1116998268757737483) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 837769593363054646) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 134702523645972) (lf 1695943) (lf 1695943)) (node (lf 974911) (lf 7231799293808627335180) (lf 974911) (lf 974911))) (node (node (lf 10182981046450943836164) (lf 1026906483658752028) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493385) (lf 1130512369127571492) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522861) (lf 855765300040679444) (lf 3522861) (lf 3522861))) (node (node (lf 156132798865420) (lf 1026915279751774252) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691405495) (lf 9150566955237920948296) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 1130522266477199422) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 855785095276511268) (lf 3375461) (lf 3375461))) (node (node (lf 12013887651) (lf 1035927976698888244) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 138001460928574) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 6493992579054663139336) (lf 679987) (lf 679987)) (node (lf 1035913683047514123) (lf 891820490707484740) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1597575) (lf 109960223064116) (lf 7453376426261984362564) (lf 1597575)) (node (lf 125355869642884) (lf 1116998268757737524) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 1103489669972656136) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 7231916385199915925512) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 1117009263874179083) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 8043735279319965663286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 138001058545686) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7969741114352389636108) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 8043645193033766928412) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 8486403099391829803072) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1103500667102363686) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 7305766419586253045782) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 8265006130714777223212) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 8412724220483030745172) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 1103512764146368586) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 972878685722574886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 11074084997) (lf 11074084997)) (node (lf 7046750245) (lf 119852807929908) (lf 7046750245) (lf 7046750245)) (node (lf 13490495625) (lf 1103469879031496716) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 7453367386077380771848) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 1026943869403299936) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 1103478676466827296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 101164465848332) (lf 3293463) (lf 3293463))) (node (node (lf 12416458889) (lf 9150539909450900865052) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 8412697187890150195264) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 134702523875376) (lf 15101305049) (lf 15101305049)) (node (lf 3457353) (lf 7010555469509138186272) (lf 3457353) (lf 3457353))) (node (node (lf 87046201075363972919820304) (lf 954857686116761644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 123152416637014) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 7453115184498247565320) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391869) (lf 1071947978162110502) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 125351439925300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182523896823820) (lf 1103500665357533196) (lf 182523896823820) (lf 182523896823820)) (node (lf 3113076) (lf 6272559594774731063308) (lf 3113076) (lf 3113076))) (node (node (lf 1220755) (lf 7822194192156302082076) (lf 1220755) (lf 1220755)) (node (lf 106114751766673) (lf 864793390150582330) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1130494776941264932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 7010501419716539875348) (lf 3457321) (lf 3457321))) (node (node (lf 12550660243) (lf 9150611967044938924060) (lf 12550660243) (lf 12550660243)) (node (lf 12953559197) (lf 8486457146985404858440) (lf 12953559197) (lf 12953559197)) (node (lf 13134604255219359170628) (lf 134703463465030) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277145) (lf 747687705076613156) (lf 3277145) (lf 3277145))) (node (node (lf 8265006124671624773776) (lf 1026915280154820652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571876035) (lf 1117012562409242714) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958125) (lf 7969669054559328321544) (lf 1958125) (lf 1958125)) (node (lf 85770967089180) (lf 855780693203468336) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 95118293082253) (lf 1008916276754251848) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 864791189785149494) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 1103492969312894996) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 7305631306099873546252) (lf 3195139) (lf 3195139))) (node (node (lf 10537312389) (lf 6863008536317934354460) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461703188) (lf 102261695627322) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564368585) (lf 134701181108260) (lf 14564368585) (lf 14564368585)) (node (lf 3375413) (lf 7969885233938512265236) (lf 3375413) (lf 3375413))) (node (node (lf 10805813389) (lf 6863008545114027376684) (lf 10805813389) (lf 10805813389)) (node (lf 106115691372703) (lf 9150593976835685220424) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808365607) (lf 1103490773510832196) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506533) (lf 101166076461092) (lf 3506533) (lf 3506533))) (node (node (lf 3557072931) (lf 900822184887795764) (lf 3557072931) (lf 3557072931)) (node (lf 98530627489893313900199942) (lf 1130484879457419272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007267) (lf 8781388844198808289288) (lf 2007267) (lf 2007267)) (node (lf 94561490010123) (lf 972886383511928902) (lf 94561490010123) (lf 94561490010123)))))))
set_option maxRecDepth 524288 in
private def p37090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e488587768107011404146d58daa45263dd86e4a28311d48a0514788da11c46c551458d5202728a1c7a90e6d1b6e36d876d0e75450632d84549a97352c203c3b909ae101a89fc02104e144f61618270a277441466051399a9a42446a551358d76042a898d131058e199432e9135076244de0d8838aa26b0b1c32e81ad0716074488d513388ea02ca898c2c70cba0c4c879512fa1ee0272341c683013944b63d486baa1ef1aec3d486a88d071a0c35546fd8c1a181423b85908d5b02fc343c09d0d5a0b5c34386fca1e31ee435b4d6b813a43dc3494d41858e017c189823299e735041238c189357199432e80a1018a26aa605c0c9010d19f66798c0b083a33da1c4c6650cc219741c4867d21c20b1c6b5829903e209c26b5d0e121e235aa886c391037544261058bbaa1f71ccc36650f18cba0e741898386a1c319f46828d27047e36aa341c6830d7a042a33ec1b1221219f40b8804521e2021233ed10907120a3c6ab90fb186a19f412090e11a4d44160bf911a8cfb19f466d865d221a0e1a87dc67d19b604fc6b5467da2120e241478d5721f6030489682c71a4e015c8978c3522620c146b58315028a32d46d3910502161adc33e86cd0a7606f2898d12d058e349c02b910907120a3c6ab80c121f60a2469e82a500e219741c3839103761b3433e86a521ea0272897d109071244b41638d27051e09046ab512d836a44241c4828f0cca19741c7838b066e0ec2884c1b1071244ac15e865d22120e2a895c6650cc2197414e82a10586445a878c3890cca198432e80a101460e2c16f90f1053a44a6150911783d609c2878c3890cba0284051838b05be355c8788665018a030c1d8911718691cce3dc8732a24f1eec3535125835a197415e912387420e2a1c4c3891ad5448636681bca23f19741c580b30722119c88ec1bb013a43dc366511b8cba196c0b551198cca19741c39111871e0af41d843898cba44441c48d57073a0e2c88ac0a105cd441e32e81ad073e0e2a1c4d1071a7a0e2413a8d0504ee44546325117862609046935115808a0854010911383624392888d1071a7a0e2415e8d5704ea341413b8c65015a011410a802121c9443e35e879b0db11ace3dd86b2871344446b5839d1aae06c41c4865d042e341411d8d27221e0c4c1c75111836219741c5910f87120b1c15e8d271aae08ec10b8d04a21b0e7c6b5510b8f9a1e82884c39d1ad5441e32e90fca20b035c87251038d0e1b6a880c7cf0f231f043c850ff8cba196c87c50fd858609b210bc217002e087a87dc19b0cba196c0ce8cb521f303940b750f78f721a9287ac65b08de11ac6ca90911b410e263308389057a17921c4c3890cba43ce0d8838ea1e31974871c0a101460e3a86fc05f058e41ae0f482329363017c16381e9046926ae1d8838a8713437c330865b0c1a17f42b7856d20d610f483689ab071226c2835c04d21e236ac30686050846365483590e10b25437e330860d0c0a17f46d390df21c615bc2b686531b5601344d9842b21e341a461a50ef80c20eec20850ed803243ae0128214a1d3010483450e78a6227323e5c6350d2319ec3e586910f7b1ef432f50e38cc2196c30686050bfa15b432983df13ca274c22b8388a1bf437c87150e58cba196c0b750e3a1c2369c3068605196a36ac2c984cd0b4a2722827c62d209d43861898d6aa1bf0c546b54389889636821c3c389015a0e1a86ec65d05961774057838a8e2711e42ee468f8d1e1c4a344c3470e2a1c5c34886890dfe1eac38682fd0c9a08fc18450b5a16a1c520fac1f303ea186286dc625067a195286cc5010c4a0cf432b50d78c4a13f4329468d8d1a1ed286ac6290ce5434e3d690d18f821c02345c7af0d161ca41ca50cf81a6077a866c6432197189419d8654a193190c312833b0cad431e32186250672195a862c7710d1a1cb41cb50c3a0fe009a860c6910e4942fe1cb830b217b1c94385c7cd0e1542ee28490a8a173138c4e347038e060e5c3458728a16f1f2c85ac7cd0dfd42ce17f90818cbe420438150b18c3a193a857c2eb04520c223d2c7a50bf142b636287538f621d4a855c74f0ec71f343b150a98c4a194a853c6c5214b1ec438150a385ca0b7405950a186be19ca84fc2c304d14276160826aa137181c2ff84f90ca54266313856d0cda12f284bc63906da0c2284ac62109ba123c2555093802a008c1f6509188f60f0c22c508f86ba19ca846c0610819422e39c90898f361af2843c0ab004d421630f85672107197c3bd90818f621f0a83fc1ed03de186283ec06108f6103283dc0610ca6190420a50798046041a83bc09f014e077a32cc5030cb141d63128658a0e702b40ef507180b60334036506f8a8219ca836c3bd08a141ae23b806108620eec207506980b6033c21f806ca0cf016c23b8439081d114623a8450a0cb11dc21c840ca0c7197c1ca87bf0f821c9a830c3610ce5417e3e687bca0bb0b14136505b83e209a282cc61d0c9a158482bc7ad0ef31f043bc505584fe414e32f86f30f3e1f12828c44b0a21413e326904d8cf61eac825c7cd0f9541260758168a08f184c30485970b220b2411950458c3a18cc327449d893a127c01350438c3a193c2f882fca083410427184e51635410658c84ed166540fe81f8a8f09da2aaa81fc4e309ca2a4a81ecb3b16961384591503b8452093a325c61d0c95) (ReplayFast.packedGroup 6 0x1a244cb8b0f0d6e472c63691bf00c646ec19b86df2342086c2fe86610c1a15b4316861d21fe1974110805f0dce16bc380864f09b2052406f802707be2bac59090c114591c063d687af0f821ec438087510e522b7c1ca83cf0cba0da45058aeb05fa0c0c1f185f701da46f457a46e78e2a093c8c387b28dbf187412682411a461c5466c83130f5a35ec3e083930e022b7a130c6b70d12472c0318b0f18da46ec87f86110c0a4694130833522a245ba130cb0f0d6e1a244cb91cb18da199432d865d02d6198c87280df03320a2406b806323760cdc8df861d0e2a1eb43e0870115be1ecc3cf86df04e643fc182805304420c4c12780bf05a2453c6468cbd198e01c40d1836902161b9c130514f8c3a0e4c8c88d2d209e0674085807108e644ba56fc65d15be461450e4c6da1fe199430886050cc206a487291050036463c19a91c1053a03445fac2bb01661bf411a47158c3a1c5237ec5d90df91ade58786b7035243948828021238d1ade4cb8bf521fe32445878689060a014c03186650c22181433091bf237632e431680bd033a453c19a822123820a7c14c917b059a052463684d9005a0364327810b0f661adc3cf87b90dbe1a4c12785af00cd453e3328661036245bc16182bd05312c3e4cb868900c647348e78b0f23760cdc8a78313036245bc66f82bd0482339a8a7d18319c62fd487f86110c0a197419a8cef231233ac673824d05a61c5456f8a1d0f5a0d0c3e0914e99d71994331865b0cba0aec17380a1018e05ac622d0e501be0662587d0ff132e47348c186890cb61844302865d035205ac8828ceb03a2073c8e8833519de46246228b0f19cd4746892831319ce090466f51cfa39a265c67591bf0cb619740d4816b0d120cec0e88b57162a430453351cd8d12468410a91cba1fe1844302802103d2444c19a51c985a60e6a8d0c6650cc6196c32e8015009201140b6918182de06a40cc4b0f85760b9a4cbd1a10c3a092c123868900c6197438a87af0f621ca44cb8b0f23760cdc5058a1d19e70da41ca49978496468430e87150f5e1ec4394824703fa43fc3448063036a06a467990e5220a00848e39183132e08141cd8a1d23020e9c694499783fa06a488290e50042471c32e80630d1243fc679897b132e430419b89a2a34307f487f868900c619748df81a921ca44140108cf3234208148e3899713ca430419c89a2a38f1994330865d238b0a8414f91c3857209c2679c6110c0a0cbc8928cf2a37f1a2403191bf23760cec53351bf8d12018c8dd833b066e19745ab8b1521830da48604b0f8496188c344806323761c543d787b10e52082c12381fd066e17f430686610cba46fc1ca83690ade2c3a8e0c65d235946fe2fe860d0cc215bc5a751bd895613640a450c185da449c1a38247218146ee87f86110c0a051c8b8832ea3731f3c38bc7c10e2d46de02980bd033a06ec085912d0da146d60d882c7071546ce26c8544a347198c8d146e980c211dc1dd840c8d471ba43b686a2a363031c14782e68107031c1478082a35f464c39451ad83e20b0413851ab8dd200443b68684a35319e465a51a7857608ca8cfc64d2333197c3d687c10f7d465638291878f3e1b7a57fc01500762aee0cc816c8d131a2457f836f1575456e332813302720eaa88cc11f07551a36346875696070aec83546898d122bfe32d865d15fe2c0a5ecc6650cc602b405081a917b20b9a57fc53115fd1a263448abb8cb6466455d4bf7956214ac56147158c5a1932344d1870cba0bbc38a81fd0d120e1c5fb915b14391a2638a86891ab644640d691252226441401080152256085288cc1b12231454616591508d1318e432d833d233e1a248ca51a58cb619740b7816b0cca198c010801501be2f6410a51a38a7613342a28bbe97b30a3c0cc471585de468431183470e2a1f3437f82fd041617f430686610ade196c5ec85311789468632d919594a214c452346898c3a0bbc34451878cba0e441c3919505de0d1c38c87b10e1e461c84b82431af5467e32d919d97be14c45e6519b8c6619341848243072946662988ab08dcf44b43735197859a171c2f251958cba0e441c38bf713f20bb41a387150f9a1bfc39282fd072a09246bd51938f621eba8c8d0ff1945463e892912aa31b1f043a8518b8c460bb417f51898cba265c1b489a2a30f45e4860c39521821c528c2c2ed05f9460e32e826f04da008405690e4a30309541d39105188a313c13c8ce6a2ff06a4882517d8b3a416287fc1af21fd45ee32d865d22f5315632d865d005600b462a8c7b22f7037c0c1816ca2f30bbc1b78346a2cb0b3489891651a1e090c6b350e7a1ce274a8bbc479016545d615282a71a0d457e237846b22bd45ce1238cdea2e3037c8895165a2ca0b2c0d8916f8cba45ba893c623224d45be1c783370715449e176915a8dcb097c04e91270dc91b8e3dc86e2a2cb0b348a84c45a2ca3114626516d83ce1604116516b8f521b5a8b4c10b192d459e05f80bb17f5459613d827719c5458e36886958f521a528b0c65b18524244612515f9a3a424468c515d80aa027487b8112a2b70bf485a8346a2b31f3438a5157815e0e3a8aac0c1017e301a8a9c62305fa434c32651518cc21792622c2751889453e38082fca20f19743088605035a441c198838ea29b34742c08d8aa2971eec34e505f8bf2197c82f87a0a217)) (q (ReplayFast.packedGroup 6 0x8ca651d1471b2a11a46d04c718d4a027262accef055234b2620c65b08d611bc6b990911add2f665ec82b5056e34425eccd27056635f257ac6791a791e8e3e087a30bf12b7e1b68a6c94df0db45374ad78cb61974540836f15ad0dae1b58d08932f0eec25c83ec8db309041228d548daf0b841d6436b849a348a12cc5390915020e0cd80af015a196c30886050cba43fc0d881a901061b5c1b58259066a2bd46888cbb19c6328c683918304e209cc010802502da11640b88d1d00e61b641c98a6f1a124544636879b18921a8403e46d999c62bd40dd91b70da62b7c3cd8c710d4245ec03e8c4884b302bc056865b2382112436c8258889301c403991411a6909668e0836b0dae06a40d8819b00a609646968cbd017a265c04e86a908921ea40019134932f470415b82a91a7a178469444498dae06a48e08cbd017a06c4696836b0336028405680530cb6197435286a90f721ea434d86cd0d76042c22480d707220e4c0b68d2902e20b9c620827300f909664cb836b0dae06c40cd805304b2000c62a810b055e44ba12cc99706d61b5c0d8819b015e02b405380530cb6197412c816d0042008c06b845902161af43cd86ab0e72027415782b1046a35cc6be85770b1e101c6b749978352018c05e9155132e330212cc1a900c6096467381b104b233bc0b8836b0dae06a40cd8053013a1a943548c410f721ea45ec86cd0d7609dc0888cdf198133be15782a51a8909660b881b10336014c12c89971882027415782b10bc235f2620c36b0dae06a40cd80530d4a1aa43dc87a90d9a1aec085811101b2310466fc52b03793106620917b18d1265e13081a9017a45044cb8cd084b305c48e082610352066c0298075016e2f64139825904f2027435287b90d9a445c0f491a104292f6605b836b0dae06c40cd80af014e014c03e87510d3e1a7420b87a90f761aec3538111013a135c15782b11ade35f42c784128cfb163c2ee436b810606a40d8819b015e02b4029865b0cba19f457a8d1119762f646718ca31a0e460c1388273004200940f5816d08b2337c0b88d1d00e60dac3dd869d00fa312463682471a110dae35386cf013a0dac0dd4ca381062f640d88d1115ea09840cd805300e20abc04e86a90f521cdc6518d1d0b6a349c691824d0bc23422671c02b005a31248bd8c709973014c018842900cd328e0418bd90dae02bc029865b2122116468c83b3077a135c1ff841d1a292f6632d915e8cfb02bc056865b0cfa1b66235847308de43d42ee858f08aa362a33ec1b10db219f41258d7a8cfb1b648e0867d17b1324615b8d3c8cfb1b6433e87370f521aa413081a90336014c0318071055e027405e9155198232444cbc5b50bc2336a36cc67d0e6e1ea43548305035206c40cd8053132e338c6778cb900e20abc05e809c8cfb0c1436b80ad014e1b64651906b015e014c031865b19f6424422c8cf707660ef426b867d07fd338e8e0899719c5328e36c8c91860a02bc05680a70cb608cc01284590496367236cd1c1060a098436c85b5132e338c5ecc24b1a75265e05680a720d51b6618286d7015a029c0298233047207a42bb84070db234141258daa8db3163c67b824b1b211b5e87f86d71936093465846d7a1fe06c465186790bc232d2041c1a9036243fc0cd80af015a014c04186d9191a328c05e82b322fe2f648d2809d0d521ea436b823d1922265c64b81e7045a15dc2ee91a897b343fc36c824119351b660d4806317b21b64673c0bd22aa330236ccbd9010643fc0d886110c0a088419a82610352066c05780ad00a6090411e8d451982339c36c879b0d7a1b4c8a88a6f089130f623990f497b306c41228d7b17b202b40d4823d048a30f404190ff036218443028221066a09840cd80af00a6340436c879b14de06a48a88cd894df196c32e836914dd454636986bd0336014c32d865d0216044406b852702da05c40de4bd9835208f41228c3d17b2340668089971a7530f605e8cd897b3020c13081a9033602bc05680530db21e6c35e86d319b211260cd80530cb6197408581bb01ae4542041c1b101060c1c1228d7a810706c487f808304824432041d0ff010630f4015917f0362328c15981a9191a02f40cd8053015a469404e86a70f7619fc35287b90d9a1a6c13080a10cb61974111844902da05c40dd807d072209cc1734449a1fe02bc32d802301ae116400884491951020e87f917f0362328c15981a9191a02f40cd8053015a469404e86a50f721b348bd823d19222f6404151a580e201bc64b8c6d187945fe32d846b08de32a48488ca6a2a305c40b6514f88d60272886cd45060e326a5ecc171035243fc0cd8c91191a44345ec51178336028405686650cc20a7c65c910d05cd1b6615681e700e21aac36c809d045a15dc2e585dd21e9430632e82bd21e5339e32e8ce7222e34a24cbc1eb132d35060f5829c8e7b1c8c39e4c6d8cba0a1c1364bf5808a0a240f58214961f1a9c04e4af5817a02dc65d917f18912b7e06c90ff1929282e8d7839a932f1974142826e8f5f07a46a0475180a602dc03e80670d2a1a7a327c0d10c9d1c0632e86de8dcf017c58146df83621ade15e838a8c9f06a4872801b004243fc3088605224a2fd419a425d80e20972130c0630c22181434490ff132e2c3c35b91cb18da46fc8dd83370dbe193c19a81b1234a09841228d088c9f) (q (ReplayFast.packedGroup 6 0x15e42678bc30b562f2a624c5e119ed19f623f867c92270b142ee470180b600fc03646778cca198432e912904d9173e355809c8b37307409f8d5a8a1f035423b80b288a319e461a440d860e349a1b5c8ff06da244a1a1c6770686143a130c44b14dd020e1b5916504c20dac2288083058e19741c78325081a069464d445186d644942cd426186d6020c32d865d04c243fc0b7802308b202c42e7426186d6020c32d865d02de008489e845106d6098438091651a291c061b590ff0596173e883859ba1fe10340d281a1191910361b585cf0e02166c898836b0b9e1c042cd80830cba0b1c1c78325060a0e2c1c891c10cb6449488d816f081a43dc0b880d708fa46dc15883888e030dac041906b189d166e2e780830cb61974228816f00461164058846708fa35f42cd45cf86d6173c041865d058e0e3c189838b0cca446c3808c3d83a20ec2380c65d01060dac1c78063224a46ea206c65b0cba020c0b780d70042446c0b8836b058e0e3c192830507160e448e0805f00a6449487b91b7014a119c038911f013a103464645cf86d6184430285cf21fe313c36cc70121820e7419845cf86d6020c32d86110c0a19742e782a307160e3c1c8830521fe446c0b79107066205c401080d7073a09c48ba91b68b9f1b641b58261187a173c1c44c3d8db2119c32d865d010605bc00d911b06d645c4165913a8db30984228836b0b360b0c1658d15071233bc2da8d188b37196c32e808302de035c010911b02e243fc1b5805307160e3c883827107220c148db8071013a1a9435487b90f521b3435d81bb02163232228c36b01061844302865d057a0e2c1c7839d21fe0cc21b5c0830cb619741b5816f004611441b591910cb61974041816f01ae006c0108d07189e098403986d91a2247046968c550b6a348c164859b034a014c206809c8b37119c234867d1add103602986a90f521aec65d810a86d70dac32d80830cba445c0b7436b84c20dac62491c121fe474c1b58c492382196c32e808302de037c06b80230042341c62790ff1922166c0298c651b1632a46408d35005a01c42068c3d0139103602f80530d4a1aa43dc87a90d261aec033810b082e0c142064c6586d631248e0865b0cba020c0b780df01ae008c0108d07189e43fc1308d151922166c0298073229e09848e0805f00a61a9435487b90f521a4c35d8c650b6a34c46399169005a0c140338417081b08cc058840c98cb09346d54c49834e341c2cd8c491a3244e2624c36b17b2341c632846b230609cc039865b0cba020c0b780d7223605c462790ff00a6027435286a90f721ea434d86bb192e0904671807d18920a248b94c9780a6326c8e78d0898cb325c632459b86d6341c130859b238243fc62791d31922337a694c3930375337e32d865d010605bc06b90ff07ee328c13080531a5201cc04e86a90f521aec66f8cb5a3a232d2694c0531a6a32a403884d70e6d34566a68d290b6a355a2cdc1a706d62f6468390ff189e196c32e808302de035c1fb8ca300a6166c04e86a90f521aec68a836b1a0e2f6487f865b0cba020c0b780d7189e0fdc65182411a79166e30283f70c1a166c0398da11952453426b88ac9a7b35348868c9b21c201cc8ae436b8106196c32e847906d6017c164911b02de02cc06f8d3c86d7341c1b586d99a0e1b6289dc0b31a7b19943318d3c8a1f143c82f4d3d81a603240cc4c4f810602f405f913b189d34568af8c9499df46f46944c5599de31546944d0784c2020c32d865d0bc2341c691816f004634542da845188a235ca68acd07237e0ae46964d078106345468382bb21ed341e2f08bd91a2a020c87b82b90cf2319264bc65b0cba020c0b780d721fe0984029807308da16d46838c97060e042c35e879b0d56027405e80b7197a44146264c65834e196c32e808302de035c87f80531a7a44fc0388c3d0d7a1e6c355809d017a02dc63250f78cca198c32d865d239934561308083016243dc8e091d7234a46842da8d1508ee362a8ebc0b10156178432d865d010605bc01082350c1a18141fb8590a36f325c8db8cbca1ef02c40418d15034e17845ec80b104c2020c32d865d21fe05bc01080d704e243dc05e80b715ea31942da8cd1220a31728eac3070d0543de233826100a643dc038809d0d521ea435d913f0b6a34748e78ca8a27f014c65a91cf1a4d43de23380b100a644fc6838c9700e60c1c04e90f722d1474e0d18cb5195247462da8c96a39f0c1c0854c6599b6441463251cda23605bc00d80df0166031c0688198a3971ccc34951bf8106196c32e8ad71a5944fe041865b0cba34d456bd13f02dd29be5378ad6a273196c89c51bd8482341a870c4d7193535f65ec8d7d21c145d68ba82ad1a11469623c84771b29468623b8d30a2ff14ac5db515f89ae04328a8c61d209d451e06a9135857202ca897c2e30165445e0118456996332c42be84d7192932c626b8cb08e6f027487b810c800b027435286a90f721ea4349873700ce00141ff50f5864a0e3a835c2bd1a29367632d84589afb0aac15a8d089aab017c15d80b28cfb0b2433e4c6d857231b269dc47508a9345632d847501aa345422c4d23871235f2627c0bf016e313a68cc2411a39345600f80b29a03150c2454cf78cf23682357c6af0139339e65a846d1951337e26b8053021933062da844e99230abc6484cbb860a) (ReplayFast.packedGroup 6 0x1dcc3ab474b8ee61d2a3a0c7730e811b263b986c88f1f1e7c3ca47898f3e1e223a4c79f0e911cfe3cf873e8efb1e7c3be46858f9a1a123c1c7cd0f1d1dbe3e687828e471c8c3ce476d8e461dba3b0c7230ec1153e3b6854e8f1b1db43c6476b8f361daa3afc79b0ebd1b4e3cd86d28cff1eec33f465f8f92197a3dfc7c70cbd1e9e3df865e8f431f1432f47758f86197a2fcc7a70bf11a163d085f88a9f1dd42a740118d0a0042340c681002119fe33f801097e7017c8d34bd98c464612581c64121ad2bd603090648adf189c2b7423380be08ca11bc05f046d08d602f82348473017c11c44bf8c5212fa28bc65b0a2d103e030840e823b017408e456d8c4e15b22bac6270ae915c631385708ae7189c2b944c58c521312260c629098112f631484bc898718a4261406d80b601b232ac6250ca9195e312865686ab19741aa441180c21042209c0610825098622382608107020c8b04a6f8c8242a24e1c3c320f9267601f907090e7020c61a46f3810630b236cc08318511af60418c248d77020c61046ab81063052354c08318251a9e0418c0e8d4b020c603469d8106300a344c08317fd194e0418c1c8c9f020c61845b7859645da2cdc28108a31c1420ac79f0de510361ae82988687018420a4261813a184430290ff0db1087e29589c2813b02746b0821f013a184430290ff065e1a2433283a904c2356a04ec21f0106027409f8c29183a01cc0d4911b02fa05c488290ff01063054601916717f62ffc1548055034600cc1a1807d0d3a1eec353914e8687020c13982772306304a04ec21f0106166c8e08c55013a464460e8d73198e351402a819d027201cc0608c7b01b205146bb846b0c9d0276332821f075a43fc0418663013a30a46a68cd119520e4c0a28d990a8a133429d8b32813b087c2cd91c118aa017c33283ad0686103409c814508a201540d185b7015a0284036841708d602746348cd501b21334354409d8cc615140d191c10686194c060839300aa01cc32d865d013a05b40b8911c8ca719746a884cd0a762ccc1b48af8813b0154039805f0042035c1198235060a15dc08586bd0f361aac39c809d018210e46a545b7843e19941d691c118aa0d0c22881a300aa103402f86630cb6197488d816f0332035c061806d082e194c2db86a50d53043435e879b0e7241a421c8ccb199a0edc1ff46a5899a3352329c05f08ce02cc1648439194516de88d8171043e19941d691c118aa0d0c22881a300aa01cc2db80c1072644722dbc6650cc6446c0cc80c3043e47046a885b71a2a468a2dbc05f059245da228c073043e470462a8665075a43fc6468c9b072616dc228846919ce19f465345b7a38201644398ca70cfa32d21a1c07321fe020c60a91551806301c02a81a307260d0c5ff80d908d6027435286a90f721ea436686bb0382042c08683050a4e29ba1a1c083182630545f986650cb6198432e917b17f60a7413b9189133a263c2db83428b37087c87f808318e6166c8c88c1d1ae634446638d45033a04e403980c1054e31ec06c81451aee3104327c4cd0e6d166e87f86110c0a0cd4332821f075a020c33185fd0c1e166c6148d1d1a9a3344654840d02720c1c1c98c81028a12fc6cc8a7d095241a46c0459b843e43fc3088605066a19941d68a6f08961a22228d0ff191a326c0cf80c10726027435287b90d9a070429d8cac86eb0364085421f86ea017c32d865d043e06a40b780210c9e469a10fc375043e35cc6ad8083183a47046968cc7232205146bb85e11a4616d48d1421f86ea470402f90ff0cca18443028661043e0eac1978ceb0d122c0c8d3829f08a2005c8bd80c700da110c0a5445186ea47040418c29182617842da8c34843f31241ba8451019a103402f8139028a01b48e090ff0bfa183433085e120d210e4242856d043e46a42cd860d0c0a164432991a3099a333466c8cdb0af22f22329c6791b4d166e2cd8cbd0b6a336a2cdc5fd0cc218342b68af50b6a34146d58da71b1214ec266855d17750dd632d865d06ea06a40b780210ca6166a390c023002a10fc1f846538cba470a2cdc37521fe184430283350106166c32d865d035205bc00a801b0042446c06891050d1243fc2fe860d0c0a19843298aff00da074439085e120d210e42b6859315ea086c13091c719f6368462e914d04f2262a390c721193d2bfe0418c188ca70e9c09f8a6f0106112c614437586ea35cc0418c1d0cca198c32d865d0ca631b415c8271004205b40cc81391ab5194e87f86110c0a0cd43448d2d0b6a17846914375a1fe1844302833508a21a2433286630cb619741ba8c6d0572325a1bad0ff0c22181419a85e117b219941ba83ab0ca52aee06f8026881b00f4206465399221a221bac451019a17f4308860d0c0a198409c8145157607ec20690690ada194c19f839105c20dd2206c6650cc6196c32e8afe86eb016c34490ff0c1a183c036906908720f3401381a701ae2bd42068d1d19520c1c1ba440d95ea32d42da840d06e92aee22881390bfa1834330803f20d215b410fc6650cc6196c32e821b043e00841478aba992f09c4010816d0332456c09c8c908e430c1c68743758c1a18142cb8c7302161aec3d4872106ea096c4c58987131232c42d08d90992b082c82c4c9184c23582639c05500ae3252228c0830bc211420d5c1ab0165319601283f2989f)))) (q (q (ReplayFast.packedGroup 6 0x1d9440988710e8e226c25e860f22cd1d1e37888c50eca204c438888b20d2236431287471172196c8b34765a2c21d9489f889b097a18248c44765a2c241a446c86250eca226c25e907d0c1e22b23b2c6f1118a1d94076888b20d223643128747117245ec32d83d7115b19cc2e088ce8de322b43788812915b222c8d188ad20d22364312918522cd1bc644591a322c21d9407691a5119e41f4378889aa0fb12f483e8767082a34f2378c3d70de1469683488d92152222c8d188ad20d22364312860522e5468e28f845f113522b68b0876501da222c33891890c1212f4456889b091e13748d0c621232335cc2565189a0d242a446c5185a0d2236430290a89aa31dec3c948719aa20d841ae871d0fee21c43648d2c8e8f01cc3a38d10a2f7188427391759ae612ca378c82f00de01c410782810de242943bd83010bea15928b9c5c10ce545b6312916986c2459e2e186729a7b01bc0388d3ca2c30f3c037807308c61d2441783f58c461e821f5c3eb00320fd28afc04d07e9456e023914f877a0fb289fc62120d2236403780710cde1e8420a828103fa44fc467914da152181c2b7513f80e201bc31087a1082a34f26ccc2eb1b231c2417e4d738eae1efa6b7c1b50a891d96445913f113601cc03783d31b32118a3a3d06911b21d1c1e783d7119e17048a647479b221d9222fc45f118a35bc28c85210eca22e43fb875307a6124469184b088bf01cc03784e7229e35cc3fb83d308be1d1c3a98d230965453e039806f0ece1d241e9845ea29b15b430390a8a27f44e489dc8b90a6222b289cc51b093612fa897d18d0ef2157c2f984aaa253126c261512186d20d22834d069232618743ba511f80de348c0bc51078f7a1e0c2de5069a20e231431690692161447627490b0a20f1214883511b85d60db418551078c5a222c88390b0a22f1e843c785bea21b184c2b7856d009a0efc1f6510789ca22b2882c4df20f612b287bc1d90755438636487bea1830f3c25e509987c6426283ec073091a126c28888b8a0f71d5c3da90b0a0f31d4c25650718c5a42c2835c5550aa6009a834c4e31159419624d8516a07b182428b4d5180e20d646a84dab85b644ba6d3c1b5236536861ac86729b331d1c6c8c753212a22b26c5c6312162075e8d78396838f075c0e380b29b13040425f4d8181e205e26bec4df1a6935de3c787a09adf01cc28c851f1add35ce03985230a3a35be45c8d11113535863de82ed22b20d2a6abc7bf0c4620ba6a8c859105e352e176834a9a3334642e08783119e187c3de4d4583d609aa68ac07300e2345269ec207050134d68cc90b09a6334743624d2d80de349e0db81769a4703c44174d1da32642c268cc07300e2170446788d71a2b152c2df4d1189221442684c2c306a643ca683c07308da1d0a682c015042931560dd8c5500f933ee023808499ef012410d440780aa135c203908b022533be0198055017233ac1ba90f10d3533ae0b9807c99cf189c10d4ce38a42066266fc031083a100466dd1cb00cd32a601a8ca899b306bc072816699ab01f462a81bc999b068c183810a8d470ab40f386a29997059c0b580eb0a2d331e0ce80d9099e043427987610d8133060238086997b148c3394cbb878e0f1430c4cb583260212658d10f021532b61e083ec874b0e943394ca9840a03d2653c05d036602ca651c39d05cd327e1d1867299370afc17341ab80ba06aa64bc5e30ce532461738c8d8162122a640c0d10916178c8374c7b80260212639c043010931b6063804518d931c61bd80b298db0a3c0434c69876a0ffa06ec0dd0239317602683ec8b6f06cc02e85b698ab452c3674c498e921172193c00f07fd0c8619383210c31310635a869e8f8b1a5435a912d0f8a019a61ac2ed068930c63d0874908c5265e0258996985b11dc8464c2985fa43443938394984b04348448680852b11dc2454195832a19ca149c295052619ca610c0c9032e021260ec3bb07d9306601283ee982b18943394c1389ae044a607c7432241301e00e8214980701140424bff88ee0d0a5fdc03b01090a6e397865e852f0a6c33782969357420c2b247cd808a1f2606480848f8f0eec1f846a380fa1a8c12f47c581ee137408647c38cbe1cbc1cb41918322064c33943c187820efc30c47c182e202123ddc70b0dfd0cce069848a86570cac30583328db71b6c20047b9809641e23d8c4d923451ea60398cc08f4f01648b6440788d6101a3a8c06f0ea11e96312907a8f3f410481e4375833a0dd2287c0610a1d1e7602482148f37028c4d546598c4a1962033c05300cd158e30f85628acb187c2b2425f80e2097a201c0590805100602c840080fb01bc03e43ff80b20ffa202c059080908b602b822c82270154089410d80aa0432087c055021d044602a81108217015408543018c460c0217fc62305fd0c0e3118302895f188425744b38c4212ca258c621096112b631084ac85fb188c17e444f80e6113a326c61d0c99194630e86508957188425545678c3e159a2afc61f0abd158630f85608f2b1ec43d247878f621e1a387c7b10e1d1dee3d8877a8ee71f043d347458f821d12377c7c10ddd1b0e3e086c28ebb1ea43ae46b58f521ad23a1c7b918e11cc63dc87428e5f1cc4397471f8e621c7a384c7310e111bde39886f68dc31cc437046cb8e621b2a3b8c7730ee11da63b987688eaf) (q (ReplayFast.packedGroup 6 0x3bac6e684271df13bae21084191b95373e030805b1b9e3bfc20e8efa9ca73bbc72992b11faa4b4c2108eeb257e09047784eeb80be4afc7754eef9faa4b4c030805f1dde4afc7744eef9ca63f54969806121a64afc77750d384824ac27ecc64d21a60bfa7ead2b11ca6017c7ea8f9f04823f627eac06100be10847ea8f9aa563018402d92d125624b4e20b926ca5634afc95852cb80b61af433952c9883e109471e52b180c2016c9644e5380c2016c72992b1259337346e7841f1ba14ac672992b10846108478152b180c23bfc2158f009ca7018472992cb2561394e030805d00b64b4c09a85450bc24b2402f80610b2a017402d92d51bbe383472984d711554b5602d84cb083e229429d8df2a5a7018402d92d19c5a38bc20f8e30a59f4b3c810842b20454b3e213842920614b3620e8423084240a2965c417026a151493652c99bde391c29d8ddd099a2292963d2190acd4b1616682411eb54b0e72484191c85459e04f801323c2459c60552c1803e004c314862707e14afe09a8544a35302ac02f805b003e3674130c2610db1225e8d483d5112d487690e918aa57b38c420d8e2aa57717c417f52b9803e004c27d83eca56f1ce48a19089228a001c08652b58aa215ba712ce251c1d1d063a087b49a0f341c34952b38a92157a2ccd0d1060516562cc86070b294ac6958842b08424002958cfff08464022957d2af0852107480052af9fee108c7fd52ad80c2017c7cd8245200131ee04f8c7aa557145c0b452a98c4e45ca953c01f002617041f752a58156007c22952a38f5a4a8686882fca53f082c5ec4c41988203da94ec20524714a6e2e0856ca5330d7417083b0a50f4a1c43c52978c860ce432a529584364a4e2e28672a523123c2554c2985d630a2947c64124e1337e1da8cde9eb7018402f805b1c123d6c1238f92a51b486417e4e5380c2016c72985811c8d4a2e1b28334a513211c11488c2822708b48878112a50f1fa4078881ea50b0e54941c72f0fa9389611d8e24a50319cc29183eca4ff090c6fb527d9bca090c6f4527b80be016c93d8f411be549ee02f805b1e6a379411f8de29e6b09141268f34a4f30d5c1d64ef38a3a19ca6e3cef31b8e0914771527785e20cd293ac241047a3daa939c5c50ae949c6030805f24df15442cb4fd580c2016c71682411fa949b6055809f091548163359204a4d70ed420c83fea4d325142718952a4cf148c25e526588fe103a7a0cf4104823cf287ac2c721e9498e05280a30bb949861de8458a4bf07d4119525d87961862391c2ad04591bae061806c8baf097c37587230bad496e3d0878f0b711d9e3c78766a4b31e0c37f48c586ae231292bc7ad0ef2157a92ac65d06ae19ca929cbff088949462a5855ea41717bc2f8920aa49f17c4326524d8aa215b2925c74b0efd453e2b7856d009a453a924c07b248f1e843a48464a48b0f7c1f38026a487081c1698282a4830db41cb523f89f644e2045c047011548f63119214a477380c7cc841d1f3548e63ba9237a14a0bf291ac5010cad48ce31e854d20bd479e31091e69d4709ec75152318c821952917c5070cad48b60ee83b0a3cf0bbc1b791e6a45717e4914c7570955489e8589225a3d21eb2911c1b50a79488632f871f22f1487e17f921d8e121edc858521b84360a7a90cc77d0e09485e17582fea09f18741b7904e8ecb1d9432f5215a1022f62909c7ad21a22f62908c54b0ac1483e22585b8a41b112c2df520b895a482617f92078e121d62902cce7053d480e3c7871aa4031e843be855ea3ff1e3c2dd51fd9aee16ea8fcc63323f147ee38b870ca3df1c248f751f9861642c48fbc68f0f6d47d617690b2a3e707441d550bf8c660bbc1b390bea3e335cc25551ef8f6e19328f6c2c103e208d28f5c2bb23c547a631187728f9717243e551e784b61ef48ac8344a3cb07dc0fc8618a3c707a411a51e198160d8404251df81a20e9c17351dd8b0210128edc07308d61d0a8ecc24d1f41475e15981a7228936c605d80c11b61474e0d8835302cd474631a867aa39f03448e6c1ad0165471e23f8412a3870ae413551bf85720a140f58268a0871c9c39490d12326410a8decfbd0b0240c28ddd0570c9946de2a58564a3530f641e98884a34f18748cc904499b7336c1ff47618ec21a62794cf271e5215ec78851a5857a0b9a8d1c7710f7d462616180b2a30b0b1c119517b895213c28b0c5c3010d03a6074816e8e6f015439b513f809a009a89dc1e504f2097288fc557213f191430c507d88e215e420050698162029411a801700d9355e0d780e50239348e0d8835305860e1268cc353213d23662dd88d786ca09541aa48cfa14a1ca2462c37705e20d5245cc50720e922b62a485609137123c26d84ac91171dbc3bb48718a0e21662908544905f147c33948138a3e12f23fbc6430ca9117e06f81668697355c417845f06961214462434b8d9201bc1a587f702f203b44098529113644e445c482f8d9201bc1a587f702f241a446c85011a46226a409c34b223e1fda1a5c34b22751d1e1b283aa8de3126c25e434b8696147432d86f0869701cc03780710cde0d841ad8813105e2164176834b0e3610543c7828103fa083c467856f11ae151c2df46f1a0d223643128d190ce5117e44586f1118a1d1c22f889b0a3614a445c47658d9605e23a3c6f1118a458483488d90c4a) (ReplayFast.packedGroup 6 0x1f0602e805b04b21a742158c010f820fe45878daf00ba016c12c85432562374c29c8dcb006602e40b98de10fae09cc66a47d780b6096402e805f1bae301c11f8dd48f83105c9538dda8edb124425542598eda3bec12c473fa34614f212cd2a504b10fe629f867284b310ac3b687c10e7e3b2c3e281431b96036402f805b00a20fe43eb8469077209647038ded1c3e38cc153819d0182475212cc0d900be016c028803704b237946f48deb054e068c66683070d061ae46d8867f1c7a078c6f38bf51bc5096601b80d900be016c028819d04b238747008ccd060e0acc35c86830cfe38f405c81e31c2636dc5fa8df684b3067406c84170156027c02f805b00a2030444b8e0507260aa481082590381225e06c82a709ae3bc23ebc05b1c7e106c72743f988561db43e0873f1d961f140a18dcb01b2017c02d8051003a1f5c6f88e0b1c7e388c0ce83b5006e030415383f9229619fc71e81e31c2e37ec68c8273051233ac6df47d78f8a10ac3b687c11d96372c23487d70e7e050c06c84170156027c02f805b091613ec44b8e071c3e0a9c26b8ded1de306740608736912f19bc33880a70036004c00e88971de20d3428b81670c260d84721c2150ae51f5e3e2876d0f823b2c20b80ab013e122c3eb853f09f6459c339805f00b643947038e1f0486390a8b3c05b0c4e225c60f4dbb8c52189428547d78152029c8b7809c8e7f02ac02d801f00e61cfc6ce86d88e7f36ec20b80ab013e016c24584fb0e7e1f5c1e98c1e9b7701bc02d8dbb0836370a587c09f002647821fcc6b907f22c3a810c6d10d9a44b43a183f987f20432765c7c10eda1f14765842a9edb05cc62ac0b918a93b2e20b80ab013e3b2c02d8f6d0bc646a464b91a900b63db471680a700360d841ac81669edb30bc20d8c1e8f831db477d87c10856108c20e876d0f8a050c7a74ecb8a7e122a3e0c42b084610746e5876d082e02ac04f848b017a036400f80130a7213ec3e083ed033a0364216912d0da206f40b98eca8f8314e40ce80bd013e004c216912d0da21f040de4f5ba31a12aa77fc36d10853b2639491930e29394e30490a88edb372c076805d00b605242158dcb082e02ac04f876d091539161cd853d0ee21cb23b6c0d9014e006c29c81a508de135c21686c103a61db429b8dbd8a1a05a2680c6f30ce51fee57f86728f8b1f1420b80ab013e340402d8dcb01da1ac602e814c885b069426b810c885710ac21684171ca510ae6e5805d0856016c076814c885710b43588dcb00c21fec6de8e451fc210ac7f14e459b7a1ac4030805f1c8a10ac759c2411f653916030805f04823ec270ace4520d9373e13d807c9b7b050c2164c7b87ae137481047fb9b7a1fec63d4dbd882e394c20b8061254e4b3a63dc06100b61af407684170156027c00f801302864b3c2458c8107da0fbc2a084bf0c2615bc1468c068ff7105c03092c11b1e1fae2148d7e885b1ac4216805f00c23cec1228f508f8b372c07686cf80ba016c0a3442d8342105c055809f09161ac46e58dcf0da210b463d80bd005a018402d86bd00be01743678f111a2e03643e2873f1f611b3e030805b0d7a03b402e823d0d9e052439fc53f22cd1b3e0308013003a339c67a442d9b9603b402e805b0d9e338c6de814909b213ec28387eb0fda1fec31885af0c961ecc39f83d308591b3e3588dcb017a00b4367914b00c2016c35e866f0cd619c470a8ceb04e64ab47168c07258a3d6c11e8f6c980f004c6034e2d8152027c64f82e69c2b018402f8e9b048a3b3a6e7c5390d62372c05e80a9014e027c030801b037a07040b88173072231ec0b38dbd06b20d34760839305ce3aca6dec0a702e2006c0308dcb0d6231ec0b4851902e6105c6de92a71d9210a47674dbd80c231649654c7b82e231ea358c06100b61af46e5805d184638b46ee80d91b9e1ac47238e151bde0674086912d0da24b4c29f8eff017236f277fc53f0a72016c030805d1bba067461186bd037a05cc6ded1671b7938f603881e70cfd3856030805b0d62050c72346b180b6018420b801f00261ac425384a907da38f2358c05b00c2017426c80ed014e006c77f86b11b7a05a40bf81488d6300cc02d806100ba377406c805f1c1202a4053801b02d205bc0b880f70d621ad4878869f199a043471a808f033a0d4c03e8def1c2a09cc13b91df1c413bfe26c91391121391689c83ec9b9f4b4c02d806118461af46e580ed082e02ac00f80131b9e14fc27d83ed22ce38f46de845308b6391277cc609097d373e6e7805b00ba05226e7c05b00c201746ee8543099a391a6e6c5e10b29372e77c8eff00c2016c6e592bd1c59372e77c8dcf00c2016c6e5813d1b9943962e08897882e225a6e5ceff1df2372c6e74ff7814e006c8724ddb80ba016c6ed841b1bc1372e7fb805b0836372a7fbc05b027a37426e5c13d1b953f5600d801309f6041a77ccef908524afc7fb8fd500c23c027fbceff00c24aba77cd2bf1dfe373c0308ff7027a3be296ac5c124994b4629b876d0d814afe211841d1dfe373c03092af027a3bf2958c05d00b606840d28dd2a4db1cbc1ca50d382fe02127eac13d1b9d3bfe6e78efb882e4ae49694ef1814e006c0b7835b02d13bae38483029ca7150c9364dcf9ca6105c00f801b00264b4c290851f07da3bac0838dce9ddf18c48584eeb8036004c083806100b6))) (q (ReplayFast.packedGroup 6 0x4bae9758beaa6cb188c8ea92efa5de2f929b1ca61257e299a9b0c36d153d4d7e26f8942a6bb189c6d0535b8d861c9a90dc013003a486a9acc54b26af420c2b052a385d64a8a92dc54b24b54d5695f882ca6a72f4c2718bb6a6a318a46d0c65d1b414d3e057838c957712f425f83bd15754d362958bb2a69735448db5349877a4d2268ec7190c5a34729a4c50109794d1e30e861f14c14d1612c888e90bf096442f5343836e075e1b681d6906720cc9a091d504b222129a0c259111920ce30e8623106543d631890f4a67f0084011827101621162995c0ad015e4caa99ec2c3226d4cee067806ca6730d941845337941642c299ac4e3171d4cce26f8bbaa663136c5e3532f8bee0bf28fac63906da19ea85ac1c301653d7685a8c348ecf188c8fa45eb8eae1dfa288cf5d0bd217ac2df87670a213d763de91170ec63d72996c3cb077a15b20fcc1f903d615ba995c271004a1162994c4df177d4c9e85b867aa64b0cbc991c1af01ca05a2990d0b1263f1eb4868918d23b94c7690384ac9a6334c495e531b8e06485a83cd11720f21dd298cc4df12914c5e1b2867aa62b137c52350798be641e288ec62323aa1dcc88b895f0f5a17b488e53138aa24c32988c531177d4c3e0db817aa5974b2c2564d739ae612c2986c6410b214c2e37f82fca61314a4983c52b17154c0627184ed16b116662cc87aca15703c49804d118922344485584aaa60b14c45de5303809a086a980c1b725ff485c467839a992b16ac64a52fd873646bc3265105891e441297dc01904354be62fd867281bb03740a752f79a9642d45ec52f587f6160a979c36916214bc6078889aa20b03c43189104a5df14ac5e352ed8eb21c2490b52eb8a562f32974c62d0c6e29220ebc1d720894b9e1098572991331e433c8c88a5cb18743108a3ca5c706a405952e18eea429490b52df8ee61eb438a52dd89b62f3296dc3370655207e12c881ea5b3139c2748b84a5af18b482c52d38f5a192a967c52b148d4b3607892cc8fd309643f452cd89664b2e9038302a58b096443c52c1946e28ec95fc61f23a94af60db8174a5732e3c2708b5ca56301b40a352af89ce136c51152ad858a1792953c4370b29495e06f8106a40b139c27484db16dd47860d481dea3bf098c0b180b2a37346e433d51dd895a475e2fb82fea3ab152c88b51cf8c4203c43b251a98c5a34d28ccd1990ca1468e3188d34a2d306dc70f516789d2136c5245161867e358a8a5c48f246543d62718d34a1cb06dc39f4cd5817233523ebc59d0fad1f1606087c49e83199c9024f359e6a3d0284ec05723ad416e05e81bc880f06942034e3d80ae38f2810d2cd259d3d96064916090e3074c4384efb88e24772765c2bd239d33ae0198cea8f5311b43d447a785621e9a3a8c02b0ea1381e0f98e069d1b06cc87a4cb5818a32d21bac05506e91e6e063879a9cef196c32e816d004605ac057845903620272375c03b0dd530860218c209bf70b0482d4815810a011c765428b851639dc415808689ef37ec40a806f00e6170c2e084f71df6085c7464efb8b82170c77d4e8788aa114c24d83bd0985205640a8dfb00de01c427b85c30b82085c77d8e869057005c00c826b0162114a40ac4f70b8636fc40a8f6501620b1422983c310553d966df826b004a114c23e847b105701cc0388595069620ac792c54d0b7d37ee27b8f25019237ea7aec5f30a2137ee2e185c1010e011403980711bf63bec7b24dfb810e011401d80171b7e09ac15c8efb00e63dbc6fd82411eb93c9606485c3010e3c5e00c8f0988ea114a77dc20b040a203a40ac07300de01c440a85c111a2083c14086f50e961182778c0711a953b2e00c80432252115a73bc0a3014a09ac01284529c7f153488b4e2d8936388e08084c2902b170c40a4e1f8cbe1b2c0bb4d77841e0a02418c1e9046520ae3118d7690471e843a4846090430bc419644f78cda01cc03785c1106220b468a87970e961da423183d5104213dc41588231052149c41348238cda20c42e0882d1a2a1e5c3a5807300de118c1ea882107b2208c1e787932326126c25e84d909fa20d4777882689ef01cc1e783d9104613dc25e848d093614444144e178b42081c4564e13857608e266dc7790db9001601080150435000600280010016336a703c311046d37de0f482369be3185c1984403876a100a06ec0dd02a1022606480888e47079c3914deb8092041a6f4c3d9236d379e28f84be9bbf19142a885909bb728a45ae80f1125d2fee0618bfa9bab238c1ec88de9ba727541ec89b8843307ac10c4dcf8c320f046e5c559004d36fe0f8909c9b6336c446e820b11c536c6102820711ed34662e182e6994b14848b443298b2a1644194811c980f301c59484df1695301e26d84e3165d2c3e15d8234912f006484647d78c5e152492b864c8f8310ac44a84e3112110ae27484df114909663e08259085601743eb842108463caa3ebc05d00b6377c20f8de08f831f0496947c582e6373a3e0c2590f8a10ac6e584170f82107421188970cde1f5a44bc8970a7e017402d869d0ce64a9c792489780ba4b0465247d78846150c3eb81a100ba3c1a3ebc4230a860174783841d082e1f5c04f805d0026478495c8e768faf02f4335802d0a7e14e402e805b0d3a017c0b98cd504e638b460387d70482091c78447d7883a105c02e92b91e2d) (q (ReplayFast.packedGroup 6 0x3c49c682ff1ba64dda9c5c3992716390e78480250032390a9ccc54d0b9216e29c5c39927154e5e03d8462a717111c9c592dd8c424b729cac0d505cd4e2e31084470f7e25dc3a5938980f611826cccd990cbd4e1e6d88de8a6f3277c9bac07b10454c860ee8544a55b09ac15c92aca583083c8eec07b20a60a0288ec62112f6297c1ec807b1861390e1e583bd1c85387e4bd807b1c3d38fe078936287330d6432e83991b4f144c60a4d73836e1f0a1cccda70732301e51d8baf0c5a489c6b98b92873305746d38399106723c449f862d244e24d427284e31252121449b439982ba369c1ac8833270e4da422392c10c46301c597865f07322e9471f85fb0bfe189c5d5925b0b8e17242c88bac980f188c9b48447223a1dcc3d68c071c7e17ec2ff86271656496c2e385c90b222cb2603c62d2162301c592511d8c460d64223911d1c7e180c1aa83650f7e418c3a582cd053a01d4230511d8c464c8488e865f0ee61cbc34787ad07322a84175836d23350e66384872f06b206dc1cc839b05d20b348ee82fca23b0d64178835502ca0d9432f877320c60e643d682cd0e2a0a642d28211223a2e82990c62306b24c8417482f10cbe1cbc38482fd03fa0a641668395073606dc1b68aa0a6cb0db43e153218c46197c3b983990f5a2e7c98ac5ab0e294b0650892e50cbe4b0451a8e3f0bf617fc3138a3724b6171c2e4859114714b0639781b707320bc492089eca4371dfc3c087090eae4ddc1804da7906605749c58da72436259498c936aa43705741ac86212712111c90d8e3f0c4e058c96080f126f22fbc96ec3d908b94b06310931514cd486e5f58a5901e24ca49b14da7a7160d640ae8833270e111c90d8da7124e248471f86271246152c1ec85ab20ae137c48e4da78c420d6496085191c7e180c313835506ca1efc3d0874b0efa369c4af83d926c9369e310865f0e5e4dac6d38396a58318844ac862d26be34d290dc35902ba20cc9c392c125ba38fc31381632436287c9ba84df14254b76960938b06b205744199387142e2d2c0789363180e2cca960c35910664b0471f862702c64c8490dd1cf00ea0a7490d92dca6f34d8c26f84eb08ea1214244887b01654c86310844726f246a426f92e189d6121451152dd88ea36aa960d38b06b2057441993870c42111c960939501e24b7432f87a10e121e3c17f83030bea07f42dc92b50b922fa296ec0f10c4218b499084df25ba4b8455552dd8c420d64178835506ca473c96e9062a72b188452d93938c5a34d49c8c4df14814e2e1ac815d10664e1c29c938b25814e3e2958948a71b03c48c8538b8c4e144c6d05389814602c416d8453053a0064042538785c24e1614c87cd05394e0e11d8394a70314ac4a5537f8c5a489a9bec5c914354c6e1b6931a87331b2c39781b706b20d541b28d2707324b7603a82cd05394b06310883302ba111c96e92c117c6255c52c83d901e24dee3df908105fe1d5c9bbc5f709614b06310835926ee4b045f25377a6ee4d7c9b553778c420d649bb865f01e21c2418181fd053e01d48e753778c424b0452a52dd8c4205749bd937717de299c4b280f107b21efc3ab92dd09654dee310883302ba0d64223937726f64b044af537b8c420d649bd92c116a14dee310835926f2197c07886cb25794de63108a6125831efc3d083d90e961df423192c1236d4dde274936aa6eb28642a583d90b56415e2af90570ca14dae31091a8a6cb37a423192c183fa477e03a829ea3bb07f414c51758b92496a558ca6f09b24772419c83304ca45d455882850ade468e1e58f08a32313a49b15175a23a008c784511d8aa215bc2b68213220b0ef484384529c7f14646d04bbf841622b25d4c4df12892ac62f28475122511763df874b08b920ce960825526d205741ac865d088e20cc55892bf17262efc5d48d7389ca138c5b0848517452efe31b922717532ebc60a85190a562e8a558c62317522e3c71f8637174e197c88b91070e12151c2fa85c7261a2eac91382ff09ca138c6ed8485173d20ce960862304aa05741ac865d088e20cc60a8519177e13645379105257e0f64558895709b62522558c4d90c4603c46b990a90cbe190c3849217156144168828e3f178a136c5f1510597c2136c5e14bbf8c4609545df92bf220a4ddc4a451058c4644725dfcbbf178a14ac5f14bbf84aa2efc83cc9530a5625125dfc62301e241e2419d2c10c4609540ae844710664afc8828bbf12ca2f3407883d91ae7123c6b94bbf977e137c275848516d9441695f8623220a447607883d922e94416311896523462522419d2c104aa057422391050a32447426c854501a611d4242883323bd4476311911d01e2257c8d18944a23b188c9b18bc7091e4642882d1050c46095488e8bbf26634cc45f2510597de2f14882895ca23b095488e80f126ca4d8e3119362a23b44744a95363a41634d2960c25506b2197422392c126c6305428c936aa6e30f64948536ba6e24b3e9678a58a6c7111c12a92c126d24d8c9b585191b4217ec2ff862126ea4c5652f8a47262a4dde24783d923e14dd631091d5220e171c2e4859114b94dce32e82f1223d4dae223825525824d8c9b5937326e318849b853738b56297a9b8d1d526df29549b6c52b14854dae9b18621177e46629b4c3c308f6114a9b3c4e3173d2efe27484df177e47545dd5365a6ca) (ReplayFast.packedGroup 6 0x4f0c8b4854b273e1cfc55d844726f6276c107807b10460f3c1ea84bd09fe2dfa8b4c07902ba4e7c24d851b0e7e2aec31189e116a2257c9e188eb17c92aee9a3897d11fa287c9e18a5b11d701ec8b447dfa76646da39fc07902ba1cfc24d851b278623ac30e87750ef61f7c934937e91d74e7c39f844700f2126c28d93c311d62aec30e87750ef64f0425e83cf041646da9e0c61d09b246a255dc61d134225ae3df807b0d921d2c23148eb8c3a01e43ba87bf0ef61b243a588eb0fbf1f7c28d849b097a0f3c2d5925091d7126c28d844711d64eec4ea48eb8936146c95e80ed097e1f7e26c937e8e7f1cfc0ae844711d61f7c47c48eb8c3a4e8a3efc07902ba1f7c30e849b0a3618a423a8453004a00649b98abb09b223aa39fd39f00f2126c28d861d088e4f0c3df86c90e964f044b581b7257a03b425f84d90e7d25ae9dd896aa78711d42298025003e006427d8abaa78325d49ddc07b08c7118c0bc93a7879e03b426153a580f625da9cfc5c300f24e6e28d9350a6f7188c3b98727036e14ac5e3925b0cf20e5a9bcc4ff097d4ce60769138a62b19146e752dd81da136425f5241836e49025c9c4e3172548e63118d98a4530db4831521b85a6418a880c5c9273244048e852098c4a197417886430c3146ee19b8820a35716a48cc5175840a0bf2345c68b0c9930a61b68c28a27746ec928512f892e2e5282bc3d520ad447692892290efd37562478bb89ba7062c14f4da7a10649425d4c1d103312ac61ec91f09397169438a49bf892247c249ec3d9225d1e4e2988bba8a07081c82c407980f234ea1ccc5fb0bfe164203cc0790732170c223815d0a061e4c49e89cb137d1e4e281839902ba01e43c985c11272188c223925b1562172449d4ab18b8224e42e188df041e188c223877524b642942e3936b1baa24123c9c7930a06188c1cc85c300f217042238ab126ea2ea2618c62324712ea631193690b82170c337844713821dcc8ea925b22ea1c3412a85c7261a16546ea8615044226141aa82eb0c724ce2558c9bb1397188c9ba47938a0601e41cc85c30b821e4c4b0c6230ee6239e3d693148f27111c6d389ba8a070e642e1815d00f217042238dd311e101e61cc85c10b86111c0ae80790a06257447d896111cd140e2e085c30f26447428180f113951e4e310937880f3111c03c93a70f2523962849074902348242594793873217042e1815d0f264e7c03c8621088e1e843ba878f214a4e644ad881112be190432a833b121a0bac6d882fc9023111c5d44793a73e4e9403c474d81e2486c8db407980f2111c96e45d181e212561ec82038c424dea03cc3990b8605749cf80790b82238c3108775214a1efc3ab80f104062ac44f0420381e230c4316939a80f3170427b85c3088e4eec03c879311c901e61ec85c30682111c078874d00f20f64310925b0f4247543df85d10b921df43ab88111bd212c4101913b092612548d553bf85e223141bb8643067236fc19653bb8c4217042e193a313b94e1e00b8bf28f274e643c9877b270d4e7e9dd839902ba111c9d385c1273e23da415c6450cba231428a882b23ca4dcc01353bb8732170c2e0844727754ef632090daa7774b744bb53b98c421e826eac64526d2375298ec4dd091e4c728bec5490c5e45f29dbc2eb0c7a1a129dac54d0b924bd28bac9bb22ea26f299ad335173d4ece90c8302a757191419853a18e5e4722976d2ed11354cce247931d242d4c6626f84eb16cd47c631091f0a5474a8c82248eb8eea464c822815d11d5468e6df8820986303c49c6933326c5237616685e49047118c92585648a0701ec61843c98a0642a21ccc15d07320f2441188f111be2374721893891bb111c49e86230f421e3c9cc893b0eea1dec9b4854b041e496c2b085c70b564e8449f482387320f2446e89bf00f628ec2238623104523761cc8e4307920e6422388dd1ba6188c22387a10f1e4e649ba9369088e26ec4e089bd24b619042e38dd5a34616426e9c96f146e01ec30f882291bb23746d3c61d26e9237630e87730f5a4c544dd43c982ba0e646e988dd0792239c4b08e4312b9258610783d91b4e259431087bf0eea1d5c3bd85650be61524255896109b229ba6d3c6210f7e1dd43ab877b0aca17cc98c84aa87930e64721839902ba374c22393ab0cba111c6ea83c906ae4e9c6d3895e879318843d0878f0ee61f3c9b48447274e248c4af93990c4a11d44ad84530c820f241e593730b2224349d8c5c723e9375631084471baa11729d7d28d1bd14eae0ae8ba927554eb6107936b85d60bf25d4d3a717524daa9d5c15d11c618b49d587ad2162137c47053ab8ef24e1a46ec8dd1c8623ec22388f7274f0f6431087bf0eea47543a5877b08c609e46f44dd38732390c1cc8dd3274e03c4310844726ea272a9d4c48f095930c631083d9186149761e4925c939718844ef83d90f7e1d5c258848f13953bae775865ea74f111c721911c9ba70e647218dd2a7471e843c79398a71707f495a4dd3a7160e646e9474d88c61d343658d809ba7374c9d193a580f6473a9d1c0f10c421e843c787bf0eae197c384844725ba27849cc8ab113b94e868d1930c9ba7374c9cfc62127131efc3a5844727114e7626f84e91775374e31680f11ba64e6e31087bf0eae197c384922705fe13ac2fb84b1090a0f644d64dd38c421efc3ab865f0e12))))) (q (q (q (ReplayFast.packedGroup 6 0x236497292bb14a64bf451993dd147d4aee46c92bb11b24bf49728529265d4e4e1e7929aa65f4bf49c98a34a4671efc3b4939e91b34cbc8d58bd525fa2e7446c84db177123665ef862306b6236455e8dd524654f461648232a4670bac31191f124660f3c96a8bdc91b31ef43c1865d05e223645ee909f091a4f448f853cf85d642ca997d32f27ae4f3c9ef53e383d6470a9efd2fd27be4f5a9f0cbe7153d4f7e9bf84e317154f5e97e8b970c464f745d8532fa65e14a49eb53dd8c6235f29edc6230f7e1da49e653d78c461efc3b493cd27ad4f662e092b491b31f2c2e4854d11b14f5e994937ea7ab188c9c7532f8a52188c3df87bd0eea1da43c190a525fa2e8c22593991742170495a81fd265e41429e9c5c10ae94f461e792d4a79f13a49bf538b8b824e2a9e6c49120a14f2e00b802507d9427e3138551213d34d632f870905fa17c469a53c98b4a4f22927d24f05f94f262d78b5ea7774eec59453c785a60e529ddc4ed162d4c665bf8beb17822fa41fd85c920654c0624791f0a40b4c64902930127754f0e17c835484cf00740fd826701654c669e3931927854f1e5c68ba509ca2d6a9e2d08d0b294f0e5bf84dd17814eee5ca84e116c54ece0cc8075248d4e9e52984e3147d4e962958529147d4e7e525905114b14e6e0ac802685f30bdc17c8026a167188c859538f8f7a1d8c8285389877a114a9bac62d243d4d36313865d05ee155430c47498a461d2299cd37f09da2d92988c54d0b9223648e852fd8a4645ce1ad86270cba45ca942c523020213fc26251bb8a562cc28d1c5c11829430630484b5215141fe942867aa0b30ddc8dd4e438b2e164c70fc47f2119373e8fa836d25092f261b2864305e20d6c5e447498a021d225f3c20526d505ee0db89d902f52f4e2a8857097930d546df92fc9577197401382f71b9d294646283772345268e13d830292f71c5482c87ad0bea4a824b5c5f1251925264a48a508e7f1cfc69d4957a6222f4a4a4c527148d1a2e1b2868a8e930404262473f80f2146c39f849b27851cfe03c873f0e9223ee280882b867a41d23a4c0790c52146c39f881502ba118c22387491056287447d8a5914be06dc30f8e1e9057188c28d849b12ae4e3c3118775214a1dec4a4851b09362d3c41589a3041e0c042fa85650a0243024a4c6230f7e1b2495e882b81da140489c473f80f2146c24d815d08c618a4223873f24aa170c2e0882b11f625ec9a3896a9057188c28d849b0c5249542e1815d088e20ac4b2896b13c920ae311851b0936111c9bf84d9097a0f3c22e473f80f20574231873f14ce287447d8a590c3a1efc8d486c909b24ce495e48158b8636823a4c5c11c851cfe311846300f2057455d934d0b861cfc4b28b5717d61efc36492bd01da44e426c90e48e7f0d6428d849b02c605940ae86290cba1d249bf84d909c644e425e804b077a114c05580b1014a421c40a8265053e0a74415907f059a252459c8bc5179218ac2ce873e8e93146c24d86290cba2f8c463862d0e924d4491383cf158613643eb82f122722f9c0259314a69b01e4231815d0a36126c311844712ae4d344b28b5711d627929a6c44700f2118c24d851b02ba188c4ab937f09b2138c89c80ed1292276495e817900f6268a4ecc62321c1255e4ab896b13b1118e2318d3aa69314a49a6446380f2126c28d846326923c2297ec33b10414b7615d85e4a57714a452d5269841e48e28d5c5310a522f02231c4631a7546662918e22a27736fc1aa50578c3a34d2415c65d00420bdc6e783550c8a0e323a4c61d0eea429425e84c309b203b495d92268e7f06dc97e446380f218a4223849b0a36057439f92550b8617042318749268e23f44b5897c8e93118c03c849b0a361cfc31492550b82170c0ae84470c461d24474895f041e152c3ba92bf1056095417588c512211d26311846300f2126c28d873f0c5249542e184470e92152c82b8775257e0954462898d05d6082c41550578c464e22415d0a50ef60c049d385648e93188c28d862924aa17042e1938913c1118e03c851b0e7e18a492a85c102ba18743a4846311ee20ac24288f520ae16ac8cc505789c623ca415c8f70c3a45a441588ee88c71d2439f80790936146c31492550b82170c22384630b5646ac03c86290a3649542e185c1088e126c231854b20ae18b427f84bd079e44ea82bd16912da136482b51ab888e01e424d851b0c3a25aa415c4d92355118e30e93a508c51d2639f80790c52146c92a85c1254a170c0b2815d0e9218b49bd862d0c3a146c24d8629088e1dd43d090a50f1e4e644ad882b25ba24323a4c73f00f21874314851b24aa170495285c309360594223862d0f42197c3a486cb26a249a4415937526f7152c64a5375a7762622934c62924aa4d4430e87a10f1e4e6432f86cb0e9217042e19269257e0954462937513154d4630e8775214a18b496ed21725ba34d2934d3bb13b9118e3d0865f0e921b2c23150578b52415a8b4c51b093612f489c8823877a012c1f7473f80f2146c411873e9c8736842e08e429577170472185c12735208e2e08e430b824d4239fd16900f205749cf849b0a361cfc55d8623104623a410787750ef646dc1e783d5097a13fc499482380f2126c28d815d22d2152c9cf873f1576111c93489a500f6083c41183cf07aa12f427f8b22a4d301e424d851b02ba) (ReplayFast.packedGroup 6 0xdbc5454b97a6122e5a7becf9f1efa08f4717543d8b4a22229bec3ed0aa615ba940c04725012a2654485c9150d28769be8a1ca8772c542e48b12a87312ac3b6848f176150de123823b1c054a061b085c10c4e15bc30685532501213e427885509b62142a1ace311fb609047d05433829206bc08b816ea55f4abc51884e1144150c6291849d004e03f425f542f82320522a16d42d15ed47468e88bdd0a522fa2a16c3d315d950ae1b491b9069135863118d6095bf0da456f542989d229aa9ddd3bb16462cbc2738b4aa7774eec27584e91635509e1b48344972f2e342988b969c373e3c93a8e1a800301640004ad395a60dbc53e542586da0da453c54238e1e1f42071c5211829038607080e30c3146a631691a8a843148c25f81430331507e0e7806ca16b073c85a541da8163e3c1228e1aa837147428b4f5d97b20da47ae541985da0bac53854178b4a230aa0ac369242721542958850a16f484c38a483ba16e47d241bc05d1fe63e8478e8307106e0da441d54138452425aa08c22917d1503e02e80a707160caaa06ca150a62284aa05c243049a380a6bec61d1af950264f4836f13f9501e8ca903aa80b14843395403836650062858148a7ef0d840aa818b01660afc14e4c7186f231c29fac013003e016c03083f308894f9e2728a46a7bb2c5c2728b2495634b1c17e4859843e2ac40e98859043d4efe05180a107194e9e4f1820f14c94dee3048d889563087c27d8ab0a6a7120c24480b28b73152c2dc4ab197162ac299cc2bd07194c061b68394a50712442478b309b2336443ac496b81da25aa913c50714dd43d6903876c92af255c3b64ab1a44e4a0c0ae90f50e8e4f745585283972a05742988b9ca44f21c410f43c98c860f228dbd3e7050546a631b8639156544be941867a95632ac45d750f5a6022ee23a3c491225d087e10f874721ea057489dc793179d43d60ae93bf043e1d1c52c85291765296630e90f493a3138c521496b80ea06623b5d0a30761087e4e8821f0ed5140e4b58560843f087c2a58a590a05372e2ab8dca843f274410f815d23562f5252cc62d1929140e4e88a5913a225d489d862d0a0544ee4e8821f14b5274629489d08a07152c2814b8b8c3e46a24e8d3bf274e18b40ae8b8b26f627425c5d3a7041e2e2c0ae93bf0c3e1dd43bd937f09c64d4c99c913b236d2e2e9df862d274e057491384e309d22e2a9f7c4e309d226d29d3d3bf0c3e087c0ae93a723514a3694691b6a7ab187c10787750ef6429418182fd01da17d49f784c2a77f14a410f815d24d314ac5dc513b879e4a12281c5ab0a0537a66df90588ddf1bbc3934be3a40e12c22fcc63f05d617e24e7c5eb1bd1255e2f591b6843f1d1c10f895713aa273c9df8abf14aa2f263118a4b85d64a724e7c21f0e8e255c4ea8b45139e295431182d31792418a4e7c957043e1d1c5f189cf179e29545dd849727a9273e4ab821f0e8e2afc4e78b9f0a464fd24e7c957043e1d1c4ea86210eea42945f38a5492af087c4e7876b82ba255a29bc5cf0ed614da410c2f1227620824e7c15d043e0d6c93482f10c86187c3de87a120961e0c3be9311139e14c44e28a41041e37a48db8b8d07aa435c5b349cf9496273c5e8820f1bd229bc8db8b9709fa4fda934c21f02ba49a44e793ff8a622712934c21f02ba4fec107926924724ff62988aaaa7f7292c2988a40a4d3292c9348ab4a7f30db455a53f787aa2dc29fac49b27d94fce26d9370a1970cf48f9421f82ba1d1c9a48529043d2ede32090ca843f057410f861f0f421df45db53f18a461d2486093ec976f14ac9d28bb7041e37a48db8b8b079e1d229f7c3cf0ac9087e294821ea16f42dc9b553ed8202140425f53eb8a5246ea9f4c54b0b754f9610593e4a7cf1bdc3c052378bee48da9f2d36b2432484266dccdb04a547fe3d0854b23fd4f8646782fea7bf08a42c253dd88960f64688530187b24c029edccbb06854d6630f9358a74318848418de8a5fb0f6488e525f8592497a46cc56d009a08523a3c35b0e8e147432e91a311b1413682690b0a46702bc245514b87f640c2828c61d23511d1e3a39051149641443a390db8a5628fa828c52925fa1d1c51a8621092248ca554d3a10cbd1d1e0ae874720a2236455490db06b6197494b8d572346061c0c093daa1b7188c97e88d91552197c38492970e8e0d6c8a590db0a524f844db50db8c461ef43b193cd0c461ef43c1904b0a56436c305931117694f6e284833d02954d36284882aa297170432092d522964ad2554c8d906b61974554851d23454c361e991f0a2ff49142b64aa991b24bf42e08aa90c8229bc96a92b50a12452e026910d269a0852554c8d922fe1d1c97e90cd0c461dcc3e78529261a2aa417593db1682452c59853dba3ea14ac2e48bb4955314ac55453d78ade15b4997c04d21d743ac1f6530d97362c9c9b087caa2ff1d1c828c52922fd1da631a8b6a859f0b5416785ce8e8f236497e835b0cba05740aa932f277e255c3b486230ee61f3c9ed8ab50c720cf48d1905103021d1c33d50518b82171c2e485e517a20b742a8850f26191da631187bf0ed24142997c15d0c46236497e87bf0ed2255c82890cd265d4e7e0f48596a65f188c32f87090ee61c349ed8b3d156a0bac1b6936b212e08ec8315051972e414424b8b8c91b3236428e9172a5770f4c84a48d9a5fa)) (q (ReplayFast.packedGroup 6 0x412c2f38623226219ea22ecb15160a112c506862308b9512e50f8ae1134a3dc491e52df8c3a4b7a9c1c25518693f06a258fc09f8b3f143de87750f0642949cc8bd916253f1658a836910e53f064cc89a512fa278c4f283690c6a15342e4867b0f9e1f443ea90d10f0e1cbc5ec93830b093d765868a5b1eba2faa7b8c205143d3d9e1b493c69ec717042b74ea39f823a8c7b14eb7a9123aaea3485c128cd3a3e7478fc51d6e09e47b84e8f9d1e09d413d8eaa9d1f3a3c13b8f6692ff0db41b4897ea06f0da41a35019a06e19e480c548b88a6154c8a74a0b836a282c8384c45988a19ca46cc0b111b109a615c8268a9131704a4451718a4614848b885c128ce522696a932f256951a607f8c90a83f0104a0f5233814248caa33d4412893498c2f25401a4c6510299fc04d0ad94cae42f934504b245441b6883ea22b02b488a517181fe1484648c0d519213ede9318c9a91b3029417340ff832e1704313835f01fe14840ec9405033223648b886d681ff0d7c0cb85c10c4e03fc29192550ce6196c7db82e122560a7404e9113a67e4cac0b74fb78b82148c0e888d98c4e0d7c339860d24aa500c46c857281ff0d7c0cb85c10c4e444c07f92550ce63edc170912b03a20eb27dbc1d111b138f60f5826e91b30d7c0cc94870f3907b630a81ed11b103fe0e89113032e3edc07f835f0b820b8414e82111c793f960d8816e81ff444c2e08fe501fe0854012855507da15b27f2c51d1f6e444c682816f01421c040d794009a0b00846824fb786be065c2e0821f05c20a741a983ac977314ac5dc844b179939367db8e4d04823f92889c35f032e1704313911324aa19cc306857303a2500e7fb8199290e037c8b8804b013a45961de802689db13b457384eb15e113b627484eca227444ca0185c1256a498c28e85752882424c16e91650bb9500e889851d0b8215d42f2909301aa122c8b2c0af02dd444e2e0819706be0a9410f479b84522e8236ac0d902190a9617082a0832f1b540cb86270b82062c92a41978daa189c2e0835f032e148c339865b054a34ec04e86eb0f360e7c57f479b8daa189c2e0835f0a4619cc04e860d0ae6011c88992990f36021a889c6d50c4e17041af85230ce61bac04e839d21eb459435542a58daa189c2e0835f032e148c33990f503b20a94a01879b2225500e36a86270b820d7c29186730c1a1814307839d0f5e04042e084c307c2390c8adc5e5090651ba889c0452532021a87ac6d50c4e17041af81970a4619cc3758aff054a0e7402285c1290e085403f9440854b189c2e0835f0a4619cc32d8d3b0139065e36a835f0b82065c152819327a6011c1f6802528920b8414c8e3da27a0eb25fac9db040a296a37cd44d12f90a962e0835f0c4e19cc306857322b6519a0cbc6d506be170431381970a425014152860d0ad9065e02286d50b82065c1f68025042a01fc1709440854b51a4a2441978daa0d7c37585c10c4e0a940cb867315fe04f490286f2854b1b541af86eb054a064ca42807f05c20eb46469299066e500c1c74689974a296c5bf8bd5161a0f4c87a8bd8854b2fd4022835f0722170431386730cb61aec57f86a90d1200dca43821504e60b8469d86ab013a1b6415287af073e0edc353915522260b5c06b8e3d0df1521e01280210cb605bc88980af1b3b367404e5485808a302a711c49d1c4551fe8d59479977214ac5ea528194a6274c5828f5d17bd421ea3c833e8dab4a0436a908728fd1c0e38182fca10f020403f865d0b82189c1ad94050ada154c2aa8159210d520ea1b814900ba009aa40c5c9111151fe32e85c10c4e0d6ca02821ea8fb074c2a252e58c464b92a16c6230cbe47c43848bd9285951ee196947982620cd2a3ac2c7046951be16585dca8d70cd419f51319292296a88dc63922351b56a3a80450daa302a86ec369072d21ce9e388cf17b11b5694092d50dd61704313827306c251bca358521280a183432d857308ae0a2414790dd0db2027435486ab10e60e1c89882a5082216d418286a70d7a079c3d386d504bd51ae03f92810b8251ac2ba5087a10e122aa3bc41b1c8d51d694093d2a8e7506c229815b210d37563a38dd5173951c62478a408f774dac3dd911aa8df17042a992810ad925264a485290b92293aa36c5a5135d0c7632e833f05e2142c1e0831d029151ae1479440a8c7197419f82f107820c5c1aa5281808e17043139281256a518c290944900fe0844147829328d217947fb86fd07c2176c0138153016551a68ad86270526519e8499465a22602727aec25b1eb9518ea2492810b824ad403f8211284a1764245546196c626fc5bb545f8c8a5176a218618a84b122c05884770b2a377c1194a8ba84a2a2aa2dc2bb0b2551661b48a68a4eb2c342958b009c37386c6fc92751eb1515e24d941aa8ab081412744ed89da2b8aa29c20517b15146597836915ed513e05180a107155136506825b14cd512e4d985a713c5510e1799442a81f017c054940ea1bb43743395281a50251260238c0aa86f045c0a44e1ba86e386a940d281288f11d49c4544385ea009a940d281051e01fc1b085c10c4e510ca204fdf9fbe38e41208fa89bb3388426b8dd89bc3378426b8e489e373c6c26b8fe2a88b0b2411a5443a80a179486ed0dd0139510624584790bc94136316904ca87f4e94513530996260da45aa4a8b95c2) (q (ReplayFast.packedGroup 6 0x449404e4a0b8c2a181c1974837833e31522c6c58d0c310c761af81d919c5073e24884b0838f0da483141978c8a165a07fc31d106e4b541f08523038e0d840cb85c10c4e282c6e6819701fe071c1b0831d106e4b541f485c1256a08446808a0b07c21544291862702020664a0f8aff039e503c322849d28b9073e41b92d5063a148c0e38361032e04040cc941f01fe0fa42e092b5042234040fe8d57029a13640e7881f268a0964951883e839f0c7429181c706c2065c0808199106e073c2ec85db2169073e18e88370a46071c1b08197020206642e092b50422073ca124d01867e04043228eab284120de0cb80ff038e0d8418e88371c5e282c74f82110426148c680940f1c4538be29181010332050c2624d0181fe34040e3819706c2282c41b8e9f04220c7410985231c4520de505831d0a46071c1b081970b82189c1f088371b9b501432d9403231e115c04e483794160c740e3836101fe065c41b8dcd0036029ca07810102de126ca104dcd81fe071c1b0831d0b82065c29183e11b820fa4505849d004e03f40cc80e52842373405883329b9b44dc11a832a906f03fc0e3831d0b823704505833f070e08dc6e6934504b250f441b4dcd8b82071c0cb83610a460f846e083e9004e03f40cc941f15fe148c31385c120c2071a6e0c555042215ba680d34504b250f48834a0b863a148c75e47fb83f209c2344c5db04e10c7618e85510b82453c96a81c7256a084c1f683bb003e4434849821106c203fc0cb86270d1238bc90a8f67053a26743fd946514151a2618e85510b824b540e392b504260fb41dd801f221a424c108836101fe065c31386630a421a247e082db133a282c6e686e7262a377c19185d9216a142c0a74a0b867e191498a83110b2d1a26290801f26e60cfc3449441039e033c285818702a11a2617182850dce16542ec93f6863b071c1b081970b82189c344829d054207ac505831d242a44c25dcc2f502dd0c762e0831d0c4e31240ae947e941714842e094670d13071c1b081970b82189c5058689177238bc90a899d038e0d842e08d00977317043138da11d3d1a2618e851d0a422ee40fe8dc1240a46ac93486889b8317040e38bb90422084c505831d268a15b42a9939a97734f4c505c31d268a071c1b085c10c4e424c5058213042226748f5916504c219cc18e81c706c217043138a0b23d626749a282112126084c8b28261280a03fc1f6828503fa0b6c28e8dc10a16481434492330bc20e2c5dc90189b83189ca31850b240a3702505c1c706c2065c2e08627200a368450550058a42147433185c1038e065c1b0829f23da0f3c18e86270ade18543038553195a01042859205082251842f093190a563dc42d38bca9a03189c28592051a010c760e38361032e1704313831d200a45c490ac1d3280a338c622865b01f23f948e8c0af237f115404e5171832e071c1b0831d200a282c10885c10c4e142c9029131053a26746805131a37e3f02802c31d1d7b071c717c5c126b937068048e2f048a3e7a18ec1c706c209cc0cb85c102e2148418e8dc10a16481475e8a0b04223f044ce8e2f0ea216bc8044a0b8b820a7c1508a0b0add3f167e28ff29ff315547b14dc1863a14840cb8dc100f2142c9028ebd200a116c7fc510784b24caca4093409b83071c18e852104e6065c2e081711b82154c1dd850b240a3af47ff856f28ce40244ce8e2f08461d427e2cf971c5309147144fc1853a3d9e1388c8d8146323274fc5c1053e0a842b98a0b85b61554138431d863a170450585530ad9282e0e380ff067e0c7429085c10aea084c108850b28ce26740c3818129050c7618e8f67079e03fc19f85210a3a071c1b081970b82370401291c528ce0b344ce850b240a41c43d6918d141650cc07684b3172d0c7607f86271b8214840c3818121d20c726e0c1c71ece148428e836104e6065c2e0817107da00a41098041053e0a848f682cd240a142c83887b70e5e3f041cd8395033e335476b8e9f048a37027e0d37f27493dc67c48e51047a3ef27b3c0ff0a424eec83880ff0a424eec28e83cf1ece4a0c5cb4f678f5a46342558b290a522c9a7aec1d30bcd3aae938849c838f3aac96a8f5d07c2170495a804d0aa2071c8b8821503d213649bd8e429ebb52247554eb786d24c9c5ec4eaba2e2071c26c947d1d552fd612d827e929316945b5445da7ba137c2758b1887eb01b40a441c788ba4b542e092b5265e0f84026821503d200748b883f509064f142ed81c70bcf13ec2a2445d81fe0fd422e86270b8231248288fc11292179a3e5c25b28a649642dd45e78bce2fd41b4872514a62994533844b2201179e5ab8a1f16aa2b845a1825b0c461724225910688bb0fd407f85c10c4e31248288fc125ca11742f383691d6e29943e58a669d6f0da439245e7a5ca179c5064e2d85da40da624c65d06b650124a4c101247d21ce076923e8e4b081443945e795ee08143ba9237285911769728a1f15c23dc490a43f59d6e03fc2e0845d25aa4ad41e781fd288e515c10f905128964a041fa85291eb90fd64be89e507ea112c624445d843e3adc07f917108ba41447e0944b1c5a179c5fa83691ece1c9c39287732096188c4a491d097eb2c545068b050c4608142258fc488bb087c75b80ff079e41447e0944b08ba511ca2b45e797ea3d7222ec45d06d23d9c39387250ee6) (ReplayFast.packedGroup 6 0x8141038a6092cf259c4fa82051311259e105820712cd46461208ea0a24700bc03346fb8da61bea86cc239046a0c6c0fa50a789ae3c021d1c3a3192d0ace1598742a0ef10c43745059877211a42004f1b8056019a2f3c51f0bcd0fbe00a83ee868f0bbc1a3421d809a009c1f0821c9e1f15a410e43ef80460fba77fc03f04360854755c5c50ad939ee0f882c1046539ce5f08ba709d22fb223dc47b07860d0a6ebc0d512f710e4036440d8b861032346c2c9047117b623a85168a0725ec2f68502895f12bc3468eee843b013410e4daf809a390c6c4c22f042914be32d852e9a6307241bf83ae8fa71e243e946d786ba1b5a609c61f23fd27662e192548a6b137c29a48cb80ba039401347bb8c721eea455c5810af64002450c263043d22560d480d3226521fe0d4816690cb0edc01c868090a306b4891484f834a133436a484388de49aa3ecc46907720ffa3ebc53b0342416a3dac1a518251dc60648475010a006422c45899cf636bc1228e7281df1624077830c8a5f147460a40f3a316481c44d4051a62a0142077c4d50d0901463da877109b2043441280ef01da0144316805f20e248743d6885121a2416490b884281df04343b887b5104a1f5c028c4d910ca41c43db872f04b221ec3ec837100c2017c02e805b00a213fc448936301de03cc297852d109e0e5c826839503720aac39b914522861a540338dd71df63772427c86500be01741b28eff24ee50523ebc10d0ee21ed4412825910f6228426c84ff112241c43d687170fae210c8bc9363254a4c9a3ebc0a700be017402d801b066e41640a381d102cd1ed61b888950ee20dc42848f1a8ee3213c43f83710fae41c43da877100ba016c911814890ff213c3eb87c122722282427c10d262a42a445847d786e214ac3eb837101da04344128891232222aa3ebc8a106e203b4086852b104a1f5c465817110fe22c43168d3110ca213c90f487f86e214ac02e805b21b221fc83b88430676053a465c52b264e0bb49ba88aba152225243fc52b0936219498d81b71b121fb23ebc3710a56126c076853b0fae219496d884310fe436444a487fa6561fb490b90a702e9213e1b8852b00be0bac176884320b2484a3ebc53b0a561f5c176932713b24af23ebceab05fe4c9c38386c92579043630487d7115648543eb88a1115605741b88643021a3c3c29d887f2502213c461d1790e2e1c9c86e48ab90fe3c3c26c805d00b641dc0a4887f20ee0dc44508f0f0a7613642fd80a9014e027c00d8013003a041c378851b04b2059c46583e304362054173927a8faf3c3c43f83711186138c432887f265e41dc1b88f0f1186138c26c805d00b620943f68149036e1f5c076931b11561914421532f9e1e230c304932b89b236243e04f0f90fe3c3c94083710152029c030805f262a22c43218641071a0434455836d04b2232c28490131f4e15f480d4fffa0123ffc2be8f9ea5030dc429588649e1f228494083711e1e146c28e932b271a14ac448532b8a561fb2993c7ed02ba2142787c6091e1d3bfe77f8864a643096443d4d898a46362296dc0a700ba016c00d833725b60ddc0b381d10202051a96dc05f00ba4b6a98cc0f1242d22a6291810126f11f5e12c887b00c2016c26c87c1088a096443d83cf07c61f5c454504f85da0d1a43fd28106e2413c450931504b2232c98c921305da18ac02e805b10fe42c490f87ad01da4a9438b87ed03a2051c8bc8337108521fe053801b09b21f0443f9138a6330dc412c88cb262a2284940904f0c5605743f69319021a0bac9529217243e1c1c29d86c902e94c6602f805d06ee4b6a98ac52b06e14a9607880ed112213fc89c528985de0c22940c3710a562092827c8c3209e0dc2450c3710a5614a4450504fa69a3c6e12c88ca9e1f4a9428b48cb8a5621ea463c4ff1f3d230e44a8370917f148c85048a587c64a6a44ac52b116121fe0808166821b14ac421400380060432435d1f52846425a42ac4d71f35211e02f805d0c2a181c19847db9116161a1b8c371119643341b888cb04b221fc85d87db10d6211c1b888cb114a02a4053806100be0174320838d25120db47d284d71e1d1f6e1b888cb04b24d3443f46ad85de0d9c184442b8b860b842f2437186e2505c46180ab0152018402e88a5118e17742e48f2f09ae40d21b8c25906e221fc2d59281117e22542a8929b085622941e78535a0e21eb48c6929086e31f6c054806100be017402d8051003a16542e388c70e2a45443d68365034e1e4498a8847209e0db41b8885510d60d5c98c860b06aa229413585351bc209cc17086ad1e354c6602f80610b2a171c2cb92710c2a22fc1aa825527d14c56030805f00ba4ade32281970c2a0cd2940c5ab117e49662e0923787c6493244ec7c1113a136c465522f8b1e51123e2c0330f891ec60da87b0a42b148c9f64ceb817233aa6e0c5c51b811bc628d86f0a337188c9a3518f8cba521a6cac643067648ba1c4c65b1b2a0e24848809ca2e318748cd468380aa1a0a8b2c055256d44c60ce86d4a20f312410f49a38ee61dd439390a513460e6a830c61f0ee50b6616f82d901654066078918aa00b012c1f64fc181a645da7b3c4fb1bcd3af627d93209d574f8486e4e41a0423904a3b8e509d3f0c5c30c40c38186021a717c55307c215b2711d37d0ae937361b489fe9a032c7c2e48b2098ab)))) (q (q (ReplayFast.packedGroup 6 0x51aca3b9481082e17fc2fd86030cd6170c2f0859124fa36146bf841f0846360c60f81450dd604bca418330a4fb105c93e5483a3da47ac14f54818c4a0cfca2a8d5f1aba108c8748c16a8ef51dc16d81b10a1d51de2f0946b082e51dc3748d86a8ef189c31483eb0cf235b2a35c2e104e651ac0318053084e10742148da31b1e51541829481026204f40a19477190a335c06c837519de42246308287051e34e467f936900e207944328d9aa90351ac2148d64a8fb0464287546b882e17fc2fd86030cd60b842e1947d185e51542f094330dd651ac2c8829f1b1e47b420c8da3028a04bc198547d8c4a0b8420d947d067e357ca358c16a8fb109420d84170bfe17ec301866b0b8651f46118d8d0bc20514a1986eb025e164419891ed053d51f620b946b0bc251f45fc89c308b6309aa3ecc330c4e1894143828f182230242ae9369184e16d42d78beea8ab1894a2a4f41804a00647a05477980210a4657546b882e0b8c90e5435803230b2a0ec1451ac949f6313862907d5464639b9165001b00341ff4e319bf23dfc7d0823d1c6137e68c88245047e37e28c8cf590496380a7abc1b106a93a562a083329b6f3d5c74a8db7048636d274ac245049a3a527abceb92322370a79ad41d28693cc679a927d1be53b8e0f682169c4b05146fa4de5847e09146ff4de39bca3cc41228de29bcb092c11f8de49c030da41b68a709b8f371c7008dd104823bb2700cee3048637126face251c023d5c6fa545986da5162700ce250492092c11f8e008ed318dc3b45469819a519e020806ca6ef03c49bb90b2838f0b4c0e3545d886215b29f0c61d20c535f63188d7ca71b123c26f84aca65703c485952e788964afa771c245049a3b8a970c6412175496e30f925aa543182c30a8590a4ff01ec2324f57848a09341258f56a49f15f4725522f890a077a8c9d0e91dfd44be72d855d1ccd37d693f8df48b33166438a42fb804a008c17d50338b863052812c359204a09949e1502582ca009a458c5c507d24b9a412c29f018e021230dc369225e4372281d025206a109481943a783d248ba0e1c12b065d043e0d5814c81a3043c30d80d11ac9043e97086250c021fb499588b081a3140c08783a7059a4b840da861b0c4a18a49c680d1172a50f4592839b0e4e1ca48689193249d0346970938d0a06043c1d382cd036a186c3138625095203442748bc71676082c1cd87270ef24a842fa856281a34b84281810f01a2519c9f0882503861204a31538d8c4a18a49c68a30821f140c09f945d27c2186c3128c2f195e354c01680d9017e043aa33d2e128ad068e0689462821f019c34990f10346043c6bc8305073e0cfaa31c5fb0c06189476583a71aaa51aaa2ed2e10c4a18a4a2e54619aaa164aa2ec4172409515e312862924094fde1058baaa5c34b8428181d327ee515c27580f1090a24aaa2bd2e10a06074c9fb861b0c4e18a4a2b51ef8c6647bc9b55455867e3592970c6250c5228c49708a48a7c3140c30d81291ac94e368b38a40a497295410389748a07140ca2a862522ce29249708a40a213082c10289d48a07515430d910927ee4e341058502a2135154254861b0c4e189488484e9178e082c842510981da5154254861b0c4e1894925910904164f82925c66b0cd2066403a945d0c4e189492593e1978e13ac9f0524b88ca492c2b3545d8c4e18945dd85031781516e2fa82fca8ab186ca2a86270c4a18a45ca9457971e50f428154558c5228c2a25c68f0f1550f63138629171e082c51854338c4e00fc10d81eb042e19ac33386eb133a0a72a16c7330eb550963138629173e082c51a542398ca086a8e5d1cb0fb150860ec8544a217442c2af541f886236124a9c6270c4a254c4af41a383461b52a0bc54924014fde31293f6a71b189c9c68a42a82b18943148b63145e03c449954038cd2072c2a253f7949218943148b9501e2252a3e0c6250c5202cc3e088b0a7db2de496c8b5c8f8f01043e353b38c4a18a45528acd09d2121456049538c4e18a449c84e912a54e3607889448c371894314861b09524e3230dd3df01da189c31293ed14922f1c07885a10b5a252c5e58b6f0c4a22c433385ff0bf6120430d81c3278a42d4a2d85e48c3719a4335861b27654fb631384eb09d216ac5dd93e1890a2da29efc6250c524e369c68b94a7bb10e437553c58bb63f029ddc5db0bc94e3631386290b562e3a412c629128629040788b8c8fdb18a444887ed01e220929bfc64506694df610590b6a6f718f49ef53758d1a384c2f2535d9f423c741838ff2a32b4654a2a407f80fe0a8265ec62906c232f260cc01718314a262e2856ea3ef0dbc31985a51f2a47dc38a4f9584524a22712cf951c4a37f27cacf95048208f47b94f959ebe091c7ca4ddd80a6015402c8ddca68f092411d8e0ea65f009400e801706b64f0a67bc1e919ed4c9e314865b0a3619ca4cac66d0ce20a72061c03b018525a64ca820b12d136766ce83bd01394c6e02584bca62b0dbc1778344a5b7148c26152a5858a3f02940cfed0afa3e5a56ecadd06de2a1a93dc2c504e11ab631e82290d5949de23b8412a447488c7bf8fdb04763e82911d223049208fc7c752239ed6090c7ac503987aa157a7ddc6210ee53ee627c90a89f5f3ebc7dc902d0b0240e27d7d2231f5e15e47dd52238afa15ec817521d985a484e00c806ca3ff) (q (ReplayFast.packedGroup 6 0x4546bc41ab8496318209bc02f0c4a05c43a88c3f017a019c349869721e21b4c09b8c53033e06f46288539067e04f4091830518be30ec0ff8110826f06c41a9838a807304dc09a811f035606b401c817103a61d4462f81ff0f1a1f0201cc629020e004c01c41ab8bf6180c1978e7b1b2500e60d68039231101e66bf85c30cd6003c0fe829f000a09cc03c8c370bc21d440b891d3191104560cf82b708e61d0a03ccd7f0cd6018c334862505c60b841398079067e0c1408a819903560464a1783f316c2335c6308cef195d0fce33581ab0bc217fc2fd85c3086e1644a4181b11b0506ae2f085c30cd6003c2ff85fb05b6143c2c89483049608f469041158bc217fc2fd866b05b6170c0a181290352143c2c89483022a32846578da31b1e068e26780d0822b189c314848127ea068a03ccc511aca1d440b8817316c248bc662400f90a204541428f410c4e18a41f988511afe003c03c85e108e6318a03ccd7f001e001408a8851050a3d0413980790bc206ac2398d9e835711b422d8d86801f214408a82851e821b6c00781ab1e12316a0d5c5e118c60a142ff8c61189617ec16d85b50356143c62c85910af247ac46a8ca1090236aa0d5cc63035a19e4629400f816e214408a82851e82014c16d800f1896315c2f08071006231846318f090562316c1db80670d261ccc3a1907d0336143c62c400f90a204541428f410db6001417182e104e601e40d5845b1a5e17846c385b5056200ac037805300ce1a4c37187310e86097c00785330f5106ae015806f00a618a469985e11b36367c15880670ea21a4c0b887431bd6066c63f81df090a2d8203cc62900f205c43a8407988a602bc03c8166822b214436d80530cd60b8c16d85c3053e310c03780b7005635fc03386930bc204546818cf108b611cc67c84750356323c0d28743056e0ad46768cdd035a017c8c44c658086041a5b0c6270c5250542d58dda90cb011c313862916c12146147828719c21b6c16d82730bc204546bf8d03056221440d4850e90a333c42f08d0319fe17fc2fd8cf50b220ed483e88650e6a08d48a481e104ba0d0433c885119d91b6e16d82e10db602f405b8cb7236230fa1f9c04d07e5311e025810696c30ef41f947a78afa337236dc2db05c2045436d8cb7199246c41428c3f1e823c2422d8cce8db704546bf85e10bfe17ec16d82e10b8609cc36d85930b22017c23b8dab0f4e10dc5b08cf1236207a46738c5700921d440b98c7c96c3066c029803116c20a1c1478ce11a060ac49b48cf91a0e019a5b0c03100c62d840f486e719ce0124a174b61833619ac67e829f1cf6019c182869321e2046464784cd02211e9e23b8627211a270c0128019043633c467c87a7050e116c62147a79a06189c3148ce126d233e42da8b8307b22d8236dcd7f0bc2014c313862505b61b6c02f91eb046a47b467f8d03004a078467087a7082233d42bc8c648f4f178468182b100e209cc2408f091b5633e40cd85b508da1b9236dc1151afe178416d82e110ca46c41428f41188e10446508d8528aa36a46908d391b1e0c141da84710f4e160436d4ca18c4e189433a8c65970e16ac5c04c47822a219414282e105b646c47a0848108a6311c6c28c6108b6366a623c2451a26311c22d8d1a822b178431385ff0bf618a416d83eb0862164408a82352606219667f824519b904563138629002e3192002c0df0009042e1258cae8073120c0ef40058072018c313800501ae18941708865033604540d48147067e0c146508c6b191e32dc016810b017a39ce84486971afe019a650c865022a06c417086250072018c0d48147067e0c1406b85e11afe32843499123017a32ce1258cd69943066c878810b196619e46504d93847a3432432c865003636ac31286290902120c285486590ca00e4313800519fa092c6d14d258c4a4582432c4d90072018c00d82e305b61e340598115035205223c6c6250c52120424192048e4307fc06845b1991e133c67a41ff8c4a18a40ff85b109b6138c51e45b183fe189493e942483ff189c31281ff284a137c1058be483ff189c312862909b6138c9fb403985c607fc17082db007111fe26680d083c711fc1a14039802a01b43138005003600842ff85fb0c52178421c8721090a12042218591016608d40cd811500723614678823f1a2500e62fd85ff0b22189c00280d70c4a18a401c8cff191e33f467a8675099e39cc1ec93de807317fc2fd8591007216c4a2a8da9195e363c690830500aa042c1da81e30b0242241a586808b6315742d886758cea15ec2be8d928ceb34942bc8d168b63189c31286291ce608fc68f41ff85c20b8c00a8627000a035c01180210c520b6c6049477060a045c60085e11afe30bc33a8c05033a042c35f878d03fe12141f98c1f0aba16c411a823f181916c661786270bfe17ec31485770b2216c421b8c2b273a4d9ca1e41ff81ae0b84171801528ee045c600830505b635fc33a8c05033a042c8448c2f0bc2015431380051812008c2ff85fb0c4a18a41f88c1f0aba28a45c2888703fe16944328b81184e270c2c846758bc230cc6178627000a302400a80230c4a18a416681b529020fc460f855d163a2e145ae8675266e521e26f8b68a903006c24090b5245d51de312833f182d51ae09e8c16a4fb137c52d522f835248ba6c1c5fb0c06046419a4d7f85c2) (ReplayFast.packedGroup 6 0x129602f83230c320f04073849d0949309e21c921320cd306e1648c118cf239c2089c0070012044a53ac19d033e395c1928e648fdb39bc05280a1014630446d68a750fd930461258e6e981b135c72b4bf99b5a2d861268e6e95bb0d4c8d64adb9cc61ebc72d4a7580b60334059498f80e20abc8a24981854e0ab473091471cbd25fe65d8af492f70914737495387862bd246ac3c1227d21fe1ad8ce290cb07c40f48297002e375a428ce5b0fdb092473047c1819a39841248e6e8f5310ec3c6d08d014a01b2390d26b21d2399a36dc3191cc51a8e9c3806c8d0709141258e5d1062396a2ebc2b10bad19fe1898e628c0304fc73145ed848639ba2d8c1451cc515760968e628a674f1c4679174881f09341238f8887e74bcc5a8437584be2a141b78ada84bf0db41b48a7283cb2b741b6836914e906ae4bf898106de263a0d1c1a306d238041b6942883472b4c274813795060dbc56c411586b23d5a01acb2f124e03c450f400f82e61d42002c00f000a00d46028115026a050c0948bfd185611fc6004115801e305c01ac035000a045409f8145025a319c669847f191504560028cc5022a05046b14115806a31dc0028cc501a2049c2668c9c821733f46478cf5034631aa01ac005027204cc6624005801e0b8c1708005060a51dc01a803d024201b409d8d250c4a0cfc64e86270bfe17ec2f0843928aa35a46af8591189d00d6170800f000a0c14a3b8625067e06d4334866b04e631dc01a819918a233ac34f91430bc243a46bf94551ad235745b084391abe00e61da907c806b0b843128005060a0cfc63b800f28ee0a3c3758ce9090a1c842218d24800b001401c800f0bfe17ec16d82e10bc200d40858591047204bc18c8c168217042ca3e9476806b17840028039001e00d408a81371bae30cc33c8c1a822b003c1708115026f10dca1a41159bae51dc1898c16806b35fc2f080050072003c2ff85fb0c0619ac17182db0b8616448f5948323da08d411c801703c200d41978115090a01b46178c331802308c2bc84d716d500d60a2813d1802308c6ee8c0918222ff401a807101b20dd435c867f076a0ee460f8865184d04561898dbb0886305a002c039036a00142ff85fb0cd618a42e181150356178409b814b007a041c6eb85910306520a09bc5e100be17fc2fd82db026e0794a2b8481087236ac2c88119047107962f0805f000a17fc16d82e11a4a04646d5850f09020ca483441ab836a06ac0a74115807206d400286270c4a0b8419f8319022a052467b81e50c5214ca0f2c00f185e178460481b51856189c2ff85fb0cd618942e194830b22097c242843103fe079460f425f8cd2189431485452409045601c85ff0bf619ac2e181150bc2097ca41810b0b21097e09c90e918fa321464186250c4e0a3c3758c6b090a07fc0f2c55d27be4e745e34115827218941708039067e0c4c18c827307e632ac08a8d7500aa03641ba8287051e1ae469b8cfd229201c40f282af04be00d433f83b30bc23c246d285b51b2d0fce1708625067e0c642ff85fb0cd6170c06885e1021616448f594830dd6121439085b082172bd400c8dd68073003c01c8c0d0216347c6868139025a31bc23f8c92821705146864039801e00e408581ab0262305a0d5c05d05c2003ca3b81191b561e34615410b807204840968c77036a00e41708121025e04dc096800f05b6042c6b141378cd21512085c1b50cd219ac16682730e4233a48d882850332314469580b902e633ac01986a312a61a7c8b587230b42336c908403984e600e409b810b0356051464e8cef0276051463b41ab828a3142085c13700720b84139810b035507ee0ce84cf022106ae2fd86031a4a045409c8330821735fc09b85e10bf6042c02d860305c21e346d581ab03620cd20d5c5fb0bfe165ca2a8ca10cea4eca09bc10b0072003c2fd860305c209cca3b8c0118462fe4198819d19de2ff409e8c2b099e0444360873d0bc235fc77d8c32821700e400782db04e6042c09b8c0117f233bc5fe813d185617fc2fd85e10a1e30bc2c98c33280615ec266853b177904de2fd85ff05c6178423b84390b2601b400c840e822b317c6558cef1905042e00785fb0c060b8c1708273066251dc6288c9d19de31dc01e897a807317ec30182e1051e00e408a828f001e04dc9ee810a826f302464786eb087604e467e847f18d504561989455047e33a201cc5ff0c060a3c14381fb001e00e4604810b847e30ba01cc0050bfe1804171805b00761bac874802709020f346d5808502ae1152017c0d90d05003e0d5800f1966045401c8131005e042c007402f801e045401c813d005e092c642402f817a003c1708625022a0cfc182802f1ce60dd201cc03900c6189417081150356003c19f83f3026e052431480050a67060c632413782460c6409b43f383560b843128115067e003c03180ed029250bc02e83191b561e3411e8d1e83570b843128115067e00e4143800f000a0b8c09a814302520fcc0e581d3035619a4301866b0c0221fc0b483550bda0c4ca3180610fda08f46498d17099e347a0d5c6030cd621fc0d5835487e70b8401c82e302fe47820d5c313026f08f46374115801e092c6b24079833a044201ccd7f0b8619ac00781fd053e001417182db05c209cc03c8039026e06ac05b8f1b0d26474c05b806f00a617841258cd71b52))) (q (ReplayFast.packedGroup 6 0xabe02f82ae8abb09f422882fc88fb0f8c2608613253510ee266830a880f096c98a440186da4f1a1e3c4df26e10ca629184bf087a4b6a18dc5c3264d0c6630a860706590b0616591cc856b0d7c1d642b185623f1c13c8f72856309ec13b8f6882233c5c605401b8036044406a8e60855f07a446a419b89c613a4592401b803604460888bf88037398400d8e6e816b16d42eb401b803615dc157401b822236b400d805f10c9006e0888dad0036066c61c8c37048a092c72e8e5b1cc6355437381e906360c642338311016a2354733847719be39a20fac1f504690abe0888dad048a092c72e91eb1cb504460cd805b022239c415880cf055e398415f85d901650abe06781111ce239bc02d819b08f20aba158c2b1022239c402d819b056a01ac73042b58bda3972158c1111ce2016c0cd82c923c6396c3e09176855f02cc1648bfe822339bc08885770af239a40fdc0cf184d04460888e6908e239bc8748e6708360ed4200873b220607ec1578e5d0562033c02d819b0bda39842ae8e57060e399415e848101650ac60678e6f00b6066c39182431cbe39842409134855f0abc1a581fb022239a42388e6f21d2399c20d83b508021cf406780590c0239640cd91ed1cbe0ac415a8a750d5e19fc61f8e60856b39bc7098df710a10abe0888e6908e239bc8748e6708360ed4200914300b2171c3008e5900b6006c0cd8595055e00fc0f480270aae164419486451cae1b9c73d90df033a398472f8e650cfe263a157c5c70222165473781fb019e066c61f885083f739bc0888e6921d2399c20d85b11cda033c380912f09962dac5e98b68822311dc737805b0036044473082430492397472d803f03d2009c1dd83c71dfd0446737819b019a355472e843903f502d633f8e610336018c157850f1cd202f472c8e57016a133c73681431cc502d672b867f1cc2066c03182af0a1e39a42118093011e044405a840500be15f472e41118e72422408883050d050abe6d6867f1cc20aec43240b5833602d433f8e61112e39c428780b31cd211d415783b91cd50abe211907c822706848ed406b81aa225a00dc06b1cd211bc010801b1cba044c16387a90036397408982c7056a395c0d2806b1cd2135c15780d7058245740388add1cbd0b0601084068227006c72e80211cca044c160867f1cc20aec203c4070aee08d2160ce6500d639a406b82b51cae044c3da912d003639740d284d700aa0abc8ae898f1cbe0b0423e8c108227006c72e830500422b6a00dc2b51cae044c183801b1cc9044e2f68e6100d639a421d8e710b021b6c15a8e57034a135c15780d7080e044c8ae401b8d7e39642f68e6100d639a421d8e710b021b6c15a8e57055e035c00a801b03360c14731839d1a46397c038878d016a02f40598dad090201b23c6c1a509ae1cda36dc06b1cd20ad472b80d705720af472f8e65060e1fb43da46bf8c021b6a21dc5ed1cc20ad472b81a500d639a426b82af01ae0afc21d873708fb008c010807100e6397c735847d04e2059422c440780d639a415a8e5701ae006c0cd80b5016611d42038e6a80d71afc72e806b0db51afe0358dad0d7e0c140108bf312f501ae35f8305056a395c010806b16c23992035c78d1302006c0cd840b00d639bc05982bd058e39845ffc2431cb91e3601180150f192d861838e5d15b7306c119498180462ffa35fc4770046423421c8dad0d7e25ee5b08e608db725ec6d646bf856a395c06b86db057e0aec15e82b91ce239747328e5f1cde15ec39191030d7e33323f6d10f0e451b6e0cd850e856b0ad43f68e6105761b6a3f6c55d17f10ad615a86db9cba25ec606443b8036066c05a9176856b1b6c0108232855f0ad4151802104660ad41578e71056e10ea157c479056a0a8c00d8021033602cc4c082711cbe0abc73287ed15b52606151801b056a008c00a8021187230dc17c80eb046a16362c5858c856b397400d82b51ce2066c23c8980986719141178592912f0afc8bb4721817a019a201d16507fd07ee11f82431cb62674730419b8336397405088971b5a180472c8e6f047e398c72d81450e0204b473684390806395c73487392112066c72e81fb03621c82606c55d1b59100e73788971b5a066c72e8417088610e421f8e6d1cd2399c2be84cb0805225e737819b10cb091472e4721860e399233fc0c1017e39643008dac887719fc73241f1815e028421d889700d9066e0f88e570aba066a0f8c1f10e42066a0f8c0ad046607a472d81f11cde092460641f1815a08cc050819b047239c40f88c4e8e431c841178e6f186639841248e5b007e086c2a891928e43180472c80a1015a478c11a82391cb60c1473782491cc639840a2833705ce39b44328e69099e07ec360873d0e4217842388e70833739bc6d680ad0496396c731883106320c4c72b819b03523962628d08b0221312e21b89c2880b135c202419b9b5a39946278e710496396c625819b1cd1313e33c8e64989702b42c791e2833702f40cd842309ae11bc00082b7055239c4606c5e11cc11ea6182823283e307a41638025002e180403681f11cd21ea42058e6f194e052c4328ca310a107c600b806d082e07c472f8e71056208bc010857708e230342028c4b1876395a625c6011cb206748b280c11cc206c461fc4811aa930360108c0d187706cc08e4c339cc60c4c73285e11821) (q (ReplayFast.packedGroup 6 0x434436780ed242e207a423d19903bd139642384eb09ca2242423c87b09be21e21c6c05f00ba0e3464e88472412503a32cc05f00b6386a1c6c6590152029c1c6885f00c2017c12c883f06da3c6c32a86412502222232cc65900a13c6e02f805d26b93c5e26b8f2c9e1f39b4790485f90be3bfe24280509df707f49a54ef989364122764cec917da16b45c34ec98b4e16845c246118c2a182c30886170b2e497c95046b180b61ac275ec2ef05da27ca75cc5c710753ab62d0903a9d4f148c2624e9f8c0e182427e90989d1b1704280914c9d1715540f4856e9cff0bb48688bd90f4607f42a38f62938b4fbc4e284df1371354692885b99aa216e2739d10924952ea63368ba91a311d763ae83d3146d39c69d293fa98a33afc0b98f4882df087c0b744a584ea3a2a202c32309461292201c1a509ae3144202400ba322002c2014e6586b20d52587c1e91cca511401f821b161e08542e285e49cdf147c2624e6d89ae13348094e6b89522192734cd1309812c9e24b8b269ccf46b414e44a38cb61864250c4a30942009a732d0e903d200fc10d85511dfd398e01f821a9cc33d547a885811e79397e6f58c470ae5397619d86432469396e022821a9cb3188c0788eea9caf37ec87e832c9c8b2a4c56083fb1555158e2a4820b0ac537c61ab83549bcb1cfc3d84ddba0563f342da90269baf3de411f8f989b7706840d28f069b5b402c4558fa09b53510c74f4da780e201bc7534d9b817a02dc73f4d2f8b8a34bc6e092449b2f438495e473b85a6081c39d4d938996133478f4c778c1618542c9487386c2252c439893f06b2246c47e8d9312be366c6cb89630c76123c1768c769b37136c26e8959090a24ca6cbc3611b26257c1ac8361123623f43378d832569364e1b0894b10e624fc24788fd06b2246c17686231b2e366a439c36106ba0d6448d8d9310e636964a88531129521ce49388fd10e61bfc1b48d9e90e723f4439918a9b3f45648274d9b8c6e417a2b1c5a10ac5365e1b0854b12c9364e1b08d87a70225626c1c1fd24792fe65fc83969aff0f5c671436786ce47ec3564d758c3e369a065c0cb0e0135a62d285af145534e62d289309a6f0e2414b4d3585960e2a699cec9072d34be697856c820f008c00c81069a6316ac2d78b1c9a5f41ac10985749a5737048bf49018c920cfa1b5c36b06d22402692d093188d24061b789009a470db41b489e686cf0d9c1a34d1d836e437230dc1b70c35346e68e8e2c91ef295447b81b71431314e62990708603481c1804d17867e3cd2689c0fb0206009a523c51b148d0b0606982c090a300c4428440588de1012683c5ab26f9340e123934699f309048ec4cc9886e3322531c4ff14c51ea62ff87a88d7f0cec35f46a3819a1a8a0f7c1ef1e1d33de05b8f1a881b0b8420648438996210a678c3371a610a962e182a48f63146c83246fd835e43e2354c0d31fee0b021c4c0c919f5020e30686050b22198421c85930cba1bf432d8455013a3a342f28c550d4a0fdc041838923821aa42da84370de61ec434e426785ee099a671c6212455336e2e191c499a7188c69a4ccf8c424202666c5211eb90a961ae82a4999311dc6134b7196ca14ac5b84cc5a5a21b5265dc217043607ac4ca4cb38c3a188c5294cab88620a52653c0c521a5328e02490c2994306c48c44039883600e264ec6091be11ea630386150c1a1ea2649c10501fa372a647c2c7047127e64fc92ce991729d41504c89836e391263fc501215131f62e18cbc98ef188482f91f10a8e4e4a637c70f0611319e31e8f9498cb08d48f585550add318e2f286e718c341dc2ca4c5f8b860b8453a82a494cf1904989926f256a0b24418409b86be026a531c10307ca130252fc5212841291e378944720c928ee2a4937a945b189c94942c188f20b024fcc9f914ce121451693e720a127e66068a3b0a0e29bc5318d9513f212145168c5914be291c2e084dd0452169c9ba8fbc981b141c28f8545181a3ee409a8ef898b7170c8474c598c3e167c2a490832071315e28f8ebc905f18a44174c53a35e4372627c5a704523eca2d8c35d0b6105d60788174987f01ec829828298730d6c2974c378c3e18845ae429785420a5c1ac927a8dcb01c43724c278a860cca60dcd051bd50bee17d8cba982339ec11c82c706a9303627c907497ff15242af4bf9a17a0c225e9c61d233d26661b7899897a31b741284bb984162b6a5dac2ef0f452d863c3937a95b7188c3d0865f0efa1c2456d4add841e1de48688adba8b6158218cc3190b252ac62718eee94ff428c15a4a75842e086c2e18d40931f45449a242f5833a06f2179c61505ea0bcc922929a93030bb4558497b8b3a18bc8a948d58a2e05b244bc07504ee3a8a3aeca2907ff0f6451041f98b8207e204dc33723e5024e278875b0eba1ccc36883ff0136024c0de486588de14ec26583ff285a13c2428c4270fae458c39047ed9f2a512c9bd43458b76480c1a247c9922651bc1aa431b86ba0c6a3e0c0df02d11ed602187c88f5332ec208478d95be29fa357c20b0d5e0c0a39dd1b70ac10f2e1e584568e47188c83146db8db63efc7c5823d1ca91b6e6f28e1104963d8235fc5090c86195a2afc3d90abd1abe90c85628d070d6414c42b185623ae474882751d5919fe5da852b17a118061ab83aa8bdb0bc45dc45d786be43da2d8c2e10751) (ReplayFast.packedGroup 6 0x1792111cad1122a4d0c573410995d22bac2a5862d1929004600881091f2a346c2958d071445042629e8011999a0f1c2eb84650022042426c8a5e821318cc0848d07144104262d586ce80232d74a4391f7110e220c1b782ef0c661874838904d23f21eb43d58745231a1c2c1848b690446123c29a938d02121e8c1ed83d101da004418e854f00ea16cc230446595d22b8c79981d90a420d7c83887ad0e8a46341ec846512d612ca2ebca951e8229a21e3cf5f078e175c7b48f731ec21364080913916e32dc4294853116cd3e565bc852b16d13da666683c68baf0f1c666853d95ce14ac57243c79ebe14f41e385d71ed23dce58d852b16313da67b48b5b0a562d627b4cf6109d2346e6838a268baf2d7458e85d71ec10f1e29e8f5f1a363da458b845d0c6642c43d6918d078d3da629081d323663d8617790450f5a1c5c81b4d1b8a422c7451481d32366346a29ecf5f15c614f48d34f5f9eaa33347aeca8d1afa2a3a7aaca930a562a3a7a2c52916f13d0e0ec82b49e83341c4f54f3389b2297c2764bd397a624a2797d45914f651641b78ad09e5b47941374f2185e2170c63e83591cca4c9c8f6932306693c7e30f92009aef35dc22d85be9e37081c8be4f0597ce2a523b5c0d30ed5325664a89fe9dff0bac4bd48bf8c5222fa777d23d15d93b2e576861f0cbe1c2494f4ead98fa087a734ca2714b2288a6f1c5a51701372e3bb878327d136ae05190729b5349ec14e4d8b840a081c5144d51a2d21ec25e9c93309be24aa318c63117a510161038e1705a61e043708eac8027004c2024d2f80264b8a251c0130945128600984a09a57004c7344ca38026328a689c0131a2534660098d2e9a07004c6d44ce7802634aa649c01319250b0600982c09943004c65042f380260bca65ec0131b9529fe0098a7e993b004c899406b802601aa638c01320492aee009945e9563004c835421d802608724c7c013278924f600992a49203004c9e142d980260b6244ec0131f81225600988949123004c9cd488f802642d2446c01318e122260099430910b004c9a9487d8026510a3b5c0130ed50be600982f890f7004c55d48798026491242fc0131d9521660098daa909b004c85140b3802602ca013c013004d1276009849c908f004c823483f994a216240fc20f1cb1201e19e83b08fd3136c8f843c7878e2c623d9d0a71db517be8f885ef20ad1b3e49e92d28d17082c2a482eb276e4c2a2f5d2191c2d175e96c8b788abf112c6a8453d89be2b92272c013116240921b8d10d0a2d09661ad8ef280bf2d8c1ec8b8480bb157c2f5937080a3138c572401fa18a14f2009c01f00260cf4009884700a1016e24791a0803b07741d540139dfe4d1400e80131dfe139400f81dd04b24b1443d8eef0f5a434402d868b0d9e3f54076881f0bae462c426837705fe0bac41f405b9dde1eb48c690d104b2007c7fb8337103e20fc71f8be70fd2201c1af8521145a0f1c442401d80263bfc00f805d00b60dc402f889d0a16096455892c50f5a123c8c684ad01da00740a4405f9dfe4c8200ec1d1250d004e028851f003e18a47fb805f00b61ecc009801c874703c4976401d874637d2009c013003a085400f835d1fee004c00e8ce72529211e283868a8f6713ec34546b1994a021a345c01f00ba016c0ee814e8c5f146c894438d9f7213e43048de6821b378c7998df3047a3cf2055cf3102e636da054c5c51979027e80e8fab0afa405a030c3610531007e77f801f013e0cec9a2881f00c209641058885040a201c2e281fd10be017c02e805b1a064a2495a86150c0e222419a85a50c5e1a2a030c01f013e207c19d934504b2004c00e810d111216944e5862f0f5a1ecc868878905fa2f642fa82e9109a018410a80ab0b0602a42c240ab8b922232054c259111202ac02e8581131e0d94732887b1226135c7974061815602a4030805f00b63e147af85810bba1b6a086c2590c8a49c444293410b564d6204fc10d04b20e34447881f0152027c02f805b00261ac46fa8d19108e082c4428e8d1c45211e12c810d107e0e34447805f00b61ac46fa82cd103e30a442f46b184b220fc40f82eb10be004c00e81fd04364dac94786ff111219663859412895f1524357439b811e019a086c01f067e42ec242810c871b240400fc01f00a1029e0d081bc803f121400f86cf01da0e349a2805d00b6207c05392c5029e13649b140a790be007c05383710d9e0964030805d02021fa443d81b71e0a135c7a240a780ba016c27d814e803f017402f80a706560d9400f81b510be0e349a2825910f613946c540a7803e06d41c6934504b2217c41f84e5103e41143db872f25460e6c0fe82cd0cb1007e0da801f079e0964257883f10f21ac427d837110f6029c24d852710f912be00f83cf00be017464e80a709f6204a053c0a7013e211a00fc85f071a007c257805d00be0cac1b293450c3a06d43e1885e895f4d1402e805b0d9e053c25792c509f612e408083711e8606dc3f444af89b203b412c887b091e12ba00fc05d00b6007c0a78259107e06d402e805b029a21e6076838d268a18cc42f805f00b6207c1758fd928164bfa00fc259014e027c00f8013003a21e444884fb06e2077c43d852710fa126ca394891871a4d1412c883f0c66136485887ad231a4b14948887a90f30e349a28259107e18cc26c90b10f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af62d28ba0895716945c84441a0f612aa201c0130106154411885c1249a19149ec8a7b0902100c220888f01f224dc43c40f981f250da118c6450bb608c42c944418106004c92c93d903fa25ac35e844114c529ee21a8b0f24dd298e322808305e6189c2a885c1249a0f9c6e084a324b22e5a220c4e909be110472c8a408337066c59984df16511af604180130b82493417986450c4e15441f3896b1b82128c92c83df0d7a39dc55d497f81c205324b5c08300264f642e0924d07ce191410a89379d1610c49374441a6be24da201c013010649642e0924d07ce1544322857705e6105c313830509b21104219926f045e21e425181170806427c35ec48d079e41c43d68f5b172d100e34e84030d7924562e0929b18ba15ba25ac4b50c31004e00985af0f7122760d88d34909b48cc867483f98060a722d9c5c10c2a16ca410ce2f0ada184c2aa8d2a8f7316945bd852b16d51dae2ba856f0de70fa455841ed8c2a07b22d9c555066a51148f585e483db07b42b740cb829a032c0a54331a53210ac16085b0865f0cc42d9832e8c2f0aec86c45b39d1651d2009c649010603fc2e092d527b201342a88645002638bc721822f1cee3542009c04d0aa2191431393cb07da44342859205077649bc58786f3213e1ee400983110299162e32e883e881f112c9d143af84aa477218fc5190ce5020e18f808303e10e8623c85e1090e34bc1d6431f8106121404d41f18b560c7c52c81f0864b02bc2ee431f8b4a2f0a18cd349227507c62d28be0813716ac2d78de2810719140418337063e0c6424284890906077420780b306fe0464678809b14161b3c2f0859109f607c46168107028d0c7e19b864506ee16c42c5431981060cdc30e83190b8e17842ed8cf1113a0ebc31683650d210c66041833706320df41bf86170b2a19142c88613064a0c7c2d986490a161b3c0ed83a1193a0f1c28b89148d9f052c0a7867d807a4cea30bc50f08ee1794059866f0ed50c6604183370c2e19f419b83190462191469981c90232341a30bc5b309021b3c82845b38c3a16cc1b2862d0c2e171c3484617810616cc1bf837d066e185c059884d01a628241d84617810616cc18f8ae28b67020c19b86170b6617842ed83af19e222722d9c3370b6619f6245833301aa0eba2d9c337063208c404d84ff1a66072408c8a470b66052a30bc475090229ea2ebcad120a1162e1ab88208aaf21349dd80b286530d7462f431f86fe0df4699431584c243d2189c149062a0542041c5d7192a0ca45c580830b1604640d684ff0c5219142ab831f0626053c0a5897f00d203ec65e85908aaf13fc2c985950c2615642ab84311a55162e27f8d330c8a08c415e8593078e25aa194c5d7192a0ca42ed84ff1a66291c69d8119013a185c95b822f0b1619f424e8c931aa119f627f806907ca111230bc4090cfa4dfc30b8a6310f90ca62eb8c951ca202846b7822f09fe191472d85910c26155c4b5832914c634ac33883c719f6086c65e911502be336a72dc5d7192a39442428119014235bc11784ff081210e42188d1302924a148f04d6f8c8a35ba728c6451a6608c46b7c5930b2a31dc18c8613066a048c6b74e3f8032114a649c3dd07990ca63098c93065135be953843109813546314849d15750c6632283189a0f282c2c884391a0d34ce2408d1b890e02ca683c437029d328e4a18b8d1c7e290264ac5d718a741442428ad195a216ac99a4b8b8b8e2d9e1b2862d0c3a1a42575c5c30bc92b462d5939c941319bc2f2438187020e0c05948838b562cd22ebcaeb05e20ba4568862d0bb2171c44184651a62282426c904d122a0da43d8851b0bae487c0768e8695d72b442e3888308ca18a43228a0909b2413448a83650cb6126c2c6947a92d715644b54ad1910611945688ae3922a11d43d84ad1910611943228ad10b22155c2298a7a95a3270c53dc7b11229282623288831aa224524b5c6130aae344c25f488388ca13ec232851f0a8a220c2ed81cb1139220e28f84830912151432288830462072c05949158b5e2dc2232c46520a1239e14c8e5b053911962d785ab08c9221e24180b2910716542c9855718591eae00291148e8b4c6c25f46cf8c9216bc2d593ec8c03328c26145d793fe16a450445b381be05b229ec2f106ee4c92230c3770c01103e1be8231075e191415e82bf06310f6e2828a5e868f08bc0cb4301a0860e52177cd7316390a6e1bf80b28447123c07883010959075e7288f71081e2fcc7f34109911a2402028cbe7135900462eb81090022088c0288ae68023075c62b8010844718749104109a0e21eb438b917917162ba2008c5d70022088c5e9810908ca0bbc1b786330c3a0a6c3b9870d08762d6214dc4df11ce434498c8a228447469c2eb41d780223cbc1ed829b03ae088c29e9041068e16cc23081b705de18cc8bc87190e1e10ec5b345b3925a14ec3674347925e2de40db88c2844741c411187ad0e2e0d1a0ebc29b1e5e18740eb84d9244216ca367d0bf099a24aa2d9c51f15a2153e6b787c283af41c43d68717068e147c56881d709f635ba14dca69120629ec2a7903f0a9e136428f829b1ade437214dc61d0535153e62981b5036e179c54943dba0a23d749028f2f08ca117426c83da88cb521c5ae43db87b611862d58d3287b706d430e877320c61f3c16691f507a315142e383c78cda) (ReplayFast.packedGroup 6 0xcfc7bb8e730f72138c30e865f0e5e14ec1cb888292e300442eb82ef043e004c4b8835f0a464a1408081d1198206624bbc5c10c4e42822ebc011090a175c177821f20a2004c0cd89c505a6068c9f045d7802600442eb85c127b20bbc10f89710902155c0ab81fd20a22e5c6be84e91ce216cc55549718146028405281d5071e29fa4a4c5c10aa251742ca47b9802616ac1ba44e5a73e211a26fc5f30ac904261ab810885df0044177925925aa4f641e781fd0026137c27285b312de14d44b845b38c3a3662272c9851afa261a26fc4e50c5a00442d9905709be28c427184851469137e26f84e9090a29022d9c61d14951396009861d249224146be890685df0bbc2d980110c3a13942d589770eea42949b58485217244222d9c0130b562622177c01109ca0bbc30e85ab0eea42945f3848513a22952272d1a705df0bbc2d9861d0eea429400984d90f7213942d5896713ea0bf418185f701da44e49c78ab68f73004c2d5896713ea396448645b3802616ac4b38cd313e9139600985ab15450bbe00985ab159100460088d690b5e16cc00884e505de1ee428f861d0eea4d44852861326d607f47b14903882a0a022d9c5b30022252448193c8929300446b449038b4a16bc0088013152e24c4444c2eb26551e7e41f82988c6703c440845b38c9203fc272c0110135117610289a885df004c2d28a968023004422e82ef0a46240c197c629102900462d78649002611741778523120600442a885c51b820cbc9448e2f03fa222426c91a70c650bbe48182ef0aa211746e088b1093a171471785b312060bbc00989490b5e11742a88dc10b8a38bc94489830c920cfc2a888b1004e07f452c879f06ca139446580df287e4a8c26c80ca94b32a4c52c8a8e930716bc4a4801312060bbc2a8928903fa18cc797879f9cd21924175936b25461bfc38490d10f3e1c2c3db872722e1252622e85af12060bbc2e28dc10aa238bc458849d0b660c6c5b840c5818a0a722f7c5ef288118ce4f5923d14d10bbe009845d0b5e240c4a486490b8600441ac865d105e0bbc31985af1206004c32485c308ba00441ac865d105e187421585c70bb20ccc3de86d720964c5a4a4c6490b8600441ac865d105e2a4c2948de51521240e2d7845d12924f640fe92d507d20f3c2e0864901fe004c54689031306147c63185c7042a07a43b586090c3a1ef49a8904b23ea283a481c01312052a364a485af08ba4f640fe92d5079e170431480130c3a2a3428f925515a21ef432f91590e124dac4fc896d080e27fa568c64901fe240e30e8902951b19244a480ff0b5e4f640fe92d5079e004c30e89031307187432f870926d639a2481c9832492240a177c61d1a620db42d5892f05de2de24a4c5af1292187484085ab135a2f9c5144949802616bc2d58a948bdf032414e44eb9d160852232cd0502d11176232801327b207f44a4845d0b5e2c5c5468a2115a20bac5c58c2888bb11944a493d903fa4b542e080130bde13ac26f8c6308ba2a3c75c8a229717090c571c6ff0e16425a2f7c46525aa0f3c2f74a63954214ac54e494994c62522568ca8d26d62882531c46525aa192407f85c10c4e004c1ae82e1085643a42ec85db07120a743fd88151d2a424c69286d718760dec0a488850a152526a44846481a7034c697422f8aa238bc2b68e43045e046225ac6270ad212d248ac36114590116022804903311dae2a8926f0776390a08cc3e102311806a0d8cd8864717146734261814633ea0a6c3110646053208cc55107d23542041c47708f2377a009c013090a004c04185c10232147c717832f04c2370424e85b39a263d9a197c01507d20cbc3b542618026192404180ff0b82046428f82610b660f3c9e98d05065d16ce30e85af1a724924a36432f9c5e189c2b686130c1a181c30042618b8238bc32292d527b215446d7411980260cbc324808301fe24542e08dc1221a122424181190bca046c1098c0304c2424c8828913053a26541ac88d484c317042b68607156251bc08b85b28237370469b85748233004c2418489065e192404180ff122a25ac2e08dc1046a189c16688590232084c380828d2916098464083f90826252408d8d25285d046e041856d0c2a181c558811b2516298a4a4d3c90b5e137c4a44a63a09a41c472087b724da340208cc01309060cbc42c84890c92020c07f891512d617046e082350ade18543038119066a0e0436f496b866e0cc248ac0830b8244346e0862725aa15448498915229e0eec9b98ddf0d1225ac1c4899511a925ae04192d5077617846ef432f810617044b580830b82004c32480ff291224542aa82350c0e18541978ad10bca12242db832d14c615a48748df494c7020c9e981fd20a20cdc2d78a6308ba169416989ae95a30b34041864901fe522448a85c10aaa08d456883ed200a010482885af14c62f4c2d2824b047e28ac5af80f11b892b4616680830c9203fca4493d303fa4144531c6490c3a16bc5e985a5187e26ba197c5c10aaa08d43038615065e0cd48ad839d057a1224173496b804a006410a8e22904321e4558856c88070f1c16d8d32846b08d4a2292dc8027004c04185c108061af61f184ff1041100e2019051095725ac25584e30d7925ae27484df0b4a2ef2220d0b10f6e1cbc3d6918d21a2110494885f719460bf44798a131a3a280a49bc3890539)) (q (ReplayFast.packedGroup 6 0x376e1ab83770751372e19b922c9b9311e4489464b81e2482c98f864a97c703c45f193189b8b1714516860d0add36be66c81469b3316a479783fb03c9098613082709aff3b9c6e4823d1dbd33160d28cc49afb02bc22946ef97b6112c5f7427f84fe1bbc9e34d6fa3c205226b4cdcb242101fe2e1807e8fb718f411485a10fb6385a6a8c5c301460b6c161879e9a7308ec1844d379382273426d89da9a6b081c5cb4d31891e136c97e4d2ba6622eaa68ec3d9282d2fe60db8bf89a0f01ec4e64ba3a6522e8a678cbcd17d6136c5d74ce781aa122a669c3fb189d32f608e81489947050c0a280aa992b0f645d24c93972a2eb41fd8b6280bf2b4c02f49ab8c3e26aa629cc5317dd32065e58bad09b62fa209bce01026d31de9fc8b3c98df187ca0b426b815a09ac7ab4c65a01a107c8074c5f89ba24fa0a8cc5f02a1318e20d8fea98bf317c71984232019317e214841b1c69168e56983d30b452e4e6318c5f1725318e8068e330842403a62fc427083238d262ed01b0836404a629cb1104b6278261dc0b1269d30ce80e9017084638ea2c1c5490b06222c2b04adf8af615e47d243cd8c12181c1e6478d8cb63bca3a0c6390cf631bc3e845a98f1a0dbc56f8ad48b47168c2d48ba6885f10bc3a0864a87a30f443484825904a0a62569c3d507a62eaa535cad306d20db45354bd397d214ac5e5431f8cb60c7a5cbc61f26ad2e4e71b841d20252e2e32d91be8d3b067487f869c9497390481092c9149502ae0558dc6936326c48f583a8964f147c8474ad195a215ec2be900295a33e6c2bc8fa294b3296470485791c212a4670f8c60951b0b741ce826b1be10fc602583f094b315ec92749d194b2376c20e89d094eb0a149f145b98b724842534c02d0056006a531c0bd038129667278e190b6a3952525d02125851396309860909c9274681a902d0b6a3f3a4e2cbc70a622f6a4d1c25b23f9261e2a58d7e930702c48ab4935a0063e8c2be900a92531b7412948978cb6147451648838dd60a82423c5f309611fb600892de8f731bac70146118a9a17249bd460f890a03fa03fc85900fe02ca2e5cd1901fd138e49a893b07f624a2027c04f1462138c51a411582020454689410fa506043a08ac2f704ca04543e0410584164daa07ec10501fa2ac21fec54d0b960ff42c145d787f640022abc411078a12f2274c65d1d59096632e82588137026c76444c58ab230ca255c0151cee1994331865d0cb600ec01e9180887718dc21d446d8c46268a204c63d0fd90bbe15d8c6483e70b3444b41f19c4a488a0f0c623276d066e2e1882e82a3405471c841d2021043e5938b24820703b4317404f89d24e42008c2ef0022066c2e186bd0022121402781f0816b0f8c9e9404f80220bbc0cd804f06c2148c05a860f115102d62e190d4809f013c008848703360bbc2e19237016a0d74170842b138a005c0428328816b013c008819b05de170c91b857704e6004c324833f0f720e1c08182db0bc23fd405a8f970b2a10e471440b59cf608cc7e4802503c23c247f7846d0169040e009804f05de0e1c0cd85c3002248dc3dc8649067e121c7e88103021e19c450485c7130e13640a8821b03d2090c7cb415187ca0124262410f9806170c3cf8a751cf600fc79a41038026013c17783870336170c00892370f72192419f8fd104923dda027c0110902121c242819b05de19740818ead009d040e2e18557111a072436b404f85de0044240819b0026192419f810f05b6178442c888303e6102421b9077087231dc08a8441050e0994027849d1a55013e081804e821f0d6424084870b8648dc3cf826304ca054410d803f0092043a0a8c5c3090e120415087b517f6043e27f810f02a107ce73d823303e604520cdc19b05de00440098487090212ac21581d10dae223416590f28957004424282ef1306004c324833f0bae1844255801100260bbc6e082371a321784008864900260cfc240848705de51bc4a485a51e6a07942218ff08c230bbc4c180110336346424089d102a621622ebc5d71b82189c2e180130aa24b549ec945d21d218444238a4b0bc2163479a4a4b8b86004c63149d195d60bba4e2d27b11cd261e3dc904c930b13a45c9419b8022121c0cd8481002120fe1ae85c3107e1032220c859050a04520cdc2ef0022260c68c898503361214220894906ca12ac009801105de192419f8d1900460d0c6e08237209a059423e857b0af23e6a4a4c359004600544a489008883004424284ab0026004417784850c920cfc1c38d1900460d0c6e08237002a110482692810b8e11f42508987078e3c2428b49879a32058442c4441802616940f2419b802212144c1801105de346400a8085002626142e1819b06b2110414e894984c6057c059444182be21620cdd3d903fa4b541e78441059a066a220c5c30882176c4a48a091ccd1106324833f25aa370411981a3a1d23cd20cdc61d0882066c0d19062888318b483884410f6e1cbc53192a3260228424c2cd19002a37042e1835d05c210ac042829d122649ec0af85569307314c00849718c061842441d2a10b2a39ec08a467fa73a4cd223ec67f0a524c12177c011090a220c177801120a213640f888a507c611f42aa879d27a5220e82882ef0955175e3068aff21d24a6a177c011090a00442eb905105de49644b8821f00260e1c32482170f72) (q (ReplayFast.packedGroup 6 0xa9402283288d4302f460745cf922203c455342cf9b263c3a12bc4cb0832210c39c875f09e90806350846b00e602e467585cf0376080412b82cf20a901862e180608f6f187c7b4479191d225f20eaca7f03aa02ca3b7c377066e14f23b4c2170e6a33fa39dc04504291cd637091ff041625f2370d1ff13c11a0e011865d0cb645047f2809c8b73197403680a521c62e2a2d2c5310449070e32183390386431a2c8c52b0449161687682c98aa21904721883101620b24846931288bb08a45f382d3232908961128a2285f329a42d842258b0a26a422e8b1905f22dac102822515ca2f6437f87090e161edc1a28a8f252e272c5b7434586de319a112c585135208141a2892b08ba2c641128b690b820be45b5865d06ae16445b79297151e4dd411485a50b7226a4495808900f6006c60d8e848b734c9c4178b708b4b117458c80f111f62d622c8c2f916d6169496f4585a00611742c18b18868b117458c822516d203fc1a28583867a0cc21a2c22516d2117458c80ff252e2a3c17585c10c4e0be45b589a916da441c2a685c915ca096c1b783448ac30b4c5fa445d85f22dac2b0845d10762a3c2c18b6f00260be43b492250c99160e22e883b219a2a3a22ec2f90ed211742c1867b0f9e1e4417c8b6b16da15342dd458386da2a3c866900288bb160c57282f90ed208945b482550b0a41fc1b2836d151e0bc4732845c8b0b09540fe82cd04ea26a42e286828b070be43b483690b0619ec7c887d48b070be45b585618b922db2112c20b044a2b9417c8b6b0a922f64129c7050efa16842b0422586820be43b48b6b0a922db42e4820b0b4215846b485b90b061ddc3c082550fb21dbc37087350e7a18442c291490d322a3c1138225118a097458c82d30e7633dc12942f985f2400a272c2f11cc90be617c8b690b222db427285c30c3e171c3128a230eea496c852844b16ca082c94f93a115ca38045ac44e585f22da42c885c71352288c10784e5151e20ec58c87ed277a2dba272ca2320160be6511855109ca26a42e292891b8215b40fe821305f216cc91e8ae48b671914313865d02320bc465644e585f209cc6c4440791ae415217cca8f0b22176c96a93d903fa0be46e08a2304661dac32085b316dd0be654785910c722db42e389a905f22b94203836f23710be69ec92d5009a43ac32e93d925aa01342c885c10bb215443138e2f05f2423427286190c82400e3f68b6e8b23400c511859120172da45b6854b0416402c5db8b6ea017004496b4591a00619142a892d520ee1642801ca2320064b542e093d9009a07f4805842b09d63182805ca8f16322374614500394462a3c5b48fe3841648e25fac20508a32fd422894529fc3132c26b8f2a9fbf187c3118a289f2714045374f918e3e38b26e6c21318e129a619f81db0dad282e6e68a0e8423084c1088026933329a403346178c0e185430b8a0a931b26644c64dc78b823872620cf310156371c6db8033188233aa710ce211d6639241218e089d6709347594e219fc638841228f929e333c647f04f119f6213347884e1da65a3c22702cfdf1c0a09341228f909c0b38741218e049fef1b5c1ae80c49fe32e1c2e48b888b1b0b2486c858d062225c279fc05900e611a48a24f399e7e090c79c4e3d9376081451b4def809a011c8e2426d843e09b210ccdef0a4238f432e835b255208640e980449fd710445254def843e38f26f6cded083610a46f74f4d87b24dda775c38701390d463118eea81d30d44074400da1e21ccc26b846f001a10b278cc4cd09963c6213fc2d304fd37b67a684231bd93f9e92e8f089fb3394c2604fd5a466059a135c26b02d13f362378f9a8dcb004c8a84323969614ac59d42ad85a630fa07cc5c50c8a493495a855114f603e419141e783ce0ab437240fd87c603f42b64d13a3da51d41aa48b1897a0f84689449d8c2622c424e40c5818a1e7a77ccb8709ba2eb26f1cd0515611f0677c87c11ecd0e962e08627074a196c6f14fc7970e2f2c95d8bac9f83170435e4d898c8a4b549ec876b009a3622510c6210c4628827d5c7a921de15b27d2c4e725711bce37980fc9eef14a45b94f698c42188c51b4f61a2320caa6efc96501e22eba29ecddf0c8a14f2474c9c101e223a27afc20b040e25b27aec20b26b134768f885f31e3d25ce105820712e5115e92e8456939f273c25844618c3e34720e1c2f106ee070c2304f5b841e2e5a671c48f0c76338a7a0ca5b22ce28f2756c3d91d59221e06a88869e674a640ed883e864b02b41924f21a6b227e25d1c717209d26164c28ba29dff44441d54efd8c0a4be2779c02525f53b9e75085811d9d3b7e80a85811f513b262a481e084470bac11141dd83ba1b5a4a0c52b12813ae6011816888771c2c21d44b187b212c2197c51f065d3ab61ea8b5e8fb715243ed4a3b8b4228ea1fec63b07f93a7e74f90d69cd31974790422fa46e08ba5d4c66f1751399e30f910a8237171408d483f85c220fa345c6230d15185e30b83349cbf066406f8fe49cb7082c8f74e51866e1182727c35d05c2372a6f4cde91189390600992de9c77074415a4e29819e5102712c20b1dfd387e00b82369c3305cc77e4e1186be1e3244bc361112d380628d8da0987b0d7c19b8c3c81fb184c07e92da9bbf23148f68dde934717242a689a29bc734ec62a40e181c2397a6efd3230655) (ReplayFast.packedGroup 6 0xcc0998f370a8606a46978f9f0546132c035808f034e06947cb8f0d0586217c0728f8d1f1e09dc05d807d02e2059c1a081271c0610844cc86930dc61ccc193825c81773e7c34f914310860652035cf9f00de11d40c780bb1f1e01ac42f8fa30cf23e5a0cad4471f31063e265846f00b2451429b91430a1a210c8368f98826701bc237805900163b9435281a1017205cc60781bd05461b4464e912d035e3c3426b86d48243036421640dd8996135c46b8f9e80870504701400b82423e6c23b818f211a04847cd813301ba010c00583c51026041a0c7c48500150616018872082431a940218c731d2e0fdc0908f0d1f9a0612090c0dd1f3e04cc7cc84190242380c67b86930e66210a0c2c0dd1f3e04cc7cc8419001614e42678c690e721d7c3f684f482fb06c47cb414f8996278a099d0771f3603747cf90e91c0610848748e0300860e2474b90771f36012c67b86970ebe04cc2539256826703747cf800b0a72132c27840dd826603740a789971f31053e0a78e970e2604cc06e89c2829f1a940218c728267037402181331f3212e469241338016150c79b813b1c0602f47cd841d00621d8c03340dd8a0a002a021cd0f1a1a002c06e8e970d4a010c358411fa1d2380a06ec18502fa3cdc0998e0301ba3e6400585211a1e053c7cf84b9087a047a0a7c17120ee3e6c2108cf70d2e1b4c3eb413381ba3e64352813b087e0484099814e823f4aa41f540dd81ba02dc05c892b1c05037600580dd1f3e047c786813b02e214e470185431e6e0bd4368818d8d2a049665c8fa0823f049406ec0dd1e1a05c40be8f3702420702080c4851385037606e873910863e6c22d93691f3903760b8800b0a721b4c17a80dc8017040400580dd9e6e063c0c681331a1e343464b8f3480173e840ca8e97020205c408f8f9901ba105c1688f9b076a002c7cf813b1c0633dc3a8869304e61ccc83e8fa30bc208647c7400b823e3e6406e810105a2136422281211e1a065474b80b90202037420b8d0d1a1e06140c3800b14e90b460b8843708723e7c0e0c8511c05013e0278f40832b06540804183966e168459a400b833a3e6c2678fcd001a14ec00586cd05a20702080c1010306041c7844125824a3e7a0cac0431eca30846868d0f0329060e7ce811f1f32060c02188c683073e740809257023e3e6422d81831d2d047e06e8417087a10fc2188f9f1c063e6c08f8f0d099e511c7ce89a91d2e060c1c4411fa88e3e7406e84311f3610fc701843d1f3e105c08f83891d2e132c4d4411f81ba047c79b84311f363e7421f8e03087a3e7c20b8171099629943eb40dd8cae037409d86f10202041c0928f0d185a3e6c91d84d70449195e3788f9903063a5c352845b2466323464e8f9c84af0bac571921681bb3e7c08092050c923e7c3788f990d4a288c79b853b04ae29bc7cd84110826195c00c80af0c8601b406e4a238266047c7018f0d084e133411246f18d4a012c3788f9b14fe3e7c2658a2294ff04ec70181251e1a1bc47cd8fa109ae108c1124a65a1f61f62511c22508422992378c101009630720a7d467029d04065118f990de23e74352810118e6231e22d8e968de31a9423a848b118e288c26c86f11a7529d664b8f8e94471a946558a75087e12e451185e11e6929d63528cab0972122c23c8a2294cb01b47014a239f4241d42ca8ad100220fc24f1c4211351272e21084cf1353472c67b4963a0ee3e6a10cc27704f63e3410c8f58925704cc79b48d7825e3c32450c4231f411f562148fa08f5f116c7cc47638d2600340928f0c8e27116c7ce46a581aa3e3c0678cf91c051a7674593d08b47321c64286728acb3b846e8823d1dd90c5604e83150f5e2bfa24fc69d0d490fc65e9801d839e00745aa83f112c6278c1698a65040a188c61f43f192562c4c1f8821f0b862fc42748bad093e189c5f6821f000a170c1ad93a103fa0a642f288a10e25127e1f88be912562c4c12c852917b90fc6532862307e22fb432f87750e121dec0e793a705fa17d42b283d5090a2e1a1f8c521125645cc58940618c46197c38f923d03fa1c8c61a82cd04aa0182194c6230cbd073e2e1801d16aa073c1b289a90b8e0fc432e8359105e2eb4310836d159a0bc45f8835504aa304c3de8bed0ec6189c9e6832887e3073c00e9308839f170c46b87d50b86168c0e78bad0c52147c6d08a651626367c37f918b01da48fc7b3849f02d9073e2428b870b46258c4d484a714ca03c44e58b13039e189c6ac8c79020e04e409e83f124ca2e4a0e7c35901e2170c18f8bdd07a6073c3a78763279a2fc24e5c0f1094e4064383875717963be49d445a38c1e12145c389cb0c5235e41f585a31ad9272e652809b1af526a62e188d791ae1792495ca650c4600745aa89119f22197a46bc8d7162600745aa82cd19e61c9c38b8e2d14c923a68df867291af170c32e8359105e12145d686210eea1d4c7e3453d86ba1e7a00ec53d003a211e21587d588f251ba29ec01d0dae07440e4801d0b860b841ae842b127a031207ec0fd01fd0dde3ab88468657188c3ba401d93c600745668bc914c90076532862321020cac4f1801d1626514c532432b86ba0b846e58bd286530c7c5ee401d866e23141bb835723da3d8472888c523da376c53a835706ee007419581d10256049c29e8f7d2272320213fc36904fd01160ec852106be)))) (q (q (ReplayFast.packedGroup 6 0x170c55092b51ec64f4c5d093750c0e42ec5ad90ef19a62e320a5caa1165204044dc85c30bca171c41d8a3482672ca45d08aa1146a0bac9b586590dfd04ae07a880701ea04044dc812b03860ce457883a906ca28d40e88bd90dfe456461a82551e6504ae550879b1bee044c07a4125889640b208fc3690dc9044e19e800a812719049ec80930b0904060808aa1179228d2080d0cd01eb1fb45d240dd802218c205dc2d3014f0db483f4093a15217049ec92d50aa20f9c21984eb0b2d024656d8f20811f2d2c5f589db161a158452d4087810e023c72a82471f15023e12682491bfd021e7f48e2704963dd2035c3f1151600ea016c02d008722ac49a403ba5023fca01ccf391e95003605182bf28c1002e006800b1f3100360168e0300723e747d0824b1eb2003479b86a508b63a5c0bf8c02801741dc005402da1d23e6401c8f9d001610e437588c68017003479b802d024e003479b8e0300163e6c210803b1f3d002e005804300723e747cd800d1e6e26a40bf8e968017010c0068f37005a00e47ce8f9b00163b940938e0302563e7c4f184211d2e1f641c487391f321d7c25480598fda13ca021cf9b0086003479b803b825600b2019c353227900b60058ee51e1a036401c8f9d1f3611a40168f9908b63a5c019923b026500de01b8c690e721cf4844869907361b52019c00d1e6e00ec653402d9e1a3e6c0168e97034a003479b80331c0605047cf84cf00163b9401c8f9d0daa1b0439e806b0fb100ce01c8f9d0066272c7cf403380723e740068f37087a150c04388a1135100b60068f3702fe0e22006c1a100723e740058ee5005a3e6401b800d0066016420b8443086e380c7cd80bd00ce1a5479f4059801a00b47cc80391f3a11ac0d08073011e3a5c04880591c06014c0c69144812302f43dc408f805a3e6401c871280b300cc01c8f9d0dd63a5c09780f480673e7c0168f9900b2024c019808f0449016601c8f9d00e600b47cc846b0342003402c8e0300163b9425483b7082e10e44328f9a806706bc01c8d0d1a1e132c6ab8f9b08ee30b420983c5223e4dcc30085ec801b1a94019800d1c06024406e921d1f35024621c84431f36010e2658f9e801b00b47cc87d5005a018c151800b1f3206d4352800d1f3611dc05981af028d00360058ee5006e0244033869300723e7423583f719be003478680431f1e17845688fa0806702440168f990066380c05387d50449029e0058ee5005a3e6401b80391f3a11ac20b80670d261a5c399875f18d23e6c21b8f9f0a7645ea019c0391f3a00b47cc83b700163b9401984170872110c7cd8e6b1f3d00ce0198f0d00863e3c151802d1f3206bc2878f9b044a10640978f9e80871a9415482ab1f2e16dc7d1403380723e740168f9900163b9489880431c0600cc74b86eb00163b9406c80391f3a11ac20b843902663e6a021d0890d2e024401681251f3100b601690e91c063e842118962805b02ec0808f9f014e06bc02180391f3a11ac0d0800b1dca1a94029802d017a019c34986970e661cc408986d3054606f4059847908ee3e8c7cd83b90fb2416429385cd089d029e0808f9f087a029c1124101817606840058ee50a76047c016872122c6416a05dc00b1dca05c40b983891d2d024e00581b50295023e2128fa080d7107c7d0405980a6109c05e8d6b0309010e0978e02807300e479b8093189601aa01cc1011f32024c3528d0d1a1e010c74b84751992309c7cd844300b2380c7d08895054602ec7d192a715a200e4238834b19be023c0ab40bb88ea177c0c880ba82af380c8a19145017e3e3c6368df8808701bc049800b1dca04ac78680d9034a225415181571f363f3426b8737016e010a0abcc4b012504ce21684d70d821cf463441018126070423a843d02f9024e0808e970d4a11d404981710175024e09981011d2e3e7c049815703522fec1c48f371c0621447cc40938266144c00591391a1e1a940808e971f3e3b94049808501120e2400a8f990fda059c254893f06b240ca049c1011d2e11d47cf817f1e6e114c29d800b1dca0ecc1de83c31f323e6c25484190996024a099c1011d2e11d47cf800b1dca1dc4930909108b205fc7cc8f9b07663cdc254841910c9040608081331e6d0406223810112a6002c10c81951f3108667cf81271e1a3e6c0058ee50403213c84588428267111c080800b1dca3e7c05c81a102e614ec0de81950da23e648a188430265040670180b71f3a002c7728e03005a1a9423a81010916105c03386930e66511c7cf8f9910864da47cd410188ea380c9c48f9f00163b940168f99084e019c3498733108604047cd41c18866270a0bec06b184e3cda07acf0d00661ebc053cf0d20ee2152043c6a5052a2152019c19d00163b9406c805502e600cc0398d0b22621ae489690890d661b4407b80f508b6129c7cc8041087e0fb41d982010d0101ae7cd84750d4a343468780a71c06110c245806b1d2e00ec0438ca517f5029e7cd847500163b9435280bd04321a4c34b87330da6029c0b881731d2e02ee71f8084814f1a940538f991f4200e47d185e1034207047c78c9d017605f2053c4750d4a10f42458539014d086605e800b1dca00b47cd88a100cd070615f82cb1f1e02ec7cb4195877a010421f8e14831f1434836413392a63e6a05dc0c11a5101ae23784750a72002c77286a500ea) (q (ReplayFast.packedGroup 6 0xe6c23583c2873711ac5388a0716120e6c1d98af90226123c3458b070b824dd457c846b14e208a4503839b077a1a2c5838509269a453456c8137070e07f43dd84cd1f4d11c6078811288d70ef472086bf161911a696a83cf0a6a2be2229c0130e29104e32190d6877b114c20983bd16120fb686683ca877b2b9c2d38577082617041f683bd02262b9c8668af924ee13741fd90312002051472493751d660cec5038a71280e4daa1f6ca0707da07f423484130b820ef41b08ff90aea1196711804719b50fb650383bd02262b9c1f684dd15f10fb623581fd08ca0fb2235c5c1082511962098ae7256a169c58443ed877a044c48c80f103fa1194586841308d64ad41f6446b88261714234c20513250fb61de811315ce0f4c1de811307da204419d941888cb0ef408984ed0022192c50343bd877a114e5868ae70b5e4b7a1dec4130b8238bc86683bd0765113e10582d315ba24a2209c413161a2b9c58383d5140e113c2d6820b0ace1dfc3ab8e5d15f24254089444f95ce2c1c5038a71085b0f542d6820b258e0412209ca0712c22c1a1d9cb0908262c1c1d98a0688272c2453885c11d3e2b9c7d58af907f60fd69ba8c4e87db2c245738ffb15f243bc2eb43cb94de0f162e092d514ce10cc1dd83bc878719045388a6f217613642808af915ce281c089863f161650642478987160e17040a543bd85924ad21dcc35d05c217ba1d9ca710c7a08a4a0c820b12f62c341db870d07660c221dbd0d102090ece5388365026e0ecc19e85b08767281c4c985eb02090e6e3f68b0c86e33b9c76c434d9a0e252a1a0cd8f083a3612193cf511e9e10746f9430f8a9626aa168ca3b11164aca149ce7b21be0a6200ec485003a14642e082931b8e145a101c97d13821e44101429389364432135c0f1040508f62e486110fa647d20e7c46b08e640ba0dec4410bc906be0d780bd016e3a0a0d7cdbb035e135c06c8ecf1ea23e140b981bd19aa1b4435a8ca8835f3c2c11e82351e29055e1e98224824b16945bb40dd92ca112c4a8401d81ba4f04313801d0c0a1704303856f01ba13ec242856d27960ce410a8ca5035e09ac283833f0c16443484f92e507da0eec1e781fd229e13640e78157024a4b345ce840f175d074e2e081cb8c0e4f5a0d7c0dd09f6141c24285c1003a181c2b7856d2126072a00ec4850b82037427d801d0ada0ce49e583ed035e1a0c13541af81ba12142e0801d03a606bc27d910d0a0e183c73b86270c320c3c19f41af81ba13ec24285c1003a074c8a7809d221a189c30c853f01ba141c19f83110b8215bc27d84850ada4f2c19c8215027a07f431392a905260a340d78ca310e506be17484d9002219443d690d105fa06ba0e9c5c1003a15b406e84fb090a424c2b7850703970c9c0e580ff1bd64c8c0a3401d81ba13ec24285c10c1a15540e98e23003a148448a8214803b15442aa85c1046a121406e860d03a60c9c00e81cb2646051c13586270c2a141c19f947b036205ac1a683f884d713ec2e08e230c4e08541ae83f8803b037430686270c2a13ec24281d3195a15443d483cb0fda037409e80ed09f617042428e2303fa141c26c8dd5003a4b2c5ce8baf1926112c7fe401d81ba141c00e8485145e037427d850713f2294c51e8a4908960f4c1fd901e83a715442aa861501ba141c19381cb0b8200540e985750426012411a860f264605b40a3826b069a0d5c84341d381ba141c24280ff03a504964b28951126604ac2d3812483a70374283848509f60f3c00a853f0fda0f2c2e0910d0c4e235440a92e505a2491a06ec5c101ba0ce430390a901ba121400c81cb0a8a147c290832703a64f4c80293230291074e2e080dd0672121400c8551082218540e585450ce2005400b8521064e084c026826b14961fb400e8ff103a50ce699f856e81bb170406e856d0396151428f848509121484692932307e903760e58485064e151428f85c11c46181c2a985552152154420885691496089470e823501ba00745bb8b8908963ebc2f08e4d09963882193c4850396170431383270ade4f4c30686150c0e01042f38cac864f121401f848900d90bd611f8db485af3a44750823d1b850b466d2807b21cd0a562e489f884ff2a9451c8be7137909de2e789fa84bb096c13f41d395da2e244d98a2f0a9a1f2a0e5c5430b8238740e585c10c4e41bc12e86a918aa17920e5c1cb03a617043388485052a371c13b862708ca205466542c38c6a41fa13bc5c10a82150c2428277052b291c14a42bf8aa615ca14ace1d06e109de2e081d3039612143e08169002a388a0abc15714a5097631385c1063e120c2a088e884331bec16b41c186f649e20d7c4d9035e1eb48388a490a62294a0d7c2f105d21c5ca069037140614c45024043867e010a0d4cad11b59065626c90a9240906460f592ac831b1cd4674417d911a37c2021c00b00860fc20b3d1a307d5055e20789f8826708a4005412b92960fec4994101930a33c207ac101252e03d2089c0f5219a040608089b901ea2a84099835d02ae1e6c0b38b9f146a082c17085c302560a6473d811282cf2a840ab879b020226e409980f5067a002c6e0823682af04cc9de80f48297493495a8a67009a3072099caa102662e7c7f18a348267055c0fe8133020226e40ab81fd01ea37042e1924d0c82052c85d8bf30ed5055e07a81011372) (ReplayFast.packedGroup 6 0x3a2147c5fd1cee19843328663231e1cec1478c450362196c8e843fd827a328a117c645045d01fe1b0807e87a3141c52f41bd8b8206f2164d401078d06be028801d1ea901460d78c37210228a41648a9507fa0142164c3d105922c721e8cf9507a22a540d78c370ee61eb42298d9517090f461b683fd135a06bc61b921a835f103458e846b152a0db40d78b851f2a147c27c8fdf0a9d06be0d7892f081a2c742358a9506da18e430e91a727c21f0c6b984d9059a06d41e88b78835f06bc5748ccd09d111ae7208e5d170910361fe89ad14523f7c32f87091e0a0b260d78ae903860b221fec1af15d219742e1846b163a13ac5c28625081a2d7418d8b2707f91036514840d152a06bc57484eb170a12d4444892e896b18942e184b489d7004438a87ad23d228a225acc491f2911ae16481af15d20d642e1865d08d624bc61c80e307f911ae0d78ae906b21974819840d152a0db431c85c308d62de44178c370d22465c831446b86da35cc61b851b1eed10360d78ae905e20d642358b810c6a10343218b830b92153425a836506aa39a412a8c3723f912d67ef869088d72edc206ce41170906be0d78a2887fb3d145b941af835e0b244388f94835f0b241fe81af15290ff66ca8f94835f06bc58e892f0592230c0db8b790a0e29bc1b38b80835f0b2419e82c9035e2f6437f9297152a1c2c1b7923118ce2e020d7c1af252e07f417082a5081a1bac73d833d1c350b263f68b84835f362c4d640ab85d648e411d9096807702ac2e281af007606f696a93d914ce0eec16441af87360fd485d86070c5619047b1813703fa06bc0de84b5150506f65ec86ff0e16319a0d7d239158100ee0d780ab07ea00ec19f9277037a2b045de8b4707fa140474681fd070e39b43dd43fd95822ef431f80ab168e0e6c2e283f50c46044c2478e7f0e4e1f3c9d885e5059a33ca0dec0ab07ea00ec19f9277035e370411b81bd09d6044c1fe863b0c7a2aaa1fec39b08d649dc01d8dc1046e0ff41c384f109da169c76f44f18c4617cc73f870d18cd13b62d3840887fb0e6c2358623108a21245558e450b4e13742478fb3206239fc1138131028a04f40a187851b7637843d98f51158603c41fe86a089d70fd41cd81af015600ec19f85011d1a42a40fe862b17b21bfc3858c67096b2b0c2e48eb688d7188c549822516f62df431e8c670a9a1c348688bb517b2123c0fe8e8d022506be05585c5035e49cc94d82130aa60d9409b828506b224020d7d07701560fd401d81af067d08262a68ce2835f0f3c1b2803b1b8208dc2e28137096a3d8c746914d0c2a044c26c81310a12051409e81431cca11ac27281bd06da2a4c55585a71bea08243d98de1050e06ba272cac106da2d1a235d2cd08d61d543ac87890e1213949b58ac089cb4dac17e8ac315262aac2f885a7276912d609b8359079e0d942e281fd04260a14732890105d2182c1ef83e1022606549668d9108d704dc3b6929118ee30e44a141bd95062c6c6698b328077370411b85c500161fb423590750caa182c3038f630ada07f425a81bd007604dc25cce65050b0a146e485e4837b0e1c61d83590f9206f201dc00b1fe600ec5608b47048630a225ac4331f5511aea088ac4815702ac14e846985c2121c2354333802a11e4170835d0dae252465a8da8853b10ac23c8333108e1b5a055d2d521d210ac2e2869d0bb611e4198846905c20d7419e84b50dae0a74059916f1a66032451680ff12b202ac25d8d24853b10ac25a86d706620cf49ec8dc105c20d742e2837b0d120a743e6889728fd11a6234842b0b8e12d45b386d6896b07244c7446985c211a4235c8471c7610ac23c883f058a02cc0e48ca10dad11a61988649108e29a2223c54d241d0fd61fa808b8126160c045409387ea024c52b8a6f09b2111c5138469022651c4986446981263e4c52b44478126295c97083f48127024c223801314b6169c35f8a26888f024c223808b0b4e16845138a551a320594738444793e6285c1cd829523ea1f4438786ac8127024c1fac7ed14b507e61b284e4812743340498a2714820fec4f9808b0b8615dc93b83f48127285c35f89f3047a27e2045c7ed14b607e452b84470116187c0498a54888f1fb45db8a5a811707e452b87ed14b629bc04585010225022e045839b1d7a27cc4fc81f914ae25d412d87ed14b62904247863f012629542a587950e324c52045c1f914ae022c52a92d5079e1fb452d85c10aa20ce49ec865d14de136432086251a0a3b8c876887b096a12348f881128117087c0fc8a5712ea23d403d855b0fda296c3208207042e11a41ea85ad1d22022c7c141f98aee27e44ba8447144e169c23585c109720e6c12d84eb1c5e104452083fb1f9e07e413744eb93f2153408986210b9247f225cc5c1144e169c10f84b888d7111c51385a713f229547399358888f27e42238a551ce616849ac44478fda296c520863b13f215344ba8e9f022618849dc848f0ee61e3c82f87cf27320ba42e4844723fa39c412d839b262211ac338903c8973289c4ba88f500f615dc5208fab07f60224767446b8fda42ec52d4469a176289a1e1c63b0b4e4bd207ec5c101f90ef610783b38a960bb412d8bd9251a1c1420a878f1aed0e6e1de839b07662c341e18b0708d24964089446987360ecc58683c308d22c1a1e1c46b14e2281c2d58e5a8767))) (q (ReplayFast.packedGroup 6 0xfb442b4269800e040c40e8583105a00741fa422d81d21904081806f1b0208b443788991a5a3ee4460422d80e2171495a81fd25ed0626003807300e21f943fc81890b861c6c3c78d151e4a1fd41a592b503fa4bdc3f04189800e040c03887e522421f9a0bfc17f06b203a40038e77031240cc28c85d7119106261ac818901d2001c73b806f2066146428d87f30226473c0454189800e17b40abc07300e234b436386cb0f1e055a0bfc359000e040c03787e70b864c9c43191cf103903a600387fd020621dc07488cd1a5a1b1c3c786cb00e601c40ab88da81d30074469861f000e1ff4038883501d24b0440b40e9906a03a444f8629031222f428c8071102a358442e40e9800e1ff42e68834800f001c0bf80e90dda1e0c00e85aa81d3001c074881702fe040c43b806f003a490c46941898a6222ca0bfc007119a17bc003817f02ba21720bfc0070bbe20d2074c00700e601c446d92bf11a6144445e800982b6172a003c10310e2001c10f80e9031200240bf833b00e601c47e5933d06d23fba0bfc1890c860024003807300de01c4401822d06ca0cec75d8fcb02fe37ec7a3832d072607dc1348fd6845b01cc038822d0dbe4cf41698fc2845b01cc19d8fee83130024039806f0ae60e1c116827110720db47618d710312062c03980712552215c8ea885a84e30024116838700e60da46b8807122421c7c32f422d90da14ac43340e9800e20144258071103a081497b4009800e00242dc880c801300242f5839a801303a4004834b00de01c41a4871b082a1e3c11688c91a2a0a049c588c0845b03a4295807106921c6c3c7871f115e01cc03881578b7e17a432f40e984e214ac33c80e88013002407480710a5618d4429942b10cd00260ab857708f608b42248008845b01bc0388da70b023a4c33c91b51d49055e003862500de460c6fd905d267a09b488980ad02b6145479686430c82047423d834b02ae08b433c8e990b023b02116cec71da239f426b85a882af001c889851d23060a2c0c48c1481d301cc038886d0736232489092030b7900263128189031613dc339400786f6055c074806f00e601c47548379000e3b0ca278ca0800f01cc074806f02ae001c33c8ed4800f055c037807301d20de444e8ec306fa1bf473c827109ae13347668ed3000e14248e3400780de01cc0048007012a025c2bb858f1d3a0c1c658822c86f70df41bc815701d201cc03780711d5202c40578ad681d30de41be815706f603a40378071113a3a94038806f0dfa39d48488da709ae09c2074c15700de01c4626837906fa1894206838701d2190c22b440d80de055c0388eaf0cf23a921bdc37906fa444a1bcc73f00e601bc0ab80711d5209940198ec306f201cc037867908f23b521bcc15700de01cc0388ea906a63b0c0aa865d06fa0d84819885903023ad4740839310d214a4436427190ce0da44294157831645b48c7865b0cba11240198271013a02c422a41038206055c15cc5071055055e08185a509ee236c0818d150f321e5c38f8379102e055c15c885d113e197420643799a2a1e6437b8d3c85730ae43fe806f0d92360441a42b991b620d415c81030be2234c68a87990e3e3bc442e837b06f222122f8c01d0205169600e88d2857320d408181d90dae169442e81031e860b340378071102e08142ae82e91be2055415c88868b4b3bc438c90a50b4a514c40b45a58206076436b41579de220d2081c1030b4a055c2f7c5291179055e0ab852b1145055e41585010a12136403985311126055c68845a582060dbe45a8531114d040e03781030c4a20ac1b7808b0a121404453888101ea13dc70887f31b0242b495d436f86de18942d284f71c2217b629587ee8b4b0d5c27b93270b4a17b429588928bdb20ac26c806f01e2360436287530966226c28481568b4b14ac413436f8b4a01cc037807106de022c1cd88c90fe63bc438d871d0f1e1b247928d151b020d2c46080f516064a5c0de436f86de17ae295885286df0dbc03980710bbe4d544fc45df80e235821b7d29700e601c46b089f910320dbc9a69101037a0d2a2ebc52b115d16e6295880a8207196c08187fd0a3a20d446d85b910ba3bc438d878f1a2a25dc46945b9820605743fe4103906a01bc31185d7102e197c3df91cf0d961d2c44f81790b72040a2ebc5cd0636227a2e6c06f239d16e61e78073272d16ae4698d1511b51696312835f09ee1e321bec51d0cb645b20eac1c503a90a6e1be829a8b0b2c3c00545839a5a1f822b9c65d1dd503ee07d81488ac33ae448045599a820a82130c66d104a19b413091c485eb170c1708ff6856b15242d08d34838b071415a42d7a0623ec41228e4684970b5c1258db3048a3a12125c24b05e9021e36d8e13010d150e73d8e13053103ce102820b221225a407989ba8567015c15945138416144a01fc2a1007e32ea255c6a7095616e22a0c3a9026514de1ae90328a6b0d7c865447188e225521d4cc8f1c260ea2293c9f501e22432289c205138d13ee33c87c283cf09cc0f344e39272138c49d89050fb6237a27ac70928b513ce1b0866d1ba513c62a48f5a84a71524082820b04a513b6078837784160c0c35783770e0d13ae3118723247a197c16681fd0e3e4e0c14c44b5837a11ae00e829c864f37b419340bb8c7202ea206c629164d06162138184868f15641a340e98362) (q (ReplayFast.packedGroup 6 0x2b020bbc1e700e301c45c8817703fa29143118775214a14049b590c9155d01c60bb81fd148a01c411187090fee4dac557417782ee09645e181bb2512181c32a41bb83762e44111c223166e2914038833b01562aba0ddc17704b22f0c0dd89470a460d846e241bb84b22f0c1118b37148a188c0bb8dc12512426c5de90e509b211f428d81ba84b3079c866825881570db4055425984462cdc557836d148a0624055c7230d1e02aa0bbc259148a05dc5e189c9041e088c59b82d304462cdc8668c29155d09665228177178625841f84177803a079c4e48177128e189c1118b37219a2abc2e0840108fa1c9c12c90d115fa514c522417782ee4334557417784462cdc5de81b702ee2912111c1e7067a0cc41118a450c464a744e44223948a079c17582ed155e070c57e41e78fda0fc20bbcbe7119e472205bc01d059a0ca40fe80b7049e286c59b8177150e088c49240b783fa00741668329016e079c61492af0125079e56084e1155d02de0fe801d059a02dc5608c89121d02de6148093191223e2015c5c1055e0df400e802b1e5e30e45b8402b8b4e46c42e082af06fa49dc9ba801d02e200062f0939519ce0dc404c827308ce069c029802b016e01f434d826900020adc7df41cf8b820abc1be927726ea15d42b691b10c1a1854303865521520dec09881430ce237741aa8dc71e5e16a40f2832707f6169c2f09395033e39246cd81cf13a23ecc0f38fce876b2b7c76f437da4ee17049ba801d06fa147423e8b710b4e3b7c2f08c3286fb194c1bdc5c1122a3edc15f43799d8a3a641228db8800f0d6432e800720650dce29d8f4a849f0de400e8b2b049e082c508424f849e2cbc1b98a7d08a61eb43bc801d16560dec596859d11590dce1278b2f003a2cac1bd8b2d1c4a2842127c24f090a2c5a127c01d16560dec1be8d95165a29f41148a11041618f42d082730a92218409083b700ca1b743868785049e42bc9bd82ab06e6174c128437d803a2cac4cd8a1106fa2cbc1bd8b2d1c2e1e043848be71b2a29f21becb2b13360dec78d8b2c86f70dec3f68b2e86f7489c1bcc1130a562c921b7c5a11eb90d2e85985f723410d1e1758532865b2b045f189548413334c5908209162d0506483891d11c223cc0a0894681df08a431d82eb26d61c1437f87890e1603ba194ca97126228ac5af8b7b21562c7a183c3f517d6276c228839a85cf1c04a338570857f4e542f240a181424454a2042b387c20afa063cc6d018e33042ba42af933a51a42ba42a38b8215bc00e899d1c51038631380e08517082c4f5400180020aca140c001184900be000802e84fb0004607427980024272138c0010e6d09a6000874284a3000434340e78aa24a6c32286550c8a094400993d914f62bfc134855107be0f9c43e909f0ad60d1c41086270946039c282947e84d3102c32286270aa210cc9ec8a7b15fe0f7c1f3887d213e039c43c84c5055e0cb416593ab0366346a128c25125aa0f9c1ef8551068e359c313887901d62aea128c55108624a6a073c0e712fd08b62c5821e840319bc2b793d90aaa08d20f9cdf70a8506ee24e88b1097d05de59684e7168d05ae1ea83fe82d314a49fe403f8dd600fa0abd31901e24c720a0c5a708b904ce6e085c10ff649ec16d85e4825f2adc0998bd6824f19343d690d117b2245c57780f10b31048611485a7076e082c5e840e386b6038a081cea303e609e47b540d9819e00043758ebf00da1c04a33803d1efe3fec77a8121200211bc081869f0da2049c804812f02823c746dd8f4918a2036426b80b90f8a33ac0dd87371fb609cc1c882a305cd049e1da84a9083208044328f1d024e3d22090c06d00324234a338ffb0dd63afc23a845b200d040e8a1912d1086402409781211e3903a62ac8e628133383c72485811ca9025e5f08229157d025680d8fa704863f72046c16b02d200542b040738b422efa038c6210cbd01be47e807b12f9001e00e852480031fb40008103103a08b441e8073100a01bc0388be7040a166a000c07302ae1ffc003807302ae00044068d2d0d8a1d4c074808d1002397440492f1101502360398157000e00044068d2d0d8a4294074936b263204140fe88091d1a203a000c15700e603a40468099012a025c00e880f1b2a141c4008a6f05d60d2c082820b0b4208a431e85490e0a1bfc3be91870f121c2c2b182510b0e0c3420e800109aa1a2a0abc00700de055c0bb86c90e5a47220abc157040a001c07481b70116055c1028207003a20b20abc2d3045a001c037807104fa1bd43648d2d04e206d41348d8102ae21242f3884084e3105439591c884d30b4c037807104fa1054395822d08022062003c0e9000e09a486687e284d3001c3f081030fce01cc3ee815785d601bc03882d3040a1572039c26900e6055c1b7407382ae01cc0388271003a14440ab807300e24afc45b4271917614c4457426982ae001c13485290fe109a60ab82691a5a1b2c2948329105109a60ab81030a5221a2116d0cd01d1062630f865e82ff146460a4157820601c40bf818902ae216c43a91210e321c7485286c91a5a232400e88d1253e27e20abc17f020608b40ab80711036448440e4157845a05fc03980711de2055c95f885682af05fc1168ef10206212c0c4801d02ae0e6a116c17f031203a403980710e361c743c786c91a2a3c941a58269045a) (ReplayFast.packedGroup 6 0x1714004800f07e20754311865f0e3e49d491e81fd251215d430a860707d22ac408b904f1a960d9412a833504022092007c00101ae007400483f103aa49d4972865f0ece1c7c71680348013001c0008dc10b8a189c2a892d527b2191419c8009032e164c3b584330bb248dc007810905e6128a007c5510462223c07c40098b8a3704003800f0622154419c86451c8200743138008801f154419c86451c824f6496a801d01ce1dac07f8b0f15fe039c32285510c4e08bc28580e1029a0026251947e800f00046e080d7003a17143f6833f000e46b411b869d230a4b5454594471f923fd47f785b525d5001e007821301ae000419f87ed1b8200742e28627070e2a2ca3f80090942001c96a8013042200a42408dc70a2e058433888590266121c3cf40298aa2035c19f802905ce3f12014c33f1fe6002c17182431fa1004e71783df020e142c66c80ca800f0e1c5458d5b00d6191c17d8006801f035c000833f0fda37049ec9289046e154c003c00b07e20e1c545806b1fe6078c2bd8ff48003035c2e280130ade3aac014804300021dac30586410c8a1ba419f85950bb211040d14001802600a40218eab079e17142b783590cba035c00e855b04e63eac02387ed00fe0204717808723460a1487482c906aa0b6c8d882e90c16355c32a90a9032a04f40a1800f014a00ac003816310b2119c0178fa91dda3cf40008ea0805f08a411381af1b7601e403283791dee3d2c05c802e80f33c1c7938edb0b120fec0b9890680cb01946e88dc319de37ca032cdbb00ca09e4017912d1dba1ecc03c40a5803a0292007c01d001e029605b815d08f9003e8d882cd0ab6169c11281af045208240528f3b1dd238240078e9a814b18ec2bc80a6810f0cfc28592051ffe0fc2040c3590b8a0ce42b78285120101fe06b804700524efc61d801d0915011e01480131d5617142b7865d003a189c178804700fe38bc1df83c124120c8418b80ff0a16041c065407f8706171419c8eab0ade0d6432e80d7003a189c108807f02b203ac07280df1a06052c171893680ff1714142856e808f0bc42e28013097215ba021c3591b82010c11b82f11a25010e2e283391d560d646e08043230a39ec1aa8901077625c2021c5c506723aac6e085b28053004c75583df0b8a15bc1ac8115005237340b18d511a6500a608a8013003a229408f40138b8a18542a880131cca0a1401480430fda34640b2801d016a001ca3f40438c2a154400980290086035c30385530cba189c3098e6504c607d43f68047219a19548548145082217141428575028604f428083592346007400382c90712058c42c807d80fe1644086847900fa021a03fc52b00e101f612585a7076a1594000c1730001011e06b841106b200742e283f100fa084c2ba804107d2011c191850b240a0a841668c8902560b5a03ecc7128fd010e2a98551082200a430a80131cca098c30386130cba370400e85c50c4e07d402188cb066a1fb403e90a9050a1404711407d87e22dfc5e08cd31589010e00e85c5042615d43f6804107d2010c85483f116fe48142d38f70808700742e282130aea0fa40898015188e01041e783f50a1643340218071091e0cb2021c4d9003a0fd42ad804301e218cc17581af0b4e1592021c92d1286334c48540298c2a004c732826306b215442a986070a8e184c32e8dc101ae00742e2862704e605c40ae889102aa0564014821301023464379857500fe07d4150841101fe0f3c0b390050082433485481811aae13646ee804300fa0fd42728113287231dc3a7849103c205a203ec0a508ce0434125819f037201f423c869b010e0adc13440a5821a20dc1254043803a136416685c50aea0f3c06b827300864e943918d7f021a092c0d08f6c8087044ca1c87550eb21e243978395168e2c6c59983b50785004e06b8043187602941ac85530b8a4334093801302ca0d4c108829f19f615d2093c0ff022b056468c40138c4e205400e80131f821492009c6270aa2010c06b8c3b219a205405283650aa61cfc00e85c50822045426c850b096e51049e982cd055e07f414281271ce251fc5b88301002627449f58b48822b02bc06b80a5003a077c31388151876154c2e284790bca0abc18981150a49010e30a85510c0e197431393db0aa20d6430a87c90c0e035c00e85c50bca0b8c177885907021fb491990bb0085075631a83f511fa287c50682950c35052e38081df028d049e2f085c51f820074a20411f8c4e149440a4109803a035c2e381fd0212004c316811f024e42dc294839a823f0fd42948a15023e2812084c01d28fd02163cf927b002e02142ac40d792d6042425a85c50c4e0d740ea842b058a0b8408480ff02360a2433b867308f21a7400e814b04e60a742928e9509164b542538e2f0976033c10880d71881088e37582a483ab088c084cd19090e37042158015004611e40ea883f021209641658153071d096623c814b06ba1714313833311d1075621584791a3200546e0848702960b841ae85c5058a09640ea888d0d1211a212cc2c5003a189c04286770ce6149491b85dc82970b841ae85c5112e052c6a882f9090e34cc3cf837f04b10be62e2801d07720cc419b82599a12052e1ae889705ea052c21582c50741052e2d8833704b20c6c2e2814b08d509662e282e1003a0be4a204223803a17141dc41bb8a56))))) (q (q (q (ReplayFast.packedGroup 6 0x174035808113f1029605380a513f1029e02e800900a202a42d08785014e4d64308828a81530174004906100a10296053857700ba029417580a90e1a1e14a098d01147601aa054c0a7014a0174868810500d5029e31a808d00ba00240288fdf0a92168405480b713f247f4053869104aa07e205bc05d00122ee402840a980ba002402885a10151027602e800900a2168404e80a98b922ee44fc409d811a027402e800900a2168431a8bb900ba00247ef806506c214bc4fc8a25015202dc05381d1253102de02e800900a201943128c4909d205ac2af40a986760172053ca0b0d21027604e80a500ba00241298050813b27ac4fc809d00ba283c11e80090b42014204ec0650aee02341b081f300ba1894708809d13f227ac5128229095622fc510840e813b0274052ca9906de06ba04ec09d0119027e2bb8540813b01741b08577067a1502046c05d0012023204cc65d01c6087a046c051056a25b402880818b422ee203fc00900b901e62a48635045216841a2870d0e222ed43c484d10b0d01ae004805080cb019402e800900d628ac2e1896d056a0142035c05d14de189400480510b8601e426c822d00d60194507896d11de01f60c4807b0dee490a03cc66f00ba1984336903300d60194507807900ca25b203cc06513f201e4028820700ca09744ff40798cda19bc02e866123450196337866d0cc2017403280791ebe156c10b86230f421dd45dc8351247a105485285a101da0bf42fa82e913560f6403f85e300f901fe1ec83cf00f201ac03f89a705a6093a03fc05d071a18bc5b8407d80ba01f47b7845b1d120a0c04489a713220e3410f407d8cda19843128fe708ea3a1c320864304fd01ae03e866f0cda198402e807f010240cc4d7806b152e2f245154087a14a0caa040c66f0cda198402e85a100c901fe9de805c80fb017400480510cda198429b8f5f042e0cf47bf40798cde0174330866d206501ae94b805c80cb468c028405d8fda0494517806502ba01744d9806b00a2083c777406b81fe01960328a9b00ba188c84082eb22ea26ca032c9330c4601744d9820500ca2c8c777805d13660ebc462406580ba26cc10289330c460ab202eca2f00ba019407f8ecb00a1019602e893315da0bb4311932b0cbe2d8c7c8831b164501760ae800100a2188c49987750ea63d346f28b62808f00245c74043828a036201dcf01027a4002017c4dd229500ae2d0805c80533a8c08184a51d61003e1af8e5e8013003c47d8009269a0cf40e986548027296404c400fa19a0074004800f192217041e59375001e002488a933911b2142485d80c71b8e4534305860721da34142b68fb703221e9443c811d087e007c00985a903ca3ebc014802b09963c5a009d32f06aa19c4009402b8b0215e47de837101323f844f140298cf2392c7da82452069007e1678177076a027a007c00f001217042f290cd079611e400e81ed043e0c94931873f0f9219c400985092881004e8a690a91a0a1824955400f8012170486683cb001e0cf447d934d03961952007d0cd070e17042f2869d003a004c85d8607001e15b2009c5c10bca11e400e802a801f10fc7028043026d002600e85c101ae000400f80090c1a181c2a889150caa04cc19d90bb002648cc6468569070a073c1644009803e181c85486550286007406b800f003e183430390a90caa00bc00485250002171460a81451b82154411a802905c60b6c14682910aea41dc21e813d24664334245838500f900a600e80d7003e181c8548655000217140a28dc10aa208d46fa87cd219a14249198c8d070a00a2017c01f0c0e31fa009c5c50aea37041b080a908c9002600f860d112e00bc9548001001237042e285751bde0982004c5c5112e00bc00f860d0c4e4c9c0008133270a181c8548655028a0b6c16684d90aa2184c00780d70ab607f42b4800919b244dc009861702c242ec28780b7007632241b3836b02a206ba01dc04302a2449c507402f803e183430386150c26189c3388fe70a2d00a632a90a9219a0ff41b58e04803f00a42e2856f003e0a3486685e508f200740de802b991a1772014c5c50ade007c1468eab21d2000406b800f1b8210f453790a9046a190c1c3802e803f035c7558001003e00a40158d19003a10f4874848719b2037c6b7402b803a424c7ea40298b8a00a477e8c7e8053171475584b7003e000474f90a90c86035c0998387264e0074919808c803f000475590cd0b8a035c0078dc11b8e15cc954802914de08d400f802b0076100a021c52b0b5100ee1c390e90bc200be29585a91c0900ae0a98d18803f29bc00f4029a19a14241e2801f9d5643a406b83870b8a15bc00e82c905b600ac0f2837c8027154c6e085c50422009c6f78574801f000400e90cd007500260048623000200741cd87ed000e171400784d92152453432181fd0eea42949b5852b14d9003e0048623000200741cd87ed000e035c00782cd0026439439190cd06d5004e009839a801f0024000801d07361fb400380d70b8a179408d81fd001e004e2958ad4801f188c00e839b21ca30c417590cd11fd0026000801d07361fb400380d71b82171431388ed13fa06dc0048621140238bc74f849d140627fc2708c89003e0b341b28f090bca510404e884d185a033c661858d1e61002600e839b1ae60db486689e6800f007400080d7000e) (ReplayFast.packedGroup 6 0x1343f68bd4809b1fb4934403180621fb40264031a52e00c2026c04d0062393ca3c404d80621dbc58289d314a6081491e403787b2137c25840318fda013401b8031157a2f6c659804fa1020412026c0370fda00c455e80d71792274a01bc0310fda294a018c82b0a0e00c486d8009006200dc0268bb3156e0e8c4a7404d91f600245cc403791f60cf49a68051006e2a7c9188b9b0b3e13c44db835d013d00de018934d00a220ac26c83d71282082c966403191f64d34028808b129a2ad408981571761006e0048ab680230024526400d8c3e06248318f1f210a1a3c2fa8d38800b001400680110cce19ac09c8145025a19a42d18da308fe32ba002c00d00220014313801b0bf604fc0a286690a8a2c3c3f685ff0c4a18a421c8597006e0fc42d080aa800b006c00684430062006c3f6800d0c4e18943148005009a013c21a8cff1b0a12a49fb8a3c809f00c4026804f01a101366d18005800a01346a7824919f9013601880d1009a013e076801b00220034096810b090a07fa026c01b0872003201bcd1f1b4617fc2fd86251b1a165c02640318022003400286690cd6199c09c8c6b18ea09242d1401b801a001433586670062220c00d4031a866003200dc00d0dd600340088139028a00c402887ed0cd219ac3128629033200dc00d804f196e310c67e817318be0342027c7ed0c4e189439a401b800a31ac63a827b003500de02886250c5227043c88c8309ba2732018c011027e0032008c00d002200c42218d65000a34fc0068d6300fe090c2c28ce880633594008862500a218a40188d5f083e00da018c0110c4a014431480311aba109401bc50b1ac500c600686270c521f1a008c6270c4a18a424280511aca0fac6ae801115a5003600686270c520fac006804f00620144214841d000a199c01b85e51b1e09041238d21074e33fa01bc0051aa500c60028d47049a3612006c0af009e003421e8437082e04c409e8037049a19a433586671b1e361465780310b4500de0028d471a92326463a803188de135c01b400d8062014c242804f088a0014006807f19ca093467f4053809e001405c40318062001433385e5059606c46994031809e00140188d43049a35e2018c0050862013c063804f034e121420b8053000a189c3128629006202c46d18d53015602fc15483d900ce044c349852d04d102c60588485000a189c3128629019632646a784cd01560f64066c7ed1729032e126804e8163013c0578487090a001433385e5016202bc065812919ad032e0278005015e09340948cbe816310c400280b1018f507c1268d468163001405880b99a9e09346d140b1800a18a429d818510a2044c1fa869701e21b4c05c812318ea0e4c2db8c78815f013c0028d3f049a3592027c6690c4a18a40638c01015e30ac26680d117fa013c90280b10a89013e0688bfd0c4e189431484850156013c60b8135180a14ec24a8112815f031c60081a5015e105c21b843d1846307c26b846f18d21ce484486d528d62ff2057c6250c52142c05786290c4a189c1f58c1f00be014426c83f70c5a004421740af8c4e18a4242805107d602bc61740c7982e19a43128629026204a40918c2b180a15145fe853b01a2044c26584a9240a308c2188c1e8173068453140b78a4e2a8a058c135182d02766ab80d3029101362be83f0801b01343138629284500162f0809d001a01443138625000a026c61780cd28d201b46c280190822363c20c941d1b45001604e800d0c4e18941cc80b1185e004400282170e6a3022058c0cd24390276058800d0bfe17ec616927708ee009400285e10b260aec5f993950fda0272058c00d00a2189c31483eb00c60d04057c0af0fd6308a057c41b0846307a055c67f1a5501fe31386250c52013c0ff820b0cfe2f1a006c0d50fda01fc05b87ed001a0b3431385ff0bf6180c3128005090a02ac10b8735016233d406380af013a032c2cb8dbf017205f418340cb8c4a199c1f893750f4d031e05b82dd1a6502de3f6800d0c4a1eac03f800511b2326c6aa83990cea0fc203fc00500fd02763358337013a0b7c16c829b03920eaa006c7ed001a121405580b1016e02e631380050c4a18a42958bc714922e5440f89cc816f189c31280050e6a18a41fa80f517ca2fac64a874c816318946c340ab8c4e18940028735042e121416e821f04da338462986f9013a0e7419b8ced25d626341de9274801b035405587ab0bfe17ec0598d55001a189c1a18ef30c4a001439a807f03f633741228c0881571eac058850e814f1fb4a3f409d8c4e189410b818c80ff189c312876880d749049ad92bc80bb081c156405180ba014415c807f00d6014402e809d1b2a2a5a04ec06b163e029c5af809d015624c407880a9044902ae028887100b902a61b682eb091e0bfc37f870708761d5c25640a7813a0174028806b09f2029c30486431bce2a5c076836d242e43443938397036a179a053c05d1f720142052cf91031102760358a2b00ff0174913805180ba014419d80510fee0172028c05d00a24ef47b9805d1eaa164404580658c460232028c06b152e01fc0288065163e187c515808d8156197a032c07f00a202340358b5f145601942e8893080cb01ac5bd805d0c4a0194708852916e9023647d805c80d70174004806b014a1724046809d0c6a01447ef8c130d2209541b282f480d7)) (q (ReplayFast.packedGroup 6 0x6fa002c7ed000903e63f680f884c31fb469b40078fda001a037c7ed00dd09763f6927484b31fb413b424d8fda0d32047c7ed011d080e3f6820284971fb43c842498fda173a123c7ed0e6909063f692ea847b1fb46ef42338fda21ca01ac7ed006908c63f69450845b1fb4a2642278fda50ea112c7ed0e8d08663f691aa84271fb466342118fda13ba104c7ed156508063f68b0083ff1fb452441f98fda2b820fac7ed1695078e3f6895883c31fb44b241df8fda287a0ecc7ed141907563f689fa83a71fb451e41cf8fda2d5a0e5c7ed17d506fe3f68bcc837b1fb455341b98fda27020d7c7ed13b5069e3f689a483471fb44f2419f8fda2b120ccc7ed162906563f68a7883231fb457b418d8fda249a0c2c7ed1235060e3f689cc82fb1fb44be417b8fda23f20b8c7ed129502c63f680b12339059e3f68baf1cb225920b0c51900e502c63f6816102ce27e44b28baf0162035c2e8800482cf1fb407c80b082c30c6c058c7ed13f227940ad8005041e02c491e8b1482b71fb400e92ea81631fb40ad8beb003a1fb400289f902b602c45f5415b8fda279429c821f12ca056c462825513f2188c10291dc82b727e43f68acf0fda2f244f241598b3e01420abc7ed003a0f64002415582b60042060c49b002100c606082ab0061054e73d8237191e4cba094c1291e5503a6375899d01d105464a280f1171d053671e80f11b6101261f1929b0092378a0a5cfeb00a1050e784941a827b03b4099c62f002104c628b8010825f004429493fe82570c141ec8a6a82533d4c6778ed681bb01442d785a707e215447b1812701fe16542ec938901ba108c2f08e2081bb01442d785a707e216540058e091c16107c3e685e11c1a0ff43d880dc824f0f84548400f86be198400782e10532074461e8d090759003e0e8828f03a2198c32d865d06be0eb400782890cc2463c06b88e6808b0f4462b83db01ae011402fc7ed00bd011606b83db18ae0fac07a80450dd61aea092c4dd00a1001600289c4822f0db42a7411588da05ea002d2ef022a2d4462b800512be12145d5805f04d6298208ac11525dd001608b8005022a2d42002c005022f03e4092821f162103e60b880f8800b29841c88005024e27845658be70e0e1d5c08b40058a4201cc5888391024e2b2c53082eb04e60764290853902e2001436b82e101f20d9469d86ef0c722e8c6a68cd10e1a03041858309033a0a9c10c81be824f2d440938b5103b204947288b10824f076419b9298824b2fbc4f0825b14c21cd497b411f82ba004208dc6230f79045e62b84851756014495d8bc6822b466c28c811500e6278437082ad02ba257a08ac65b14c20e4458883f305da1c944f081150e4e434407a82ff12be03b4078923f175504565308b1107220fcc39289e105da146432d90dd036a03d44af84850a8a179c26c8bab00be18ca07cc8730b8603e2055c0ab00a1042e1e9805082130f5402841079672284c0848b35020e060c5dc41078a96041c320810b021f082c4d5410b87b20f5412790d700a1042600481078fda2cea002c00518b5040e002831e81f300143c640f5800a3292075c00513b1039e0028c4881cb0014a0240e3800a0fe2070c005193d0366002925481ab001464b40d3800a41ba063c0050ce502e61a893cf12cd026e3738e8b1cf608cc10a80a30a79024e172944880a733cc13a9426806311cc13e401b803a026a008c05300222cc4018801b0a5621c459e4053818e00c402988fb260e044a029c05300a20f4c253803100360d7c04981d1067a0ec405c83eb05c248c410b83a9025e25cc7bc40c780620f4400d409380624a5c00880311b2a46ec59e4053817200c49a6809300a6004450a8011150200c400d8509217629bc3048b41242a043c34540938d7e00c2029c01100624d3459f401180a6031c008803080a7024c01880c713e23654063805281a3168423040938126032c06389f88127024c0638a4e812700c4063922713f200c45378641018e0e4404990bb0a02014451f8a330b5a34c2065c5a10479031e0328031219a031c018820b003602bc1e783d90e922a7a063c0310012031c9a48bce818f00c4438801a817f0bac1b6870281730024018409f840a0b4c311840720c500c63f68a5300622f6c105803117b6027c1ea8a53015f26ac27a8188813f2f7c0188bdb0a960144529801b06a24e844d580ed173a0f3c27f8ea680c30f540574031806200045828a530062006c06b8b43009b0da40304031800a006c2e09107160a00c41f893d903fa48f4529403193a62c1400d80fd173a18844d18bde8037013400e87ed01722f6c6ca801b0a0e29bc52686230062027c1b6851f0a9d02e602680310fda187c05c8a531b2a141c4f88a6f149e0db42d084610a9e147c51940b9809a02c605580af890a0142055c5ad177100c63f6804d006228545a18d950a0e2a0400e8a6f167e094c5a0409f949a253c55b8b9917ae03c4045c22904ad01fe1eb805080e7001440a404d809a014e86d83f4809b01340048319009a4334311908100a604144844053809a014c03f80f10c46197c3ba872f0ef601cc0468ab480e7188c6b9924126c214045378073157101fe3118053242e365c55a40538062285448f8b3d0c461dd43a98053049e03c444d8b3080a700c450a8623009a002459f865f0e1239740828a80809b) (q (ReplayFast.packedGroup 6 0x3c4a016c02d20621334793402d9e32090c788401f80c64334019802d003e00ba034ce131412304200fc03f2152182487484850902105c067907502721304071806303f6433400480c3042e01a409f812d024202541c380710b420dd400f82cf0442041c5568a4302a2095a04ac009042e182c60880950632168409440958c0e05940b18267012904a62a4812b02c604a2095c6070e7e0f342a48267004e0594094cd35025d048600490a90c1219c41b1873f0a2e04bc15a8318818741d409c90e92152182426080e300c607ec01f90cd0012085c09f812d043e0e1c03885a106ea0b3c0838afb06ce2ab2038c38700e23c8c77b9015203640447a584a9042501c61ba81ab026e29ac2d48207025100be06790cd00c600cc0169075027243a485486090982038c0fd803f0012014403687010dd604fc00b8015046e169c7308371018601c40908195246600bc0ae816e818708dc02885a706e23984854860909820024095819510fe00be02885a7018600bc271817306da259c770402f805e05041e98e18825742a430484c100121edc0288121234a0f1c2a780c3849e00bc08340719876122a016c1fb019e110c0a2806d1c3e00b2031ca6f028a48c2019c1fb01c600fc86690e90012033c0388063090a030c028806d0e02141c00b803d1cde04ac019812102862d341b68ac6828701442d68ead040e3e0a019c009234a00cc1588e8f0b5a13745d3412b931625e421689dc824306cc80d901508324042031c07101c600fc86690e90012018c028844321762394304813909821edc090865f0e1214ac1fa89d7275a2b02094c4db1f11018e071803f219a018c09085ad0a560fd44eb844f168d04860048b4d158e0db40c640e3a19a43a4067882b08860514028806d0e0248c400b81fb046e010c0058dd7047e106c7bd403f80720cc40a2882a807343a4866803f0886051491881fb0b864dd4067870100720d6437582a10bc21974071848b187606a40d6818b00e102ae23883f4807f033c83a813921d242a430484c1219a170c537937503f600e403983590cba0024031812d02520144036803f00320b342f0873f02fe122c61d801f025600440a181a3020e05dc09080ab191231647d240ab87ea02ac5dd41a380a229bc9ba818b07f63ca42818f11099a15ec818418b8a5613920bfc17f002204ae29881771f5e112c4fc80ab178904a686680cf14de42a430590e900720d640fd85c3090201a409487c90bca06c499c412986b2182c1aa894904ca025639f83cd004d00e60d1844320ea04b409f90a9090a43a43048139098243342e18a6f26ea10e41c38273001204ac0c58129059e06d404a853b007106d6083800907ea2eec052839a8317068c22190a90c0a2fec0c5916c8257068c2219075025a04fc85481390c0a10e424290cd21d217840958bfb050e31b4279916c825742a430484c10b8629bc9ba838704e6002400f8129826e16a453581e506ea136c2d090291e0604ac09441a3a19a43a400480cf00da1c043758017003200f457a81a30bc21a8c0df8fd9036906fe2ca8387008605140d68ad103c906d63518595070e41d40ca812d0b2a007a0d9cc65084a31720d6c051008605146318fec8347170c14b85e48243241c47981211289065602885a91b3229ac63d8374832700142a48247172d063656389dd169a0d1c52e4179921a08a44ad40f987ea0e6c739923c800f002400340e98b420b42053c2ed05d60652042d253029501d603a8085033101d600783590b860d4c07c8299053e01d416680a702ba03a207cc00f06ca02140fe80b1000203ac0ae80a681d7001497293a101a5029e04280a681d34b941b2865f20c61b2c0c6803502f1034e069811281cf147405340d780020014058825525cd034e1278d73106502162e183590cba021400780d3070606cc19f848501c61b3a069c5c306b2039c6a88884818f16840f34085810a034c00781b506ca00048cd87c303bd021606380d3224a0b341b28085001e1c8c0c440d3818e06b400786b68193170c64540c78b860b042f240858b860d64069400f8b860d74007804505c210ac9c2848309120b1405981cd03820212007c05701ae003c02f800505c2170c058854b08560ee4a2085c704aa03242dd8efb054903161ae80d70b8603a4111405792d60c6c1ae80c50a3e066c07580b1001e0774341801106ba0b841c885c304e644ac4c182930dd6116457f86ab0d4e1b641cf82a700ae11348aa849f04a10316062800f0332260c871848a818b1b5c00781db05c2170ca20400f885603e41ae82e10b861204a3786d7001e244c062400f86ba003c06381c5032624f44ca40f9890a068c07c80a68347170c243842b0bb6120405982e106ba02140e481c083333794053418983ea14ac08341678a560fd20b0c52b03e9056e0ae80a6820303f400340b182b600144fc80b1039e058408081891f220664197824082c327e405881cf02c207840d18167039606dc3118aa882cf02c40e7807d803a01f4002416182c206fc0084161834609a408080fd000a187c0e3410182ce068c0588c070c42197c0e781bf002227e47c8819902c2301c131823d02020d2a0b3c26313f208140b3426384c6068c0df8011180e18840e3826982ba06620e3c0b1038e073a131c1bf0022196c07a8240822b06dc08a41bf8a62) (ReplayFast.packedGroup 6 0x14c0dc4071a47a4b943df87570f7a45648f4872705da01c4948805304c101c6029818280bb00dc02e80e702ae097202ec04d000e00dc01a92e50406017408988eb10650176135817503c5013601b804d00020972026c04d035a001a026c001006e001c9728191046201340694037800e4b9401b81d300ba06e400081b280bb00dc0e9801d000a00d402e4037a5ca00dc01a801d000a02c42a5810e800f01c40fc81df25ca197c3848007253e0012003d2e500e2197c38481f903be514c0d381070a62001a038c1df049e00d40008107091e01c400e87e903e901c60d3800500bb083c057403580ba00d40d3800103be093c97280f90f7900d602e81df049e00d4073815703f2333ca29403580ba077c139824f25ca00d43df8757020e226c0fa801d048e0d4202ec05d01ce055c038819103a60bb41b4804d0a6606e2038c05d01ce055c972808f03b201c41b4921b02f9023e02e80e702ae023c08d80f98f06170c1e783d9000a4b542ba81e71b0602c41138447000d023e02e80e702ae0454047800500fe121407c408f81ce055c00e808e82af0d6c0b641158a72056c1e78115247a14ac100411583fa4f4c123405d879e4b940d5805d02ae06d40df8115038314ac0c14115822a05d20dfc17b11d605f20abc15700b906d61fa81e3035e207c72c800503fa4f4a02ec1ab25ca06e441988eb0226007400292e500b906ae9728001007e06ac0d9c911032106ae00092e5007e06ac3ba8753035a05cc44d8200835b00fc3b3803f0b8606b20d5c00125ca00fc2e181ab0ece06b60788369046613aa0d5c17307361dd400e90a5000a082c181419b840e046202ec1b9049e0174419416d8cba4aa40b7415584521d02003c00702aa172a08ac0f1022902ce059923c81c7030407284ff02a212f41ee818a819b4f3c10440758a6205da000c001000a187c0b6807501ae1dd43a9803f01c603340f18f4d022503360b680cd02eb14ac0b840cd800a14ac083861f0cbe1b2c01f81b702ea0332071c0750332035e071807280eb01d40cd82f101ae39920cdc001000a02c40b6803f033606ac30f865f0e12475c9c7419b86b219740cd8198835709640328034835346a4112905e83474c440f34197979206e20cac0051aea02c20c5c0df11aa35f422f417f80420bdc0f58f571b7905062948e7280fb395c0fb826e806f00fc0be87750ea61e843be87bd22b2007401b814102de07641168348806f0074002807d03be0114123803680fb01f41b4816f03b105ce0c280f10321039e29080e68177083c05d416f823e0014058861f02de02ec195820f214a0bf42fb938e82df056c0b680b1003a001412393a1199a06e20b6c65d01ea056a0aecccf17cd011624280448223042c8f8404598ae011415c801d001e0014123824b042e04a41f5805f0ace3de43bf8781066e1d2c384825926d649fc0bd40b383a608140dc40458a4203b41af8045063a302c08880150166519406a40b381da0c7402294850906122452f8f43036202cc16381f0828b23ec426408381063e4c00d412781ca04c2041c3cf010603740028119861e02c206ec005041600fc1234083803a006c92c8c8d24664f6487480dd0106049c2ca85e10289020e1f4801b03d220c42d9808302320e2c6ce41458aa2065c68b40dd8036496407f8389003a48cc2e093d907d243a400782151a0a07a406e94470486091418a822f024e318408e85e11b6e37641264097a49206ba00dc01b03ce04ac00d81e707c61684002401b803605740b6843d1056025c0a2852b02de16845a3416f80ca0fd20a2c0970b4205da04bc16d087a435c315882b218200240ae801b27e2025c08381771776290c4a2836d04520bac5fc4097860a14ac5a283f5012e095c3c980ed028905b600d8163801204ac09481770a562f820aece5d02ba006c1e7800902c614ac1fa8abf02cb082c05741638b422ab20aec01b1cba2b04295817682a303040a2c0e5097d006e2428c0d0035050e0958129158d050600e8005007e01bc2428109248d01f601f814102fa01f40bd4141807e05f40bd88eb07e9019e20b8066827f105c1084059882e0162028c41d00a104be2108050825b109c028412b8b4e0142094c5ad00a1048620c805082070fec02840fd89c20142075c50d02d9004628e801081cb146c00840e38a320042068c65b0021033e31185f88187002407e409580aa0a0201fc03f00e3003c0ef81d906d202542e385c300e2466c05d801100c6040c83182cd141102ee29881fe812b003c0ef8071233600fc0ec836925d21a42038c01d00c70fd429581fe807f02c400080052336152c01f87a10f1e018c12a8071241a0042038c00f007e000400280b100c60954609919b02f6077c2e1835902060fd40db84fa80c7003c8cd80050f7e1b243ba817b0a96077c2e1807506b20d5417482f103aa18e41b6879508c6018c00887b1020603ac1fa81fd23be349a031c3590cba14a424883f50336074a01fc15d00220d6432e85c301ca14a41fa40338c422b1c4ee8b4d06da486a016c0630066018c866801f0d1a1784067802d088605143809222805b007c01680e3020e41d409c90e92152182426085c7007e43340048071138e03444da407181760ad4556402fa036133c791402d803e433403181fb0d1a41d409685e1005a3f842be84d70996)))) (q (q (ReplayFast.packedGroup 6 0x4a45dc8a30806f187c9b2402580020cf4000800900020ae49a68029007a00dc012804b252e0cc402680490256050c0bb895b174e0e8c5f0404d800200dc15c8025040a39cc2898e3d009a4bb407981c31311013601b80250299012e000934d00520094025804d042e457c1ae80c505c238ac4d88cf91fa50136000803704164d34025802507d63de2025c001269a0422024c331042e3dfa020c07f06ed00fe03f8810807b000494b8535066200249188c8f042e38c4000835f03a20ec41728535057a4a5c198803d10561bac09d81b11752026477f403da69a000201bc001269a00040048001004a0ae41fa80370a5628c201bc001006e0ae41fa936d000220ac26c81291a3900de012816b0eb900b60048a36805348c4000402591f60002011c1630001007626d81768033006400e8e35025a404a00ec12100a238da00cd00f1c6604bc806400f800200b4000801d215218240118019097619c4004800f0c86148c1c4848101920b6c04e401d800242a43048023001e006400485230a3e20ac60c821b109a0072011c0012152190c07285230a3e19b441580230142009c6ab8dbd109a03ea011c0010012085c07285230a3e0504044802700461114041818f1f123a447c28dfd029e3e1a011c0011056009c2438481004642a432186410c1619c433687a5004a00a42f291c3234a0d52014c0010012085c33693750bc237d2011c001005a00a407285230a3e000485486430012085c0a08481006e1e9401180ea807316841ba4037800220ac1c3844501063e247c08f85099616a2014c0012152190c4158009042e147c320866d26ea009c64693951be9009e0168000804329bc000401d80320e2400086710cda0a8472e8009003212ec28f801d07de51a40a492330239007600c83dd090219c433682a1001e209442c801d004e057c8e2401d81ca008413280ea803312f440984c124ce003c0008015000e1ed407680e50ce219b4415803914de0324a4190a9010a190c0128ef3026a043403a80011056006447b8529279e2afa00cc5a103ae14ec5dc83f4802b41d4000400f800200640078a6f07ca130401e9252801f0054260803d001d005600087450a46147c00a84bb0082051491990a90c8632f2007c0010032012c537814a800f002400040058416248a000c005000204040034005801e00140838001003a0582002c001003a018c002803f0c46001c02680370052078c1e7807b026603b43b240378cbe1b2c003852b006e09340b883cf027a4c3a01fc00701860002002c001003a0862000c0490a62000401f816f009200140c1820103fe02ec91e403f809214c40298001000a187c32f86f7030609349214001807e003c00080490a620174100404980be015c0078001000e038c024405f800e017c02bc007018201244548057090a012202bc04d000a187c32f86cb000e030407293d5000e0304072804900a600140bd805700de4c3c07684ff02a1015e02b83f480bf034463e405d80a60294002405380ba121400781df000a042402f800100a607e202fc00f034e001402e806103350176007818880af001c9ea81ae80a703740948980801f001c62b800e806f14ac12692468053025c0f1400f800e066400780372336014c03180a72539003e01b800700ae091c02e800f00a6191401482cd1bd202c48cd8c3f20aa096c0c24029801e00dc0038057042e01740298645066e02240148a5100f901760038057006e091c00280b10a96056c8cd805300ba08b488b87a10232116c481405d87660972024c005025204240ca4037801e1704003805727b249646c480ff25aa154419c809b1a0a08543b58c61011e18242ec9389043200da022c10918dd00de07288d4801f003c022801d000e00dc02e8049018617043ce808f2466117a01bc007008a007402e821901ca001c2e080d9016a03fc159803680bb01c402280070b82017c00e83e307d207b47b18555012608d403694411c622a3402e4071808a001c2e0805f07c603fc682821d03de0a8c047805d808a001c2e0805d00be0f8c07f801d012601c4a20408f86ae03640bf80e480e3193c00385c1003a086407283a501c236ba02fc007003a017a02ec05d03cd017e10c813280bb001c2e086bd0255016e0608126808b079c00280c7000e015c0c9403781ca03040c54007800e003c01b805b02b6017402280b30321011602e803700b6056c0038045001e0cdc053805f01a200444bb80b1000a091c9d7405f80ba00dc02d815b008a001c19b80a725ca003c3ba90a505fa07f41238f630a8e06a202ec007008a017419b81d480bb00dc02d815b03b2074c003800f02fa479c058405b800e011402f8337000e003c02e807100b6074c0cb81bc80e303340ff405b89b6016a02ec037000e003c0d7805d033d017e003800f008a092c19b825900bb00dc5e48062808b00dc0318037008a08140038053801e01360e081ae808b0134003800f25ca1dd43b987a106a242943e7878f008a092c5f3917506ae09241748a51016219140d1404d806e056c91e825c808b48f40b94037816200dc00e80dd000e011402681ff091e273c002404d803a001c0228495000900de00e80dd000e011400281d301621f7c242805e806b188424786370d09001e01b8063000e00dc02e804d006a4b943de915923d21c9c176923d00e2) (q (ReplayFast.packedGroup 6 0x56400d8408800702bc01780c9001e129c069860926f212f40058029010610fc80d8f231c723d2c09f80bd033a1d6c02c90f1000500be05780390192003c017800b008100be064800f01a6182425e8431010600ba01cc0af00ba003c0698609019a12f425f8037010600e2017c02f202900e680a800b005d006633e8018803f017402540098072002406680210092038c26c805d0f6e007c021808d13f20fd42958a31025201aa021c06d016601fc24792910eae010c4fc81292239010e067854b0a56027200fc0090092008402e87b70072007c01fc0a7007714ac036401f811a4dba004c0390002002452e800100ca026a004c0010072002430f85c7003e2374914401f8c3e000402780a48013170c004801e806704a401980a527ca02d2019c61f00ae045a00fc03301360db400f403382522ee4048820712f100262e1866d00f6038c24281770c1200243db803b00662e9a01dc7bf0eea1d5c852810504fe4fcc1fa4009821a12fc00480ed017100e60008039002f2b1c0248017157d00e6000801313ee00e40a18bb8807305dc24281ba802701240218049019a038c105812926b22fda000c03d00010046337810e8003006c2e48001000e1684564400180361724000848517ed0006003801b0aee49dc00080af0022085c4b38f8502263e02008c0af0aee49dc01c801b0b92170c9ba83b506d229da000c57724ee001c00d800100ba003c06980730c12085c4b384bf0062017a000c5c70aee004c003801b002201c41f58000802700fc03440018b8e15dc93b8001000e0134009805100fe04b4293803b2379004632e85c70aee49dc003801b02a60d6c1f5804d00a200040098e21025a03548de853f02d20042028c5c700a20004009404da04616047d64039807a006c2bb80e680370a541148055009a0154175801b007202cc036807f0a920494671403980aa006c0ac854905d6188c31a806d0206161c3c2878b0f461a3c2468497061a0394264803900ba40c200dc0550a920bac31a801b00c23b243bb8bff0166038430480c9001e12f41e78e6680c301b424b848f016603240a880610016018c81884c91e4d018e26a84c71e55006e02a854905d6188c31a867906121c343d1848d003602cc247806c803715dc064800f003612f202ac5c900aa0db403182eb0c46174c2ea8635015615fc11580a322360cac852879526d6485c10680b7072a1c9c36184d3034a036c36a8271012a1ae424984990d6603dc66280771a4d02de03186350baa174c055832b0afe028c88d82eb0c461e5406d82d5034a134c13840a38c46028a055c2eb0c46425c051c7730e19018e17585c90b8e01541b694130e1e1ca41ca82cd000e2bac4ef4055800e030a026c2eb06da18d418483b70e19012e014800f0083013425f400b8246002a01fce07001500c609c800a805304d400540058016001406c820b121a0bac1b6802902f2256c3a085c912b900a6105804920f10036085800c804f02fc3dd883b1852068402a8030801700f46ab800a802b004407d400b8052005403d800b004e001c57f803f042e03ec0c08187028d00fe08480271c62323411c400b802a017400381090052046c0058041007e018c016807504a624ea01fc01509b2012c175808b25da00fc08c408b80da022c0bb404b802a13641fa936d00fe12cc3ac872f0a56012c4794041802a136403881430082010e1fa852b13dd01060208119002f14ac556400b823600a408480ed002e002c00a80a300e202dc0a1807f00863fec8af8e30814708a40bb852b0155005e0848239046e028c07f80172561046e03d801482332afc9998bba822b003c25f4039938604c2012c025007100160128004803f00940c64001803e0002019c0250065044e0128d98821f009415f410da7e20002084c8b90001041e0128136820300942d440ff804a36aa07dd16d000103e61c6800081e70f2400040eb804a0dd2074c02503c9039e0128a8881c742ec00040e1a1ae000206ec8710001036619d800081a742a400040cd8c820002064c4fd0001031e0128920818b00945a340c3804a2d3a05dc025124902d60128b528167009412740b1804a248a057c025070d029e0128b44814b009450d40a1804a286204ec0251691026e0128b4c813300945434097804a27a2049c0251509023e01289a0811300944cf408589f2000203ed2e1000101ee284800080f32c0c0004075805a24e2038c02d120901be26d89ee80db0094083406b80fe35d2033c0251a465022031c02d11e1002600488f880b3019c3b0805880c30004537847b00b5017e7c48dfd025e3e1202ec5010001015e2838000806f003c87785568013000401b804700a600240b38177148616840224053981a0002026ce530001012e0128107248227ba023cf93000100de00084130002009427e800f21ae182425e83cf006e29bc74f8a19004a286c4f48a1d01d100de01b89ef090a059a01bc037090a0fd201bc00109fa14a40a880ed00d500b601b802d0a56044a016c03d008e27b40128047049e00dc016861f009228e4202807912de280429880d68093489c000402d800200b4023c025049e0194000803d0012489c5518081154900f68668000806f00dc0238000806f009401b8113049e28c401e8065153900f66ca8000806f0094000824f036e00dc54e86432176) (ReplayFast.packedGroup 5 0x3405880f126321bfc00182eb016615dc045801f00690016000800d00350006003803d002a003400580010a7203744868005004d000601e8015001600342bb801902f22434175800110d5006601e800b001e00340008019002214a455f4015800600b47dd80010c6a001c007800d0f9e47d433d803d04be2ab48fa80070a5614c406b8abe801f000c007800d0016001c03a801d11c6023c011812b002a00f44c4402381e2001c04789c70a56275405480f313110076006800f000e002c3118205007a008c00e82d3040a30a2011c03d0016081400680070c46024c036800101de007e2a680c2803b0ab4486400f800e0074005800f000218d40068623007a259c4c48eb705a629cc161835b06ca021c17e82e906aa095482a401b800e006a00ec007001a003c00dc03d0125003e0078001001a002c175822910d6001c0ae808e801f000c000800b0166003c00cc2eb06da0552007c00d0016003c001800d000e38f2007c0030166000431a8eb7000e26ec5518af306b60bc404f400d8102002e006800f0016001c03e8a5c8017000c0068007146e002c521400f80320fd4242812b001a003c0038015007a27d200ac00104520db400a4019801a001c9b64015a3ea1d043e885f516c1003601e80030ab6002400780190252005400d836d23ea18e43e887871476003451c401b808a27da00cc48501c618ac01e83f513f2156c00480150c3e003c2a5801900360db4348401b800600544fb89ed005627ba00cc003001e0064065806f13d90066001801d1471005606680e3000604a44fc816b1ae900460688014801f001c050800f014a00f404b8003019a008402480e309b2010a007c003014202cc00085a1007a025c51d87850ef22ffa005c48f024a0442001c04700a6002c001805d00620452001c0110032000c003801f001e01cc00d401f80ba00da00dc05d0046050410b805e801f017400740118192003c00584bf01be034c00c860b000601cc2748dbd015a0c9400d80111ead006e001800f00e619741a78dbf1a8a03546fa401980b611ec00c80c9088a0f74784401980b6039400c800b0036017425e401b800e208a00cc00b288e130a005c60900ba034a001c03d003e0064064800f00f23f0400180af003603040a884bd01da0f3c00580eb01d2019c01284ae8037006400180af001614c4080400b8192003c069800b0c12020c25e401980ba034c0668037001e182425e8003015e020c0058101022603f4818400b86e6406a001c003020e179c0018107010a012a001c007008e000c01780af02ee49dc005808501f2006433e80831c72406c097901480170e6c5558bbb0a92))) (q (ReplayFast.packedGroup 3 0x2c0028001001e00f40328002801f00f400580050012003c00682eb0023373c41d823b10d5003e005807f02c9000e0018aa4801b000400b4005800a1214036807d000214ac0624005801a001400780050a42000401e804900660262007c049000602cc03f8001001602ec09484ec801b000c00280b300fe0004005803b018a008426c800d001e031c4df8010801f000c2e880b2801b000c04e80b30016022410792cd12ae0ef4063811f07350016000809b009200fa000c03d001e0014000800d000e024c114857700320044242801480330d842e1801103e612ac07a80158a52029a002c0070006001400580010166) (q (ReplayFast.packedGroup 1 0x2c002800102ee14ac004400d890a000a004c0651581000e0038003007a002c00682eb000a0024008400380060014007803d0025003e032800a8007) (ReplayFast.packedGroup 0 0x601f40068007007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37090 : (runProg 6 (evenMask 217) (s37090,get4 s37090 0) p37090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37090 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4195,(R (R Z7752 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z869,(R Z5330 u90 90),Z869,Z869⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R u121 Z2952 121),Z6807,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,Z4487,Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),Z5435,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6148,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3323,Z6940,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z479 76),Z4953,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1312 u28 28),(R Z5557 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2284 76),(R Z6396 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3564,(R Z7156 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u77 Z682 77),Z5209,(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1590,Z5693,Z1590,Z1590⟩,⟨Z2632,Z6608,Z2632,Z2632⟩,⟨Z3783,(R Z7537 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4267 u90 90),Z7799,(R u65 Z31 65)⟩,⟨Z917,(R Z5353 u90 90),Z917,Z917⟩,⟨Z1827,Z6000,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6832,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4590 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5466,Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z6198,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R Z6969 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z4984,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,(R Z5594 u117 117),Z1379,Z1379⟩,⟨(R u126 Z2390 126),(R Z6442 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3609,Z7261,Z3609,Z3609⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5241,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1640,Z5769,Z1640,Z1640⟩,⟨(R u20 Z2670 20),Z6672,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3833,(R (R Z7595 u28 28) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4331,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z976 20),(R (R Z5383 u90 90) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,Z6044,Z1859,Z1859⟩,⟨(R u121 Z3046 121),Z6859,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4651,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6308,Z2186,Z2186⟩,⟨Z3430,Z7002,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z590 76),(R Z5021 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z5627,Z1447,Z1447⟩,⟨(R u104 Z2495 104),(R Z6496 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3658,(R Z7442 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R Z783 u12 12),Z5275,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5800 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6727,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3875,(R Z7633 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4429,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5406 u90 90),Z1047,Z1047⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R Z6094 u116 116),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3197 126),Z6890,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4928 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1223 120),Z5519,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2247,Z6354,Z2247,Z2247⟩,⟨Z3515,(R Z7093 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u77 Z638 77),(R Z5047 u117 117),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u126 Z1546 126),(R Z5668 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2582 u54 54),(R Z6548 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3732,Z7500,Z3732,Z3732⟩⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6762 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4059 u90 90),Z7714,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4215,(R (R Z7764 u28 28) u116 116),(R u1 Z13 1)⟩,⟨(R u20 Z878 20),(R Z5334 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4494,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1108,(R Z5439 u117 117),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6166,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3331,Z6948,Z3331,Z3331⟩⟩,⟨⟨Z509,Z4958,Z509,Z509⟩,⟨(R Z1363 u28 28),Z5567,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),Z6408,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3570,Z7202,Z3570,Z3570⟩⟩,⟨⟨(R u77 Z686 77),Z5216,(R u77 Z686 77),(R u77 Z686 77)⟩,⟨(R Z1602 u127 127),(R Z5703 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2639,Z6628,Z2639,Z2639⟩,⟨Z3789,(R Z7562 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,(R Z4283 u90 90),(R Z7813 u116 116),Z35⟩,⟨(R u20 Z926 20),(R Z5357 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4598 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5473 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z578 76),Z4992,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1387,Z5610,Z1387,Z1387⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6452,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3616,Z7277,Z3616,Z3616⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5249 u107 107),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1654 u128 128),(R Z5775 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2680,(R Z6710 u116 116),Z2680,Z2680⟩,⟨Z3854,(R Z7603 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4343,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R (R Z5388 u90 90) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u38 Z1877 38),Z6052,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3071,(R Z6867 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4659 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5495 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,Z6318,Z2193,Z2193⟩,⟨Z3456,Z7009,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5025 u107 107) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z5634 u117 117),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,(R (R Z7451 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z790 76),(R Z5280 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2836 63),Z6739,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3879,(R Z7643 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4439,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1070 u69 69),Z5419,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z6112,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),Z6894,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4935,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1235,Z5526,Z1235,Z1235⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5194 u90 90),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u63 Z1557 63),(R Z5674 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2596,(R Z6566 u28 28),Z2596,Z2596⟩,⟨Z3739,(R Z7510 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z840 65),(R Z5314 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z5845,Z1758,Z1758⟩,⟨(R u57 Z2935 57),Z6782,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4074,(R Z7732 u116 116),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4233,(R Z7774 u116 116),(R u1 Z18 1)⟩,⟨Z897,(R Z5342 u90 90),Z897,Z897⟩,⟨(R Z1815 u107 107),Z5982,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2960 121),Z6817,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4554 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1116,Z5446,Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R Z6957 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z518 u12 12),Z4964,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,Z5575,Z1369,Z1369⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6416,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3577,Z7220,Z3577,Z3577⟩⟩,⟨⟨Z692,Z5223,Z692,Z692⟩,⟨Z1606,(R Z5756 u107 107),Z1606,Z1606⟩,⟨(R Z2660 u116 116),(R Z6648 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,Z7579,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4299 u90 90) u117 117),(R Z7828 u116 116),(R u1 Z39 1)⟩,⟨Z961,(R (R Z5373 u90 90) u107 107),Z961,Z961⟩,⟨(R u104 Z1845 104),(R Z6024 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3021 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5477 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),(R Z6228 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3412,(R Z6982 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z582 76),Z4997,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,(R Z5617 u107 107),Z1391,Z1391⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6468,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3620,Z7398,Z3620,Z3620⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5254 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1658 u128 128),(R Z5789 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2687 u56 56),Z6716,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3861,Z7614,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R Z4386 u107 107),Z88,Z88⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5393 u90 90) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z6062 u28 28),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6879 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4679 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1187 20),Z5509,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u47 Z2200 47),Z6328,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3471,Z7021,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z598 76),Z5034,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u77 Z1485 77),Z5641,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 Z2535 121),Z6520,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z7472 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z796 76),(R Z5288 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1717 38),Z5818,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u63 Z2840 63),(R Z6746 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3883,(R Z7688 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4451,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5424,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),Z6120,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3209 126),Z6900,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,(R Z4942 u90 90),Z459,Z459⟩,⟨(R u121 Z1274 121),Z5544,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u12 12),Z6370,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3530,Z7124,Z3530,Z3530⟩⟩,⟨⟨Z652,(R (R Z5199 u90 90) u107 107),Z652,Z652⟩,⟨(R u63 Z1571 63),Z5680,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2610 u116 116),Z6577,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3762,Z7518,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R Z5319 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5864 u117 117),Z1762,Z1762⟩,⟨(R u57 Z2941 57),Z6787,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4091,(R Z7737 u28 28),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4255 u90 90),Z7783,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5346 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5992 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2964 121),(R Z6827 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4567,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1124,(R Z5450 u117 117),Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6190,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,Z6962,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z525 76),Z4972,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1375,(R Z5589 u107 107),Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z6424,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,Z7241,Z3593,Z3593⟩⟩,⟨⟨Z704,Z5233,Z704,Z704⟩,⟨(R (R Z1630 u30 30) u64 64),Z5762,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z6660,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3809,(R Z7589 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4315,(R Z7842 u116 116),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z5377 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1851 104),Z6032,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6854 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5483,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6296,Z2177,Z2177⟩,⟨Z3424,(R Z6990 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z586 76),Z5015,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,(R (R Z5621 u107 107) u117 117),Z1427,Z1427⟩,⟨Z2454,(R Z6486 u116 116),Z2454,Z2454⟩,⟨Z3647,Z7414,Z3647,Z3647⟩⟩,⟨⟨Z778,Z5270,Z778,Z778⟩,⟨(R u1 Z1672 1),(R Z5794 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6722,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,(R Z7621 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4403,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R (R Z5399 u90 90) u117 117),Z1027,Z1027⟩,⟨(R (R Z1923 u69 69) u117 117),Z6074,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6886,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4703,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,Z5514,Z1210,Z1210⟩,⟨Z2242,(R Z6344 u116 116),Z2242,Z2242⟩,⟨Z3503,(R Z7036 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u77 Z631 77),Z5040,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u126 Z1535 126),(R Z5663 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,(R Z7491 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z800,(R Z5294 u117 117),Z800,Z800⟩,⟨(R u38 Z1729 38),(R Z5824 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 Z2857 120),Z6753,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3939 u107 107),(R Z7693 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u38 Z265 38),Z4474,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1082,Z5429,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6134,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6911,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4947 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),(R Z5552 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2280,Z6378,Z2280,Z2280⟩,⟨Z3546,Z7145,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z5203 u90 90),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1581,Z5687,Z1581,Z1581⟩,⟨Z2619,(R Z6594 u116 116),Z2619,Z2619⟩,⟨Z3776,(R Z7523 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5323 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6796 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4107 u117 117),(R Z7744 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4199,(R Z7753 u28 28),(R u1 Z5 1)⟩,⟨Z873,(R (R Z5331 u90 90) u107 107),Z873,Z873⟩,⟨Z1789,Z5964,Z1789,Z1789⟩,⟨(R u121 Z2953 121),(R Z6808 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4489,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5436,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6154,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3324,(R Z6944 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z481 76),Z4954,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5562 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2285,Z6398,Z2285,Z2285⟩,⟨Z3566,(R Z7168 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u77 Z683 77),Z5210,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1591,(R Z5694 u117 117),Z1591,Z1591⟩,⟨Z2634,Z6614,Z2634,Z2634⟩,⟨Z3784,(R Z7544 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4275 u90 90),(R Z7801 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),(R (R Z5354 u90 90) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1828,Z6002,Z1828,Z1828⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6833,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4591 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5467,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z6972 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),Z4985,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1381,Z5596,Z1381,Z1381⟩,⟨(R u126 Z2393 126),(R Z6444 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R Z7263 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z5243 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R Z5770 u117 117),Z1643,Z1643⟩,⟨Z2674,(R Z6694 u116 116),Z2674,Z2674⟩,⟨Z3835,(R Z7596 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4334 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R (R Z5384 u90 90) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1862 104),Z6046,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z3048 121),(R Z6861 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5490 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,(R Z6309 u28 28),Z2187,Z2187⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z591 76),(R Z5022 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1458,Z5630,Z1458,Z1458⟩,⟨(R u104 Z2498 104),Z6498,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3661,(R Z7445 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z785 76),(R Z5277 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),(R Z5802 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6729 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,Z7637,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4431,Z141,Z141⟩,⟨Z1051,(R (R Z5408 u90 90) u117 117),Z1051,Z1051⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6098,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u126 Z3198 126),(R Z6891 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4931,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),Z5522,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,Z6356,Z2248,Z2248⟩,⟨Z3517,Z7096,Z3517,Z3517⟩⟩,⟨⟨(R u77 Z641 77),Z5049,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1547 u90 90),Z5670,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2584,(R Z6554 u28 28),Z2584,Z2584⟩,⟨Z3733,(R Z7502 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5839 u117 117),Z1752,Z1752⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6779,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z4063,(R Z7716 u116 116),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4219 u107 107),(R (R Z7768 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u20 Z879 20),(R (R Z5336 u90 90) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1797,Z5976,Z1797,Z1797⟩,⟨(R u121 Z2957 121),Z6812,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4495,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1112,Z5441,Z1112,Z1112⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6174,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3333,(R Z6949 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z514 u12 12),Z4959,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5568 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),(R Z6409 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3572,(R Z7213 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u77 Z687 77),Z5217,(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R Z1603 u127 127),(R Z5753 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2652,Z6632,Z2652,Z2652⟩,⟨Z3792,(R Z7566 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4287 u90 90),(R Z7817 u116 116),(R u1 Z36 1)⟩,⟨Z932,(R Z5358 u90 90),Z932,Z932⟩,⟨Z1838,Z6014,Z1838,Z1838⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4602 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5474 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),Z6218,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3386,Z6978,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z579 76),(R Z4993 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,Z5611,Z1388,Z1388⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z6454 u28 28),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3617,(R Z7288 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z736 71),Z5250,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u128 128),Z5777,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2681 20),(R Z6712 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3858,Z7604,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4371,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R Z5390 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z1879 38),Z6054,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3092 u64 64),Z6868,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4666,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u47 Z2194 47),Z6320,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3458,(R Z7014 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z595 76),(R Z5027 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),Z5636,(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z7459 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5281 u107 107) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),(R Z5809 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2837,Z6740,Z2837,Z2837⟩,⟨Z3880,(R Z7646 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4442,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5421,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6114,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4937 u90 90),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1239 57),(R Z5528 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z6364 u28 28),Z2256,Z2256⟩,⟨Z3525,Z7103,Z3525,Z3525⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5195 u90 90),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1558,(R Z5675 u107 107),Z1558,Z1558⟩,⟨Z2605,(R Z6568 u28 28),Z2605,Z2605⟩,⟨Z3754,(R Z7512 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R Z5315 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u102 102),(R Z5848 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2936 57),Z6784,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4082,(R Z7733 u28 28),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4235,Z7778,(R u65 Z19 65)⟩,⟨Z909,(R (R Z5343 u90 90) u107 107),Z909,Z909⟩,⟨(R Z1816 u107 107),Z5984,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),Z6818,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4555 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z5447,Z1119,Z1119⟩,⟨(R u57 Z2091 57),Z6182,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,Z6959,Z3351,Z3351⟩⟩,⟨⟨Z519,Z4966,Z519,Z519⟩,⟨Z1372,Z5579,Z1372,Z1372⟩,⟨(R u77 Z2330 77),Z6418,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3579,Z7223,Z3579,Z3579⟩⟩,⟨⟨Z693,Z5228,Z693,Z693⟩,⟨Z1614,(R (R Z5757 u107 107) u117 117),Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6650,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,Z7581,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4306 u90 90),Z7829,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5374 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,Z6026,Z1846,Z1846⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4615 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R Z5479 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),Z6230,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3413,Z6985,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z583 76),Z5000,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,(R Z5618 u107 107),Z1392,Z1392⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6470,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3642,(R Z7409 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),Z5256,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5790 u107 107),Z1659,Z1659⟩,⟨Z2731,Z6717,Z2731,Z2731⟩,⟨Z3862,(R Z7616 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5395 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6066,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6880,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4687,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u20 Z1193 20),Z5511,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u47 Z2202 47),Z6334,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3472,Z7023,Z3472,Z3472⟩⟩,⟨⟨(R u77 Z626 77),Z5036,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u77 Z1487 77),(R Z5643 u117 117),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,(R Z7484 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z797 76),Z5290,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u38 Z1723 38),(R Z5819 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 Z2842 63),Z6749,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3884,(R Z7689 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5425,Z1076,Z1076⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6124,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6904,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z460,(R (R Z4943 u90 90) u107 107),Z460,Z460⟩,⟨(R u121 Z1276 121),Z5545,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u12 12),Z6372,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3531,(R Z7126 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z663,(R Z5200 u90 90),Z663,Z663⟩,⟨(R u63 Z1572 63),Z5681,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2611,Z6580,Z2611,Z2611⟩,⟨Z3763,(R Z7520 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R Z5320 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),Z5874,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2945 57),(R Z6791 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4095,(R (R Z7739 u28 28) u116 116),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4259 u90 90),(R Z7792 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5347 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,Z5994,Z1821,Z1821⟩,⟨Z2965,(R Z6829 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z315 7),Z4571,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,Z5452,Z1125,Z1125⟩,⟨(R u121 Z2115 121),Z6192,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z6964,Z3372,Z3372⟩⟩,⟨⟨Z531,Z4977,Z531,Z531⟩,⟨Z1376,Z5591,Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z6426,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,(R Z7246 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z705,Z5237,Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5763,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6666 u116 116),Z2665,Z2665⟩,⟨Z3823,(R Z7590 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R (R Z5378 u90 90) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1853,Z6034,Z1853,Z1853⟩,⟨(R u57 Z3032 57),Z6855,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4635 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5484 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6300,Z2180,Z2180⟩,⟨Z3425,(R Z6995 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z587 76),Z5016,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R Z5623 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u47 Z2461 47),(R Z6488 u116 116),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3649,Z7416,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u12 12),Z5271,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5796 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6723,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,Z7622,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5401 u90 90),Z1032,Z1032⟩,⟨(R u38 Z1931 38),Z6078,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6887,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4715 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),Z5515,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2243,Z6348,Z2243,Z2243⟩,⟨Z3505,(R Z7051 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u77 Z632 77),Z5042,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u126 Z1536 126),Z5665,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,(R Z6536 u28 28),Z2560,Z2560⟩,⟨Z3725,Z7494,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z801 76),Z5296,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1730 38),Z5826,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u120 Z2858 120),Z6756,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3947,(R (R Z7695 u28 28) u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4478 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6136,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6915 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4948 u90 90) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1282 u90 90),(R Z5553 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2281 76),Z6380,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3548,Z7148,Z3548,Z3548⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5204 u90 90) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1582,Z5688,Z1582,Z1582⟩,⟨Z2620,(R Z6596 u116 116),Z2620,Z2620⟩,⟨Z3778,(R Z7524 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z859,(R Z5325 u90 90),Z859,Z859⟩,⟨Z1773,Z5956,Z1773,Z1773⟩,⟨(R u121 Z2949 121),Z6800,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4114,(R (R Z7746 u28 28) u116 116),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4203,(R Z7755 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z875 20),(R Z5332 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1790,Z5970,Z1790,Z1790⟩,⟨(R u121 Z2954 121),Z6809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4490,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1103,Z5437,Z1103,Z1103⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6162 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3325,Z6946,Z3325,Z3325⟩⟩,⟨⟨Z484,Z4956,Z484,Z484⟩,⟨Z1341,Z5564,Z1341,Z1341⟩,⟨(R u76 Z2286 76),Z6400,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3568,(R Z7192 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u77 Z684 77),Z5212,(R u77 Z684 77),(R u77 Z684 77)⟩,⟨Z1600,Z5696,Z1600,Z1600⟩,⟨Z2635,(R Z6622 u116 116),Z2635,Z2635⟩,⟨Z3786,(R Z7550 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4278 u90 90) u107 107),Z7802,(R u65 Z33 65)⟩,⟨(R u20 Z921 20),(R Z5355 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1832,Z6004,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6837 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4594 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5468,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),Z6202,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3382,Z6973,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),Z4986,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1384,(R Z5608 u107 107),Z1384,Z1384⟩,⟨(R Z2396 u102 102),Z6446,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3614,(R Z7270 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5245,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1646,Z5772,Z1646,Z1646⟩,⟨(R u20 Z2675 20),Z6698,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3837,Z7598,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4341,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z980 20),(R (R Z5385 u90 90) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1868 u116 116),Z6048,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3059 121),Z6863,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4655,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,(R Z6310 u28 28),Z2188,Z2188⟩,⟨Z3454,(R Z7007 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z592 76),(R Z5023 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5632,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6500,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3672,(R Z7446 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z787,(R Z5278 u107 107),Z787,Z787⟩,⟨(R u65 Z1700 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z6735,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z7639,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4434 u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1054,(R Z5410 u90 90),Z1054,Z1054⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z6100,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3199 126),Z6892,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4932,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u120 Z1228 120),(R Z5523 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,Z6358,Z2250,Z2250⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z644 77),(R Z5052 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1553,(R Z5672 u107 107),Z1553,Z1553⟩,⟨(R Z2585 u54 54),(R (R Z6562 u28 28) u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3737,Z7506,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R Z5308 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z5841,Z1753,Z1753⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6780,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z4067,Z7719,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4227,Z7769,(R u1 Z16 1)⟩,⟨Z881,(R Z5338 u90 90),Z881,Z881⟩,⟨(R Z1813 u107 107),Z5978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2958 121),Z6814,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4498 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1113,Z5444,Z1113,Z1113⟩,⟨Z2083,Z6176,Z2083,Z2083⟩,⟨Z3337,Z6953,Z3337,Z3337⟩⟩,⟨⟨(R Z515 u12 12),Z4960,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),Z5570,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3574,(R Z7217 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z690,Z5220,Z690,Z690⟩,⟨(R Z1604 u127 127),(R Z5754 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2657,Z6638,Z2657,Z2657⟩,⟨Z3799,(R Z7568 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4291 u90 90),(R Z7821 u116 116),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5359 u90 90) u117 117),Z943,Z943⟩,⟨(R Z1839 u40 40),Z6016,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6841 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4603 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5475 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6220,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3388,(R Z6980 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),Z4995,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6460,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3618,Z7289,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z739 71),Z5252,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),Z5781,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2682 20),Z6713,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3859,(R Z7610 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4374,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z989 20),(R Z5391 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R (R Z3093 u28 28) u64 64),Z6870,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4667,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5501,Z1182,Z1182⟩,⟨(R u47 Z2196 47),Z6324,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z596 76),Z5029,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u77 Z1476 77),Z5638,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3679,Z7461,Z3679,Z3679⟩⟩,⟨⟨Z794,(R Z5283 u107 107),Z794,Z794⟩,⟨Z1706,(R (R Z5812 u107 107) u117 117),Z1706,Z1706⟩,⟨Z2838,Z6741,Z2838,Z2838⟩,⟨Z3881,(R Z7665 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4443,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5422 u107 107),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6116,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),Z6897,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R Z4938 u90 90),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5530,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6366,Z2259,Z2259⟩,⟨Z3527,(R Z7105 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5196 u90 90),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u63 Z1560 63),(R (R Z5676 u107 107) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2607 u116 116),Z6570,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,Z7515,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R Z5317 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u102 102),Z5855,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2939 57),Z6785,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4086 u107 107),(R Z7734 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),(R Z7780 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5344 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z5988,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4562,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1121,Z5448,Z1121,Z1121⟩,⟨(R u57 Z2093 57),Z6184,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3353,Z6960,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z520 76),Z4967,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1373,(R Z5582 u117 117),Z1373,Z1373⟩,⟨(R u77 Z2339 77),Z6420,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3589,(R Z7225 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z695,Z5229,Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5759 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z6652,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,(R Z7586 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4307 u90 90),(R Z7832 u116 116),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z5375 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z6028,Z1848,Z1848⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6849,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z334,Z4623,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5481,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6232,Z2164,Z2164⟩,⟨Z3415,Z6986,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z584 76),(R Z5012 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,(R Z5619 u107 107),Z1393,Z1393⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6472,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3644,Z7412,Z3644,Z3644⟩⟩,⟨⟨Z758,(R Z5268 u107 107),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5791 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6718,Z2735,Z2735⟩,⟨Z3863,Z7617,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4394,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5397 u90 90),Z1023,Z1023⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6068,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6883 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4694 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R Z5512 u107 107),Z1196,Z1196⟩,⟨Z2204,Z6336,Z2204,Z2204⟩,⟨Z3500,Z7026,Z3500,Z3500⟩⟩,⟨⟨(R u77 Z628 77),Z5037,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1495,Z5645,Z1495,Z1495⟩,⟨(R u121 Z2542 121),(R Z6528 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z7488 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z798,Z5292,Z798,Z798⟩,⟨(R u38 Z1724 38),Z5821,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u63 Z2843 63),Z6750,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3886,(R Z7690 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z247,(R Z4455 u117 117),Z247,Z247⟩,⟨Z1077,Z5426,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6126,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6905,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4945 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5547 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u12 12),Z6374,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3533,(R (R Z7135 u28 28) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R Z5201 u90 90),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1574,Z5682,Z1574,Z1574⟩,⟨(R Z2612 u116 116),Z6586,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3773,Z7521,Z3773,Z3773⟩⟩,⟨⟨(R u65 Z853 65),(R Z5321 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u102 102),Z5898,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2946 57),Z6793,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4099,(R Z7740 u28 28),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4263 u90 90),(R Z7796 u116 116),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z5348 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6830,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,(R Z5464 u107 107),Z1126,Z1126⟩,⟨(R u121 Z2117 121),(R Z6194 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),(R Z4982 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1377,Z5592,Z1377,Z1377⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,(R (R Z7255 u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),Z5239,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5766,Z1637,Z1637⟩,⟨Z2668,(R Z6668 u116 116),Z2668,Z2668⟩,⟨Z3825,(R Z7591 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),(R Z5380 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1855 104),Z6036,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z3033 57),Z6856,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4643,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z6304,Z2183,Z2183⟩,⟨Z3427,(R Z6997 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z588 76),(R Z5017 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),Z5625,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6492,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3651,(R Z7421 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z780 u12 12),Z5272,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5797 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6724,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3873,(R Z7628 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5403 u90 90),Z1044,Z1044⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),Z6080,(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6888,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),Z5516,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,Z6350,Z2244,Z2244⟩,⟨Z3509,(R Z7080 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u77 Z635 77),(R Z5043 u117 117),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u126 Z1541 126),Z5666,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩,⟨Z3727,Z7495,Z3727,Z3727⟩⟩,⟨⟨(R u76 Z803 76),Z5298,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1740,Z5830,Z1740,Z1740⟩,⟨(R (R Z2877 u117 117) u127 127),Z6757,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4055,Z7701,Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z268,Z4482,Z268,Z268⟩,⟨(R Z1097 u30 30),Z5433,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),Z6138,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z6916,Z3318,Z3318⟩⟩,⟨⟨Z473,(R Z4950 u90 90),Z473,Z473⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5554 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2282,Z6386,Z2282,Z2282⟩,⟨Z3550,(R Z7150 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u77 Z679 77),(R Z5206 u90 90),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1584,(R Z5689 u117 117),Z1584,Z1584⟩,⟨Z2623,Z6600,Z2623,Z2623⟩,⟨Z3780,(R Z7527 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z864,(R Z5327 u90 90),Z864,Z864⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨(R u121 Z2950 121),(R Z6804 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4115,(R Z7748 u28 28),Z4115,Z4115⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4206,(R (R Z7757 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R Z5333 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1791,Z5972,Z1791,Z1791⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4491,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1105,Z5438,Z1105,Z1105⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6164 u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3326,Z6947,Z3326,Z3326⟩⟩,⟨⟨(R Z491 u90 90),(R Z4957 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,Z5566,Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6404,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3569,(R Z7200 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u77 Z685 77),(R Z5213 u107 107),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R Z1601 u127 127),Z5700,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2637,Z6626,Z2637,Z2637⟩,⟨Z3787,(R Z7555 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4279 u90 90) u107 107),(R Z7806 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z924 20),(R Z5356 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6838,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4595 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5471,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨Z3384,Z6975,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z577 76),Z4989,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1386,Z5609,Z1386,Z1386⟩,⟨(R u47 Z2402 47),Z6448,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3615,(R Z7276 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5248,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1649,Z5774,Z1649,Z1649⟩,⟨(R u20 Z2676 20),Z6700,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3840,Z7601,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R (R Z3069 u107 107) u127 127),Z6865,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4658 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2191,Z6316,Z2191,Z2191⟩,⟨Z3455,Z7008,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z593 76),(R Z5024 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z5633,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3674,(R Z7447 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z788,(R Z5279 u107 107),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5805 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6737,Z2825,Z2825⟩,⟨Z3878,(R Z7641 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4435 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1060,(R (R Z5413 u90 90) u117 117),Z1060,Z1060⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨(R u126 Z3204 126),Z6893,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4933 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),Z5525,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z6360,Z2253,Z2253⟩,⟨Z3521,Z7098,Z3521,Z3521⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5193 u90 90),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1554,(R Z5673 u107 107),Z1554,Z1554⟩,⟨(R Z2586 u54 54),(R (R Z6564 u28 28) u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3738,Z7508,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z823 1),(R Z5313 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5843 u117 117),Z1754,Z1754⟩,⟨(R u57 Z2933 57),Z6781,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4071,(R Z7728 u116 116),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4231,Z7772,(R u1 Z17 1)⟩,⟨Z882,(R Z5340 u90 90),Z882,Z882⟩,⟨Z1814,Z5980,Z1814,Z1814⟩,⟨(R u121 Z2959 121),(R Z6816 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4506,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5445 u107 107),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6178,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,Z6955,Z3339,Z3339⟩⟩,⟨⟨(R Z517 u12 12),Z4961,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1368,(R Z5573 u117 117),Z1368,Z1368⟩,⟨(R u47 Z2306 47),(R Z6412 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3575,Z7218,Z3575,Z3575⟩⟩,⟨⟨Z691,Z5222,Z691,Z691⟩,⟨(R Z1605 u127 127),(R Z5755 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2658,(R Z6646 u116 116),Z2658,Z2658⟩,⟨Z3801,(R Z7578 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4295 u90 90),Z7822,(R u1 Z38 1)⟩,⟨Z958,(R Z5361 u90 90),Z958,Z958⟩,⟨(R Z1843 u40 40),(R Z6022 u116 116),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z3020 57),(R Z6844 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4607 u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5476 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,(R Z6226 u116 116),Z2160,Z2160⟩,⟨Z3390,Z6981,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z581 76),Z4996,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1390,Z5615,Z1390,Z1390⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6462,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3619,(R Z7292 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5253,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1657 u128 128),(R Z5784 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u20 Z2686 20),Z6714,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3860,Z7612,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z87,Z4382,Z87,Z87⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5392 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1897,Z6060,Z1897,Z1897⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6872 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4675,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1184,(R Z5504 u117 117),Z1184,Z1184⟩,⟨Z2198,Z6326,Z2198,Z2198⟩,⟨Z3470,(R Z7020 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z597 76),Z5030,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u77 Z1481 77),(R Z5639 u117 117),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2530,Z6518,Z2530,Z2530⟩,⟨Z3707,(R Z7466 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z795 76),Z5285,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R u63 Z2839 63),Z6744,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3882,(R Z7671 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4447,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5423,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6118,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3208 126),(R Z6899 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z450,(R Z4940 u90 90),Z450,Z450⟩,⟨(R u57 Z1248 57),Z5543,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2263,Z6368,Z2263,Z2263⟩,⟨Z3528,Z7121,Z3528,Z3528⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5198 u90 90),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u63 Z1566 63),(R Z5678 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2608 u116 116),Z6576,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3757,Z7516,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5318 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u102 102),(R Z5858 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2940 57),Z6786,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4087 u107 107),(R Z7735 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,Z7781,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5345 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R Z5990 u28 28),Z1818,Z1818⟩,⟨(R u121 Z2963 121),Z6823,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4566,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,Z5449,Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z522 76),Z4971,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1374,Z5588,Z1374,Z1374⟩,⟨(R Z2342 u111 111),Z6422,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3591,Z7240,Z3591,Z3591⟩⟩,⟨⟨Z696,(R Z5231 u117 117),Z696,Z696⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5761,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6658,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,(R Z7588 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,Z7839,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5376 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1849 104),Z6030,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6852,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4627,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5482,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,Z6294,Z2173,Z2173⟩,⟨Z3422,Z6988,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z585 76),Z5014,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),(R Z5620 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u47 Z2423 47),Z6478,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3645,(R Z7413 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z774,Z5269,Z774,Z774⟩,⟨(R u1 Z1666 1),(R (R Z5792 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,Z6720,Z2738,Z2738⟩,⟨Z3864,Z7619,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4399,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1024,(R Z5398 u90 90),Z1024,Z1024⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6070,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R Z3120 u128 128),Z6884,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,(R Z4695 u117 117),Z387,Z387⟩,⟨(R Z1206 u56 56),Z5513,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u47 Z2207 47),(R Z6342 u116 116),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3501,(R Z7032 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u77 Z629 77),(R Z5038 u117 117),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u126 Z1530 126),(R Z5648 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7490,Z3713,Z3713⟩⟩,⟨⟨Z799,Z5293,Z799,Z799⟩,⟨Z1726,Z5823,Z1726,Z1726⟩,⟨(R Z2848 u56 56),Z6751,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3935,(R Z7691 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨Z261,Z4463,Z261,Z261⟩,⟨Z1079,(R Z5427 u117 117),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6130 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6909,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4946 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2279,Z6376,Z2279,Z2279⟩,⟨Z3534,(R Z7143 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R Z5202 u90 90),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1580,Z5685,Z1580,Z1580⟩,⟨Z2613,Z6588,Z2613,Z2613⟩,⟨Z3775,(R Z7522 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z854 65),(R Z5322 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5918,Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4103,(R Z7741 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4266 u90 90),Z7797,(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5350 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1826,Z5998,Z1826,Z1826⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6831,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4583,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5465,Z1127,Z1127⟩,⟨(R u121 Z2119 121),(R Z6196 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z6967,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),Z4983,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,Z5593,Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z6434,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),Z5240,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,Z5768,Z1638,Z1638⟩,⟨Z2669,Z6670,Z2669,Z2669⟩,⟨Z3830,(R Z7593 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z974 20),(R (R Z5382 u90 90) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1857 104),Z6042,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3034 57),Z6857,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4650,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z6306,Z2185,Z2185⟩,⟨Z3428,(R (R Z6999 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z589 76),Z5019,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5626,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2491 104),(R Z6494 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3656,Z7435,Z3656,Z3656⟩⟩,⟨⟨Z782,(R Z5273 u117 117),Z782,Z782⟩,⟨(R u65 Z1694 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6725,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3874,(R Z7632 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5404 u90 90) u117 117),Z1046,Z1046⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z6086,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6889,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4927,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1222,(R Z5517 u117 117),Z1222,Z1222⟩,⟨Z2245,Z6352,Z2245,Z2245⟩,⟨Z3512,Z7086,Z3512,Z3512⟩⟩,⟨⟨(R u77 Z637 77),Z5045,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u126 Z1542 126),Z5667,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2581 u54 54),(R Z6542 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3729,(R Z7499 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z808,(R Z5299 u117 117),Z808,Z808⟩,⟨Z1741,(R Z5833 u117 117),Z1741,Z1741⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6760,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z4058 u90 90),(R Z7703 u116 116),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z287,Z4486,Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5434 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6146,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z6939,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z477 76),Z4952,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5555 u107 107) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2283 76),(R Z6394 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3563,Z7154,Z3563,Z3563⟩⟩,⟨⟨(R u77 Z680 77),Z5208,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1585,Z5691,Z1585,Z1585⟩,⟨Z2626,Z6602,Z2626,Z2626⟩,⟨Z3782,(R (R Z7529 u28 28) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u20 Z866 20),(R Z5328 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1787,Z5960,Z1787,Z1787⟩,⟨(R u121 Z2951 121),Z6805,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4191 u90 90),(R Z7750 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37090 ok37090)
