import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223211592) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 954863182601158710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 101166210834470) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 1071978767172091926) (lf 2007261) (lf 2007261))) (node (node (lf 352267) (lf 136348770959466) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 1035933474525855808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 882795696045457416) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 130854233079918) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 9150620974244193681436) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1117009263874359380) (lf 12953559213) (lf 12953559213)) (node (lf 1603340847750594628) (lf 7969669056758351577100) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3359067) (lf 891817192172601406) (lf 3359067) (lf 3359067))) (node (node (lf 121506572230805) (lf 136347495776296) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 1103473177297993736) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 122055723057172) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064075))) (node (node (node (lf 1597573) (lf 1008922873824018516) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 100064014581814) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 134705074126910) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 14899511328) (lf 3318163) (lf 3318163))) (node (node (lf 774704907278172292) (lf 7822239228152575868956) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 1035937872303800392) (lf 1466515) (lf 1466515)) (node (lf 16711885001) (lf 7674638242969750470664) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 828755801064947750) (lf 3178801) (lf 3178801))) (node (node (lf 10537312389) (lf 1008906378532012072) (lf 10537312389) (lf 10537312389)) (node (lf 35738356162593) (lf 125352782102614) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 891802895568650252) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 1071971072872398928) (lf 3457381) (lf 3457381))) (node (node (lf 4228112407) (lf 900814489246040108) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1103489670241091596) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 7305793440084505690132) (lf 811091) (lf 811091)) (lf 85769020735499))) (node (node (node (lf 4630683653) (lf 136348502523990) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 900825484362317888) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 5460866824533992112136) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 891817184522125344) (lf 3260685) (lf 3260685))) (node (node (lf 1433735) (lf 900805693153017884) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 9150611991234194735176) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966964382) (lf 999906878543134728) (lf 14966964382) (lf 14966964382)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 1026930672914726952) (lf 12416376981) (lf 12416376981)) (node (lf 6644359235) (lf 1117019159478976602) (lf 6644359235) (lf 6644359235)) (node (lf 2040039) (lf 936849886958714892) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 8781541999571487998020) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 1026915279752085548) (lf 3422871587) (lf 3422871587)) (node (lf 13490512009) (lf 134705073782804) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 972859988789952534) (lf 2007269) (lf 2007269)) (lf 94565113888775))) (node (node (node (lf 581639) (lf 1026943867054456843) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 105560230510656) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 738672811387830280) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 909818395200405542) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 85770363387932) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 1035944469373599828) (lf 16711622839) (lf 16711622839)) (node (lf 123709823844560) (lf 6124985642184786214924) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490125) (lf 909828291610361904) (lf 3490125) (lf 3490125))) (node (node (lf 10404098780955983101962) (lf 136347495612456) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042054213) (lf 9150621013826612281444) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 999917873928011788) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 999913480042184778) (lf 3375485) (lf 3375485))) (node (node (lf 125355399856260) (lf 94566456573996) (lf 125355399856260) (lf 125355399856260)) (node (lf 13624688778) (lf 134704670638112) (lf 13624688778) (lf 13624688778)) (node (lf 136356019617974) (lf 891813891356016662) (lf 136356019617974) (lf 136356019617974)) (lf 900825487650652224)))) (node (node (node (node (lf 548869) (lf 1026930675263766600) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 9150539923744552026166) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 134702523826218) (lf 7449731143) (lf 7449731143)) (node (lf 1810621) (lf 891797393312579610) (lf 1810621) (lf 1810621))) (node (node (lf 1400971) (lf 900805692213231644) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 1116998269160849472) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 972867688593031176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408169) (lf 972885282658123844) (lf 3408169) (lf 3408169))) (node (node (lf 14161207443) (lf 1116978477951549468) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 125351037190230) (lf 69823350956087) (lf 69823350956087)) (node (lf 195720318328900) (lf 7305604284502109274124) (lf 195720318328900) (lf 195720318328900)) (node (lf 3490139) (lf 936856486981271620) (lf 3490139) (lf 3490139))) (node (node (lf 846763051944411276) (lf 819749695953223724) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040730801) (lf 882795696850763796) (lf 16040730801) (lf 16040730801)) (lf 126452897726475))) (node (node (node (lf 1204363) (lf 116555346771979) (lf 1204363) (lf 1204363)) (node (lf 1351139265060642858) (lf 9150593966940080570422) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 123709085573321) (lf 1103500669115629636) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 936839987327189024) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 8412535038512355262492) (lf 647199) (lf 647199)) (node (lf 2523156) (lf 1008916274136957000) (lf 2523156) (lf 2523156)) (node (lf 1558312547387064346) (lf 936849886690279432) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 100064014286888) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 136347495776342) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 828753600296828940) (lf 15504007367) (lf 15504007367)) (node (lf 3408231) (lf 7674728344649111994430) (lf 3408231) (lf 3408231))) (node (node (lf 12819095703) (lf 9150485875051465343020) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 1103496267310956556) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023669) (lf 999906879348441108) (lf 2023669) (lf 2023669)) (lf 85770967695388))) (node (node (node (lf 13221568645) (lf 123151745499147) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 900825485704495168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 116562394103954) (lf 7305541231908302716936) (lf 116562394103954) (lf 116562394103954)) (node (lf 3244303) (lf 972885277557686304) (lf 3244303) (lf 3244303))) (node (node (lf 1695919) (lf 954848888681562140) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 1117002666804592712) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556769312) (lf 7969885227341442498568) (lf 193520556769312) (lf 193520556769312)) (node (lf 3547567) (lf 8781541983078813581350) (lf 3547567) (lf 3547567))) (node (node (lf 14564139159) (lf 109959619084328) (lf 14564139159) (lf 14564139159)) (node (lf 14161584323) (lf 136347898544218) (lf 14161584323) (lf 14161584323)) (node (lf 1876169) (lf 7969849200743446724620) (lf 1876169) (lf 1876169)) (node (lf 3473779) (lf 999917877686108228) (lf 3473779) (lf 3473779))) (node (node (lf 12013838499) (lf 94566456442924) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 134702523662358) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147495) (lf 101166076837910) (lf 8121147495) (lf 8121147495)) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 1117015860944044043) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1026926274868363328) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 7674521149379438624776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277083) (lf 101166882258992) (lf 3277083) (lf 3277083))) (node (node (lf 14026940553) (lf 85769021243420) (lf 14026940553) (lf 14026940553)) (node (lf 12684976283) (lf 8412724220483030745172) (lf 12684976283) (lf 12684976283)) (node (lf 6778806339) (lf 7010429357724455305228) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 7674728336952530599984) (lf 3342673) (lf 3342673))) (node (node (lf 10671579283) (lf 136347495645224) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 1117018060370149476) (lf 125908377215173) (lf 125908377215173)) (node (lf 893029) (lf 738675011216424980) (lf 893029) (lf 893029)) (lf 3473789)) (node (node (lf 56627600613411) (lf 8265006136212335362102) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436432397) (lf 134701986906160) (lf 5436432397) (lf 5436432397)) (node (lf 206716307161176) (lf 7305793441184017317910) (lf 206716307161176) (lf 206716307161176)) (lf 105558888153099)))) (node (node (node (node (lf 286739) (lf 109960491778120) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1035927976699150390) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1103500667773452336) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884832141374) (lf 999890387076431898) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 80999653353768227677749252) (lf 1035913683047612444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8412670170690432434248) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 7231871349203642138632) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 936857585150722118) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 1026915279751708712) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 8456454230) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15906676901) (lf 90169348980748) (lf 15906676901) (lf 15906676901)) (node (lf 3408225) (lf 972886383511928902) (lf 3408225) (lf 3408225))) (node (node (lf 8117414155484147122316) (lf 819749697295401004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035937878814244998) (lf 134705073684488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857723101360) (lf 828753600833699860) (lf 130857723101360) (lf 130857723101360)) (lf 774704906874748956))) (node (node (node (lf 1597587) (lf 116556688949259) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1026920779055136822) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 134705074192454) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 101166881308704) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 819740902544556060) (lf 1187975) (lf 1187975)) (node (lf 65424633159703) (lf 109959619231816) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 7231979435594699227144) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869))) (node (node (lf 10256777031044682629126) (lf 1008911876090232872) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 869299194305118384) (lf 123152416637018) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 999890386136907788) (lf 16040911015) (lf 16040911015)) (node (lf 3391851) (lf 999907981678657598) (lf 3391851) (lf 3391851))) (node (node (lf 53330676293663) (lf 8486457131592242069548) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455614661) (lf 134700106776596) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023651) (lf 7674755343157132083220) (lf 2023651) (lf 2023651)) (lf 9060401192))) (node (node (node (lf 11074183301) (lf 9060565082) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 8412670166292385923136) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 5682263782215928414216) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178773) (lf 1071965570347876384) (lf 3178773) (lf 3178773))) (node (node (lf 2214731789) (lf 954848890023739420) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1008922871206690900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212121) (lf 999913475612999688) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227975) (lf 1071978768245833766) (lf 3227975) (lf 3227975))) (node (node (lf 14564139145) (lf 1026937269984591912) (lf 14564139145) (lf 14564139145)) (node (lf 15235342531) (lf 1026943868799320160) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 7453376395475658784780) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408249) (lf 999910181238816838) (lf 3408249) (lf 3408249))) (node (node (lf 15235080355) (lf 1008900882987483180) (lf 15235080355) (lf 15235080355)) (node (lf 14564270217) (lf 134705073799190) (lf 14564270217) (lf 14564270217)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663)) (lf 100064618528822))) (node (node (node (lf 9740205138888510980100) (lf 1117018060974129252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 105561572720704) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 7674539163777948139528) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 936845490522816560) (lf 3490077) (lf 3490077))) (node (node (lf 1543675923) (lf 1008892085552283676) (lf 1543675923) (lf 1543675923)) (node (lf 104466222563498) (lf 1008922873220038740) (lf 104466222563498) (lf 104466222563498)) (node (lf 6913024035) (lf 7674512144379207122956) (lf 6913024035) (lf 6913024035)) (node (lf 3473749) (lf 7969885249331675054128) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236557) (lf 1117015860944044072) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 136347898544234) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941677) (lf 7674539170375017906196) (lf 1941677) (lf 1941677)) (lf 3383707)) (node (node (lf 56628540203047) (lf 900819986804178998) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383245) (lf 134703329083460) (lf 5436383245) (lf 5436383245)) (node (lf 16711884985) (lf 999906879482658838) (lf 16711884985) (lf 16711884985)) (lf 1026926274868150283)))) (node (node (node (node (lf 1106053) (lf 116557292945492) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1026920777310224438) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 134703731900490) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 8781541976481743814682) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499315) (lf 954873080621727816) (lf 1499315) (lf 1499315)) (node (lf 16711885013) (lf 7231889363602151653384) (lf 16711885013) (lf 16711885013)) (node (lf 3375405) (lf 972891879727890512) (lf 3375405) (lf 3375405))) (node (node (lf 10182981046450943836164) (lf 94566456066088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819292335) (lf 123153758814294) (lf 12819292335) (lf 12819292335)) (node (lf 61029808365639) (lf 936825693675978764) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539297) (lf 122059348181066) (lf 3539297) (lf 3539297))) (node (node (lf 2214846487) (lf 864785692495446060) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 134699569905676) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 7305703368091958116372) (lf 974899) (lf 974899)) (lf 85770967367708))) (node (node (node (lf 872488965) (lf 125353386082390) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 1116992771199942710) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 134705074274384) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 107764488110112) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 8486367050803601473564) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 9150593976835685220424) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269275294) (lf 7305793433487435923464) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473719) (lf 7305793449980110340134) (lf 3473719) (lf 3473719))) (node (node (lf 12282159251) (lf 954873077803057192) (lf 12282159251) (lf 12282159251)) (node (lf 106115490054320) (lf 125351439925338) (lf 106115490054320) (lf 106115490054320)) (node (lf 131407143297191) (lf 7969786150348663422988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 7453376426261984362564) (lf 3244399) (lf 3244399))) (node (node (lf 10625756950164884652048) (lf 1026915279752052780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119311039013063) (lf 1103489670777962516) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859763) (lf 7305604289999667413014) (lf 1859763) (lf 1859763)) (lf 9060728872))) (node (node (node (lf 1105927) (lf 136348770959450) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 954868682575216704) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 7231790284410349322248) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211543) (lf 792724804888559654) (lf 3211543) (lf 3211543))) (node (node (lf 5435957257) (lf 1008892084881113116) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 1117009263874195540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1013431976714764496) (lf 5534689831825006821388) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408201) (lf 7674737340853250474026) (lf 3408201) (lf 3408201))) (node (node (lf 972878684649324680) (lf 116556688949288) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1613893) (lf 1117015860944126048) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609002) (lf 7674755338759085572108) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506553) (lf 8781587036667273412678) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565637) (lf 1026915281496997932) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181393995) (lf 12349038624) (lf 7181393995) (lf 7181393995)) (node (lf 7986667575) (lf 7969786155846221561878) (lf 7986667575) (lf 7986667575)) (lf 1008906378532012043))) (node (node (node (lf 13490069641) (lf 126450951569419) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 936823494652723208) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 108864000524358) (lf 3244321) (lf 3244321))) (node (node (lf 1812127763) (lf 1026906484061798428) (lf 1812127763) (lf 1812127763)) (node (lf 104465551409306) (lf 1026937271729553492) (lf 104465551409306) (lf 104465551409306)) (node (lf 15369789603) (lf 7231799293808627335180) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 999917876343930928) (lf 3408215) (lf 3408215))) (node (node (lf 1279038238836817932) (lf 1117018059967332392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 882786895388737556) (lf 69826438291535) (lf 69826438291535)) (lf 3506559)) (node (node (lf 88859811120685952352403462) (lf 900819988146356278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495254454881517580) (lf 134704671260760) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1007707) (lf 8781541974282720559126) (lf 1007707) (lf 1007707)) (lf 1116998269764829248))))) (node (node (node (node (node (lf 90117) (lf 109957203165195) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 8412670160794827784246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 1103490771497566246) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 90170288504858) (lf 2007229) (lf 2007229))) (node (node (lf 614411) (lf 8456585227) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 9150620994035402981440) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426882121) (lf 891802895300214792) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 891817190830424126) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 1035913684658733084) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 116556689129556) (lf 12953559197) (lf 12953559197)) (node (lf 195720318328930) (lf 738675010679554060) (lf 195720318328930) (lf 195720318328930)) (node (lf 3391835) (lf 909831590682116158) (lf 3391835) (lf 3391835))) (node (node (lf 103914386186381) (lf 8456585256) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687883331) (lf 1103475376321282056) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958125) (lf 747687708029403156) (lf 1958125) (lf 1958125)) (lf 116557292929035))) (node (node (node (lf 1204359) (lf 1026937272333533268) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 8412724203990356328502) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 1103490773510832196) (lf 5436465225) (lf 5436465225)) (node (lf 3350935) (lf 101166210138144) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 819740899860201500) (lf 253969) (lf 253969)) (node (lf 2523186) (lf 109958277021768) (lf 2523186) (lf 2523186)) (node (lf 1117015867454554312) (lf 855785093397463048) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 14295474325) (lf 1026920777309929512) (lf 14295474325) (lf 14295474325)) (node (lf 175926223028272) (lf 126450951569494) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 909817294078165004) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 122060287705176) (lf 3506533) (lf 3506533))) (node (node (lf 10671579287) (lf 8265042159511796252716) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 1103490769752735756) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 7453367392674450538516) (lf 811059) (lf 811059)) (lf 1116978478555529244))) (node (node (node (lf 9463472261) (lf 136348770959446) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 900825484630753344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 5682227753418909384712) (lf 5839151123) (lf 5839151123)) (node (lf 3293453) (lf 936853181466918944) (lf 3293453) (lf 3293453))) (node (node (lf 1695879) (lf 900805694495195164) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 1026930674659786824) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 8781532959386884407304) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7674737338654227218470) (lf 3408193) (lf 3408193))) (node (node (lf 14563860629) (lf 1035937872303685672) (lf 14563860629) (lf 14563860629)) (node (lf 97322144410151951708749891) (lf 126452293746778) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892553) (lf 972878683977744396) (lf 1892553) (lf 1892553)) (node (lf 3359091) (lf 7969930296323065118788) (lf 3359091) (lf 3359091))) (node (node (lf 6644097059) (lf 1035922479141044268) (lf 6644097059) (lf 6644097059)) (node (lf 119311039013061) (lf 134700240994326) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007253) (lf 122055857274902) (lf 2007253) (lf 2007253)) (lf 94565113888779))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 1116998268757917760) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 828744803935240200) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162395) (lf 936839992964677670) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 1008892084881145884) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 116555346821204) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 972878686393663536) (lf 3178833) (lf 3178833))) (node (node (lf 85232590831888008332066826) (lf 8456421416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778691653) (lf 1035953267077333092) (lf 6778691653) (lf 6778691653)) (node (lf 7315742821) (lf 1071978766501003276) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 999917878088761418) (lf 3391869) (lf 3391869))) (node (node (lf 1026915284114751620) (lf 1116987274044571692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 16443490336) (lf 113263322349706) (lf 113263322349706)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929)) (lf 954868679756480519)))) (node (node (node (node (lf 155659) (lf 1026930672914726923) (lf 155659) (lf 155659)) (node (lf 162730942472230) (lf 954863185017077814) (lf 162730942472230) (lf 162730942472230)) (node (lf 14027448523) (lf 1103500667370799146) (lf 14027448523) (lf 14027448523)) (node (lf 134156258083004) (lf 936833390257373210) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1663115) (lf 954848888546983964) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 954873077937373256) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 122056797650952) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 122058945364036) (lf 3457321) (lf 3457321))) (node (node (lf 12013756563) (lf 819749693805658152) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956079) (lf 126450683035734) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789637) (lf 7453178237092054122508) (lf 15369789637) (lf 15369789637)) (node (lf 3539291) (lf 972885284000301124) (lf 3539291) (lf 3539291))) (node (node (lf 990878240020267148) (lf 819749696221659180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 1103492968507588616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941713) (lf 891802896105521172) (lf 1941713) (lf 1941713)) (lf 136348502523915))) (node (node (node (lf 1335435) (lf 1117009264881107028) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 1008906380545622070) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448521) (lf 134705074176068) (lf 14027448521) (lf 14027448521)) (node (lf 3547567) (lf 972868784883023904) (lf 3547567) (lf 3547567))) (node (node (lf 647215) (lf 8486322014807327686684) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 1026930672914874440) (lf 1499191) (lf 1499191)) (node (lf 1558312547386998810) (lf 972878683709308936) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3424565) (lf 891813892429758502) (lf 3424565) (lf 3424565))) (node (node (lf 47832446984211) (lf 900825483422728232) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115691421881) (lf 8456585302) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 7305658327697637818380) (lf 15504007335) (lf 15504007335)) (node (lf 3424615) (lf 7969876249829001691198) (lf 3424615) (lf 3424615))) (node (node (lf 14966579351) (lf 954857684774584364) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 1103500665357533196) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 7674737328758622568468) (lf 2007267) (lf 2007267)) (lf 85770362912779))) (node (node (node (lf 10000375941) (lf 125351037190155) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 9150485886046581620800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 936857579513495584) (lf 3260687) (lf 3260687))) (node (node (lf 7600842271574581133446) (lf 8265096193911231774748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 109959619362888) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556703776) (lf 999907978054778888) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457347) (lf 7969930279830390702118) (lf 3457347) (lf 3457347))) (node (node (lf 12416360585) (lf 116554004594728) (lf 12416360585) (lf 12416360585)) (node (lf 15235326147) (lf 8486529217773582450784) (lf 15235326147) (lf 15235326147)) (node (lf 2040009) (lf 7305793435686459179020) (lf 2040009) (lf 2040009)) (node (lf 3506547) (lf 8781623064364780814404) (lf 3506547) (lf 3506547))) (node (node (lf 15235063971) (lf 8412724198492798189612) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1103490770423824406) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 936838892513525782) (lf 8121147479) (lf 8121147479)) (lf 864791193073483830))) (node (node (node (lf 1122313) (lf 123153758814219) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 1035933474257322048) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 999881589775319048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375389) (lf 882802294994272304) (lf 3375389) (lf 3375389))) (node (node (lf 14027202705) (lf 1116978477548650524) (lf 14027202705) (lf 14027202705)) (node (lf 12819259563) (lf 8486511196778003169364) (lf 12819259563) (lf 12819259563)) (node (lf 6778806307) (lf 7231790286609372577804) (lf 6778806307) (lf 6778806307)) (node (lf 3375445) (lf 7969876242132420296752) (lf 3375445) (lf 3375445))) (node (node (lf 711654513434574986) (lf 8456454184) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 1117019159479009382) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693613) (lf 828747003763834900) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 30239724216359) (lf 8412580088802280210486) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315480645) (lf 16443179172) (lf 7315480645) (lf 7315480645)) (node (lf 25233924184) (lf 7453367393773962166294) (lf 25233924184) (lf 25233924184)) (lf 105559156588555)))) (node (node (node (node (lf 548883) (lf 1117002667811340360) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 100062672371766) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 134705074012208) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884832075838) (lf 7305793443383040573466) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 86321394720901) (lf 1116978477548240924) (lf 86321394720901) (lf 86321394720901)) (node (lf 450611) (lf 8486457146985404858440) (lf 450611) (lf 450611)) (node (lf 15101272277) (lf 7305658325498614562824) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 972886382169751622) (lf 3244331) (lf 3244331))) (node (node (lf 5704425491) (lf 1035922479140667432) (lf 5704425491) (lf 5704425491)) (node (lf 12953575607) (lf 1026943867054456918) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 101164465258508) (lf 15369543845) (lf 15369543845)) (node (lf 3440993) (lf 122059079745606) (lf 3440993) (lf 3440993))) (node (node (lf 990895282651824268) (lf 9150404810258172526636) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177416278150) (lf 1103512759717183496) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007735) (lf 7305658332095684329492) (lf 1007735) (lf 1007735)) (lf 819740903148535836))) (node (node (node (lf 1597603) (lf 6040502283) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1035927976967716918) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 1103496271471706186) (lf 14027399313) (lf 14027399313)) (node (lf 3227913) (lf 882802288551657504) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 7379562406379015110684) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 8412724213885960978504) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 7305766411889671651336) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 122058140074022) (lf 3359031) (lf 3359031))) (node (node (lf 10256777044239291965446) (lf 1026926274868150312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115624304824) (lf 1117015860944044122) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 7305676342096147333132) (lf 16577781959) (lf 16577781959)) (node (lf 3441003) (lf 7969930293024530235454) (lf 3441003) (lf 3441003))) (node (node (lf 53330676293661) (lf 954857686116761644) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 134701181468692) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023635) (lf 7969930269934786052116) (lf 2023635) (lf 2023635)) (lf 123154362794024))) (node (node (node (lf 13221666949) (lf 7114276875) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8486457142587358347328) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 666607513789169672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195157) (lf 972891874627551264) (lf 3195157) (lf 3195157))) (node (node (lf 3288473613) (lf 9150539909450900865052) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1026937269984608340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025212113) (lf 8781587002582412951560) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 7305703380186586021930) (lf 3260743) (lf 3260743))) (node (node (lf 101165137297544) (lf 1035944469373550632) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161633475) (lf 1035951066711900256) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7674737324360576057356) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 8781560015069509140550) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 7969930299079227113608) (lf 134701181517850) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523800631) (lf 7674593214670058078230) (lf 8523800631) (lf 8523800631)) (lf 100064618561590))) (node (node (node (lf 79791760605864921497911300) (lf 1117018059967332363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419557713788998) (lf 101164196823048) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3522845) (lf 972874287541846064) (lf 3522845) (lf 3522845))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 104466222563482) (lf 8486529211176512684116) (lf 104466222563482) (lf 104466222563482)) (node (lf 7181459523) (lf 7969660049559096819724) (lf 7181459523) (lf 7181459523)) (node (lf 3490133) (lf 999907980739133488) (lf 3490133) (lf 3490133))) (node (node (lf 15944730714125) (lf 123153758814248) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 16442679328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 7969687075554907602964) (lf 15906676909) (lf 15906676909)) (lf 3408255)) (node (node (lf 88858040197222780681601030) (lf 8265042165009354391606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529741) (lf 134703463301190) (lf 7315529741) (lf 7315529741)) (node (lf 1121531563521802424) (lf 7674737329858134196246) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035933476472012864)))) (node (node (node (node (lf 1138821) (lf 116554004594699) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1035927976699183158) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 134704134553680) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 999917874867535898) (lf 3227907) (lf 3227907))) (node (node (lf 702640716170477700) (lf 774704904928591900) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388643) (lf 109957203279944) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 7674611221371986198536) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440941) (lf 122059750670416) (lf 3440941) (lf 3440941))) (node (node (lf 10537312403) (lf 900819985864507432) (lf 10537312403) (lf 10537312403)) (node (lf 12819292319) (lf 1035953265466703958) (lf 12819292319) (lf 12819292319)) (node (lf 56631493189671) (lf 972854491231813644) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375461) (lf 1071967774337515594) (lf 3375461) (lf 3375461))) (node (node (lf 4228128799) (lf 8412580083304722071596) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 134701181403148) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007715) (lf 882806691967041556) (lf 1007715) (lf 1007715)) (lf 85767946993675))) (node (node (node (lf 1409359877) (lf 126452897726550) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 100064014712886) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 134705074339928) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 108863999754272) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 864776897476165660) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 1008916276150272072) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034212510) (lf 7453367386077380771848) (lf 15034212510) (lf 15034212510)) (node (lf 3522871) (lf 7674728331454972461094) (lf 3522871) (lf 3522871))) (node (node (lf 12282224791) (lf 109956934729768) (lf 12282224791) (lf 12282224791)) (node (lf 1597507) (lf 1117018059967332442) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 999895883695128588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 7674737355146901635140) (lf 3285391) (lf 3285391))) (node (node (lf 10625756967207516225552) (lf 94565114232876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399367) (lf 1103490770289606676) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 747680004065984534) (lf 1728691) (lf 1728691)) (lf 900814492534374444))) (node (node (node (lf 73735) (lf 9060728922) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 105559156768832) (lf 4228243499) (lf 4228243499)) (node (lf 121510330785941) (lf 7305577260705321746440) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227927) (lf 101166211170342) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 1026906483659030556) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 116556688965716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095064) (lf 5682263784414951669772) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 8781541985277836836906) (lf 3457353) (lf 3457353))) (node (node (lf 118759605059720) (lf 123151745466408) (lf 118759605059720) (lf 118759605059720)) (node (lf 4899512387) (lf 123153758896224) (lf 4899512387) (lf 4899512387)) (node (lf 109412288176133265261412394) (lf 999910177346502668) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539321) (lf 999917877820325958) (lf 3539321) (lf 3539321))) (node (node (lf 94569074278532) (lf 1035922479409578028) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174300739) (lf 134703328296992) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712130791) (lf 999895884366217238) (lf 16712130791) (lf 16712130791)) (lf 1035927978913873974))) (node (node (node (lf 900799099506311300) (lf 1117019160485757030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622121) (lf 8486529200181396406336) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603593) (lf 122054917750792) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277089) (lf 114361558663248) (lf 3277089) (lf 3277089))) (node (node (lf 5570224147) (lf 9150611967044938924060) (lf 5570224147) (lf 5570224147)) (node (lf 1581245) (lf 1035944469642133588) (lf 1581245) (lf 1581245)) (node (lf 15504007363) (lf 7305586270103599759372) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 8781623053369664536624) (lf 3424599) (lf 3424599))) (node (node (lf 1279039888305586188) (lf 125352782102568) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 43435608825923) (lf 1103466580228128776) (lf 43435608825923) (lf 43435608825923)) (node (lf 69826438291503) (lf 891794094777696276) (lf 69826438291503) (lf 69826438291503)) (lf 3539327)) (node (node (lf 127005338427555) (lf 9150485880549023481910) (lf 127005338427555) (lf 127005338427555)) (node (lf 1495254455284170764) (lf 16443490468) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1007725) (lf 7674755344256643710998) (lf 1007725) (lf 1007725)) (lf 105562176995392))))) (node (node (node (node (node (lf 155653) (lf 1008916276754251848) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 8486457137089800208438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1103500667102363686) (lf 5302214727) (lf 5302214727)) (node (lf 1941725) (lf 101165404782618) (lf 1941725) (lf 1941725))) (node (node (lf 1155211) (lf 136348502573176) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1116998268758081600) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 909817293809729544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 891820489365307460) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 1116978477548781596) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 1117009264277127252) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542276) (lf 828747003226963980) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440987) (lf 891820490707484740) (lf 3440987) (lf 3440987))) (node (node (lf 121506572230797) (lf 136347898544168) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 134702523547656) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958097) (lf 792723704303190036) (lf 1958097) (lf 1958097)) (lf 9060401163))) (node (node (node (lf 1335431) (lf 1026937269984591883) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 8486511180285328752694) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 1103492972534120516) (lf 6510223433) (lf 6510223433)) (node (lf 3416479) (lf 882796790993436704) (lf 3416479) (lf 3416479))) (node (node (lf 647185) (lf 819740900128636956) (lf 647185) (lf 647185)) (node (lf 20669939732) (lf 1117002666804428872) (lf 20669939732) (lf 20669939732)) (node (lf 50033349713947) (lf 882806691161735176) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309873) (lf 7969786164642314584102) (lf 3309873) (lf 3309873))) (node (node (lf 14295408773) (lf 1035927976698888232) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028256) (lf 1117019159478976598) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563297027211302) (lf 972867688861466636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539301) (lf 130856783380590) (lf 3539301) (lf 3539301))) (node (node (lf 12819095707) (lf 8412616112101741101100) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 891789700288266252) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 7674728321559367811092) (lf 679987) (lf 679987)) (lf 1116978477548142603))) (node (node (node (lf 10000343173) (lf 9060728918) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 8265042170506912530496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 630578716770140168) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 891820483057057824) (lf 3162383) (lf 3162383))) (node (node (lf 1433759) (lf 9150485866255372320796) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 9150620998433449492552) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 7453376393276635529224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 7969885243834116915238) (lf 3440961) (lf 3440961))) (node (node (lf 12416376969) (lf 109958276907048) (lf 12416376969) (lf 12416376969)) (node (lf 13356277955) (lf 136347495776346) (lf 13356277955) (lf 13356277955)) (node (lf 16711999689) (lf 1071957875780075532) (lf 16711999689) (lf 16711999689)) (node (lf 3391859) (lf 999913479639531588) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 94565114265644) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 134701181485078) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023543) (lf 747687708163620886) (lf 2023543) (lf 2023543)) (lf 94567328989228))) (node (node (node (lf 1237127) (lf 123152416636939) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 105561572687936) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 7231799291609604079624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195163) (lf 972868789983707174) (lf 3195163) (lf 3195163))) (node (node (lf 14026940557) (lf 1026906483659063324) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 1117009263874228308) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 7305766433879904206896) (lf 3211601) (lf 3211601))) (node (node (lf 10671595675) (lf 125351037190184) (lf 10671595675) (lf 10671595675)) (node (lf 55531042021381) (lf 1117018059967381604) (lf 55531042021381) (lf 55531042021381)) (node (lf 893035) (lf 738672812193136660) (lf 893035) (lf 893035)) (node (lf 3416479) (lf 999917878491414608) (lf 3416479) (lf 3416479))) (node (node (lf 125355869642884) (lf 7822284278442500816950) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436432453) (lf 134701315817510) (lf 5436432453) (lf 5436432453)) (node (lf 206716307161176) (lf 122058139942934) (lf 206716307161176) (lf 206716307161176)) (lf 954868683179196480)))) (node (node (node (node (lf 286731) (lf 1035937874518523976) (lf 286731) (lf 286731)) (node (lf 162730472685576) (lf 1008906378532274230) (lf 162730472685576) (lf 162730472685576)) (node (lf 14027448519) (lf 1103512761998884906) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884832141422) (lf 972862187813208090) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1155085) (lf 85767678656540) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 954873078205808712) (lf 12953460881) (lf 12953460881)) (node (lf 12691792317210438565960) (lf 1071946880395362312) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522857) (lf 1071964474460454980) (lf 3522857) (lf 3522857))) (node (node (lf 14161240211) (lf 954857684640038952) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 7114276950) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789605) (lf 7674539165976971395084) (lf 15369789605) (lf 15369789605)) (node (lf 3318163) (lf 122058945527876) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873428) (lf 8412535047308448284716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 927851487757353094) (lf 1103496267042521096) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941681) (lf 936838892379308052) (lf 1941681) (lf 1941681)) (lf 9060728843))) (node (node (node (lf 1597579) (lf 1117009263874179083) (lf 1597579) (lf 1597579)) (node (lf 1351139264859291660) (lf 8486529194683838267446) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15101206735) (lf 1103496271203270726) (lf 15101206735) (lf 15101206735)) (node (lf 3383707) (lf 122056931065888) (lf 3383707) (lf 3383707))) (node (node (lf 81605370723245044590002182) (lf 819740901202378780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 109958277054536) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388194831515674) (lf 122058139828232) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717))) (node (node (lf 47832447049751) (lf 954868679756480552) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691389105) (lf 136347898544214) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 7674593209172499939340) (lf 16577847527) (lf 16577847527)) (node (lf 3457383) (lf 7674737351848366751806) (lf 3457383) (lf 3457383))) (node (node (lf 14966841503) (lf 954857685043019820) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039095364) (lf 134705073717260) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007251) (lf 7969885233938512265236) (lf 2007251) (lf 2007251)) (lf 109960223064104))) (node (node (node (lf 11074117765) (lf 126452897726554) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 954868680159297600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 7969624018563054534664) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 972886377069330464) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 8412670146501176623132) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1117002667207360584) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401054597152) (lf 8781541966586139164680) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162439) (lf 999913477626265638) (lf 3162439) (lf 3162439))) (node (node (lf 14563844233) (lf 116554273030184) (lf 14563844233) (lf 14563844233)) (node (lf 13624729795) (lf 1026943867457142880) (lf 13624729795) (lf 13624729795)) (node (lf 136354878750920) (lf 7674728317161321299980) (lf 136354878750920) (lf 136354878750920)) (node (lf 3252619) (lf 7674755370644922777670) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 1103496267982045206) (lf 14564335817) (lf 14564335817)) (node (lf 8121147447) (lf 122056797765654) (lf 8121147447) (lf 8121147447)) (lf 900819990092513334))) (node (node (node (lf 40134926016521) (lf 1035953267681312868) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 105560230543424) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 693629111553441800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3391773) (lf 891809494249029680) (lf 3391773) (lf 3391773))) (node (node (lf 936845489248239752) (lf 85770363420700) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819194011) (lf 1008922871877861460) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 999906881227489328) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 1026943867054456872) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404162) (lf 126452293779558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 892973) (lf 7231817312605183361044) (lf 892973) (lf 892973)) (lf 3539325)) (node (node (lf 56628003282983) (lf 864791191127326774) (lf 56628003282983) (lf 56628003282983)) (node (lf 5033730061) (lf 12349374587) (lf 5033730061) (lf 5033730061)) (node (lf 16712130777) (lf 7674728322658879438870) (lf 16712130777) (lf 16712130777)) (lf 1008911876090232843)))) (node (node (node (node (lf 548899) (lf 109960223506504) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1116992771199778870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 134703329247300) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 7453376403172240179226) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 85770363011100) (lf 95118293082253) (lf 95118293082253)) (node (lf 417827) (lf 954873079279550536) (lf 417827) (lf 417827)) (node (lf 136903762026697) (lf 7674593206973476683784) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 122059079581766) (lf 3309867) (lf 3309867))) (node (node (lf 5704491029) (lf 94565113888808) (lf 5704491029) (lf 5704491029)) (node (lf 12953575599) (lf 123152416637014) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 882782497342226444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490145) (lf 936859785516154954) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 819749698637578284) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 7969741118750436147220) (lf 974947) (lf 974947)) (lf 900805696441352220))) (node (node (node (lf 7158066364012550996100) (lf 123154362794070) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 9150620988537844842550) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206673) (lf 134705074225226) (lf 15101206673) (lf 15101206673)) (node (lf 3260681) (lf 891809487940616224) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 864776896402423836) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 8486511190180933402696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160135106716) (lf 7674701293364533772296) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183))) (node (node (lf 84023517546408279781031942) (lf 1116998268757737512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624304816) (lf 123153758814298) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577781927) (lf 7305703363693911605260) (lf 16577781927) (lf 16577781927)) (node (lf 3457387) (lf 999917877283455038) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293649) (lf 9150539918246993887276) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512069) (lf 1103473178103300116) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 999913476418306068) (lf 2023603) (lf 2023603)) (lf 126452897726504))) (node (node (node (lf 13221798021) (lf 136348502523994) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 954868681233039424) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 738671711876186120) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227925) (lf 122060286918688) (lf 3227925) (lf 3227925))) (node (node (lf 2214731785) (lf 954848891365916700) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 1035944469373567060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179345) (lf 999917873659576328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 7305793452179133595690) (lf 3293511) (lf 3293511))) (node (node (lf 118757323341960) (lf 116555346772008) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 7969885229540465754124) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 7969930297422576746566) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 1026915280154820652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 16443015200) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 999890386807996438) (lf 7986798679) (lf 7986798679)) (lf 100061598367755))) (node (node (node (lf 9740205152083120300038) (lf 125352782102535) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452263) (lf 8486511185782886891584) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557713788950) (lf 882780298318970888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178785) (lf 1071953479344177200) (lf 3178785) (lf 3178785))) (node (node (lf 3422724115) (lf 1008892086894460956) (lf 3422724115) (lf 3422724115)) (node (lf 104466222497946) (lf 1026937270387376212) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504023779) (lf 999880490532110348) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 8781541988576371720240) (lf 3539285) (lf 3539285))) (node (node (lf 18143888187405) (lf 1035953265466703912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 1103458883646619656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 90169885851668) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 8412616117599299239990) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315431437) (lf 134703731736650) (lf 7315431437) (lf 7315431437)) (node (lf 1040507) (lf 7969885235038023893014) (lf 1040507) (lf 1040507)) (lf 105562176831552)))) (node (node (node (node (lf 1204357) (lf 116557292978260) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 100062672404534) (lf 11745452195) (lf 11745452195)) (node (lf 16040845519) (lf 134704671424600) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 108862657576992) (lf 3260675) (lf 3260675))) (node (node (lf 774698310208405636) (lf 9150359765465805717532) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 1008916274136924232) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 7231916385199915925512) (lf 15101272265) (lf 15101272265)) (node (lf 3457325) (lf 122060287541336) (lf 3457325) (lf 3457325))) (node (node (lf 14295408787) (lf 954863182198259752) (lf 14295408787) (lf 14295408787)) (node (lf 864796144030826654) (lf 125351439925334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 101166076755980) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 972891881070067792) (lf 3391845) (lf 3391845))) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1103473177566429196) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007699) (lf 891813891221798932) (lf 1007699) (lf 1007699)) (lf 1008892087498440732))) (node (node (node (lf 4630585349) (lf 9060565078) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 1116992771602710582) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1103512765085892696) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 111063023042592) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 9150449837458353291292) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 8486529204579442917448) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269275294) (lf 7674728314962298044424) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162431) (lf 7969876236634862157862) (lf 3162431) (lf 3162431))) (node (node (lf 819742003734659206) (lf 109957203165224) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 125352782102618) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 882806691430170636) (lf 1892581) (lf 1892581)) (node (lf 3309935) (lf 7969885260326791331908) (lf 3309935) (lf 3309935))) (node (node (lf 1335331) (lf 1116987273641639980) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 1103496267847827476) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108019663920054450) (lf 891795194289324054) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94564040146955))) (node (node (node (lf 188423) (lf 8456454155) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1008911876090413120) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 7674512142180183867400) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277079) (lf 882796797436133414) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 85769021210652) (lf 5436088337) (lf 5436088337)) (node (lf 12953526455) (lf 1008922871206723668) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095056) (lf 666609712812425228) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490121) (lf 882806693846089776) (lf 3490121) (lf 3490121))) (node (node (lf 118759605043336) (lf 125351037157416) (lf 118759605043336) (lf 118759605043336)) (node (lf 5704851525) (lf 1117015861346893920) (lf 5704851525) (lf 5704851525)) (node (lf 109412288167125515646877738) (lf 7969930265536739541004) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 8781623065464292442182) (lf 3187075) (lf 3187075))) (node (node (lf 125355869642914) (lf 9150620983040286703660) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 134703462531104) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 8781442895090918227990) (lf 16712130743) (lf 16712130743)) (lf 1116992772206690358))) (node (node (node (lf 106507) (lf 136348502524010) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1026926275271098432) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 792723703497883656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326241) (lf 118759605174360) (lf 3326241) (lf 3326241))) (node (node (lf 10134659219) (lf 1026906485403975708) (lf 10134659219) (lf 10134659219)) (node (lf 1548461) (lf 9150621005030519259220) (lf 1548461) (lf 1548461)) (node (lf 1035953273856082082) (lf 7453160222693544607756) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 1071978768916922416) (lf 3490135) (lf 3490135))) (node (node (lf 86322065875085) (lf 1117019159478976552) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655337027) (lf 134699301470216) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503516619794991923246) (lf 936830091722489876) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060024331)) (node (node (lf 127005875298467) (lf 900819989488533558) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 134706147655790) (lf 1695823) (lf 1695823)) (node (lf 25502367852) (lf 7969930271034297679894) (lf 25502367852) (lf 25502367852)) (lf 954873081225707592))))) (node (node (node (node (node (lf 286725) (lf 1008916274136809483) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 954863183674900534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 134705073930278) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 882790193923620890) (lf 1941693) (lf 1941693))) (node (node (lf 1269899) (lf 819740897712603164) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 105561572851776) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 936838891574001672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 936856485639094340) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 85770363551772) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 123151745499222) (lf 1564735) (lf 1564735)) (node (lf 1603340847750594628) (lf 7231817308207136849932) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473755) (lf 909834889216999492) (lf 3473755) (lf 3473755))) (node (node (lf 121506572181645) (lf 7822239236948668891180) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 1103489669972656136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958065) (lf 101166076821524) (lf 1958065) (lf 1958065)) (lf 123154362793995))) (node (node (node (lf 1597575) (lf 1035944471588290644) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458380) (lf 1008906379203444790) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396644407632502259728) (lf 1103496271069052996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3449251) (lf 891803990382395424) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 8264961085922410414108) (lf 385055) (lf 385055)) (node (lf 20669939732) (lf 109959619199048) (lf 20669939732) (lf 20669939732)) (node (lf 1558312547387064394) (lf 891813890416492552) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413))) (node (node (lf 954848892909928580) (lf 100062672109608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047604256) (lf 126452293746774) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911075) (lf 122056797683724) (lf 16040911075) (lf 16040911075)) (node (lf 3359079) (lf 7305793463174249873470) (lf 3359079) (lf 3359079))) (node (node (lf 14966579355) (lf 900814490588217388) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 1103492968776024076) (lf 44535120437257) (lf 44535120437257)) (node (lf 13651140118577370775602) (lf 7969876226739257507860) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1116978478823964700))) (node (node (node (lf 11074084997) (lf 8456421387) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 8412616123096857378880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 936856480001851424) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 900805695837372444) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1035937873914544200) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556769360) (lf 7674737322161552801800) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522881) (lf 999907980068044838) (lf 3522881) (lf 3522881))) (node (node (lf 14563860617) (lf 1117002666804314152) (lf 14563860617) (lf 14563860617)) (node (lf 13624713411) (lf 8456585306) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 7305766414088694906892) (lf 2040037) (lf 2040037)) (node (lf 3424627) (lf 8781587035567761784900) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 1116987273641672748) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1103473178237517846) (lf 14564270277) (lf 14564270277)) (node (lf 8523817079) (lf 792723704437407766) (lf 8523817079) (lf 8523817079)) (lf 1116987273641295883))) (node (node (node (lf 1368199) (lf 1117015861950873696) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1008911876090445888) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 7305586267904576503816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244315) (lf 972870989006962730) (lf 3244315) (lf 3244315))) (node (node (lf 11879456905) (lf 1035913683048022044) (lf 11879456905) (lf 11879456905)) (node (lf 12819341483) (lf 116556688998484) (lf 12819341483) (lf 12819341483)) (node (lf 7181475939) (lf 828743704692031500) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 7305793455477668479024) (lf 3244369) (lf 3244369))) (node (node (lf 10537361555) (lf 7114276904) (lf 10537361555) (lf 10537361555)) (node (lf 125908377182403) (lf 125352782151780) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742765) (lf 7969669061156398088212) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 30239321546787) (lf 864791190053584950) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315529803) (lf 134701584252970) (lf 7315529803) (lf 7315529803)) (node (lf 25233924214) (lf 999903580947726358) (lf 25233924214) (lf 25233924214)) (lf 105562176667712)))) (node (node (node (node (lf 548875) (lf 109960223342664) (lf 548875) (lf 548875)) (node (lf 162730942472200) (lf 1026920777310191670) (lf 162730942472200) (lf 162730942472200)) (node (lf 14966989007) (lf 134702523875376) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902529086) (lf 828753601236353050) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3020136461) (lf 1026906483658653724) (lf 3020136461) (lf 3020136461)) (node (lf 864788446912544912) (lf 8265096218100487585864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622493385) (lf 828753600028393480) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162411) (lf 909835987386449990) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 94563771711528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 136347495645270) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676933) (lf 7969687071156861091852) (lf 15906676933) (lf 15906676933)) (node (lf 3375457) (lf 936857586492899398) (lf 3375457) (lf 3375457))) (node (node (lf 990895282651873420) (lf 8486322023603420708908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486430125394151096454) (lf 1103500665089097736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1712305) (lf 972867689398337556) (lf 1712305) (lf 1712305)) (lf 85770966990876))) (node (node (node (lf 1335443) (lf 116557293273172) (lf 1335443) (lf 1335443)) (node (lf 1351139265060642828) (lf 1026920777712959542) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 15101206729) (lf 1103500669249847366) (lf 15101206729) (lf 15101206729)) (node (lf 3178761) (lf 891806189405683744) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 9150404801462079504412) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1117002666804461640) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 1071957875511640072) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485))) (node (node (lf 10256632915856606773254) (lf 105558888153128) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115557171377) (lf 1026943867054456922) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 7969741114352389636108) (lf 16040911047) (lf 16040911047)) (node (lf 3359083) (lf 7969885257028256448574) (lf 3359083) (lf 3359083))) (node (node (lf 999903581552459926) (lf 8412670155297269645356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101460473106039078920) (lf 1103464382010146836) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007219) (lf 999907978860085268) (lf 2007219) (lf 2007219)) (lf 116557292929064))) (node (node (node (lf 13221601413) (lf 126450683035659) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 999876092217098248) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 122059078811680) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 8486457122796149047324) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 116554273046612) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401054597152) (lf 7969930263337716285448) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211591) (lf 999917875672842278) (lf 3211591) (lf 3211591))) (node (node (lf 14564139157) (lf 1008922871206674472) (lf 14564139157) (lf 14564139157)) (node (lf 14161600707) (lf 9150612004428334268512) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084363) (lf 7969876222341210996748) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 7969903275824812474438) (lf 3375481) (lf 3375481))) (node (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 1103500666028621846) (lf 14027399305) (lf 14027399305)) (node (lf 8523800679) (lf 828753600967917590) (lf 8523800679) (lf 8523800679)) (lf 954863185621057590))) (node (node (node (lf 9740061023700435124228) (lf 125351439925259) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226795) (lf 1116998268757950528) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 7231817306008113594376) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 909823892758544432) (lf 3440925) (lf 3440925))) (node (node (lf 1204243) (lf 8412724189696705167388) (lf 1204243) (lf 1204243)) (node (lf 12013887643) (lf 9150593983432754987092) (lf 12013887643) (lf 12013887643)) (node (lf 6913024067) (lf 7453151215494289850380) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 7674737344151785357360) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236565) (lf 123152416636968) (lf 18143888236565) (lf 18143888236565)) (node (lf 954873085387358340) (lf 1117019159881777254) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941733) (lf 7305604288900155785236) (lf 1941733) (lf 1941733)) (lf 3359103)) (node (node (lf 56628540153895) (lf 9150449851752004452406) (lf 56628540153895) (lf 56628540153895)) (node (lf 7315529797) (lf 134702926430270) (lf 7315529797) (lf 7315529797)) (node (lf 16712130745) (lf 7969876227838769135638) (lf 16712130745) (lf 16712130745)) (lf 1026926277217255488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109959619084299) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 1008906378532306998) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 134703463465030) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 7674737332057157451802) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 7379472334386467536924) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405347) (lf 9150539933640156676168) (lf 3691405347) (lf 3691405347)) (node (lf 14564368585) (lf 999890385868472328) (lf 14564368585) (lf 14564368585)) (node (lf 3326251) (lf 1071965573972082758) (lf 3326251) (lf 3326251))) (node (node (lf 5704425477) (lf 1116987273641295912) (lf 5704425477) (lf 5704425477)) (node (lf 12953575583) (lf 1117015860944044118) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 891789696731185164) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 972888582535184458) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 7822284272944942678060) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1103464381473275916) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 999890386673778708) (lf 974931) (lf 974931)) (lf 954848891969896476))) (node (node (node (lf 1089541) (lf 123151745466379) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1035927978309894198) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 1103500669920936016) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293449) (lf 972874282441244704) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 8412580074508629049372) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 1008916274808094792) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034212558) (lf 7969849198544423469064) (lf 15034212558) (lf 15034212558)) (node (lf 3424567) (lf 999903582021468198) (lf 3424567) (lf 3424567))) (node (node (lf 10671546515) (lf 105561572507688) (lf 10671546515) (lf 10671546515)) (node (lf 106115624272048) (lf 1035953265466703962) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 7674638245168773726220) (lf 15503777959) (lf 15503777959)) (node (lf 3506539) (lf 1071978769856446526) (lf 3506539) (lf 3506539))) (node (node (lf 10625612834976808796176) (lf 1008900880974135340) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 134702523645972) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 999917874464882708) (lf 1859795) (lf 1859795)) (lf 136348502523944))) (node (node (node (lf 7231862348606289805445) (lf 136347495645195) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 9150539929242110165056) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 828743704423596040) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 130856782774304) (lf 3162391) (lf 3162391))) (node (node (lf 3288473609) (lf 85767947468828) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 116555346788436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890961617) (lf 1071978766232567816) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342663) (lf 7674728333653995716650) (lf 3342663) (lf 3342663))) (node (node (lf 118759605059732) (lf 1117009263874179112) (lf 118759605059732) (lf 118759605059732)) (node (lf 8338874188302428700867) (lf 1035951068054077536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609034) (lf 999907978323214348) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473785) (lf 999913479773749318) (lf 3473785) (lf 3473785))) (node (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107553867) (lf 16443179040) (lf 6107553867) (lf 6107553867)) (node (lf 7986798647) (lf 7305703369191469744150) (lf 7986798647) (lf 7986798647)) (lf 1008906381149601846))) (node (node (node (lf 13490004101) (lf 125352782102539) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 1008911876761583680) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 891787497707929608) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 107764488896580) (lf 3211553) (lf 3211553))) (node (node (lf 5570207763) (lf 8486529180390187106332) (lf 5570207763) (lf 5570207763)) (node (lf 103366039781530) (lf 9150611997831264501844) (lf 103366039781530) (lf 103366039781530)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 7969930285327948841008) (lf 3359063) (lf 3359063))) (node (node (lf 1279039888305635340) (lf 125351439925288) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026937276696404100) (lf 1103463281693196296) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438324327) (lf 101165002129428) (lf 69826438324327) (lf 69826438324327)) (lf 3473791)) (node (node (lf 88859811120685952419553286) (lf 8486403093894271664182) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495254455284219972) (lf 134704134389840) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1007723) (lf 999907978994302998) (lf 1007723) (lf 1007723)) (lf 105560230330379)))) (node (node (node (node (lf 1335429) (lf 116554273030155) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 1116992771199811638) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8781650092566125297862) (lf 16443490488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3285391) (lf 114360215797792) (lf 3285391) (lf 3285391))) (node (node (lf 774704907479523466) (lf 7379517370382741323804) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466531) (lf 1026930672914841672) (lf 1466531) (lf 1466531)) (node (lf 16711950553) (lf 7305703361494888349704) (lf 16711950553) (lf 16711950553)) (node (lf 3522861) (lf 1071975469576732760) (lf 3522861) (lf 3522861))) (node (node (lf 117108525670547) (lf 100061329932328) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 1117018059967332438) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 882795696313892876) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 122059750834256) (lf 3424613) (lf 3424613))) (node (node (lf 4228112411) (lf 7822320301741961707564) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 134702523580428) (lf 48933703852103) (lf 48933703852103)) (node (lf 1007667) (lf 936849887495585812) (lf 1007667) (lf 1007667)) (lf 1035913685262712860))) (node (node (node (lf 1409392645) (lf 7114244107) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 7822320312737077985344) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 134706148130926) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 114361557975072) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 7822320292945868685340) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 1026930673317609544) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 7969876220142187741192) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309887) (lf 999906880556400678) (lf 3309887) (lf 3309887))) (node (node (lf 10134659209) (lf 1008916274136809512) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 126450951569498) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 909828289194442764) (lf 16711999717) (lf 16711999717)) (node (lf 3342703) (lf 999907982081310788) (lf 3342703) (lf 3342703))) (node (node (lf 2886000675) (lf 94566456410156) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 1103500665894404116) (lf 119310502125705) (lf 119310502125705)) (node (lf 2040053) (lf 936831191234117654) (lf 2040053) (lf 2040053)) (lf 1026915279751708683))) (node (node (node (lf 319495) (lf 1026943869403299936) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 1026926274868330560) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 999880490263674888) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293463) (lf 891803996690890790) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 1116978477548617756) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 1026937269984641108) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709958062288) (lf 738671712144621580) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457357) (lf 891813893100847152) (lf 3457357) (lf 3457357))) (node (node (lf 1269787) (lf 7114244136) (lf 1269787) (lf 1269787)) (node (lf 6778593349) (lf 1035953265735155812) (lf 6778593349) (lf 6778593349)) (node (lf 109412288176132714901618730) (lf 999913475881435148) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3219847) (lf 1071978770393317446) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 1116987273641803820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13826089098) (lf 134704133701664) (lf 13826089098) (lf 13826089098)) (node (lf 16577781943) (lf 882806692101259286) (lf 16577781943) (lf 16577781943)) (lf 100064618856502))) (node (node (node (lf 221195) (lf 136347495776267) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 1026926276613275712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348809) (lf 101166076723208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 14899675300) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 1035913683316555804) (lf 10403094675) (lf 10403094675)) (node (lf 1548445) (lf 1035944470984310868) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 7674521151578461880332) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 882809992917844030) (lf 3277145) (lf 3277145))) (node (node (lf 103914386186389) (lf 126452293746728) (lf 103914386186389) (lf 103914386186389)) (node (lf 47834058006599) (lf 134701181370376) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 972858889278324756) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 105562176487435)) (node (node (lf 819750800901554310) (lf 954863182332723254) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 999917874599100438) (lf 2007277) (lf 2007277)) (lf 109960223178824))))))
set_option maxRecDepth 524288 in
private def p32049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a86dc40f0981436620790d789aa12f2342c2af0d09435620e84c0a1a7102c83650cda19a0f8a867c3ff00b60cfc86750d180b6433e1d083888c93192405650cd804e032a324c64920e201ca865c537072543260048070a18f0ee421b464f8c9e02b2862c05b0261430e29e81e08c8b191405650c18a7a077285fc1e503e91d163b287450b4d42f61448334a17741c435150b989aa12da85bc0d50412094c342505d8a72160281dc32105051a1602d905d0e1a1a140f98011000e40ea82ec05b0c6e197c82e5051a0a207da85ac221051d410600b80ad20821862859c1c704911b5e36086d6a163013411b90af838e076a323c6470159410e056904302c142b6071828ea15741cc0db50a9838a4132853c05b019e024403890710c7d429621f84a8a053019c81442138102084a345d0850d161d5a851c27d0651428602d80d5033206dc097909f8cb619e234ac28903b50e36034840d068a0e32321c6950e1a190a84ec0e304760a3a829c08501c608ec829509b8ea61b1284cc26703fd425e2f390958bfa1d443b28762a1271ab4345c7410d16082a848c7410d1540b6056902d00e1423e80982a48bd317a4846c7510d531d94354508b85c60cca314c6290de540a61339028a1133f2c2645087a10a1dbe3b7874ea10b171c2f350838ee61c0e3b28702a1031a9c15147538eaa1d4a326c64d015941fe16e8332a0fb10bc270507b8982103c27050798dfa1c5c3bc46ed8eca1bb2308c5d10c21189631285fc8edf1dc43b790148c470384311468f8eba1a3a83bc5cd20d541d60df851d03f11a063a68680a0e719e4838c74d0c6541a602f820920d141be02e80ad20aa04d2836c08b07bd41ae1519013a026179a04ec085013941a601d806e8d531aa4151463d8ebe18f2350c6a104fd3e2e2d385fd1f161d0a833c62d0c2141863169014a0a7013404c46918ebe1a42828d0530d0119fe02f90608c47021402180988c431b5c05686230c9d185e33f86850c2e188431786d520a1419632480aca0a341440395063867a02b41c486490da31d343685061837e07d282fc0f90c3d41760378005025d416e0238f9ea0b3022c20580caa0af4154056461f8c3e02b232dc74d0cb5415632d90538e9a192230fc61f0c950a06056864d05021a9631086a4a0a300241c446578eba195a827c06f015a40b6816862ea09b09cc03382bd03fd19a639d8668a0970ec41b8465d8d9a19d230fc61f0cba04ba04dc085013540de81b867ea093067409750478eba19fa822c2dd067119963af86648d9b1d7436650438cca41063af8646a07f19d40dc503d81660a3a341c65d0e761a0a81dc12f00de40e632b90378eba18ba81ac6770ca71d7c3294fa581163e92819c6210d0940c63b987318eca1cc20f2c685015a188432641dd83ba007c0f2502f837e07ca350c0ad0d4240b63ae8644a057019c1399029838a07fa813c06704e6071410050258b8e4024307502380d20d141c85021804200cc0ed4f9780923e5a80fc5cf1eff183c316c76f0c5a1d863b085fc8d77171c7bf462b8c561aea0e7c1cf03a216f280ec499203716fc17185f28c5318a43ac5009a0121dba80cc5c90bc9405e0888154a02b171c7f650138ea240463b286a8a01f1d442f4500d8e26189e31387530bc9402e3a986270d8a0c8a804c62d0e9e17a2803c35d089d40162ea838108e5400e2ee90018b7e0b842f94ff38bfa132c7f987629fff17742df82df0be53ff60e580349ff7132421d87131ff31bbc2284ff78ba61842359c7710d653fd626386ed1fe71d943884ff183660c927f7c12303193fb62fa86108d571aac19286270d893fae3b787710d4d3fa61528fa98bfa3ea43554fe7884a131a7f2c47f07023d727f1c29303de0aca3a3c7470b4d1bbe3aa86ee8e031c043b8866a9fc30cb42c886050be213827efc6eb1fbb1dc43804fdb88e61bac37bc7710ded3f6617982f5053e087a7ebc7550d553f5614682870195160e2c1860a9fa70c0c3054fd184da087a7e7c5e51f9b131c7e5c7530eaa1c4a7e4c5d306120aca7e3c47b1f8b10ec2274fc3803a00c41b74fc18392071c17b4fbf8116104c1a683e29f7b0bf417b4fbb816602dc25c46bd8eba1af27dcc3010c153ede034838c80030024002800108020e7c237838702623ed63698fb38e7619727d8c38f0a5314a429985bc9f5f02f406180349f5b14247d5c5fd0e3e3ea63aa8766839707240e585bc9f4f01a4209838c9f4b10541f14fa3883a032a7d0c10308913e7e03183cf00f53e7603180e700f53e6e03183cb00f53e66269860a87bb022c1a383dc8977103403483b1068a0e3a25bc4bb018e12da7cbc06301d20f1403d4f9580c610341de838e87bb102c1ee4f93881a0ef41c64f918bfa0c8c3b187650d8518963b386270d561d8c31287511ee53e3e2fc83d90aca129c7c6c5fd0e023e2e3b887608ab717e42b283d90ab53e262f385031f0f1d4438ec7650e393e162fc856d04523e0e2fe869d0e821da27c0c5f907b212b2214c4290862032a7bfc5e70c1e1d3c7bec7710edd3dee2d985ad05c2127c2f94f79821a05aa7bbc48b0bd53dd62e685e8888f111422380349ee717a47b8c59905453cde79b8f310a3a3ada7b7c5f9087e129a7b6c47f084a3d9a7b5cf6b13e2122c5064f6b8902120c4f94f6983de082a7b3c3810759) (ReplayFast.packedGroup 6 0x1684256884ea37717f42c985e4a3730a242c851b7838e087a8dac083010246aa8d9d0950bc946c603f807d02ef06cc0bb51afa14a189e3138704a35b103c21a80caa357139c2ae51a9887a12b28d3c05f0daa1b4481991a5a0ca00340fa51a38106101c32251a1803a076a1d9c34507663eda8cfc04f0135467602881e09bcf06740cf8de6a1c70e248718072a33700fc02e80d123321d5432b863aa33305d4048519784aa0c8418851958b8207828c9c2550642193435f8310a32312c40c9518f807a0e741c4918da1c601c28c5d1891de20ea47735189873a0e8c7755187893a137a8a8c09122a206e28c2c0e71f3701247cd518383420abc097511f84b206fc834911f0c5d40ee12c81bf20754606027809ca2ff103c25f4f619ec210047a844fd89fa16f28bec23d0c1545ee259860a86a30d441a785bca087020412d9042a2f340dc0fa5177881a0e3a8bac72b0e0a129a8b9c43d094d45c6197860aa2df0eac038916d8c721ba4213516b8b1a182a8b4c04b013940fe32b903ea2bb0c7417f915ca2cf09748325165819210da8b1c01901354586025809aa2ab038c0269154a2bf0c748aec29905ed456e3328677036d456618b80caa2af09a40d690eea2ab08ec04e4fa3835a3e8a8a9c0fd0279454631e86768d9710641ca434386861b2a7d1c2771f45453e20c8392a29b41cc0dc514b868a452620c8fb6a28f00e4067903a9f3f03a47cf514587763eda8a1c40d1f6d450633a81b7054640443618322a27f13140dc513d876a3eda89dc52f072944e609891379f66005a89ac40d086d09062c5860a847f090411f860aa26703940c3809aa2630d147db512f85560b92896c03306e144ae2df860aa253191481f5127835a12e2892c3450729448e01281daa24306fc88fc68f042d447628b8394a237013404d510b8c3a1a9a87ac40d0729091e021809a8487091c3038242a1e709dc18e50d19f56141a862c51306e542fe37e85a6a16f0134853c0e5013541d6048863f20e201ba833c0e5013941861a28372a0a3012c050503b8122190c10a434b8bfa1b1c192434986960d242de50258d661a9a7fbc62d0c193ec63b18715098d0b6621e900685a30b442da82d88ee3017c85f476d80be41423b5c5f520cd1da60348fb08c431014310461780c2185a3b3c25520751d9603090748ebf17d4830475d80fa429a35dc5f50d751d560cc910a8e9b01a487a474b80d243ca3a3c19921891d060cc90b68e7f1004868473d8bea409239dc5f51fed01ce02d807280df016c037407180b601c203ac05b00e9157e2fb855e8abb17dc2ae45598bee15622abc5f70aad12ae2fc84aa894f17e4253416180fe05820f9c05f03e50856040821482c701fc0b1438980c20e22048c07d01210e1e0308386871701841c541f980be07e20fac05f03e907de02f81f6826b017409a413180ba04c2099c05d026504be02e812e842f020410b460d8bea1832256c5f9095912a62fc84a88c1f17d430746138bea184a395c7550e8d1c7e3aa872a8df71d5437d46b78eaa1ada38bc7550e3d1b263b2874a8cdb1d94336461b8e9a186a32ac74d0ca919163ae86448c2b1d7430a46c78d921b1a358c6c90d611a7e364869e8d1b1b2434646738d9219ca38ac7170e291c2638b87088dfb1c5c37e46f38e2e1bca370c7170dc11b7638b86dc8ce31c5c33843438e820d0a39ac7410e691cb63a0872c8dbf1d0436f46db8e821b6a390c7410e4118763b8861c8e5f1dc439747278ee21c9a360c6c10e7d1ba636086e88e1b1c3439e46ff8e761bfa33dc73b0cf518663af86188bfb1db42fe47638ed617f23a5c7630bf91d263b485fc8e871d9c2fe45a78e96169a365c7490b4d18763a185a686871b2c1a140178c3a005a30dc61b002d186630c80168c2b185400b511580b6065c06b8209007605bc88a502f80be40ba824c0f900ba41227f7c4b31fdd44460cb9110a1971034865509980ce4262852c5f9214918462fa86109fa302247e84f9380d23e4a050c085014107fe03381fe87c3022c1f0420780ce081a101c067040508060338200840b019c102421f8112087a233c5c308cd0e3e034838e827b019409e4099810a026204fc085013d14562e0851488db170c23644698b8611a2232c5c308c911ae2e1846a80f7018c03d45f38b7e17ca7bcc0871ef105ae043816a872301a41c8439380d20e4a7d3c34d1f4d44660238f9ca0b703a482d511789ee0d5a88ad0ab00dd444e11081daa22301fc079816f02c11a8e356869d8e821a72319c6330e9a1a8c81d506981ae41a20c5c301048906260c586090311443e2898370a21b3e347b7439580d20e5235fc70d0d7d198e3ae8662a21703c4097510980620dd2883c087034e43ba882c54b05c9440e0e2827521cf019c8735101838a078287fc139021d43f605980b70981417620d905ca1f709c42c0464b80c6192a87cc0c50981192e023807a894b12947c540ad8c9602b287bc49d09c143d61e0807aa1e703ac20680caa1e310fc7c750ef81d643b620780caa1d7088413f50e9864206da873c53104014396040906ea1c71b34317462180b6020c31090cea197019c1dd90caa0a34144056502f84b240ba870c08904ca032a86fc28b01954156056905502610f8e04583e2a1bb019c13380caa0bb09d482e50c980b643221efc08b082a)) (q (ReplayFast.packedGroup 6 0xdcc782531383321912988c06500c6054a987d313194931660348c5907420e9c6d04c5980d2018c62d839918b1400e1d083a71e0921b6990886d003200949838e9c90db4c3c801854b10da1f5c0348063004e00642a39311073e0eac1d2837119714c4e2a38372a31f11bc6e24dd3867a463a436c54b10d936ee03480671cbd21b63eb886d00d2019c40284c51c4e019c03287ff08de36ea436c06900ce018c1cf83ab19251f5e99282e110da4c3c3eb80c30162152c21b806900ce01940318c951ba64c9c7614e6380ce398a987c7b3265a11fc3d847d7a61e15043eb847f26454c3e2a0854b262521b6436854b261d4cc694d82a2a61f019c00c80250a8e07847328019004a151c0f08541261e018c6448e9904124cc2987c7b5003200940f08069261e3a4a999d0bb04fd4cc600c80250b1e151c0f08e72a65f0c1c16d47d78fae07bc43153118f9a1504988532d8a961eb2995c06900ca018c66a8c6b08de332a994c3091d6d4c960319321195a21b49909324a64f0e8c23787fea64b01940348f231e2637941d1846f0a961ffa991c83b0fa207bc3d85321818602fc25f4f2583f21a0c09a486d8be2030c05f8067097e3acc43680bf018612fc2f880691e3e1614789851d1e4921b62f880c3017e128424c84bf004e00642a08547101a209c436837306c23c3298fc3090e764c76191931b8d8e1dea98cc4b306dd4c5e17d8334a62b082473453138f9a4c460f7880ca61f1ec41c087aca61b01a40318ca704123b7a985c019004a0782984c5d5217e4012983c54703c14c1606180b1086d4c0e061802707c54c0624184810f5a10bc3d9527d8c0649f2864c6350da60e848648386a32f066c8cb52ff84a61dc230bc61703e907562db85bb03a94bf610f92fb85324be617e82f2a5ef0cf41cd8386a5eb09840fa52f3896611927d7cfaf071d4bc620d838ea5df14dc92c52ed816e02d42c052eb810201fc64d92e985da31c2973c19d01f204d2972c25903f14b8e084813ca5c3038403d46c18d821a1a34bc2150d2e1b06360857ca5274a4c2be52df8e921cd42ab52dd8e6a1c1a90ec2fb24394b6e013801920fa0dc26c7c06500c605526b2cd8b1b1e11bc6b252d980ce080401580caa5af0bec30552cb8ad24b2a96ac44506e14b4e94d82a4a5a3168c15352cf8b2e166494252cd89621372965c35f0a014b262cc85e6a58f155c818860ca2d3181c302818f22d20632962c4e50ad214041fb92c38dc21c8a960c7490dbe0fea884c01d22114afe2b5827d045d4af61848324a577013c05052b9893217ca8bcd17900e54ade24591b2a56b0f9475452b38bae13b47c54cf9a56633fc1f28cf8a5670fa41f68deca56300ac0ff52af8ada0d7493452ad84f208ba91cd23909914aae212835d1e894aa624f85f2a54f44dc3aa52a58b4e4a8e379844ea51b0f647b74d778d624a326b5cd771ad605c467352a1854a1ac43ad85e48f8b15943e2529f810a022412482430ae649d294ec50325371c84356527b86020214044828924f54a6614982a48323048c0c8526f860649ba94bc11103214a5604783d91a454a4e386864ca52335d40b88cdea51f139c281528d8ada17f2945c43d08a14a260f78dc4a50f0f642ae528588a24a0e15292818d621bd293fc01b0056076a293c5270b7949f68ca824aa4f715c412452798e6a156293bc24b24eb006c01581e090f321e42ac5273887a3e3a938c5cd056a1794315875aa4df021404384b1031d34360ba816f1a1949b6243843d24d73fe43a15269a3da113a933c609067149960b98d1aa4c709b40e68200a4c3099c92c525f92a20d7c49c525da0220aa280fc5f50ace15dc80f525b810209443265259838a080292bd067060a026a92ac407067e14741c5525381ae0364738525181c608cc04e524f8b9e183a926cf0b074e3c72925c41b07254926132821ea48f139c2835245a46e032c04382f6a4870d8c1ae8808a4830fa491fc3e519d548f684a8f74a31b46341c35083a10612a2321c1bf0122190c109523b833a03e40b052398e2a1d8a91bc08904de032a91ac27303fd48ce07880f919b548c62b8809ca45f1864318505580ba4152916c223245706fc109522980aa144c0f052278bbe16f2912c0c9016e080400f807aa447068c082813ca3f7104c8fd50578332415c09952218ab20c1c10882f0a43f1654306521d8626486e14c82f0a42b485419c521987ca131a90bc307066548568ab84e0a42707bc753521189ca140a907c43b08f21142906c7270e35482621d9208a4171c543bc520988f2184422892078dde1dd2902c49f240712c426d5201895e182a8ffc4af08c947f6137831ca3f70d341c751f98e2e1cca8fbc56f0c1547d618285710c150dde2fa874886db0db40108376a3e701541bb51f1852647be35882a2a3db1bcc3b151eb822a11528f4c5632369479e376871d0a02168422751e586d211b28f1c29306120ad28f0c35d0dde113a8efc7490e6a15728eec72f0d31476e38287530bcd476623e91d7a39e11428eac30705e5474e38884c6a3a3171c8e7c6f3239b1d642f251cb8b8e179286fc28521bd472617e860aa38f1d4c7ba51c5892613628e1c4772383048c23346718ce246fe08a8178a37b1a7c11648798e6a1d22427c84f0aca21e2427c8790bee01fc04180810ec61d84384872f0aba) (ReplayFast.packedGroup 6 0x39247858def1d7a462406a81990e820824129868505560cac7954ef1837e1dc236ccc591d324cb417383a3004a1b649a38e728db3316474c932d05ce0e8c03380250db24d1c73246d99d324cb417382090db13b562b582a918a34a6c28446d987460e5c013801906e2161429e85130f6a147474f450f872e0e741d186d90482143a36cd3571851143e1d1839d07420e5c0138019186e3d0c287860a85cf316462d8e99265a0e5c03482e70db20ea41d5935b1e751b6603483971eaa0e9c9ad8f3c8cff096433f42e7a65a3a6403482e71c9a03540338ec518a21b6479e803d1daa01bc104858f23153b5603280691bea39340cc80d500ce3b1406180bf00b2009c31786350cf606ec18f858f1de2094c3a0832105563cbc8798f5d23460f8c7a746d99d32019403482e71bea4cb472680671d8a10841ac83ad0db240442c793451de10b9e99683a918b6316474c930d09a600949ae82e7268e4b6c6dd85470f6e4c043d842e781ae161426980c300d2019c03280271c8a37a475c8c231e821d04157820904a64cdc1208f271a9600e4173806f07c63b543178f390aa644829aec58f00d200948c593471cd936ee1048dbaa61b0e5c0348f5b07524c3479f535ba4861382996cc5b18b23a649ad932ca66f02c400c9336a6b7030c05f84c0a6b3404c94c43af8db60eba9abc0270032170c2e08372a65b0e5c034806319aa332c1cd8cc1261b136c921c0270032118c1b74e9998b631640318e99248613540a78caca487316462d8e99261a490c0a784930732018c6529323872e362a921cc591d32018c9964823a4860d7c411530d9d324d5c62c4e9998b6316474c839d074e0d64034932309aa4c32991c069029e4c8a74ccc5b18b20e5c0348e9909aa053c2498d8b20063c2299ece450742391a986c14f1e253a661cb84931d313d2e2c78eec9d33362c0a78f0c9b17009c00c836e98b7314462d8d8b267a218a6c5cc5118b2316c6c58e9900c63d2c29e930b18fd3d2e6c5814f18b13a661cb802700323a64230853d06e53a661ce83a100d2019c3d9814f26463aa42c7930c9b17316c6288c591b160e841d18e991e95362e06180bf00c6362c25f8cd4a67b0e0441a4f4b873a0e840338f431d7a163c9aa918898b74d6462c933d08ee316c628829710ce01a40338065029e400c9918eab1bc238ec41a858f0b963b7c2f28f4b0e814d6662c933d26af01a4031814f194d4cf60348063267a362c664533d98b60e5c06180b100d2362c79e83a72679316e628829710ce316c62c4e9980ce00949a38e990f654d462cc82a49b17314414b8d8b10cd3d2e3a890112531316e62d8d8b890620d262dc397018602c421b802700320dbc230806900c6009466493471d260eac7484c59872e01a401380191e96316c6d58c5906e2144c6c54c5b80c601a47a58daf00ca4d4c62d5337a4ae090262dcc511e96018c0348c5b00ce364c2c793551b313d2e7a5839726a24c1499b535584121eca99bc39d07424cda9a8c3971e960e741d183a126a24d546d28db3092643146c6535580ca018c9a9c4d502a94d466db8da9269f009c00c934d89260dba0e0c1c3038218729a5c5e50c3a1d3a7a5c06318be01941cb81551e9613542498c5d18b2431462a4f4b80c64c8462f4c51872e030c0588063098610947a58c51086e3172369c6d30da23ecc832800b026131462618c50a6931ab4848820ca67f139c2b1850298a30e5c06180b11e9610dc628533b8f4606cc3fc4c51884a0a5c031933b18a2333a99dc063084a4cb60a78ca89e974cec7a5814f26593d2e212933f07463f347a553458e820ab4152534389ca14029a0c25f0d093d2e99f83a3073a4cec212829700ce00949a2887b26823d2c9a193478a2646727a5cf430b0a3d2a9a2c067004a14f48ce93438f6e3a667328e990412163c739534187460e5c06180b100ce147421b8ecaa67f0a5c6288425052e01a40338f551d8a163c778820926694cf621b8f54a67710941cb80c3016201a499d84371b554cee2128397073a4c1499bcda5266e4c2c6c653378a26363299ac7b71f9b3f342f5532d884a0e5c06180b1265a10dc6cf532d80ca018c0ad8397052e128c2308069072e109498293239e1e4c3e1ce8f08a61b082476e50c5804e006486251f780d2019c755858f2619458e289930a9c1302c48b14d099a1238240b98d169a1305d40b78d08a0af17048fb4c6d8b8e183211ec23d051d314e157825f20ad3146245847f1081311614b84a288af115c251432b818202fc195831c988721b46298c4102e23142436c86d188a05cc636486d82ea05bc62147d78ad61422287c50f06e10a5e3eb886d0be20a5c24c839700d2018c0138019261e4c8c653530f872e018c013801907420e64987522f872e17c40348063004e006424c88350a82151c43183730702169e8018ca6852f21b499b93350a961ffc2ec84990ffa10ec40285f126761e043eb806900ce01940318059004e00643d685410a8e4cb4404837303de13947558c8f1b9e3004754838301b204ac2d3803d052e48bc03853378a96019443685f10bda019c16b8291100a12643fe87ff26761abc0328063266e0a92871c015000e438a99dc06500c61bcc99cd20f266f04440a9533589421f32996c4a110194c9e180828906714c963fe81150f294c8e1d083a70a8e))) (q (q (ReplayFast.packedGroup 6 0x37d431786310be2411c3298d8b0896046400880f503e649c4249886687b71e0c17380d500760e5c034806700ca0f6c7618df31dde03c483482090c5e453432b84c30e8e4d1c1588f5487b71e0c17380d500760e5c034806700ca0e9c21281b90cf241c432a806f0cee11048348dd107b63ae2220c06900ca3b9c6eb83dba18a03c4225811886874d841a184250f060eac1d383db055a1e3c17380d500760e5c0348059004e006432180f10332110419681b90cf2195432d81190eaa112c155836f05ca3cf424f922e88831e3c1ed878306860e9c27982e7072e190c07882ad00760444060806908820c7c3c3844b096604640c98651213a195c8c18e828f0f0e5c1738783055a0d0c1d383ad0f1e0f6c279864301e2110418f819901aa01a406080b100b2009c00c828f0ae2161c1b7832b1e4e3d04305825f055e100c258861f084a1e1a279c069072e019c0138019180613cc75c464380d201940138019179637a4279d31922d5110606a803b00d2066485081b7055e19e479386551d06046422590c486870ab41d6878305ce019c0348ec30b0e3d64130834287b709e415683ad0f060b9c088806900ce0194031805902aa0f6c2208ec31be6385c91d819901e2035433386630cb6460c3aa829322810f6e3c182e707b611063c8935487b701a40338ec30686097c12c8f2d05da3b621a1c06900ce3b0c06a803b0032009474881db044208ec1188d530c863b62158c19901e2035401d86310c6a194c33d81190372112c2618c44855b0eb43c182e701aa02c40348065003205b40ba816f055a37cc6a98e170332026411082b120a63a42158c06500d237cc0338ec31dde348483482090d0a18bc796868f05da48ac76c42ad85ce05d40b680690162019400c82ad013633ea156c16d05ce05d403480b100ce0064156809b1a550ab60cc82e701e205b43c183a70f5e0eac0ba878f01aa00ec034839700b238245d28d4b17463554890916b1a6a348483482090e821a14317863105620ab46a3865705da1d1c6998081223e1864322844107b613cc1a14d2180d2094c12f82591dca0bb476947af82da01a40588019266d1e3e1d6878305ce01a41cb80b1003218243c784e10f5e36e40b6816f239a0e9c6909337813634228e6c0691aa6060c70b4db9875a18243c784e109861e0c17380d5007601a403287911b7237cc8e68199229936e63c182e70f1e0eb430484e10f221ebc26180d500760e5c0348065074e34848e6806f0c6a19ec0dc8199032e36e28e6c303060a030405893529a4301a4013801903064d346a547af875a18243c784e105ce05d417f879188ee124c24f87970f321e8c21d85cb08e61bf48e6478f875a1e0c173803b02224d843c887af011a05d499b818926b6109403380691d861e3c6908209224608e477747af875a4d843c882e7022201a43d781891a12354c9aac4250f391ebe30486030c0e1e0c3d78d21084a1ecc33b9171047934860348e908f231e0c034806703061e446a98d2b084a34849aa8d349a4301a430486030c0e03040589171051e08e4690536185ce3b6e08893108f230b9c0ba8183266e181c3c1803b00d24d6c21282ff05fa0ba43c88edb1db14d6e0cc80d5018202c48a8879d229a08841819353851e448c33b533785ce01a40328df319f6109499b4183816200640c182fd01314cde0ba82ff0f393b6e1118eda875b0eb40cc806500d237dc173806302224d4c62c43ad872e030c05883ad086d47de32d80f10eaa079c30d512fa25e466a76dc6090c0601a489193651cd936ee13082591db508f606080b1047919de6dd80691cd90eb61739361075a018c08880650cee055426b93368cef01a400c8025232a2fca1d6c2e70842044403280630cee46449ad815508ee124c24f87970f321e8c2e585e50eae1b6c1ae83ac8cef1e0c17380d5007619e4838806f0cee18f403486070c0618249b19199044247dc9b291231b7639b2891c01922454d9606080b122e20a3a9b1c06900ce34ac834858f1a694d86261878301aa06e49adc0bf02da008c03482e726b605ac684535b82da3822649c0b1003208dc04c4619810206fc30c478380c601a41cb935b26c2331c3c18cc9074a32e42708c77804e0064257836e8f070b9c9ad93610926018c034878318ed1ebe00c8025047e076a3c1c06300d2331c06e806518ce0664078806719260e5c013801906de32e4411853d00b2108c1ae8783104e1ebc0f681ef0c3d4d869ad806300d22e241738111072e030c01380191b1e135c249836f266e32e462483e307da33129afc5b708d54d762b391b2a6b701a403180c3017e12e4665534788fe120c9a2c29710cd31e6034806318eb31d463c839918ed32561cc8c94a65b312c1cc8c46a61b32741cc8ca098d301940318c65073231a2411c39710454c0601180190926049a96dc2af0e8145368a6806ea2fb0304058917122fa0a3a921c397269e31628d1c0bf00460bfc0b551898d620aa2890c02700323d3e22e836e9d7b172c2f24e9986ba18a6314844e9bdf06cc2674c5b81ae0824129864520aa18bc002806e98b30e5c98246d987423c72287c3ab1e1d0cae61683a718450b9e1cb8c5918b63a6499682e707420e741d1850f0656163c270450fa4863d242698f428657316c74c84e11d324cb4173850f07460e7403380650db2) (ReplayFast.packedGroup 6 0x60c1568397018602c41d68359073a10dc63443ad89ae01940318183055a0eb46328063030601948b18c60875b01941d08c59075a458c6e544d783060ab426b84f3073a13540328df122c6373230cc20904a6413a2bfc62f00dd13ce03280630306135c26a8c6a89af0e5c1568183269e0eb60328c69073a0e846f6432f87323342188c43d089d0b9e21e8650847b402430641838686060c1cb802700324d3411e42b1a01617aa11ec2ad06860ac40c1823d072e009c00c8425106a0e04431853d06e108f61cb8311072e018c668934f2641060e1a182b103060b9c0588019047a495c1cb80c30162018c21b84d5092633048d1832e86fb076c28a432f8222018c436818906ba1e5a11ec3430562060c1cb80c3016210dc26b84930482018c2e08823170d08d62e185bf0945060e15882ad00c60eb411a807d00fe4cb40c18c71073231ba11ac3ad055a0ac41be8063047a4c341298c7901b6066417380f100b20cbc2bf8cbd046a0cf40208618846b018c64d8c87046a448a1d6c2ad05620df4031823d261a094c63c80db03320b9c07880590afe32f419e804109e6190c1d6832f036e18640b6817519364cb46498c868c87018c040807f0efe326c63882ed066913ce1be825301b6018c1908cb525d6018c65e8041067a06641be80f100b20cbc3298619193613cc1ae8118865f196419786468aff0ab4158837d00c608f4986825318f2036c0cc82e701e202c400c8399084a190c1908cb10afe06e40b6817501364cb2321c25301b606640318059037619e41d6865b010201fc8c18c9918de0bb4658457f833203c40318059075a020403f8c9905da31ba279c06302de4ba21d6c6790cea196c322832f86fe04c211ec2b106864d8415682e70b1e31e42f883ad0b1a018c3018609065e08f49b2867726590eb6156806305620b9c9b0858f0b0e13cc204837d18f206640788019075a32f406e857f010201f464c9251188d15fe13080c1017e018c02c861f05560abc6588441865a0c721d6c2ad00c60ac49b083430b1e161c279837d0be231e413c8399171a45ac220853d0afe0ab41cc82b1068611dc0318cd109a20eb499a87b28aff018c00c808100fa326c9288c4a875b0b9c15682b100b20eb41af887089e7334c1cc8cc288830ab415882e726c20d0c2c7837d0be231e4031827900b214743c487b510f60eb465e842510c6134466043ad84c21474204833d008247dc39c857f210a1d5c848820e86fb019c0318c9519210ac61be82b1055a0e741a1839700ce0eb41888e24875b0ac42c782b10686490c1d64311818602c4013801906210eb61be82ad073a0b9c1a1936101e238cc2f89069041218bc32b87b72306421c3dc437d85620ab41ce82e706860e5c06180b100b20df43478437004e006426a849306de3d2a1bec2b1055a0e741a18397260a124c1a184d500ce4c8c75f42b1855a0e841ce82e706864d84033844109e61954158837d1d76458c731437d872e0e741d0864300b21a3c1be83ad1ce11a3e0cc80d501e241a410482530c5e41c432b90470e8e0e041bf91a486fb066406a8397073a0e8432180f100b2458c1d68ee920d20824129862f20e21df4832865706fe1d1a158c39d07421a3c15891631a990ac61d0839d00ce0ac48b18eba856305d403e80d500760e5c02c8019004a0ac4037837d0cb218f4889809086fb066406a803b01e21d543a381eb03ce0df41bf90408d1f1a3c1d080c3017e12fc6af468f8742398c2f88397073a0e8432182b120d239c48b5858d065e4d9433bc221225d0ac60ba82b08cab0e741d08069267a458c70f44f385ce0ab49b0834308820e741cb8069004e00642798f4f267913ce1a18397224213ca328c6ed089d13ce1a193610be20e5c27984b3094513ce1a19361055a0e741d085f108ee0b9c0588019013635340ba879d1f9a1e8a220c3a1073a0e5c2208c7709a23d12220c493072e0e741d08643088213cc32893230caa4c2c7434655818202c48b5853d051e0c1432a81150f320e043cf465590320e0441344f38c8613cc328cee9218a39c2321d357184d13ce197916a8883124c1d0839d072e110403382091cc6431475d444181ae00ec037862f09260e841ce806700b211048b1877d0f623aec723837f04a64c4a220d32307420e7474343db82ea05bc687434385ce04446c74311a69a10da156c78305ce01a41568e3b068638d418883db047638721edc0b1003202721d6c58d22f90c46034803b1a2e033c18883ad0c7e024411091231c390eb6188806900ca36f4078803b072e195408c8e1d089643142c78e45074e392a188c0691a2e01946de80f100ce389c01d80c1016234241ed8e410342097c15791830cbe1afc70e8311063e0a3c1108231075a38ba1edc0c1016201a419682ed1c5e42d41d6c06700d2389c0df825900fa0e5c02c80270032084c349861b1c3a0d6c8878e4486870b9c0348065055a36f407880671c4e1e0c83482530c5e1a3c32b91831c820d0c1d68d171a120bb49168e2e875b0b9c3c182ad00d20d0c0b680671c4e41a431b86a504a6082406b80b1003243ac04c434380d201946de80f100ce389c83486310ca600ec1cb81190896362c1ae8e44855b0b9c3c1803b072e01a40338065075a0ab41a183db014e06640cd8de11ba237cc6eb83a70756109483482091bd2)) (q (ReplayFast.packedGroup 6 0x1c5437e86f30ba210ec8da50f3a1e6483a9e7c43b279b493494c53cb88fa122454e508d8e5e4eb27bad08d1ee917a614985e8a6bb171c9ae4fa98ad63ea29e4c789190d471e3a18487238d4a7694e938ea78f0a4c9e2d3c50d5a0a8a9e2c4e70e42140a9dac08f27694f0e3909246a78317242f353bf809a02829dec5f7212d4eee2b285f720e94ee62268dbca76f15943a1871710414ed61b1937b07f20a9c36f859f0e9127569cf89d513c20d8c2fa87630de6114c21d89baa31346242fe53b38e921cd49d653b188fa121c5895397806600849cb53af819202dc9ce53ad89da15dc2ab53ab811e0fe29d4c565274f0d8c9d2c4e70bee43428f8d1f10bf94e8e94c8a3aa7430bec14c831305e54e7e2b4856d13a94e76147914ca737023c7c1822ca73315b4737539786aa0d1c1be53958a2a15241b75393822a3b4a9c8c1830f99232624088c8a71f0a4c151538d83660d2a9c5c30906954b3e1b184f28d1f1a3c52e4ed3a59e3b4a355c3090d550c9e33986c703660bf47de82f102be0c1c0bb8327011a09e41245389890e4e1e2b28624a3b7086c10c829925fa0c6c8ed52578b8e495a8a6c40b22994e162fa93838b8e15a484b4e0d884a38329c0c11526b14dfe16e8330a6fb102c1f1537b8d5e1ac437985fd0b3a114a7fcc5f71ff147662b291d89ff315947fc51eda3da11529bcc43b24d54c2e9858b4ea6ef2c7488788f8a6eb15948d9537386c63f129b8c3630ad249a29b7c35307c54db62fb936b8aca1b228afc16b22bd236623e88d8a6d30a6418d82f0a6cf17048e45365830620129b1c2e502a54d862fb935b89ce158c9abcfab0a054236149908ca5bf17dc273856325bd4d56598935389022c329a7d1cd0bc9047e045844708ca119c1a3811f00694d362e8876aa01b403426453478e661c5c92353378916120c58a533583062052996c18310251f860c187e0a647060c4074e418b9639028e9c70323a54c86074807aa633121c2f5531388761caa986c48115a546ae2b191aaa61711e458f53059d062cea97ac5a505454bae2e983090c1d43162fb84ed0b9e4312974c6f30e4533ee3b090691fba33ea871d0e30ee94b9623e848915454b862438489156d4b16149910b253149f6183830925fa28e2938c2d524cb068c082816aa4af121c8d94ed38bca1d4480886ed1da549369408450a48742342f546ab8d564a62918c5f520e93fe683487430b423fe2917cb71168a17d48ef4ff1860e3fc2916c7510bd548ae36487430ea23f5c9a885e6a3ef06cc0bd51f5a3da114a8efcf8d22e5476e2df85bd25f2177418e51d989da41a2545c48109162a2a8e6d25d0ea146f621e84a70b8e476a8dac44f08e60e642634fdf887a46a47ef844ea34b04544744ee5952e2bf47728ad8a3470c1c8435199a3ce1d428bec05503c145ae1848f36a2c70ca484d85e6a21f10ec8875153a49a32aa8a8c02103c1453620b8590988b31140ad51418bee0a4c95951339f9617aa862d0c5224d1dbe3b785e4a25f0e0428f512789da15dc2af5123838e1452890c3611f8d447e0608034a22711dc2f9510f822a172c8ec50f38dea1ac494c50eb83b21452871c753210943267eb82a4a18b1cac39950a18e863f5c94c50758d921d4484250698bee477a829c2dd05a1410e242848715914026243847910813f962e38f889fa304547e8479583061e527e8c45525020aa27c5c1830ff93d3e03d81529e971214243847915493b962bb8fe49db330ec2628be29d0717dc2b18e829da71144748c5a505493a0e27391de9cdf17d42e391b29cc7172c8d94e4785ca3072720c481236538ce06891509c5f06ac09e4e27833e410a3c8c0d90f2138962ff927c9c3f03648644e0d86be4b12310c0d90c4120862b188209c1303949184de1807e46626e8c43f0959373612d82128ecf036c3b3476584ba1d923aec0390eb9077e02a81de8eff069c3bf4dcb834e05aa6dec563248d36e6184873a9b1706b48794d5f81ca495a3aac05d0ea9351e073874c8ca714ac32947c58ada1f12695c04325c134860d38f789a2f012c8994d0f8a3a185a67dc5a10959325605b906c8f7b158403f808300fa02043de8c95045a1a647ee84ab10a51ef62b0807d010217dc2fe91bd0f79321664282091cdd1efe20c83b28f7b158403f80830ae215bc3df91b50e6e1c2425587bc9937048c2354c958ae21f0a649c5f50bf2217241fc083107e3dbc4294c91838a07fa643c29905a531e62e8860c98ef15ac9084c7184ce0812637c71d0d1131a6017801d03c131960e2820298b3035c30b4c4b8b760b5a623d03900e131168a9815c974b039404f4617a1c6185a436c41d224d20d60df92e490470144093482186c6491a3dac56d13590f6e1ed92651c191ece25784668f6317542e585d116dd1ebe07584de8f3f177c1c8479d822a48223cbc36315f91e1e01c87868f230eac2628426848f038412341df8462144c0e381de847b171c11e478f8a5e4bc23c4c1cd1fa11e1e06790748f07397c1048e6c8eff105425e4693896247d2347c68f149e11f453c468f88f2120452b467783520c7232ac3030665194e2d885ab0b6e073c328c2670401026602780988c8701fc07c819d208113ce2b4850089af135c41084811031135e243847d10690eb61498f8a868715a47c442ad8a3a4bd20c1c34309ae) (ReplayFast.packedGroup 6 0xf84836841711ea15042b880c90066087c2b783470816181c2b083d512ce4e9c2fb854b1e8e10f44e18b4b157a0d74242926892cf15bc9d4938891eb1a2c2b785710ac20f5447a8d4d12ce3b5a47ac3d50d1615842b8856f27de23d247fc1ff0a7523d683680c907c200cc10f88ff0bee23d490e93a9238e2da247fc9d127f51a2e74593b71d16434c345908d13aa3efc8a393f727b64b3483683e111f2105c8a6803300420d1c1b1909903c615047428e8d1cba147447f51479d161a2c2df908d13aa472425888e90bf2451a745c68b0a8e4234345906d07c2102c0198021068e07842a5922f06c63a2a917cb4d25562afa8f0cb3916622cfc7068aac9ff32d9c5ad8b6d1c1a2b2a345c68b276e2754846868b21a63fe42fa90d3259a451e47c856920870d8c7d64ff9a59a241a345d08d0d163fe4821512389f2448a821c3d51a9a3b5c8de89df16ca15ac4b34ed78bea271459c8b45166215ac92b4e99968e27845b88b5b0bf215ac24386249a9b4e7c5a38b6716e22d6c2fc843d090e47624b3d1bd245d1a2e84689d507aa0884821906d07c2102c8a68355068e14f413c85490a2a4464314823b04623a645a28b3112ce2cfc556868b06ba10940f481ed197a3b5c8a38d4ca08742341ea935d16722d9c8de8b649d3310f48218b59156e4b8474c9084a08710f48b991bd20861c148f08ac88c532d1c5b88b6d159610f49708628a6bb0f549ae938726ba46f42b4922ea70f4e145a2535d968e2dc45ad85f9087a121c9b851d986c649a28aec48506c2113a846d08d13aa022c1ea915d1ff2476486993f705f64b3483683e10aca03240638417006600c42a0821f02d63f6417b8fe10b6a17cc23b935d278610f49c3535d91fa23944e188f6a3b30f5483683e10192102c20b93af006600841a3854127b6078c10f820126c2152c17d856523b23d1c4e18abd1696109474d49c3887a17dc27685770b9e4eb44e187330ee61cac9f6860ea3b32d44561897b16c628c41ae842503de3aea8aed08d0b7e27541ea82fd239241b41f080c9018e102c20b80310a8e46e42a0915d0962457c1088e8323b223da8aec2fd07aa41b41f080c9018e102c20b8031068e46e42a0854b22ba4ea49398f47965e2aac7a38b36a2bb45749fc508da11a4d749dbcff92747170486982fd239212c483683e10192031c20b914d00620d541a391b922be08c428a535da11a434c4ea935d27464b349f253a38aca137c23b8e6ea70f4ea4472535da59a4d8447e521b88ee137a8aec5650bee4fc43b182110e12457c8d4815f22ba0bd24e1c4ed087a17dc38187310e8a46a49f391269333057c10882f68abf46f4243935d0b8e26644e184ed0aee17943a8874f0e623df42af92eb0c1e08444c58307243542369d185f707aa4e1c9db94010aca14f43b0908d16a9500683683e10816105c1a3853d0a9249cca0054038aee173c306540196822abc7a3c57706ba10947a353b7a76e15242b293cb1cdd4e1e9d185f70a924e1c5668b4916ba15941ae848527ff10f493453878a9217dc9c38abb0aca12243125387890e40662fb93868c530d743149018a6970a4c9a553fd86c6479a8e3cb51238e28c29e1c36327861bc422753efa74e48c49f748f5a0da03241f08033043e031c2b285f701160f549fc87611fba4fec8d488f502be0bfc8ae8fd8a7f74ea45b453f9a7522cf29eed14d20d94e8e9ee93a2a7db0c1c14882f0a7bb4eec2b293a727d94ede24385651cdd4e8e2fb93a3276e2da29d1d3dd16a22cd421e93a327eb11f458c53dda712158c24393b58bee18929c4d273167923d62fb938911e94e8e1b191db889e4f7437849d5a3b627547fcd39707c127568ed8ff913aa4fe27d4cb4716ce27849d185f91f51275608a83d527ea17d483683e1273e275406480330e86087c7eb921d25324ed451753f9a3b64fde9d7906ca6ef06cc35551db82da0bf483683e10192031c205841700620d541a391b922be476c28a927d846245328edc16d05fa0f84018906d0192031c20584172372457c7fc8021024e05ac1a3835506a600cc9fa811526ee453413c927d23b64e0c1b18da8a70729f498f8a2ea4fb17d45b28a850ad249f47c853779ff205b49fa85f527064dda9facb4716ce17e421e81150ad20d8c8fa53e784224f9a9f9c15f05e9274608a85f713a2159c8c4526d9fae0aa24e8c5f713b227244e8856324d94fbe2fb89d71676159c8ef536985320bdc9b4816a9ff304542fb816d20da0f8406480c7006600c40b58ff9043e15943a18fd7275e0bec17b93e985220a9a7fcc3e1068e0d54018906d082e102c06380c9022a05b41ea82fd2372457c1088e8327d24534118851527de15042a591d91ff22c6c23d8abca7e33a0c8ec8b62a7df3a0c9f6d27316754fa61ea816d20da102c20b91b907c200c406380c905fa457c108834706aa04542fb914d046214549f493eb8aca41d29f4ce831da647642448b630a862b0a9f3c15f05220bda8afc16b22be0bd29f2d3a911f546ae10891aaa7c710bc8c353b5822a4ed24eac11513a94f869418454a7bf084490e53dd8e4220829edc299243a0c4c2ee82df0f120b4a9ecc38109064f62926c47b087649329ecc5e50eae1cb428f53d789ca17247c453d58526175c30e512f89da15dc89753d3a61a2ba29aec5f526b94f4694d82a8a36b)))) (q (q (q (ReplayFast.packedGroup 6 0x17e42fb8a1ca3771d6c8dd50358b3e16648d94119823240d40dc540f8ec23f747c0437d8ade0df29ffc3d922d54fee2e0829f09f216f29f9c5650ada2782886c4b322194f46240848b154d4f268e98f6ea0bf017482f524f9cde122c54d522189da15dc910924ea75f15942b689dea73b08449f9538389664d4617f9056a66312cc091849708d94c760918192a60b15b44e253038b96120c8d9529782be0bca93ed31d0c1d471e18991c6a3c303140d68fd8a38b0c1c34d516b8bee1d847ee87490e6a12ac253815f0b42165c2ae876b04224f4253bc11125411b16240823c8d37177414c82ff14ed08ae17f869b0d8a0c8c18382f103260844046822aa21b1264a074ffb8bea17e45a34ff98e861d247eb869d054e08b404692969e8b17e49ff4e8b8d92349e361832882f706cc9f3817a99a311e47fd4a7785e21e2498249d1a43a0c4c9e4440b868e0f821eac4730df61c121aac5c70b9a28ea1a9cf890ea2168c35441e38b324cc208fc68b238a0f841aa8353006641b420b840b1f7e12441ea811f0ae2402c0f18cd114ee27442a09257229a09e42a591e11a4e3fe42fc8f6f27061c24706c5690ec527461ea8b65168a15a42fc89d094ef031c0648a7716b2150492b8b5b16a60c74513820722d533460f1811f092233445a393851671334624883e106aa0d4c34585c30bf233445b38569212e17142e685bd053228ea668c3d505fa42143a887532022475459fc2910545078e08f81e30d1527567a28f57073a33420f1d06d082e102c80583e1068e15c41aa8515006249f417e8571018e03242e1917b22bd047e1f08021006641b420580b71f7e12441ea8e8b013a078c9cf811f167e27542a0854b23c217e48868d27963a2c8c7068aa2967f2d642a0854b162a2d4c55b83811d2927569cf8b4516ca17e47d68d271d35047e24883e11d164e7c019906d0192087c1aa8031082e031c7df868b01160f549a882fb243a047c0b58fd927f60c1c4ea8b4716722cfc2e38fa989ca0d0a4eac5f90ec23f747b78b2b13aa1daa08fc3e1006641b4064821f243a3a2c9cf834706a6008498184b3023e11ac23b81111f5217d49d7535189220f84745868b273a4e7c1f0834706a6008401993030966047c235847702224d442c9934e93a31d847ee89d0a81f048c236540d93c215ac5b354058ae247229f3c66f0ce63f5c2fe859f05494f0e0ec81d700694c26240848b1545326e2b58e6e89231a2c64d9309095e124486984d8a613326c1f0835306aa150492b854b0a8e0f549b0930920864f0a984cb2115862d4423f9308a7872cdc8788b1aa61317dc59e8b2116c62b0c518843f09da0a4c984530585c2321a917c3090c21471625790d3238941a69c78a1e99370f841a383530d16326c8368417081648bc80582fd07c200c406380c920d20f548af8211280a159498293c327cd50168368417081648bc80580c707c200c406482fd22be15c41a3835528094b467eb92d0a45f1a2c91783e106a60d1c64d522fa0d20f84018906d018e05ac74580330192087c1aa84171f7e0f549ce82fb243a4fec9b0922ea817287c5378309169148be5b489d7245e2d82a04c0e30b21501e2b29096a80b1454a00c2310b21326e2598c9aa6d30a649b480ff05ed4fee9fc85b50a7623fc3c4827305e94fe617b82f327e309bc10f50698d1641a41f08033068e0d4c010930327e212cc08f846b08ee04442b285f7275d4fde91e8a30a7e3477c836840b082e402c1f080330192087c1aa8031018e0bec7df816b27420bdc2da88ff0aca17dc9b087430ea642142f385c916c541a6345906907c20d1c1a984b30bee15949a8506987c200c483680c7019217dc1ea939d05fa457c108856520d2165484b53ef8ac6139c7f253ed8b4a4e229f3d15f042241a29f2c15f27a30c1c17a53518e863f5c232846b08ee04449a891b2a78716847c751638366458a9cec3e1006641b4064821f0062031c05b915f0c0e4e729c4cfd70e2e0a9c9c48506a76f014c1b853afa36643263a1859921914e8e4d18483136d4e5e9e88dbca7130d64088846aa70f125c566535d96ba4eb45aa52ab83664af28eac7050eea12ac8dcd0151f23057c8ea4e8b8ade4e5a345c68b1d163e444d9856d15c60f841aa83530bf246e4580925723e2281a8dcce8b0d163e444d9856d15c617e49554f918d163a2c57183e106aa0d4c8368417081617e41ea8f9115ea151c29e8b0115f617242f3875120221c0c15185a5094d3e462b891b914aa15a49558b0124ae16445818a0704f20c247c852ab8e861d4c8428b02a11b09f47c84e8b9d160f841a983550d16495c2a083d50aca17dc8f8908ca5473f5c9c752578b7e0a642ee85bca247448c10f522f8ace35328efc56f20da0f84205841723724e5a8e3c2dd190d349e1f88d26a28f15949de508d94163534502500b8ae246e27a3d00b0bcd3a2e745868b0ade0f541f093970a7a15249d18f47160a2bf4821c5651a993d1e2fb93eb1daf17dc5788aff153215942e492b69d174d843458e8a85f30a6417c4e8d887e2b62745caf927762bda6a6d3ad2062500a4eac5c90b962c8a4e8cb291ede2d124e1d2a30e45259e21d8b0e91eb04f40ad468b8d1641b4205860509ba1a2c2b7856107aa23d42a08967138627442fa904293a317d48ef8b389387152c7fc49678d16) (ReplayFast.packedGroup 6 0x4c4a521c76b143b0c1c84549bf82be063236ec6dd0e45257e80e85b328751cbe308873b1425151690f855884530584114936513461514397895f05fe1b249ff8773163a36e4a22861092bf2d9c8788b208e5f2cf458485d10ed60c1c184869b1431151653e8a7f14d20f646a6854114f508a60b0854526ca268c17f872f137e4ffc36485fd0ec21dcc34f8fdd1b722874509829927ca08444af8229137528763b08fdd0d921dcc17f86111ede0c1c252869b09ca150451949bf93461d847ee8a1d13c24a344df4a1d93461d847ee85fd0d621a7c9b08b2b214a4e3c0af8a3b05320bdc4c18211045309f411444a58ec23f7436487730ba218448528a1d09491cbe4d1872f05fe4ffc36485fd0ec229843b986b11fba1844852830702be2cfc1794a1d860e057c14882f28a8b05849b289a30a8a290c9b286c90ee636e4a118b0d238a2872a11d3650e921c8436487731042508c88683592749508e56791c51401290e9b08b468a8b268c5388a6d0d921d243b98721280629aca11854514854f9617882f7060e057c3b5859709514e7685293e50c2147168e286108e5f299453890f1150d184e36486130ee6487a309c6c90ec21dcc7ee872f0c264c0c2ac830727395116183869b145d510e1ac8506a8831c746de543f8ba2174c507543d9b723fae7f5938ea877048c24c8466a873139c2ac50c9a1921daaa1bc7d7045a50d634f8724a86717e42fb89c498df31bc10754318bf217dc59c52798e92139c93c52dd83de14822abd2dd0aad491e22992e9248d2ab62fc8aaca8470d7c6de43f787b20fda8d5c3d906c60c447ef86f102be1cd48d582f6a8370d8c7a553fb86c63d129b2c565273d4d761a88394a35f172c8d75323818e10da98ccfdd09513f1e2428ff51f8d4b861ae8425090a4ade7fa8310a45b47f40599168a3fb0bdc8fe82f2a03f173c5504f71805e00cc2244ab584fa4c7a0b0c54702c12aa61ae8fc68f6b0a6417983071ee23fb2334c1c7249118a69c78a0082c315240b0421d87de131a0b0c21d02c1153e21e83d9090a0d74212844f07ee0df636f86f085cf165c8d942d98b9a425a0b0d38305fe0df40b089a305b24ebc3b1871505ce2abc2428fe685cf1d8c384854f090a0b9a2a7c54f15910b6624382d927e6171c2f4856d0aca264216cc487134648f416c8e6f14410b66243923d1e8a0d744fe931913f1058617f938306fa4b2416c942516663e3c5ac401782c219a400b42d9934618a416c848925c22aa41ec8d4d0a7a2ad216cc7630de648f44f982d9142d0df64d18add1f1a0df45738a8d15ca171c95b437d9f1a0df480f848b0f6a2a6280fc9a3247a281c9ff8a0a9f1b15b42b289b295bb2bbc5788ed72461189e7c693028a9f0f648b942e786ba3d1210ec2e72706153c9d7829905fe189c56e901f27f2007c019821d06de15bc891501fa82a1d8c38486f302be4c0c557835d1f8e2c3a56ed3af282a1d8c384829905ee0bc40af830726062abc80f835d090a3fec21c92688c4f4ebca0a87610e5e2ccc5ac83d90a7a4d722a7d3af05fe2b941becb0107b245ac58242e786fa153c9d08add0c4e0b9a857c01f00660dba313c48702be4fcc98285c70c4d2b769c18a8b259239bc314454f86fa4e849c1815f243a084456e82ff0a9e42bc9f9454f8f6a50bc573854f1605489e2fc85f716612b76a178add15da3b5c2a7c3d919f50df62b7837c85cf268c364875105ce48c42f584870ebd0df61be835905ce153a8eac59724d13fee2e0922685cf268c17393f31ff50b9e918908525924c143a8848705cd153e9c1829905fe153a3dace6f09162a349ff8a948a9f268c2a793f315322bc4364848b2459153e2e39231210a1ed43a7875323aa3df4306854f0ada26ca913c4f5244d4c661ec91bc9ff71b2431487512631268e2fb8ffa8c532aec59a875f09123d121bec29906fa268c17f801f27f2057c29e8628a06b46ec35890350545189e31393028c534c8c9f986290bee157e2fe86c90d621d442af5323a46242143a8870326064c162b29304a60710f425452c98aca15b44e649a3a7060bfc00f93f902be14f44d190afa10a48c43a887b520221c0c97a84a89daf159457649a39dae2c0a3afc35d1575157e96482a286fb0bfc14c94270a7a1d7c1be84f909ee506c99193650306205440083d90abd0df617f8299284e1d7c29e938306fa14548578307134600cc25b84a327f60b04791475fa70650bc3af84f909ee506c99188190ffa1594981475f8a7a4e0c17f8515215e0c1c3af908727e51d7ea11943109161d7c54c54318c4a50be2fc85f715c550b62e685c9140950ae578848b153142be85781db053e0bc280fcb49168a271c80f8b40a8530a4c2e682b2a84750a45788aeb0aee2bb24d1d2e1090e122455a89a3203e2aea527d423149d50a635d8af0a84b2ccc21e8aeea847122c51f4ee589462bbc5828ee51601478605c91e09e9710ec9344ad1883e032a545cad11e962a2ca1153fb805e11249fd53cba8320bc2568cad127965092568cad115de120c5475427810e00ac9fc5425957211ec58b542395b211fc54b54218b8e17342e48a36a583023496051d3a3a64292a0fc2f305ea0224a0c541d810e022417a541b85fe506401a816727f1506614f82a10069505e0c980e102a950562fc85f71689504e1ec93c8a823)) (q (ReplayFast.packedGroup 6 0x2b3a34dc9a326ca1cbca0d89ad149a1f0434d894d0a960c1c13e8a8d06460d7ca2086c28f8350f4500472f95ce0d8c21d91da83a7005c17f84b122564fe417b8b4703a63dec92b461385fe05948f04559a6321d822aac5d10c2618322a2d435045d13ae2e885d3142908ae273822a89d3287c3979068894b47645804229a8362c3a0c8c24109c1058621e8e8c802f129423b801702c206445a685f71396159c1148b4f09d216ec1488fe902224ec457484b308cd13a600b816103222d342fb89cb0ace0bfc5978b5113922c4a252c01702c206445a685f71396159c1148b4f1cc62c4a0c8c017045205840c88b65094a120458e44a582c2005c0c88b1d02c208a400b819116ca172ca18939f236506460b084e90aca0a6414885bb0322005c25284b3238617dc2ac84eb1366171c2f2843f0bee1d443a787030e621d147be85451edd129600b816109d2064414c87c1094a156414885f70f8626cc21d85c70bee17948de87510e9e1cc43a28f7d0a8b15542a88544936748f450747c3a47a280a2acc5f71382159c2ac47c195f2121c2754559a47a2862275c5f713b2159c9fb44e98322005c0b082ff09d2159c4ec89b91382171c240916a89d306442fb801702c20bfc7208b0927fe2c82252d3b1261906460b080170452275c2b382ff16d24ffc59d4017845206441488299002e27345ac9077144d005e0c885bb002e12cc8e18191139a12941488161273e47bc8dd44a5845206448188017096616eca0a8558802f27340c88299094a005c24391c5140e2c0c1b2c5f523e1005e0c88299094a27341aa816d1346326c4e289e10f861f044d98991087a487c2f284e909d61d443a786ed0e063df41888451260640541b28113002d326e4d1856b23e2326c51d4017833e005a7f7cfd5067127360c882911333158c9e24191832226644e6856b1662489c17f8b1513922d6a521c5f7281d078e0f185029333290c9f7819105fe2662521c19104522ccc8788b16939310fc3b1934d0e120c1c94b84a88c2741e423a419185fe06444e48ff90902184c52189bb0b8e17e42b58fee9487184c0c88ff909022caa309c9c90c26158c5214fef8ed61d0c3b183071fae1c2417982a302be169425446138ac63fe423b89c90c2612cc2fc82ff02463fbc233815f0872503a8b5c43f22d53fe67fc89c9032205848d751b98ad615628d7c5f924e626ec9cf8e62a2d728742f24ff98322158c81a4a1d8ea21d3c3818f7d237212a23b7c5c70edd27260c88a1d0b8e27244e2856309ce3e224e4c56b1ff228742fa81910e861c5c737848126aa493c4e48dbc9ff3064450e85c70bea45ac7fc89c50ac646ca7fccff922d712042438ace9ff315ac8d94a1da60a06444d18e4116211cae2fb91f08ab31d0c38b8fd705520a8c08885a3288611aa115c2931439064611585f9094a12cc114903105fe1d0c3b08fdd03224f94108855902be12a421c85a127d915662fc86c90ee60bfc1798307269a3fb44de85991ff10646114822b0bf21294818819102be08a42fc90310ec23f748528b2c832312cc17f82f713c608442fe869f045a02340c8422b845612941149031282a2d1458784e722d61cac50f921d04221e248e385df168215dc2ac94028e57139c259872b0e8545ae1148b4884571294091822a9f0f158c7c34e99890246ba115c229168a271c5379031096625a413e822b0e2e4a3a4e4c3592661184e252822905fe268c30984871d32158c2fe87490d621c848d592b313911ed6a0690348c274d8458144a58f6a08a40b0941516d22bdc5b289d70ace0bfc59d916b0c2615442528b1e8f6b08a4818941526261d847ee85fd0d621b243b982ff26962dc45a2938f260628e40af87b4a69708a481893a7262540c62b5856313bd15668188558a68f0bb416d531384524d8458052b38ad60aa49dc9034a4e715ac81a522da68e50e290fc5cd269547162b5856313653e1e2f28f87251d456e2e985d916313da6392868d1ed140769748dbc845340741148161169a2cbc8788b12a03b08a480e89cd244e15ac3a18fd7271e289c5ad8b150d360c1c9a6510b860e420a866c15f2149420e2e8843f21063fb280ec22905fe407414c869b060e26642b185f70e921c849a68dbd06be152c54e49998ac617dc59a8b19087e1d841ec8fdd133140761148563203a17dc3b091f11fba4a34506501d8ac617dc80e4999895a2664741501da3e2285a5a3c2ff245928762ec910b271d1cbe2ec8293221518a604590cc845308a49ed816105fe05b4314872f143a2ce458e939f238928760b0822927b618a40b6872f287e159417f8a1d14870bfc9ff4a1d9382159c521472f93460c7c5908b3d16ce2764518843f0ace0a4c3b092b31fba2d8c85285db22b6407457c472b85261cac21c93888c5305841148b4712be18a49cf86290bea4f6c17f86c90ee6287439751c5a7b617d436487730e5e0c1c3b08fdd214a4e740af80891fb2099417183308c534f6c17f856327fe17d42b187490e4218a44108ace8c5317d43a18fd70c520d8c23c8f4a968f08a40b08b4712bf12cc4af4b4793464f6c18f816d26ca1d847ee8b470e86139c8e29273243d2d1e5a38b2b160642948adc7430dde1b243888479241e48e42639111032e03748ad521f95b6282c21f872b8526176439551c59622288457382930bb2) (ReplayFast.packedGroup 6 0x5149a3818893c33f0c0b091e30ade170433b8ad08f631ec44f0467785ca0a64258830500420d2416082f3030219dc7cb807b051644aa568c36f07c2007c00c81d90a161e7e22491e3012a15bc182824d0516092c10c816105ca0a648d084b10b8216f42c785870f3e2b42526c7510dda113c50e8a4ca3c315bc8f0524f80f60552922c49309b5273617f89cca47b0e0459652078ada48c28f7c56d0e854686043808905ed44562b79114a18b398c2c8503d811648f2733c1ad05e534967398d250446399a731c0c91cc53dee05993229ecb09f41074f49818a40f2731c0b7051d05862b785c106062734181856f0b8245ec0b049c5816a03247bd48f5805e46820b0d0c5060602542b7801705124c9c124833521520bb40c4814b0222053c545831302c2398c29e94210bca1d4437691ef0b4a11441498a0a82c30254181856f051209241898317060e08448629245060e14f428989c502c221b42c284bd9ac23d241f88f6482c30a2480588f502c212f24e2cb5914520a4c4e248f591ea33547678ee584123be2252cb0f07b22ca20b0c40d094a3b940b08451240e3fb2922c5c723961d443a786ed1efa183c29e91ef0b4a0a4c2288a050aee281a91ec347006947669829230a3770f8427b83470a29445600f8033272943162b780950606061c00b50b18262002c3224db781e204c20c3c2890499025604a8187264e478a4e2d42516aa2ccc1ec90c4830f025418185c10ade4b5c0c289c52162273429e8187096634ac25193a1065a0c54102831f096e2a2c6db8ef919aa386c72a91151d9d42c62b782f3066a16e414480e3230214524e2c0950ade170496b81852742061c2598303139a34ac85882f705ea0c5c4e282a1027923d64ab88f5130108562a98214812b4e0c04a5153a3b20b92771c27d12d102562b785c105fe2734545856f0b820bfc4e680950482128c0c2818705fe34ac8dd82e502aa0a6415f82f2812b02548f1856f0b820bfc4e6853d1dc614542dc84f709f2128c04b8d2b010a48f4996803502ce3ef41199263248a454c8b48946a48b046c83b523d812e34ac91e815d030e472291ecd2b010a0b9491e8111023600d47698f8aa47b41a40aa806500693b8e04a91e30ade170417f89cd0a7a128c77151ef8bd61d4480882a69dc708dc17f8d2b1dc647bc0ae4ee3847608dc695817d247a3ef42f5829905ca319465591531dc63ac41048946a47b1d448088237022205f49f48fbca3df0b940aa8299057e0bc28f1c56f0b82478617f89cd002d476e0d58154894b1ec425242d385a647660a482daa38f09cc1004efd84ee1602768c419071d395e77e8e571da2335c3a08e00a387174c8f14eef81c644aa650ce551e6a0c8477c496799423ba41ce8eee8ebf2cd4578875f062105860b08966a37b05844b38ae4a04b4e3c81291e291eb25a42a78946812b15bc2e082ff22f614f42b785c105fe273404a80168cef0b9414c84a306920b1c0aa4095809e0dbc7e180950ade170417f89cd1a56144c33b82410b1e10dc0c38185048a032406391bd11ea0d2497c91fd059e054a47ac4a311e946f601982e50532128c97e8349059e05520d7c165063604ec0d751bb830e057233bc04f05fe34ac8dd8591050a49443058187030a3ef417a82990cee4d8a568c2e505824bf425b816515a146ee027836f1f860bfc4e68d2b0b0e182c122818521f6031c20e84a311ea4be41a491fd05822a2c79148f585320b9447a51af8bbe0a6c2de51ab8aca2c0a8b5c56d045d45a663f93151cb5456614d82d2a2574bb42c8501d8926138214dc29b2039438e0279066a0f306ac0ad507785ca41a609c8154a03b0a7401a4ff9881e10da7f7cb2d26ea2caa7f5c2750401316e02f8c5a899f10942674f7b886e16422a7c5650a9d3dce417847910893a3621f9004961b2c3453c4c9b8dea1bcc35887591ee52da664d8b692855398e5668b49160a4b845ae4a4f8b760b4a522ca451496295c2428a78948b293c24484871489326e5668b05090a2d725b4c489090e2aea5a7c6b70ee9040e258912a8203040408185bc89d7171c2754b47928e255c23d8960964b3fac9754b0d94de295c9708a4a953717842de4a8d92e207bc5aa49e18b922c9a4e6c4b10c1527268718c6c938b128c0aa49b3862a45624cfc019004e018c034837507a51f0e24189ba8f832b2c2418b2a8f771eec244847d13411eee4d58483133d1ed69728a9509062b5a34dc69b091211f454d469b959e120c546461386c24e92248c3df092113a60c187ba8323064400b84b109b61384309842d098112962e78b24845302d4059831c8323005c249819083a710b421a9244832306440e987b526ca39ba0e9c563206a06460e98191045108ae24e907c84530a64a0a822b04522d1451c8363094908a627384e906c608a2274cb0f087613a2115d41515b22c045048ae5087e08aa0c8c01705fe12c424f85af032112969c79281062108a680e831083a74d940e9941505fe1a6c1148161282a46ac252469ba82a0bfc56c8b0513922b920e9c01703a61a6c0b284b1240a127c83d472f885a138234dc01705fe12c4895942705e64fe48b48317004a02dc1718fee83a74d9417f89a303a61a6c9fd8b0313922b5a34dc9a3161a506c57141d383a6268c0af93650d3617f452186b125e91a6e9b2869b274e))) (q (q (ReplayFast.packedGroup 6 0x18c24b90150f2605541498a768c8705641a180270b8a019403187cb0fc20a4c32187e5092e405c95046438bc617943a886ed00ca018c321920e82b3009c0ac85c50bc6019403187d10cbb0a4c950864382224d8a0acc5df108a20ec11e85771079009e82980c3017e12fc1a181590bc60c7c2e2806300b2008c00c80271002128c1cb8c6d0bc2197428b85e50eb21c540e1876f047a0f1c321878510e22062321c31f0b8a16d40db881d087e0bec50e41c38bca1d6438a874f0dee1d4438186ed00b22114417885b0f72483c21d8d270bf23dbc85284c7022e487c23a847301ba066419f840502be38440e181eb0c8531b601385c505ba40b4183876f108a473c78b480180ca018c400865d05ba056a32ec7df0f9e19743e8480180c633540338ecf18da3c8c3b78f35065a3b943dc4027818602fc25f85b3016201a4033806500c601640138023003241cc4008397092e3b3c6ff8cd51eb640541f1809b02d63d8c6b08e1b01060cfc2028039019e0674038862f0d9a195c322838903e24122400c0c3017e12fc1a185e30b8a019c0328063266a060c2f2823d0ede20043a8874f0eb2098c183843f1d321c0c37b8715205a379c7b7847508e6131c2f087cd0a2e0abc3108c96a0e7211483984972157060c3ff507380d2019c7678f5b1c0220ec2ef87d118da1dba829c1590686120424587ff1f52150c41d501589664702636c06700ca3b3c1578dfe8cbb178c2f08517063e17142f281b788761d443a787590dda3df437b8715236a483c7e2901518da11cc26384c9022a0cf40cd840901ba06dc32e8388a05b019c032905299af01a40318ccb0a3a335a708c06700c6325c708807102de42aa806c115253103ee07d80f108a13ea60c187ff0b8a15247d488389fdf15a47204fa1892e3c5e1a1806500c64ce44174ecd887611ca70fc5750479380628e823c9bc301941578de49b53045408b85ed81aa06dc839807082b305642f68841105610ec1a188670f160c7c2e280c3017e019c03180590046006425f888510aa350c2518397079a0f1c6d48fed0c1a098c43887110e261bb438186fb241e4c0c253847508e6045c0ce840518be325c76680d9205936a621d87730ef21bb43818715089e48642534d43887601a4033806500c63b3c6ff8f5b18be1dcc3bc86ed0e2a46d422784c710260d6421083d298bf17147f6860d055e14743ee85df10f521c613184c70992100c06e819b015a191433d862f036e05b408a812718be1ecc6d445ed8bda177405f806305c631120acc297030601a403380651082204c6f081591b9e3aac23784971d6105666f081831026019c0328063092e05640888d431c021f741688885060e21c2700c2af25321a9c7be873b1109350e3db81831a86204a6f0c7b70306204c4208019004a350c2a1854910f607846f081ef05ba1f726f0c06900ce397c23784971cc9376e2378e649a87350c3ee806700ca006401285430a9221ec0f092889a87030c05f806900ce019403185df10f612fc6ea8c6b1bee14741048e010b0e376a438c5c50ed615a42a488709a4f121c8064ca1a5d62d3c7e44c9b80ce3aca431c06700ca16e42d882d690bf323c28e8ca686870d0c9a248058ac61c749084343830620142a4885f1936218c27285c90685326e0c185431009314e9af851490cf135c415847910cd2da6259943a961b03446f04ad18bba0b849544a4d80be314a30fc05d0c3d29160cd91928da7017436949e1833236da3d9c3a7007a01c23a3ce1f07423ecc3a38013000a46323cfd189044b089492e8d268ebf131c9058fec86df014c1b746658cca48ea345c4930f6519de0d984c88a170b042de41af81c202720c0c0bb223d05863328630812b0c0c8c84057812a478c182805709664c7202bc53d035e478c04a856f060a0604124805702c217044e684a31516063c17684b719422c320d7c4b123c602542b78305030209340ec824924c608840b684a3151612dc77c8ecf1ac206bc66a807b20b644aa0c0d1e30d1612c40c080950b1e128c54584b70979060628991e30ade17048e491e3030215bc04a83050496086c2588fc300ae4cb40b085c10a16128c5458e7d0cee1e7a02bc05726a11a2e2b79366835f08243c3412189f2445202bc05709620254090818109462a2c6a18f1707da3c2a0c0c3df0d15059e01a8167283d048602b84b109462a2c2898e7c80af058417282ab0962478c11080951346015c5b484a3096e1ec47f78c9b0bd6490c3af874f0eb216949a786f70e2a13246b0919b08e9015e8f1830502c20b9414c91a113c212c404a856f0b82048402b802709ee145425184b71516047c0d79273069e29141248a4d0302468c1794a4d896212dc0c482ed194129162c78587083e437a02bc1210b8e478c0b082e50532278425880950ade170402b84a3148a14342de84491f42059c0c44a4585320c1416382c105e606040b3815500c62b4202bc299060a092c126851500ae498c13c85b100ca4cbc7a34121a3c60584172829913c212c418280950ade170452287e12396048456884f70a2a128c25b811f24e610e45268f6307da3582939c2990b7a0d5c160839308361034a0082f095a30c1414c91a12786015a090c1670236062202bc3050532468412585150436498c2db85b100ae00d40b3811b21fd015e14c812100ae) (ReplayFast.packedGroup 6 0xd4c2f34385887611f48e8845087070acc15b81a102610ca63968776852f0c0485e421d8ae24b5a0f5c5d32049070e1298c58838315a45b2416380b619220b0c537224903ce01d80f302de03540b1816100e106de200846f25ed06d60748063035a43b20d8c405067e0e1a0acc3b1229504b60828dca81f713547fc40c38a4a070c15b405981ae01ca013c1c1004e056402c80fb036a11dc1a18ebd0eb61b1c0c185cb00ce0194061812d0fbe20543dc82dd092e1fec417829905b6216c18383291a4e0c8c0d8827b0c8504b623b8ebd0e9e3df40c185e300ce184411e83070aea06dc18f812d05c9030e0e0815900b203ec0da8477018602fc25f814f043a387c0f5421d836a11dc1a181830f1a1f7c40a87b905ba125c3fd882f1d7a1d44376920f022610ec3ac87150e9e1bdc3ab90910b960ca469384c708ea11cc0d884010c3e07b413d820a83d7060c033806500c608f40f58dd51c5a325c0f38d9683d701a4032851d19ae393c6fb8daf03cf03543aa803b188d0706013815900b203ec23b83431d7a1d3c7be81830b96030c05f84bf00d2019414981c10bea1844917823d0aea06dc0f382af0a3a37da0f3c06900ce01947638dd50a32070e238861c836f172c23b806900ce06dc0e1880d0a7613d4271880f1012158c7c441c3892e150c41341c18556056402c80fb036a11dc0c185e3102a125c17281830b960c7c06180bf097e070c1a141b588ee3af43a78f7d0ea21bb40c180c3017e12fc0e081b503cd070623b8ebd0ea21bb40c180c3017e12fc0e081e79f4220520e0cebd0e9e3df40c1806900ce01943088f131d660c1c70082d10fb6150c3e641b580ce0e1430840fb82b201640c187ff108a11dc73785690a9220e202cc65902b2030c05f84bf004e0d0c033806500b2053c14b80fb0fba04ae14c82d681f7053c08884770706221410e920903d60abc64d405982b2030c05f84bf004e0d0c988829708ee01a4033806500c60164442878b265a125c41581c103d604ac0cc87f9036a50f43fc932d092e20ac21d85d10f1611dc3ee87b703ce18443af87730eea1dec37686fb0d8e0c8c13d80fb08e60d06200861e83cf019c183812d8532454a095c1eb0f16060c034806700c6016418f82dd0fba1edc096812b055e325c6d48d96825704ac149843b0f3a482408b81e683d710ec2e8806900ce019403184750aaa31ac6ea8df70df2102428e80d50dda374c7e241e7825a17b46658c97025a17442fa82af03d6079c308875f0ee603742008745068241020e0cc7b1b0238b47278dc30076044c0e04383870620aa10ec4c90e221bb476d920e838311c42e885f509921c4438786ed1efa07047e28611067a44dc8c141599b1e009c0ac84d7099a211410e81110686019c03281230f52154444285cb25423af414882930eb61f7c36382dd05b63fc43fd45518306152c40a421d8686120410e44d782b2211408883431ee620bc90786f30eb2211475e821d852e22120acc111018602fc25f834300ce01940118019004a0564093816d043a4cac14b88671d9e37fc0c18e5509ae4b6c77c8e9d03b6088411d875d1ac1135e3b79209105508760ac8111043a2062266c06500c6056a10ec343052e4024769884082b3009c14b8159043a21021c2cde11d65087610e87d10b8e0a560889358843b019c0329087060e0a6416d4159852e056442a80c3017e12fc10e843f0ba20a5c2fa811102460a543ee829325321a9c7be8fdd0c3a18347b7855110f908760348065043a379214ac297018602fc25f834305ba4cec14a8e54843b3c8c2378f1282b317441a1811109024d3a013c02702b211dc03280630bde056a013c159004e0d0c10e84810fce0e141a18159043a120423b806500c61e640aa81b31f52211408886ab1076177c3e8438582b208742d98477202a135a10ec159004e16cc1a18385043a4cea1c2c159052b210406180bf00d2019425f8dc308de393a10ec84108ee405443341598cba056414b83430b8a22142fa82950f0a20ac21d84730df21bec37686c90e2608747e24383892e4cb214ac02702b219743328297265a125c32e829702b2009c26680c3017e12fc14a83830bbe21ec1c282ab00ce01946ea8665110a1e2c1a1806310561e4c183830b061a0b440a78e2d1b2e06d4089861e8f27482475b81110582054a1c1c885018202fc03387dd063a4ca214ac65d052e05644428027099a0d0c3c2882b052a50f43ee4295887617d43c585c500b20aac2ef887b0706147428d860d0aaa1dcc3bc86ed0e8a1c5490780fb052a132408b92a68f0b009c0ac82970cba4cb424b8665818602fc25f8297110a0d0c26685b300d2019c0328d431eb63b3c6ff882b18be1de438a8677202a1e8a32ec1590cb30a5c42044cd852e1fe20acc343004e17142f2874f1efa056426685df0cb21fcc3fd94030fe9196632e85c50bca1d6438a867705561d3c37b885b087e3a6423a90490cca196232ec5c50bca0ca42ef82ab0e9e3df43b7830d0616190c426940310a1190e2f287590e2a1d3c37b87510e0610fc74c8f6f098e11d403f83ff20bd13360ac83430b8a17943ac87150c8619dc0c185b50b6613343e687df0f261e143e7843b05fe28743e944cd8b8a178c013806500c61972194c75b0d8e1d6438a81b5099a037c194444381e2110c23a478580ca)) (q (ReplayFast.packedGroup 6 0xf4461e8beb02962fca5d3c25904c230325d0c0811a852e662018dc88f23105c1f1475d8096049a1e3c28505120f1c06a80cf17aa42745cc43c78b1e2e9c1e383970eba08ec5f88bf7107a31b23aec3971b02309c1d08c24878f2e9c2c785c10b860a1414483c717ee309c84e823100aa363c1ba43c7974e043c2e18221078e1e445e98bdb17421d740b6817510462ee25e9c2311b1e17042e18bad80aa0dd23c8c5c317aa2fc45cd875d02da05d45d9864f80a6049a1e3cba70b82170c11d8bf1009e0f1c1a38374878f2e9c11d8bf1009e08cc5f3808117aa016c08786010b82170c5fa83ff175a01c4002803b1766049c0be816d17a6389c1b6819717de08ac1e3864f04ba2ff44368bfa878f0ffc3748791078e2fe25d6c3ff0b82170c31c86e90f222fe41e3836c974f163c5d3823b17ee2eb41f28bf4975b08ec1ef8bfa974f0a24142858f17be30645d48b9b0462363c5d68fa507ca2e9a60cc10f044230641d3839d185a3efc1f68c32983330641f88bf69833170c3ae816d02ea208c1f88bbc97bf2f545ef909d07e22e622d6cbaf161a2e5a08dc5c10c060a2c2b890df21c2021493b410f8b8216fc144827918d2046c08780fd01fe16b417282ab178a2f4c8248fb30c6a2dcc2e085c3221235ea2d6c5c118d22faa09bcfbf1831043e2c78de50b5e16b409b810f0b7e069c6db86010b8613742518285005e37942d785ad026e043c0d285a9051216fc08d806b02a60b9416d8543040137962e08c691b6e008c01490df1bca00c400e85c317ee2fec20a837517ea0f945f84de58b7e170c215842d094536de6db85c118d22fe26f0c5bf1c8d36de08d82891b6d37562df85c3085610b45454dc981b245ba6dbc06b08ee170463485bf20ee2faa08dc5c118d200740118029005e0a2c1428289023601ec2c785871a8e150c1e882011b6e437c1fe8beb0b8231a407785bf05ca052c0a282ab17e630dc6178bcf187a30145f0851d04c203740cc884f0c3d2fce6e48bc508de2fca6e4c3fb176536de2e08c690b5216bc2df85ad026e2fac172814b1b6e0b6a6e1c46f17a136de0d2810e9b5f2f2c6178bbb10560fea6d4c41b0729046e08d883b8b1e2e3208dc28b023620ea6cbc5bf05ca2e1208dc11b006200742e085c306ea026c5c383f116e920ee2e0828b003a00c401180290b860a145c88375170e0f941f88b8b16ea105441d809a8497498c930824a9b1f00cc0108e24907b013c41e4d818b82170c1b64c259742308c7df83e9184935ee06c87b317e135e682a86d300260e1a6bacfbd034a0bc26b9c5d1203d35be0738d6d809201ea6b4c01f00660dca521c56514853586258822a8f0b04547f443db87b61e12247c48f20f91e663cc8db88aaf0f642b28557094d350e12d861e9a4f4a446b44d119a22380c0b98d749a2b06cc7454d138112021c14c8fbc9a1340449c7476f9a121dba687cdc9055e396a05dc0bb017a1602683c171037134163688388854f4d241534cfba39a421266bc563278d326e2b9836b21d5325e1258c7b81c6026a636c3a117e5319e2d786032341221e08a88868d531aa42d1850498bf035c0384b7397ee163c5f44aef8b7e170c545484d8b9a20be809938e87f72bbc1fd884d18b220ba1fdc11115de113430085c10c0616fc0c9808d18be121c58f856907f63eb42628b7298bf0444577844d0c0618040c9808d18be11dc30085c10b7e319c58f848920fa2a7a633c4770c02138421083fb8ad20fec961850898bf17042df8b13162e31662b481e2988f168c1514aef8b8216fc2e18ad915a6078c2b18ad694ef170402381e1038e077430185ff1a5644641244a4f8c0617fc1e08d471a56092247dc56b03c523361d483ab184d221623b8ed917be131461c48398b8216fc41c88fa90fb0ed45c3487b834236da438c4e521a1216e06c87b2905f170441748558ac64e92428c1ad09b521362df85c315b2045446f484591e6045457748418092418241ec5c10b86418241dc0cb034e1f2a41cc5c10b86233424388ee905f045446d44318c0210c4270482b88de30c2413c5d725b9207607f8dca902b170c182917a9023479c80742c98b7a14ec0e782c89003007c89642c984e60b240ff47f5834e399a3f3c05b00ba018463347e5806600ac012801f05fe4f2a3efc1c523391f762e58fce8fb7124c236411981e2066408c47d3896205aa3e8c6050c1209220d7c043035d1f3e02690668f73014c23247559f8a10ec7ed47458f721d143aa47cb8c0618040c647b982ea1d523dbc5b3149d1ea62048d0e8f4710341c9479d8bee33ea3ccd31b25791e4e3c9817302de34523c9cd0702ea381a3b7c76f19d91e368a1878b804201ea3c2ccf31ae605c46bf47779ada05c46bc476f9af605c46b747559a2605bc682474582e63812387c5531021024695880ca807300e404846ab81f204c2332c1cb233907360e690e68cbb163c19b448d8a5616f21d8c46f09190e361d8838c8cb300e403846538b9a172c4f84649895e124c0ae84db02aa119c16e81ab25c5190e257901c8aab00742aa45ed8bea43222aac03106e1154606e913e8a4b31a409e44f5839a09b40ff44d788260d341ca44c7a34e0e2400ac00f002a1dc2238c65324c214521c1c3471f49062e2b8818a856f0adc1c1805d226d0d4e13a820483c70d4c2ca81e286a7) (q (ReplayFast.packedGroup 6 0xb1c15d82bf19d202ac6788401080633b467b813b8a5e4d72055ccdd0276019467980ab015e02d407580e919ca31040ae832105860b741708ce1041224d44978481090624c4214892a815704ec03282ab19e62e542d68c4102ba0b0c16382bb19c202ac676835117630eec8a140ab814a02ac1fe83a3080a10246778cf70116032c138826b19c633940df8209175f07cc81b807497570ff40458401080633b467a8cf7069a3edc03c8fa29753339c1618ce084a32ea41288ce4975346149204ba78b0e33da128c251033216b466c4251839a018404183ff01ba19143718b7501ba2e5c67941cd849e0944129825719c633840e68cf6974704f466c487d880633da3aecfb7016e01ea39cc87d19e901ce06c80728e1b2de467081c501be1ce4368870d081201843ae851724c64964671827324b633a40d08cd904062e7e1618ce68ebb1d7439f469784ba1a5a5cec2bd19cd2e4e8248cda971702047784b8599c62e0e1768cda9703436467a476d83ee1db482380030afd2df61048cdf18822dee5bc905b19e12de628e840901be293c6208ce702a233cc66e8b97073e1b9c368875d07112dde6798b7582a2339a527c0df04c208241d087a890fb10142008cef19e2022c0da483b84a6017c3b886a1037a06fc11093f119c51dfe66e80ed03363e8c6744685800600348bc44278d0a336219dc0df08020cec1c486d10dce109c261877f1073336c3efc19719b90cee19d8fa48ebb0cfc677833d19d60e0c67a4745a4c6338a372c32119d119f66738641828a052462083a319e518fe66e81972446336a2d6c14519cd14b628e833d08120e2a293c52d0a4d15461da878e8a4b149465f83a11e8514961cc839d199d0f1e2628e2084771d146b5423397ee2fc41f88b9a83cb0bf46ba41d194ae045445e417da482369209bc11b1b620fb4678411b87e2043e1f28cee808700cc0e8911506e900061e3800116fa00042df828900860b945eb40438086018c00085a90b5e046c0a8814517622f845e1883907f611bc16d8bdd17c606b4087411b80022f5a087c419023503e65f98bf8808700040a58bd680030f1c08785bf0b860a2c144800105560b946cb8043008a04fc03d8127029a2f241cb816d1bc206642c78c1b01ba13142a8867d0dd22e5c2138c1707fe04da021c58f051216fc00082ab05ca2edc1108043173e2c34320867b02ea0f1c6cb85c1183603e45e481471bc22fac2a881950a4903e658686410cf605d401f85bf05ca170c0cc8e330aa2130c6f084a30792293a021c2890b7e000415582e503c900061e382210b5a010c5bc800116ee466c31f400185120f1c02185ad16f2163c5c68d9704760004033810f0b5216bc301828b050a15c40a782d502fa14dc125820101f200cc1fe839482fb16a42d785ad05120f1c0218d970476053c16a8b790b1e2e340008067021e0a2c5c4840101f200041e380430ae2180c1258b750b1e2e3411d80670a861b940d6811b082a0fa45c540f9833203742e1808504661d740be8b8316f6020407c861f04ba2e4c7d18b9080870004021823b02a22faa372c6010b7e170c26e84a28087011c02145ad84760f1c0a386e48477163c30084e1047616b40008c1d15de01dc0218bea8b5b16b40ad423b80020f1c2e085bf05120b94161823b02aa1f7c5bf423b829616fc144800105ca0b0c1108839175608ec5fc483982960a242df82e50586163c30085bf0b861384545807700860f045f940438b824402000c3c7044200045c08043180a2ffc0a58145176a2f1c1fd919b08de2e7460183c11a55010e0a88bfe80030f1c00080430b5a1b960a48b848b5b019414483c71b2e04ec08d83fd0b7e170c1108b8f0b5a2a2c6ea8397171a03742628427170a1b940a0863d16ee2c3431fcb7504762dfa021c001027e05145db8001051204fc0a385ad028a0f1c1428043183916b6032860109c2136c21681ab0235010e300860304f208845f5909d0462064c5cf8c0901a205d4586803f207620e431f8681205e31bc99f40018442010c41d80010b5a05445e4919b029a05445db45ad82a22e7a000c83b10fa010c087828904422e9c2c78001175216b45d18bcb23362eea2d6c0dd172e1b9c372865b0c7a16b4099c19908de04ca000c5c302960114093816d173e2f2460b8c1b033213140008e32974f16a42d78de11756052c16b483b90fa010c1e385a90b5e0a241108d9716f22e245ba82d7033203448cd8b77029e2e3c23781330cc21ba441d8b97880213141cf842690fb010c1e386010b7e170c1108ba7172e2de45ba919b16ee053c5c7858f09c22e341f8887d15152e5e0218ba7029605442c782211756180430181930b7e170c2708ba9098a2ef45cb8baf02ea0fec465847d11e52ef65de8b95230a0fc45dc4bbd851608848cd8b9b0782192a5d5cbab179e466c5df4ba997522ef48cd8bcc974f0f1c2d485af05160a2411082d71b2e2e7c5e4919b176e011403d83bd076e306c527c3f11829010e11d8233078e163c2c38bd303ca010c5bf41e584762faa021d18503ca010c52741e5974e17042d585a90b7e14ec2a68bdb17be0f445f981e497bf2de45c18b8d16ee066404080dd08061d96078861e83cb017c6058c2f186e2f3c0408765080203740cc81e497b7052c0a783d297a7161c11d8233078e2e4c0218d2b149e) (ReplayFast.packedGroup 6 0x131a0cfc029004604cc6a180cb033e33a46b58ce10212041c0188b951bce33b43b483c1188208246738ce5057e0cb41144de78052008c0998d43019635ac670810519b62f0c0188de519ee14745be8ce5177603ac6208cdd19e2065c31083e29bcb350c0848107172a149c2c04de1857e339a6eac41919e9350e6128d429b6310546774c25835233c46128cdc9a87067c6748d4319ce0afc31f4d439a86105408f4d43820a336c03f8bc307fa35ac670805f1a8633dc83286d119de33d420c8ced0a3a0cfc33e8388833f067c6a1819f0212041c5ca85271b61373620283e387c633ba6dbcfa519dd36c62c0819e9b2f36a46764d8f804600a409980cd0352032c2088cf0833f008c0148133033e35ee06681a9019633c42078cf49aeb135c1c88bb119de0ed491f8cf0979f10242038bce833f33dc0828cdb033e0c1c6b58ce100be041c0178d7519c606fc6bd8dcd044223d466f4d7b80fe2f0c34886470812101c6768fbf19dd35d697c821e9ad72e7c01781fe978735ac127802f03fe35ac6ba8cf704c62f0a6bacd6b049e00bc8734d6b849e008c014802f02663384129825919ca338c6b590df043d35ae67082611a8f33dc6a1c41d19e9341601984d7072233bc1da924083fb06f4019801f0a2e341415581fd19c2351c13081f91882411c3178bb119e206a43d98ceb19be144c1da88009a0b00bc099813c8e97100c204840719e233b4677808b0e951d160d0805d035234146a1862f20e21b3432b812f0016004c6368cf720ba33b4200873f0852145c3a24d4383522e543d98ceb069201c41cb83a119da14dc1c84d05834201740d48003001200140978cdf0cc2196c93086d70a2e1cfc676853919ee31b6201826320c92e66674819b19b9016610480588dcb33ac676833d080201840458397035204cc20a858719ee3374372806301ce2eec86e90e104d233846718ce90a3a066c68284288dcb161c67b8ced19d6310437285170a3a33843bfd26119bd1b9620081a91ba5046e0d4811b172e33b208dccf519d613141e0811b188233dc01e8b98823713140d48421083601a413c83c10a5e449462080ed19d61ecc31a867b0236022c3bf8fa30dca06ea62fc51709ae04da61bc41b026609ac5dd801b1a8d306601e833d08120e6c28b83890dae18e42c78c5f19c9302606a807084bb0e64831421584ba0852369c6d3070d2fd61a6834517e91ce68a4834d068a33ac09b914901d21e2a0dbc133049e095c5dd8ce4834740cc41a413383463104099839718da33c40598ce702a233cc6b683a519d5068e0998c6d19e2302467680c707560e9c61b8cf2832b1ecc675413398da33c40998c090e7104ce0db8c6d19e206a40d18c190266338402f8c6d19e206a46a1819504be419434082af03f2004430f4d4380fe336c0d38cf4987b0d1489e4c0b974e33920d4c0dd19b9068e28b8c0919da068c62081a9076e33ac6048ced09ae31b409b41a9981233b40638392834706a40d141f1a48233ba0d4c13319c2097c0f881ed19d230f40d441a38a2e302467680c70346449467541a398da33c40998ce100be065401e87b3181618bc0f786570c8a01fc0058cdb025e068c66c4c09983231b46788401026633840ca8cdd01ba33d40d681a719d2336c919825f055e302265fc5ad188131b66368c4118df416c66f4c6d836e30640998ce118da08245e54c6d826633840ca934101ae2f2a61ed03900e930de1d98cea981704cc670805f032a413c03f8cdb034606946054c338c5e01d2605c42719d1300e1dc87a29727036c66e41a9835206945c98cd897872e7467441b58a6e0802099c13319b216b46014133836a04cc60141b5818a081429b80c5040a14c467680c503fe007c0598c0300f613d46718081032a33dc204825d072e33741e883cf19e633c423780dd1af104ce09985310a6e33dc67682ab19ba2f0c67881b519d2302c612c0db17952f0e06e8c0b036f33a40d68cf4826702cc0628201040a007c01982ab00f633741e88f9b17860f3c6798ceb19da33c40998fb5036d306666c81ab19e9300e6018cdc981b163c6784c039806337a605c19504c6102467a81a719b648cc604c07f0c3d300e62080d5018a0714977925919da145c2988cf70812374c9148cea97eb33ac67783e519e116262c48ce48ee31dc42bfc645000e15fa5f9cb7518812f9e0d4813c97c309541318ce519ee03ac20890dc97bf2e5c66e41b584e633745de81b519e92f761de878b1f2900360d0805d055e0034832906f0d0200440fc400d801600347924bdb84e62de46704683849e099c1348ce119d206fc15781f90d064b9a35fc64d0d7e0aac8cb42cd8332066c66c82cd19d12f4e26181ba979f33bc26b8cec979b0cb46c54bcb8b1e33925e3c6e70dc6196c8584bc3878214dc912838e977b006c04580af19de01ec1e78cf1078209446764bbb80c6039c0654bb599ba01dc02d806b019a33cc0ae82c3057e3384674825f033619140018dc897570e841d18cf109aa33ca497c19b04aa1912214c08104b6419203bc077015610a239cc3ff080633b46778cf70a5e135a055c14919cd01de0a38b9500ee33c40558ce905960b3c4978ced08121ce413b8cf6925f0d447c94077828a019420083ff080633b46778cf701160d3426b8fa71756177c29c807722b110a61fe8b9502ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33bc2028cec826b18bc35e919682370e5c1ce8ced19ea14dc8a7410d99ce042e15582c3057a0b1415c8cd90e8a33a2084c209172641c403a40a599b20684213405984ea14c496c4015868a1542006ccdd1882003400a8588801b008c099800d04d643ba011c0030056006c016808b19de1014676852f07763eba00ac0a5015204cc0338ce10e824b6c1048183055633a403a8d8b0c6a0c7c33d81bb09860052006ccdd188233940068133235a00561fe84be801b09d413b8ce125b633a2001c031000633b400683fd1b99003666e800d002a33dc08d8cf5033e06540848cd9178603bc0cc9054802b33d4006819f032a042c66d800319da042466c8bc301de008c0148133002a33948838cf119ba06643a38c4117761054677808320a900560018ced021a338428e8cf5001a067c0ca810919b22f0c5be8217002900360ca810d19c2000c676810919b22f0c02c81f319ee14740068ce904d209bc6728ce316fa2f6c33f8cf10d0e1b5c92a852d19de0f746754059819206540868ce119ea000c676810919b203bc05181a9172633c4672805904d6099409a8cf719c6197c28e81a283e706540868ce1021233645e180ef04ee09c46748ce303420abc872419599ea000c676810919b204cc2378cf3032a06a40cf8cf10192435a0cac10919b2085c0868ce1000633b41c58ce9032a09a4137827719ca338c67b8081037e14745be92fe832b07cc0848cd9021a33841568ce705560e2c674800319da11bc679805d178604cc832907107c6110426b8209032911060868ce10216336c5e18b8b05da338a1f1c1ef070201d45f9438b821233640868ce1055e0ab60848cd9178603bc0f9861e821b33d4086826d19c602045e1826719ca2e4c0848cd900ba09cc67481a10c8a19d4064813319ba0c840d08bd3097104360858cdb021a00c400e8023005200bc5ca81ff040214ac8d741f399ea00c40418db6833f008c0148133019a06a4065840f19e1046e01880830f2233ba00ad1a7002a0e2a085ccf50052042c672811b004604cc0cf81f2832b0544620410b832a33dc0858ce1021233640ce807f000633b45e180ef004600a4099826b1b1e067c06580eb19e21004673861f19ea0aac1578bcd19d1067e0ca8d4682372e4c0ca8cf7021633840848cd9000633b401880c904ee33a41578dcd023506560858ce1021233640ce800319da2f0c28e8409033e0ab46728b930ece065462082af07c633a2156c19f0192000c676810b19c214740848cd9026609941348ce319d21a0c157846f032a33d467981a921ae33c20cfc19f000633b4204810b19c2042466c819d00fe01745e1864d206611046728b7d0ece0ab42bf8c408883042466c810b19c2065467382af19d212340998440832b000c0ca8cec891b000c6768409021233640ce807f178603bc155861f033f008c01481331af5042e017810b033e2e4c3288ce4833f042c246802f033e046a246c00319da008c014813307fa102467b8cf504ea07ce87e80ca82173094298810b000633b467b81958812046e0848cd900fe06740778bc30c3d042e0178133055607fc06484c119e9000e0848cd9042e042466c800303e6338467382af19d20654620811b0216145c1558bc302660f8c24684d788823392246cbc31726046c0858517032a31041048b8b19c6042466c8003055e33a441d807f17050f8e134826f19ca338c5c98209171507ce29b810a832b0f04018801d0eb9046e085811b19e2100c2978cf6823700c41fe914480b3042466c8023005204cc02c410b806235d202cd15701d633a486e82af19c1000e6ea80311f6e042c7d986350236310402c8ce1000633941dd8cf117261ecc0b08cea800700bc099800304ce0f8a02cc11b1882042c7d986350cbe40cc1cb8bc300b2065467280a50005046e08586610dd20ef41db83bf19ba33c4679811b19ca000c61b887c832b0eec1da819519e101661048059000e07ca085c10919b2042c10bc19919b9042e0848cd901de04ba001c10919b201745e180310006099c134826519c233a467181a10102085c83281a9228a33c2001c10919b22f0c0778031004600a40998b9501962eec0668c4119ba0664097861f1f6601fc001863519b601c4085810d072e1da21f1c74b19ee14e410042178d02447441a419f8556080a084c031042e33dc0848d97033e085c67b826b19ca09d467083e304ee33a45c98bc319ce0514620864100ea18cc66e43e3841232fa084c21719ee04240838b950a4d085e3ef819f020a336c03f8109020e2f0c5ca848d19ca099c10b83e309ae14a467644d799c2017c2048647035230321f1c217033e1234672826719c2017c0828cdb0fbe01fc5e18bcf0c8e16b462080d519b9085e0cf848d19ca0994671826719c206fc0648bc300621a4410b855307c5123626b8ce1005e041c0848b9519ce0b0c10185350919135e0cf80b5003a135c1048b7d18821d34676476796f6337a26bc03109ae100c2048cf1176233b226bc05f17261f7c0cf810519b601fc0848107178600c432686a52066135c674876719b9135e064826f19c606fc15684d719d91f7e082883889af2e5426b419f8212041c0188b951a86067c67684d78a520e52263ccef0a2e135a0cfcde519ee067c01480230266350c06580cd1ad633840828cdb1786147420487df0cfa) (ReplayFast.packedGroup 6 0x2446708397021101ce01e83a700e5022e2c280a5021633b40b0808b19de33dc0858ced081a04cc0348195173248dc671855301223384011805904a606d462082090d8219fa0cac08b19de020c09a810b19da02940b0c5170f4504d601180590122338412981b5188208245c9805b0ee1029608582508117042c0b08cec8047022c0118cf0811733d402c809119c2094c5c981b51882082409a80a519d2042c676806908060ffc67b8cef01163e8a011c10b19da008c67b840719de05861dd8fa6804733d402c809119c2094c5c981b51882082409a80a519d2042c676806900463e8a09ac003026601dc09e410f8a3a04d2085c10b19e2043c09ac58519ed043e0da8c4100b20244670810b19e2094c1048b9302661ea41d18b8119e5042e1bc80590122338412981b5188208245c98133149e068c1d0840119ee042c671808904e2032c0328cd9042e1df4087410b812233840da8c4100b20824129840117260e8430b8517149e33dc1bc81a302163bf4674410f80b6043a085c09119c206fc0408401036a31041d0805904a608245c9805b0216043e3228c32821706d462083a100b20244670825304122e4c5d781a10429024602c8b93036a310402d8091049e09d41368cf719c602040cf8cf10806042c67683a119be071438681a90a2e15f42a98cf519de48a419d825d19d5042e085819f19e2024406481610a6e33ac8fd810e8217067c678813519da07ec08541358a6e065467a410b99d606d46208ce7012209b4671827319d2337c0cf8cf106f20cf41e981350216319209ac1b51882016c28b873f02921b4409a8cd884a30eec676424b9f7e33b20cfc19f219633b20fdccdf038a48a20cfc19f035306a46328cde835306d4620809104da338c1398ce90217042c66e419f812209d467b826d19c602041398ce9049e01640fd81a919de0f74675833d033d06a667b8ce301020cfc0cfc51708122e4c0da8c4100b6337c673922919d60e7460c838919e61b440a4906503423362048c06700b22e4c0da8c4100b604cc5ca809119e241646778083033e33b4202833f0b0a337c6738cf724b242a464882c305720b1412b85170a5633a466c85bd034241943688389072e0e8c1ce8cf519e633ac5d585f108ad067e0488cf100ce04cc20680cb005a14dc87a409180b206d46208133033e33b404885170a6233dc12b8cdf19ce42a464882c319d233640d08cf50c4233bc20a86288123496466f405999ca01645e58cf101223384133819f8a6e067a048cbcb19e2339402c80690266096c048840307fe33dc677826b0116032a048cce5174e3394128809119c609645e58cf1035206d4620805b055a02048328681106a0aac12d805900d2000c099824b19de022c0658269059a33a2125cce504a202446718259179633c40d481b51882016c12582ad84b6024467181bf19ce339402c806904a204cc0548b9904d20cb40658587051e022c67b822119de154c34b425b99ca375402c424b8aa60204949409199ca016403481331baa438202cc58f19e2096c677805919c649040ef8cde80b333b412881b5188233c412d8cef219e1b5481980590122338412c8835055a188410ac2ab0c7e3362048c0590422092c099806704ce4874048405984b633bc67681b5188233c41d0824b02660854670826725b2016486e85430e1e33da10ac251036a310486786cf0d2206fc12c86210b0e33dc5cc821504d242d2166c2af17450ab620081b5188206a402d8ce7065a33a45cc82af04cb10a4340883484b733b467881b5188233d420081a904a20e0c6e98cea849733b4128825b0c0a182415685870b1e33dc678826519c2092c2a1853d059a06d462081a9219e1b4437383e519d60db422e8bdf19e5099611083fd19be08c467181bf04c90ab6128858719ee163c6788e63071633841568cde871706d4620826119ce0cb466e8ce903361884166ccef082a33d2156d0c124c1096e5ca82ad1cc6163412d42ad8b1a2e54305823919bd099634b8cf50aa636c212dd17119cd0946606858719ee0944670851d19da145c12d91fb19de0f948118cea84b70eec1da8c5f19d5094628b877e83e3073c10041cd81d22f720dbc25720c906d663781f119ee06d467683c117ea1e3a0dac1b719ca07342d68cd918de33c466e81a916ee003e2008199073e11bc0da800f1af107c60db8ce5039a31bc67881a919ba16b466c819900ba100c0f88ced16ea33cc5cb846f178d06d61cf81b483e30f0412d41b799ba2ef40f88cf7036e339a0f8cc6f19e233740998c3703e233b41288cee836f33745de81b7230a31bc6788cdd078233b41288cf50dca33ba0dbd18519d616b466c815119e606dc2378ced04b71ce467a41b798de33c467983a519ba131420181a90b5a33640cc8a9d09be1ce46768251067a1b4c6778415036d07ce074878c83e3105c1358bba836b066423786d2834733b46708b791a8d067e68281b4832b106408dc11b072904d60d4827304da09d46748ce319ee06840408c6c82370d141a681f08217339c08d8ce504ce0b3406a82ab00ce0b0c0858cd919e204d45d09233220e33d209ac0eb04ce04cc1fe874b21ba008c67b411b84b6020416680d50556019c02d800319be1afc0e283fd026a067c038811b19d601540ca419f87fa019c0018037007a33ac0cad03d02c2)) (q (ReplayFast.packedGroup 6 0x15fe2fa938a82cf0bfc0b3457d8b964f622a8c0db148915162b59436845b15ac11645398b8e1ec20c3c301030d14d62b1922c8a6307740f081c70fa114b60288ffc8a5703446834223833a1aaa01cc2230071149e02e81a10c9914960d2923689af16cc625405980b214941d1839f073632f202cc05909ae0ea41d28cc689af3cec1d58cb880b3016479e44c78b4e3c3a253c5b10b7204ba139c27304090d161a2904a892f0d8c2438810833f1d8c7a28709033e129a220c363088107e60fc824c891b0d647b64457892e4792220d1990bd510a636e8f6c884f15c440a44178d6e0aca20ac5d9070213940f7852288270c1c14b4409a1123af21f1c2e3264d0eee27292ca87670c0c83f439583661e621c5cad102790d362588303242a195219dc49320290b3625884e0858b04444df42bb8bb6406a15cc4e50ad23eac96542ad895e4912136c5c32401016602c8f5480e70c04039426589c23e5c0aa425d811e3e0c117425b85fa093212cc56d0d91094647a882284971ac474841f185aa0b5c13981f0842f139496742158d1208320ffc71f104d07f63a485fd0e421ac4623850283f7120475e41f983ba07842b890b283ef0f241b641f5835a43520efc199037106fe2b18612836f14c41a941b599f237aa0d4d25f03520d744a041a986c6497a0d1c3bb2269067e1f283eb1f6106560c7804b0319058e02d861882c30d8c923413ba1f63bf417841358ad215945b3413381fe05aa08dc04b214d043e087811b09322cb208dc10f023612649c3412f86a20e4208dc11b021e12bc23b812f09321094a098b48825f12645ae411b821e12645b8410f821e12bc5ad8477092e2b2c59584250fb9043e4d1856508ee1892086c56d0ad22702085c56d138d024604882a88213151428140ed8ac649e2055c59b1f110296182818c81234a6c282408b85f60cca03ac609066501ce144833080b314941d38cc8804715b49cd4011844e1a8c151400d887e2872005c5f90c4d002606d81b6800f0c0c19a400585ca17c40aa400380060014670825304c2302a002c003004602bc0da8c410266001c674825517c23394678810d00e5000e00281b5001a008c076800319de002c1254003800633640da840700110036002800b19da008c05b80b5026603ac3a58cf107fe33dc677834d2275002e0018cd9036a10042048cf1001333dc0068cf4800b002c0028ce1000f2e748158cde800b002c0018cd90122085c0048ce5000a000c66c8023019a02dc0da8c4100b61914832904f18b618bc340800700ea07d41cb83810a2e0e4c6764009800a002c048800319b2008c66e819901d633c406680b7036a310402d8645209e18bc01e807500b2004467540058016000c66c8023019a02dc0da8c4100b6082467280eb19e233740cc80910c8a419431786d10f66022c6758009000a187c0f7873f187a33b2048c08100fe2e12045c023019a02dc0da8c410f6601c467583ab00230e8467983b319d9002e0018cd90046033405b81b51882016c67481a1002233940758cf101163384157800b19bd01ce8148cde802300440da8c41012208240398cdf038a3382048c023019a06d4620800319b233a40d0808b26823382045c01119be07140118077816a07fa039c023016a06d4620820903fe3382008cce900223384039808319de02046718023016e2e549318ce70a56177c15c936f0b7901ce1558073004603340da8c4100b633c40758cdd148a3392039c1b50046108407681b5021a3102008c2ab0006336467481a10046033405b81b51882016c9a0820919be33940758cf10017002c32290650c3e18bc340800500221ecc03881f919d60e8428b912519d9002e01180eb19e2000c66c80cd036a3104040800b19c604bc0ef8fb319d618d43d94059875601d2001c003026604f45d4807300b233b401181b500ee043c076407780e6339412981b51882082402c8ced000604cc09e80770046033433e861680e7000c099813d00e63784674407380b233b40018133027a01dc155807319c2022c28e8ba68117008c06681b51882337c66e819b00b6374c67581df04ca338a039c00302662e7c09e40598156000c099813d00ee0aac01180cd016e06d46208b9500b233c40758cdd02ba339416182bf058e0aec6708ce926ba0824129819b0a2e1db202cc003026604f401180b7036a2e5402c8cf702ba0b1c15d813a80b301cc02c8ce480e706d46208cf30756000c099813d0046033405b80b1015e2e5466e815d098a0b1c15d8bb526ba0d4431781fd006a00dc0384059836a1084011827901d9008e0858ced1baa042c67681b5188201640488ce10412008c0458cd9034233a40998069246e338c1298b9300e618bc31b90470d4a19fc13f85170442337c81083948117022c678810b19da01640488ce104a606d46208209000604cc09e82ab00e618bc82381f70a2e046a039c08b19e2042c67681b5188201640488ce104122e4c039807519d60e5c8984023811633c4011810b19da01640488ce104a606d4620820917260294675803d074e058c3428083098d0296011810b19da01640488ce104a606d462082091726016c1a280a520ca020c67781090a2e1a141cb8fa68213042c676808319de104c89240a5821633b40528fb7014a042c676841319de020c1c88517026902960da8c4100b2) (ReplayFast.packedGroup 6 0x4f4a5c0cb81131a158c4c84b818ace15ac5174b7d8bea17dc4834a4385ee057c5214b7b8ada15944ed4b79934209125bbc56d0aca269a3f7c7611efa36e21a1c3430fdd2dd687e84dc956f0c244a442e7953a0b9a556c6a70d663f2254ec59d089d2a664fa8489140520e69318838949f013402881928c5b18b463c4a4589623f4a50ec5f7130520e6100826704891afe35f883893af0494345436986d24cc24e1c56515c52366578848115b5232e46c88ca93832c0c4dfd393120d26ce0d984ce912f15b444b49a1a23609224cfc4af0b86048c249871f09c20bfca0290e30325253e2b283d927652306181931c90fb031c2c0487182ae056c022932090cf4c2455b486391fa023c4ec483b82aa0afc0ae4839929612044a7483586320c6c0654697848a1a5c12447b98f72119a40cd3650d9120560d680ca90270a641899271274109762b6825c81170c4c045481185ba12741a6480f88760454942440983661022406c999159120262b485fc8307060c54c47ff804a46ca1a6d26f069a480a3d9c7b3117d1ff693282da8ff710fc32047f9a71e27d23f9c427002d1a162b486848fbb0bfc3ee47ef8ada26923f0c44708cd1f7e3ef87e107d20f9469e47e19e0e0fc469f47df9a823c541f68f088fbb048c259849303261384871871e85370a6c16b47d1a74612044d047cd805e49223d9c8c508fa23023d8c5cb212d1eb6071809e8d8331dc13e8f6880330064360452d803214b2092c0190249142e00c850a8a4b0064292434d80320d323d4c0192795059e00c81668f2b00644d941d38032074a14dc01905351e4600c94188f030064a0f477d8032437a3b8c0191f451da600c91568ecf0064883474580323f52065c019019500d600c8034888f006422346858aca2afa32ac693032119262b586848b2f11e493444f3974a502404f42e785ce49a224bc363092e16542cb89c309e5185e30b900e8c83139414993d52101133624f84e088a3121c81a43438ad6158c4d341fb86020ce20c1c47d154d02c654b83631581009e96792e926e500962fb8aac8033006401282e3004a02c401340658b2616748eb406386060ce2012c025265a018c32080250ece00640c187ff1d7a1d448088065099a4c4498081110caa0c4c15282930f99019675e87512022060c00c82dd271e1f32031c641004a019403183430c92219c25181fb1f161d4421d86ed202e1142324c0252155190601290ab004a172c013801900c61da432482dd0222060c9ac87cc89d312043ee4341822a43ca060c39d1c9502fe21d92a48163127c26640698d260272033c5690a05006600c8025804e123c3be4019817e190417081830032009429e880926c2203a012c57103064cb4406854d27821d4480882a905fa015c992826d004d006605f81830c820b84996874509d223ec40480b101820a3c012801903b6019c3d6827d1cb201946e3806318fa01a47368781055614f440693c10a3a17240f687511cea3d1c808858503420aa4738925301e20d02320c7710306190440987cd0306006401287ff260e02fc2f881830f5a01a403380650a8220340f78e5f1bb637123c7c5f90e85102624084088f1b1394048477f887617d4934477d893a10bc3be44978ad2125a3bec549133d1dc688280be8c83190405f476d8ad221c205fc0bf099a127401340bfa622044405f932d00ca018c3b68f8b02b611dc769476d8e8a02fc996876906864c440c1806500c6056c09184770f2a1ffc0d984088ed30194031849302b51d9e3b38489090620623b3c7ff08fa1ff205fc06700ca02fc26b886324ad02fe3a280c1017e152c18e87670a821da418493348ed3060c033880d24261eb23b3c54b27211d762ed85f28e9b0c24909474b9bba3bd42378efa8e8f39e472d851d1d011d163fd87450e8e1d42247c4af091d1d1e38e87e1004e10bc24e87e100d2018c1e985490a860d643f785050fe51d163f0854b210a1fe23a0c5c90b9a249239fce690be239ca39cd37b054a167c2d291f48e3f12cc236470f8e1e349a0b9c71f02e605c46be471f800605bc68c470f9a2205d40b78d028e1b180c19c46e9a3d6045494146ab808e1aac03d80b524b2071486146e58332068472146dd80fa020c68546d580fe417a369c2fd05e11b46257846c8d57152435546c1824a11a2052c4b1014906d667c81b519fa0fc46fd46bf88fa121c4ad46bd8802100c1ff8f528d6f011c0f046ab808e4402351c2e10bba4ae234bc04d03c11a1e21a85908d0b04548c441c38742070a282c4e50a0901de03b807a8d0710742c8450b8536142a340c08100fa34ca084c56b04fa042233fd03113ae159c5b2429d853a43fa33ed281251519860aa807b01ce03a477b408d811a05da32fc2e502ad196610481a881bf094c06f885b04124cca328c32521364212326c56903f9191e0188021024d18fe31f86788c83178c172463f8cb6088a0f8c5b903e118de0d992388c67294c2bb8a548c530f3c2c843f587d60fbc1fa8d58820f041c5f34627943e2d1466b8b3a8c4313ac2ec8a3c87ab10fc1ea928c824b047409280348c3350747ec452b832e14aa30bc56927f9184e23d91b481e7065c079400f81ba003a2d6c0dd172d064627f8190894f16ac25345a7819e19620c5c289031510c624e84308a73178c29c41878ae2061a2c4c0e5233d))) (q (q (ReplayFast.packedGroup 6 0x31bc2f5875123760cd424684e926da284c24b89f889d34db4513448d860e17ac3a786b3285232142f5874f0d660c1ca1481ef0a7a50843ac87150ea212342748fe70ffd13a62b283e709d22c8a246d36d16a50e161c2853d0e82179c3a887d1091a1094274891e8fa34db44a2448d8a7a1d04417438598de24842e685e70ea24db44b7425998de096429e838509162ddc3e843858a7a096463792c90fa1096663a82590bd61d449b6899084b331d412c943305b1096663a89f704b231bc9648b770a7a31c42e685e50ea2404494c87ad084a0e142b289db113607bc0ba848c98eb15b481a49f78a7a1d042f2875113ee4db448a49f798de15b450e8c74891b163c696425998de14f412c87d10919188e6918e610c4632123e8c6070b2617244fb46078bce1d4480882a30b3e425a246d03504b331bc12c856d0fa231bc24592c884b32ddc2b68565132217ac12c87570db606fc2b68c7d0aca1d3c359853d0b9a4d6408889db03de50a41838335137612343034c7d98de4b2212cc53d0e82096450e909684b314f43a085e70ea209642b2891484b317ec12c4c758c4a0b64490848b123531be0df856f0b8212bc96b437d86fa4eaa4fbc2d9144a122c4fb4c6b8c12093262fc0250c49316e9c788a0953b2a7436447fd8ffa4be2629d185225635b2626c09f25da13ca625cb7709123e32623c5c70bea4d9484b4c418ad215b4488426589b606ac1324c3d8b0a016261bc35d0ea9302e6058af698673b8c4e34c259126023c48b4c0ba6c2302a0f2c1e502d5306654283d914dd13f60e584fc838315940e04af7a6162bda3b6c3630ed9303604789bc98172ca45ac847916011afe35f897112c211e44ab4bf5827a05524b3c8f311a611e446f450f888e1a2a0bec96702fa143a5f9d23d15992f861c9835681632ebc0584793936a023c46947778f261ddc0014bdf9a3634e46268d2f1a024b6c6a44bd38ad22f4a5eec4e50a412f6e976868697a715b44ec42f785ee069409940c198ea4cf41d380c0843f031410f81a4979f2b241ec8aae834b0bc40d282f6840f03241034bcd9be231ac1ce8df6979711ec4694bc7a0f23112307cb0115fa15dc582451f89ca147c906850286af16cc2d88356882f174c30784170ee92f0e5e1839f075633325e1ccd307463d625dec5f51fed2eee0638c449763325c1224baf86be0d7457b4b5396a625bc0f78a2697430d745744b93811e45aa22bc45713011b665c986d9073a0e9c7964b939e5232c41d08f2682fb0e9c1d08ee6826f04dc0be8da295f700c41b94a9988ca181428a4a3b86c23f1a36cccb3073232d2267c4cf0db11e163c28c8e93db409c9308330919712bc7dc48ad80420e4236ccf110db232aa3c2ceab07423aba197ccc1065e332a334d099246a0cd2329ce6519120824739459584a601ba1a8c7a306a22ec2141c3a907463c12037c0d704120a0c85d806e8aa71ed45948b0108f62b22299c2310cd10d4629983508a1f32741cc8c9e837703540dd44c79932330c2a98cba86d3131c1b4930f1951133e2678ca9073e329a267c3a30a1d115e1ec896886d3400c1cc8ca486ab281c4aa81ef15f50cee3a4872106c214042d09268837f115c1aa8561109a06fc19d88ad06d215b44c882fd04da281c9c984890a9227e21b4c84d037e0da45174457837e21344f6833b115a289c2048a12870b122c2678fcb1eed0da62b48355837e21341aa9411212d0cee0df884d06d228ec2f18a130676115c503847d070a472c08887510dda2aa45d089f8867706fc4268a1306d20d542f18a2f175e281c19d88ca86d306fc4268a1306d227e45138497884a13a21b4c84d037e289c24b8a0706d228bca088fee892f21340df8a27092e152451741bf837e17dc2b290970a7a50820dfc84d177616542b285f7037e4ed484b85cb0b322e4c3c289fe837f15942fb81bf0bc62ef45d041bf8aca17dc84b86251532172c32981bf13fd16565dd84930aca12bc2fb922b022216542364bbd822248aa2cac3590b292eee42685650bee1d0c3a985e70c4a50842a18f6a88a716842294bb58bc61b725d7c47d0c2d2eae2768577104d2ea657c847d1641181e304860718a52e9e2a48a8a974734ac8c2824c8677048c5d0833a8e3f048c17e91a10e3e0492365c5430d951c7e14f821b05ee0794099445785fe115a19dc4b1060a064c04b833b09264b5438f4ba18962127432f9223031a062426d84e10356357c00e813c88af12c4091849308ae063438f922306d6505c9274b9f8b9a4ef21a9cc7106a616424e2cc71040a0d4c4e246dd8a92015a173c56d06ba0b9a0b4c391069e1192014c02902d1125e24384968c43172c3104039819e00e2055c5930155010e0e28042899b12c426642cb80fe1b72083c2cb020d21e62fb8878973b016c82741618ad205820b1c0d702c503b62fb80ec815717ec055492f81b624ba021c01f00851ea6a0e87a8919728bc47d89909193232c24388c897332b5c0068ae2972f15c41364b95963a003459c40658c4a0194a17437580a60dd20c1c1830906122456d45958e86425c38b85950b9617342808a0e9717056c5c58be69727228423e88a2943b17d450e4b8b82ba03f40ad48d991b2121c9fa4b4d8aca2d325c2c5bb0fe9268618085711342062a0b4c2fd006200743d48781043205a40654b83a762) (ReplayFast.packedGroup 6 0x15ac31247b388f2121449d47af8ba2485c3b544298bea48e21ddc35f08520eea3c4c56b26ad16762fa8fb08a0316742804745890a173c1c087548b3b16743a287228eaf10947e3462386c6188a014c83500511d3e5f98b6e878f0f1c74d46258bea18923a2c6f322b91d0610d87e48def3fac93085908dd3031443e46db896243da328c04906e518963a192d126ad181e7db914308324b3212cc259185d1026019915082df00c40b54135863e06fa055d08302de1e62046c135011a1ec4055413598b20034a1840ab811a48c462c800d16410236312856d0aca00343288135001a02ac62c8a7d0ac2102447c808d1699102662c800d0c0e272c20489b88ca315942b08c59001a2c749b288f9221e0bf41368af4811b0a640d982fd0b8e421432891630ea20c1c13c866d25f209340af808c8dab04541544683811e4afa312c0ab037d188e1af8a928c0f15b444c45cda456164c2cf908e838708240e1458d8bea1fba2bec5f7129d15662fc855889c717e48ba42d9851226820cec19d0da9070e20081c2852b17443af4259873a30a2125c4892725078e2768123887e155a055c0ab02460034125813503c5092ea188b51026a138a055cc59015505864ac8983022a20840b0824b0e4902ae09180ab052a09642e184b1043909660558123001a0a5409a943115f20b6412c8a3110222b0a14ac00d026a23f414a85c3095e087214ad431052a2be2271ce411641048e09180aa88a30b740454123a3460a5a055c00d0156048c5e981e282474e14055c0ab001a138c5e9857d08a240d423b812288a32be416e8beb0b1a11445a8458d860641142c68a448afb00342718bd30afa2d4481a8481164115f600680ab09c615f443185cd05ba34722e6cba50b9a027a2bec8fd15f22ea49c9455ba5361f5a055c4e30ab6003447d80ab17a60b644ca455b89c600344268a3089c70034623449786c61422246c48b1fcd121e0a5846c87e70d7c5d0431985f61d143ca8330856343f43d7425989120d74158400d8a7a1524311800c841b17e42fb9353244d01962b2820c801b019400685490a7209642fa9407041b4cdc4334065801a152429c80650bce1d449b687c080cb01942a4800d0b8248c4257856d0aca50143e18b76801b152434185390bca1d6438a800d041a0c644d190970aca0fbc54389071bde2d6a18cc5390bca1d6438a83190eae1b6c8a38b6d15963db45ad420d801a019425785c1280a04869f985390c0d003624383f3041a1a0c29c85e50a920a6417e8e6f0eb21c543a786f70aca0484246800d11ba2a8c4d98b14891b23a433b8b30890f01941f985c1095e5012090c121150229247468a6c87e714e42f287590e2a01942a483f3091a13dc27c85b7090e275a1f9c5490a7217943ac871507e6123624b92311fce4b221f9c56f0a2a15241f944878f8a48c21f9c53900ca124c81192bb06b217943ab86db24622ddc5bd85650ada26ec7b3838107e6355218ccb1914ca2a9c4d988e085cf17d42fb8b2a85630ac43a885e50b264752158c6ed1539019629c80650bce1d4415888d924620c6417384811dad0c66243847d0aca2c52158c5390d0601942f387590e2a0ac4374848d0aca2bb433b88d085cf4db456b42b18a7201942f387590e2a1ba42a48565272623c47f388c280cb01942f185490e8215942a941218aca2982032c2e705fa0b9c2b986250a2a16c42dc84e30a921a0c10685390bca1d443988065091a048441c87fd060e0c6c18c81d3056209e41228591042215d439e857d1386156c581457d8f124e4c481857d118d1e269c988e08c4b083429c85e50ea201944d186ed06b2189414c89c32356003456a8acf129e2b5a312c3111f8a4e4c46b448d8aca22ec9c98a5485cf15242f182e71896154c2fb90970b961724550848915a90b9e173806580ca18942fc85f7234a50ba173cf8d16ee17ac9c98751091a1bb417347419346425c2e385c912060a5457f46e9a36639bc2fb89bf285d1a6e3c18c8283e316dc0f842d1a43a4e8493182d08d07152411745e9a046102c20f412385ba048c2f481af02b909669e88259157508be11786238bc6015a2f4c4b3118108be1178289041a0b74189921d27421e24168d26505a117362578b748b3312fc8bf868289d312dc791449796ee317a117c20d045e0bec189833086ab3e5c62942b586260a5a12cc483163108be16e820d976a096429e82b5285a08348a38a06841b083415a825909d208340df82b50a7a09640908203246214f457f8b0303de2b9c8ef83d91cc1083629e8259056a50b42f3874f0d6606fc106856506a9083615a82591f1a125c29e942d09d208bc46888cf18b607bc27686ad21221cb42a4820d0a460e8c45f44e9973e2552117c54904b20ad424b8f8d0a7a09640908203037e178c2a987bb271e023c356869d0d36477c11783d904f2188a1aac355082650a224bc53d04b20ad4a1685e8856b125c23e8489056a15244f84497856a14f424b85491da604541ae889e892f125c3a885e50b32172437488aa892f404437692f5089d12362b2889a870b48c40c142b584b23dd42f18489056a15243d942b58b9a4e0214ac115245509662a48259037e0c046378187051234ac1c28335060e3dac23b85cd0526179c3a786b3056a04a414a8154870b06fc12c81871a560e1414485730602)) (q (ReplayFast.packedGroup 6 0x146401a81bd0c2a03d407b90bf0885002604281b91d5a1014030808312fa1914127800901963a8c20e8eb505be494475040ff826200e64be8039081e033c21b8ea903723ab426a80fe80733aa40dc803883bf06e4756897d0f7e3aa407f841909aa431a0d7c2470d2606ba0dcc3df1d6505fe21b815b895e0db2098c97d079235b2043ceaf07e2021c754412d84d609dc7518ea701fb036c8744069874e216c06c916c8073247c75740138072004c754812d01fa3aac20681311f6e03f4755801300d200e44c8834f23fe191a098c42f132104b649d8eae81ff0f9475740fd92fa00e48b08d2900d23ac44c884c301fa373c2378eb31c4603fc40e8e0e81ff18fc29540fd80d23ac40098ea9007204fc6478eb3025a26ea009c0131d5e04c475580691d623e5c64783a300d2004c7578f97191e00e42c48d2902623aac0298eb10b4e18bc31a86570cf61bfc0ad844b024e03f407f8dcf1c1e11bc111415b80d23ac401c899109860ec46e780fd1d66372c0bf401382623aac0348eb1007225f4200839f02b61b9c371907122c234a42d38c8f027e373c711846f0332004a0bfc3871c1d056e0988eab00d23ac42d68e22826304c41c68eae826304c469483e90e5504c64be803922c101a606783b71d5e01a4754846100d23aa401c897d233e0dbc1a38d28819f12744c84069927600e65ff8991007234a44be804b00d100e60988ea900723abc043c3831d6500e60ef8e0f02fe388c0ad8c8f02623aa44c884b100723ac423083c3138500e604380cf02da130c4be838d1d560e8c2d386310c6a18f433d81b903363acc753840f0a4a1da475080391d45077e711815b191e04c475480531322130c295867920e2169c0ef83b71d620e8c75584bb0a7a0d121dbc99109aa3aca0efc4b109c24b343df878482b7388c0ad8eaf132204c475489bf029a3ac40b684c309be0edc755839f080225bc0cc81df08de004c33a43b7876e452a0adc1311d5225f40a683c5027e056a4e1d05706d926fe0688e229377383c4c884c30752169c31a867b070f14ac711413187e20fb475790d31d59004e3668657070e004c098400992fa002412a8eb50ee23a9a49dc97d127526e61498aad253126860d58870932b151c1b6415b9ada056a4c8c4b71d6524ee8b0893a868f0fa41a38eac820f066c0cc8ea7020e373a4bed0fd1d6525be09f8dce87070fa41c18eac92d305d481f89e092770fc4694491f87ca3ab2480c397119d1cae7df8eac8aff10f408a92c48a0f4bec1839415271909765b785f50e560974541850712021f6c5aa81b30ae2247c5b085690bfa4e342bf8673060e28d497d829902be0c9c5b5817704223a0c1f48ff2923f1f6c48f893b0a922b1249dcb55084a1cac541850712022d540d98b6f0bea3fca3edc94f04b91e5e25787da84bb25f44ee850712021cac541827d168217e412e45078a0e1fcc49d4507968217e44b48b610ad217f43a186b10e2e0a8c2d185070f2e0d7c2478ac492d312c49a84967883a3bf24a7c57105fa09b449dcafd168210f47c78b6a8e57247c3958451146a2dbc2e983070ed51cae14b872a8433086412444538de6114a395c9dd08a228d42b6872b16d5247e2b28b6a91672adc48d4521947e148445948158bae173c51e472796ee425236bcecb1dee082466746d58a260db2367c8af022a2822348cae506ba2aba31cc7830ca5148608a81368a3f00ec6e44503881e205216fc08122cd0b4618982dd05a1084e24c893881170b7c045420f8ba60acc5a7873a83d307bc9c7827d212506c680886d48213259c03940ed954603b454f891f154200942a38aa50b92501a076c91f154e35cc55084e5154615dc2b1893b0a0603b496f851f0e361c9410881b10e4e1a3436786d717561484348863913e207b40f4921d0426290413e81090b4e083a48fc53d153e2a8c2738563154e3f942a08aa4918f15949d6474d923e1d344a74897912e48c4463474d8a8e1d348ef82e48e9b1d3403981be8e9b32543a64967852e0b924a7d02107c11d3648f85490c96144c29e91fb0a8e477c17290d306d227ec566894714961d34562491f8ade46ea48bc1d903ae00d2464c8c912cd23ee3298c2517bd23e62a4856f11f214547cb91850b2123e682d91190b2123c65628acd0aee2b22470cb41143e07bc4b447f58fea1302291c4e50a4523464009228919f14bc92548c19ee2072a3c1c8c10f06320c2378c608f071e0c104918e918339b42378dc6917f007457d421f843e05ac9fc48bd816a459245dc44708d1227e1c88f1091330c1c039412392fa260427681229027204c4da437d9496295c45e8a63133a30641be4863968e218a43ec8c5107226a2409c9bd102626a2433c7a30726492c8624863928e255c4b0891708764aba41cc27d04b905ce0b98e0b02e634346b844718ae6498c1008471016a2de2417d263238e0bc2197c9d5065e0e841d38f3e89f315cc27c81d70a2920862db8c9b088d204e1ae8f4a90230e0461b437d8ada2aa41ae837c8fff3d2473184c0824725844b481231301010e2b78471008608023f2c5f90c6d1de6276855686531744a018329225d184e30987788537011c0a3829a8faf23f408a8af88fa30d6486846f7838a1bda3e2c3d91ab51f0e482811516010b4616885df10251f0608a89568f7726d408a889c8c4b) (ReplayFast.packedGroup 6 0x1a043e9912902e2385a0b1c4c31e7246ec1f0906d0a66455401880c71a961a043e9912902e2384a091c1210ade029c2c8809f198a331c8dd840b22aa048c65c41218a8e01bc0448bcf014e027c021832f0a263a52053c0430b1e3bcc0218e4f014e434c037853d0a8e010c7a8845704123a547638f13204e319416e8f3106423062053c09f0086332a037c0430242060c0ce85850b1e01c403780d701aa38d2038cf51080e3d7a037c5c1001a060c0ce81630b1e048402d853d0086130c0378e4f1d8e3bcc8138f3103360c844978675037501be2e0800d030606740b181210986010c28985850b1e3cfc01e8071014e393c779819b033201bc7898f311bee0c7c15f81be82c701f4041807f1aa2385485b87cf030a08fa038c16300e2098477a407180b619140b1862f0cea38d403881bb1dbe462c18f814f029206fc6cc8dd705561d920cec183001a144c021819c835b216c1d3916c833b3cfc7a883e51ead060e021811e82430034289809f0ade32e409090d327ba331c8aa812387e23122090c09f198a00342898cb902420f946634121801a027c66285131972151c36e90b707da312207bc043055903761ae80ec817b24141ec88ea813f0224021856f1a56027c289905b2232137c9ee81510fbd027e2a3809f0b0a010c47c86dd0ade02247cb8f9f008a1e5c2dc801d0036007c2c78435085a34ac05e815109b61824126821e817b00342b780890086096c05e8197063102f6a0a93af06fa218c10f860909b611dc409827d1cd1027e29e8547001a1f6c0448d2b0086137432184df259a05340a8809f1f363f0c81180b30fa608ec07b8e78813f010c26f81510ade46ec0448d2b0fbd02269f180438b82022402184d12809010e0d680890a7a1ba42b785c10086164426994048087151c0d680890a7a1ba40d581a7018a15248a780bd013e0f7c2c78183129e1384091824f095e010c8de8121070239447ac8ec91c3237e435e80dd03da07bc0ce41ad8a7a15248a78547011202f404f856f21fa435486d81ad0306253c1278251095e13448de812107023d647ae826b074a35b47a04251a1aa022486d900b0ade098c0d6422f8f6a2a549c988c2824304843ed422385321ff2090cac90ef22aba044c54701124ebc090809f0ade1ffc2a4853d0246453c3ed8247049e06b40d586e90b2213543a5822f044610fc537422f84fa2ef44f141ada1aa436c2c84121813e0f7c2b781210a8e14f436e8c4d045e06b486d8591065a3c6c6a283e91e4108be2a3856f0dba170498b92d705f60a1c30c81a702d61f341504121a1aa14f437440898a7a027c4e48120810b015c057808905b2021400d802b03b608bc42c88810f4e4a543e442398b0a138204fc09f017b02f405c84c0813f027c11c853d0306151c32187db0a920944307426d84ce010a128c8f1048e093c1c0847b186d08e62c7809e8307152400685330ade170488c818304720a24349860b04da3e64268853d0a260b3c0d5825102a90b3e2688289001a08e488c91550a6609e41ef877d0832016429c85e70eb61b1c128852106460c1c1504251a6d206fa0c1c7ff0a7a00342e0856f148a44648aa83df0b1e144c16784af09a209448ed800d20423b44268805916ee12bc12888f502d6225c918818307b50b3e00685130b1e17042b7915522e21f7a04fc5750ade164404f85c109a64b5a04fc5750ade151c04f82e50b2210b42a484c109aa268204fc5750ade164426985c1280a15d42b78591085a43e42ba856f0d0e151c2a4859100ae027c26a842d0a7a032c28181a703561e8c17c81b9224646dc1aa800d11f61f6c47882cf0f06093e1278b28859f26044c2832912c10a8630482f105ea0a843e942b98b9e49f213bd1bb083e17a4253851484d72f0c7ae42638b821304a028e62849f13b41238b2d094a15942bb92c6848f173c2ea8b2c84472a145378a8909da15dc2ab41df89ee14520dcc20524c60be20cbc317262d065612e89610702251a0c7c5d1087611e42fa923926f216743b18bbd0ed6066c06e86fd0806098c3b284748263063c0ca8e08825b184c917410782be041618392fa81ff07bc00440fb80aa0dc424a8bac81ef237c1c088c481eb045447740f38a9601ec00e804517ce055a04bc0970491033e42f8cae8153033c0548ae8819f033c2a58adc819f2b74547854115d62bc42fa82b88153151c56e4087a4221c9435882a30b3e07f201cc3b52045004e2e488148013388c0dc8ead1d66002420283ff1d563abc00981591d51004e75981b91d5a00242028eab080e3ad448080131b2200e4647803b181218d433d80a907fa25f41f683d71a5203cc0428e0f034e032c096816d2236396a01cc1b91d5a00242028eab07fe3abc2038eb5077a233a004c0090026057401c905b1cb500e60048eb10026364475784c50072147c64740399d5e06e475692b50796021c01c40099d66077c0678009076e021c3c280399a5634a2004ceb3019e25f407d80131b223acc07f8c8f00760354038862f0cc641c401c81df1d56021c694804f01ea373c0cc8009034e444470740f59d6600e40438d29009e021406780ed03be3aac0dc8ead080a0cfc0098d9101fe323c01d80d500e218bc36683890baa41c40308477010625f45ff8c01035600240cb81070336383c753810524461dc41678eb50692)))) (q (q (q (ReplayFast.packedGroup 6 0xac42a58547012204c43ae90231716197426742cf941e28c41948a2e812301cc2728359050a0242158c2fb0561081e1c883930066081a039c547050a1d747ff8073044207741678a3716c60a4c2b58bed1fd10b3e2fa82210c4a28b416791f080e71d747ff8073142228dc516898f14664cfc38d8f7d11321842039c2d9050a4a643568721267e1d745b682d9050a49743b992990d5a1c8499f82df00ea1844183807303ba12dc73f42df8eba2c8a16cc0750eba13a458d8b4b08fe152c09842cf8ad215b42a389d285772c9c51b8aff158e10ec23d93cc80eb3ffc15d8bc702ca3ffc03a42bb89b6137c2c792668567240c08a8afe8563461419c428585f60ccc17d81111ffe0a140ae427384e631c419840f38eba3ffc0f7800904e631c419b407580ea499c15880f2854307bc0048c651cf90a1619c80e701e509b608a88a883631dc419a406580ca06c4173804304d906c60d889a30f6106c603281b1095e170c021940526c906c60d8847d285e0a142b487b0850b06c423e942f050a2bd42b287b08363178c14280650542154c5958ad7210a1d446b081b111b90a869dd8ba915b6158c42a844d0b990a16021806484ef17dc106c5650abd01960328277041a09bc2af4065841a157c2a4806484ef122c24080ed0a921204106826d84da157a137c569169909b62b28569163909ae1ac81110da1098e6c28c550412360a130c3af0de1092e12589f304a30d7c2b485090e4a1ac415185a30b3e4342127c57103b9092e125854b1451092e2a48c591445091e23f859c847f13943c4423b89ca4a72117c4090721087e08a82198552024422986ae84271c7435441f1835605547cd846d08d218245c241ed8bf215fa0f1c67d253103f60cd80fc812f0c1404b41bb86ba1d5a0c1c5b1030506b62e188ca833b1724123419787962e8a0c2c5f50c59060e2d581f082e315941fb4165893e2b4427084db178e0f3c7cf8871003a38ba090c2e3093e0d32055c0ab02ca0bfc0b884b102061334090920482e325240b8891b030650f44954183929224fc0768171030618443b986ed0ba202ac0b2895f12721ecc3b58fc507de1d7a0c1c0ab05fe059418388b3211624aa0b8c93d02ca0b842ee80ed0156009421f87f30a8e17cc49c813108ee4dc2055c0ab02ca060c48d85dd127e05c44958889004a061431b8477200106160b281850a8e04c20c2c5631289060e44480ab127e25240b88395125502ae0b8892b02ca2b44459891b129202ac94c86a71efa1cea055c16515a2246c0b8892b11662524444893d015603b20b8c16502e2127c0768949127e22240c18939022a05c423b8165004a4de4904830705c60ccc18085471881060e0b881650896084a0b8c1650576250c2a3813109ca00942b4935682cb25142b28947004a157a0b1cac904ba04d60f18aae826304c401281350d620d0c2fe41358ff2058c5238131068604d20b1c16502622b0c0b18a9110160d0c0b88ab3031e03b20b8c16513ea2b0c098802506861b243a8908515a22b020b2c13106862b0c1848131134a0094846894082c72b0c0b28a4702c627d418485d302620d0c3b5416382c61a8c560416582620d0c01285fd0d621fe409acac3004a022c83a8ac0826304c4523816307c62b02098c165026204d45604131957e2b0c555857d0261059614c82fd1586059455e85cf0d0a2afc2bb84ed02e20c1c178821110f105c656180251efd05962a08ac102c72afc9dd8ac28263150455e4123a64e0772090c13102ca436a084ca8d1451036606c85470a7a28a44b8825d0bae0a4c0f78297060e0acc35c872d16ba2eac5ac40f78a26467c0c340d98a7a03642f18109060e213451586bb0aee289a06cc84d144903560f780bd80e609cc00440a78aca4a1a051c2fd050a0862044cd9f0be236ca042c35f0ad231449c7406f981a237a034c9b50f761ce2021c08901ee01bc03880a7008606fc14c80bd05fa1ed42f5822f0ea2404437682a30b4a27048038b988087029c044853d01ee01bc038856f017a0a245ed808901ee01bc03880a70a7a01a405e8297060e151c144830123be02141bc804305b20bac13781970146074c20f84df0aea11dc39e8b2b045e0e045b640bd817a241c903889a817b02f4581824b159502f69188cfb022a3e32053c06f203201bc07b80890aca0e12051c795106a06fa038c5470db901be07b853d0a8e022402187db00e21b740518905118a234c47580bd06ba231c39987370dde1b8403740a38112151c29e80f700d201c43ed80a315920e0459440a38aca1f6c2be869115ca027e08a873880e3151c034853d01121d3a037c56507ee0c44210921a80d314f40448069008601c42c78391259a15bc037839304ee00cc0108695019214cc063803109ba18248af407180de022429e856f0f461642037c089119d01a6021806907fa41b403885851ec20ffc7ab40698a8e14f403780f7013e022402180690b0e16140518bcf08ae0cbc28990af1fd61a6a051c0690b0e15bc9ee80431ea101a607b853d008615bc26180a709ba164413681210246035403480a31ea23d5c20581ad1e7d03567618ec101b206b42058eb880d3058c034851308163a3a034c4c301aa392c0348e4482c709846dd8f530a6646ea06ac0d500b6130c0b181ad1e9a46ec1f0906d0a66455401880c71aa6) (ReplayFast.packedGroup 6 0x3f8c4138257061e15e41404385808629444cb838514ae0e0c5298c770e4a1ac49c78ad113c90e1652889970ad60e0c9eb8a528707295452c85650a7a294427385411fca295a1b3cfe90b4a49aa056c19b04aa03f433d80ac818707bc2ea8293271e1ab4353872d0d66030a0efc36703bd04d6076813515910df6222911686ef0a7448b433b891602a2113c485044e0cea1b7c55f0b26167c8354011802244e21aac0110ec9063e008818e869f0044293434d80222e721a3c01118d90ade00882b6868b004452643438022187a19fc01120a90cce00885508663004430a40ad802202b2193c0110c350c8e00886a08503004414043199e12144c73d4311815e35b20c0c18104010be61b1821885eb0bd40218b170ae21b7446f8b2d06220ad417c43118bea17f43638a6306224aac50a43118532298c2fa82fd10860ddc2fe87610e6a0c9c7be821b165220849108ffb04b9020656c8043162e2c3c2a7808085f32cb45948a1505260be44cc8b1e85f32ca417a84a51a9a14f412e42f58aca2ca2103cc65040d0b9e24c807285bf15ac0fe42cf8ad64a72165c5f106d102466958090845b403408a924c844f0d842cd85fb0a01085659d8b45282a4d6a0e9cb331a2a29ba06ec1d3169203742a58ab083a7316459e80dd0a922ac206ec1d31692037462c8b3c81bb074c5a480dd0bd61d44808938f03a62d2400681d3169203742f58a210eb21c541cb81bb14e2015c02188ed13662cd20e9c5411686151c59e81d314422b4459a83bb1621074e4b58547167a2d0c684872903a507d60f78d090429074e20a8b1081bb03745a48483162103764b580dd1442074c59e8b110a822d0c20a8d090e51074e588847f00862cd206ecad1166a11fc58840a785621ada041cb4b12da07bc51140818a9203b203fc043038101f62fa8838802301f4008807f0bd61d44381883e80fb037403e407f80ca004203ec01100fa01fc44190850ea219b4437804310ca46c403887a080ff004403f87330ea605e203fc01100fe213c2fb853d27d621da03fc083010213b42b2855c80fb01fc008807d01ba4214441407f802201f4842887700fa004429e93c1109d01f603e81d30ea21c0c398801118b201fc040884b10de3e042d080a683a7074c3a88703202201fc041938f0faa4bd425641d3802200340ddc313243a0bec299937e82f301942f540dda67e47e48f4407d802201f43f6804318b21fc203ec01100fa1d4406e84810fd103762f5801080fb4db43fb401181ba01fc041807d037621743d5801103a620c2008c011037621ac06e87ab10ba01fc041807d108e10fc256870b0ce605e4088822c837700440dd807f1092020c0fa8dd1106d07d600881bb19261c243b1856510c906ee649807f010602040dd87370e1220fc02181f501060204741884a837706ec113883f0106020416542278376020c040870900860b2c706886e8023324c06e807f010600443cd84ab0e121d8c2b287a08023324c03f8083002246c433586731fba12ac11385fc8023004403f80830fd612ac38487630aca1fda165d127059d08b6257864309261e5c345858907ba136c69082ca81bb06ec06e822d002d0b667818e3d06423b82167c541109d08b6213822d0a8e0b3c2b2856910dd0b3e167808300fa0b6440f836307f21b7c1bb42d980fe020c03e84ab0e0e1b7c39a83f923d20d8c41442cf80fe212c0058824845b324c03f808310ba20c48d48fdd05b21d82113c56510a507d62b2879c820734c46b1851d1aad037617f87bd0205004606e8011035b127c039401181ba08b43de887f01ba47a439b82270f8e00440d6882c83a746a438091be802300443d2807f00fa19c2008c2cf002203742588303062e0c5410e8571051216bc0e992cd03ea1642167c7c710fe0374113822d808621ca113c07d010247a48ee822c80230a5c003827900fe020c03e80810f8e089c00886990b4a3f74256885681bb0b7c06e81bb90ae17e403f808309563f74167876081bb03740398499103e128440181bb106503760398499094211dc03f808305ce206c06e8fde85cf10fc03984a109320b9c17d87050df611dc03f8541109e401440b910b21150b9e03f808323523dbc40d42df90d22124435808b0fb220dc2e9807308ee01fc041843f1ba21c1437786fb09421264239880701520e04890884f0a7e218216cc56511050b3e2b2887e82df1ea40b782f4856342cc12642a785ca1f7a150ca85151230648214285926a224c0d9897085071d0400b4273976e182a127c46d00921f82125c4eb0c422cb2122cd31189e082469d41e599823afc1048eec839307240e381e51f81081e27a8c71048903fe2ad938e81e70d8410f40d58a62093205ec511049d01ce171807281230934023853080eb09cc07f40738a8e152c039875d1ffe024409882cf017a035403a40bd92f60ac44ae40758a8e07742a3854b012201d4039875d1ffe03cc0988a0f14460e0423f8e93229e3a72048c0750a9601cc142875d1ffe02f4048820712c60eec4b9420781223ffc3ae828500e6152c05e8625264e243c194891481233ffc3ae828500e6152c03a8091017a081c12593610776284a103c29303de0a8400482a7040e0a0a05ec0ab05b227e456581ef0c4a02f44d342d98ac64cfc39287210d624a641bb89fc85630ca44bb40919ffe)) (q (ReplayFast.packedGroup 6 0x2fac5bf8bf717362ff416182bd00b6169c5e28bef20e206641a3411f8002047c2e081dd051e10c47dd8bfa823f18042e085a90b5e16fc2e182690002077407b82d304562fe40328c0a814b17040ee80ed16fe2f540a78149014903de2df82e501db17040ee8bea815717040ee8bf8814b2f140f38bb280eb145c03a4025814a04c4012864c814b151c05280ab004a1c9c0bc40ab8156003409840ab814a05e43a884ff004a1a1436440a581ee029418983b301ee0b44052c0250156010c09880a5135215ac07688c50c9217f48c48a970d62044415185a30fa21e5a076c0ab096202944d4804302622abc01280ed152e2b247c78439237103b605584b105fe010c09880a5135215ac557802500160b148c440a58156010c0988aaf004a0bf45cb8a97087a03b434980b10ad24dc43b187390e1204441fd90cd014903b605582fd172e2a5c0218131118a2b242b180b1013d02ae07b8a4b155e009455c80ed118a02ac00681311592158c283876302be1c241ec84aa8157292c076802510fa02aa076c017004a2b2400681310ac61d8c3848bcf155e3dbc07640f793f60a4c07b880d026103de4fd8025001a0acc4d440ef8a8e2b4a060c489067502ee88890a4817313941d640af9f1e2d92051c6410bf608ea04dd133099102062b28a2e80af054414d4029919e1642006c53d001a144c0eb807105fa11c42a3801d03b2010c01480b5016602dc145906d01020b940df831d001205bc02b8237054e416c05d4081805202cc05a80af05fa01c400e800d0a1a07642a485c10532020404d82371a560bdc7de915f24ca3de4018850b02a5026e0408029016e14f42a4800d015e17041c9906d00863eec145851300e20bf42a3857304920bb404d80a3151612d412084bc814700340eb851310420df400c409b8532075c251882106fa1c7c1bb4081805202dc29e8549001a17040eb83930556010c7dd828b019a02cc040851300e20bf4238801d0a8e4bec111815f24ca04cc0b585c501de026c210905b048241a425a8477021e030412e8f370542395c185830d11e215e41a18bcc813700a4145809a805314f4006851303ae01c417e84710a92151c00e80432236028c05c80c71ef641b4153831b0052088c5f08916814715cc00680712236028c2a4864b0a7a144c0eb82fd08e2151c00e81d9008603dc17281bf063a00240b7874d00ae08c405dcc731c62082405d40f78ae60034038911b0146020417e85490a7a00740218d13019612dc08f80f70462163c8af841f00620e4207bc00d0086344c2e081d7096e047c038851305fa026c21081a3048212d4410837d122e00642e0800d0a1a0a6468981d7008601c425a88210b7a171425b82ab0a92192c040853d0a260bf4238854708ee043c22f8139053a057c060825d1cae15dc17a8b4523a62d62060c9a302f21d4480887030d924bd42b28fcf09522cc204dc5730b22020629e807105fa010c2e092ed0b06026c25a405781820a12006c5490a8e015c2a48547001a0074021808112122d745448acd165a11fc4d9871126da2dc2040c0430a8e00342a4853d04ba020458b8ab906522d62040c547001a152429e808101ee23c4564856503090206006854705ea020459440f78a8e14f4006825d08fe0ca47f387130df63a345a240df88fe0a5206cc5891dde467a060c25d021207bc4f781b3115d026e00e854700e2161c29e85730dd2026c0df82e5036e097400482fd16f209c41c288e1063a02ec0f789ef14720f6416c40bb926a115c16c409b8ae61524467853d0dd2161c021859900e216142a3857527ba026c046825d026a02ec695825a81770cbc8cf825a81371524467853d0176161c0ec81d70c96144c223837d122e049409c846b02a6182411080430a8e152428991030c96026c2c284b7119e128c5458c3d01561b5c0f28cd51d9e037c77c409b8a8e16142a4864b0a26143429e929f0aea0aac0eb85730b8220844679405053216f49ee813b06ae0b1c16083fd00321f9c23b810f013603b411e8162813703040be83330db1007615a8297070601c42b985c10602182c07b900b003a143418784f90a7a151c021927b05d612d44108a9a803b03dc805830f084201c42a3853d0086152406c83010ae617040c3851501ca16dc2dc860b1a2e026c25a808d1ef60074234825d02d611dc087801305e60c1c3af430f80e2144c2c4818681ef0c3c28981870b0a01c429e85731dde03da187c549264e15cc038830124f6010c2e084f9061e05440a58d2b030e076430588bb09690c3e2a4830f0a7a1614021924b052e21b419743879a56061a187c2970a8e14f42f08549070615d4038830124f61704175821b070e14342de8821061d0e1e076800d02c50e16138914d0b010e0e14483010ae6062c124853d00e2446c85b8eee861f010c25a905685770a0412e81790ea24db459142818502151c58d428185020c3c15d8ad105c22b542ee85bf09fe152c07684b706c239fc78688c122f90c3e35182bb8ad22c2c50892a30f1d0ace2b691f0850309740bc87510e3a4cfc591420b85660aea036c38314a6295452c86330b9e15945de406780da295c0bc87510e3a010c528838314a61394033406d80da152c51f406d808629444968383070a2b4452989e503de175c11084e50fc607d46848a5900da1a2435a87290416) (ReplayFast.packedGroup 6 0x16c2b188e90366019404d405b82f21d6438a88e5036601942644037967e1b4a014c2d1006e00a462c884d143100a601b80290c4d00de01b8029143e0074085803da82a47c201bc0dd003a21340218a1713164e642458549004900a6039849f0a8e00a401b803d161228641a088e4807b0b9c2a38ade806f0b9c1718037140203742fa854115c208fc4d6830100ea253201bc02901ba152c012807308ee0d847e888d70e8a1504473402985ce152c01288e3142e02a41168b06802b151c50c400f8a8e2c22000c015001e026402d80150052052c046802500f211dc0008f9f028a34ac01b8be9173600f45e28bb317aa034c261811f02ea046202dc02500f2005402d8c1b0156305c1cd8f97182902ae00a805b03e6306a02dc02500f20e7c1d28c1700b6305204cc0010bfe18a203cc0150052416c00a8beb02a22fe2014c00f000217fc2c8400f802a003c0a880991876003c00a81510296051404c8079078236bc1e7860109b600a42df88851b862c5a04cc015001e17fc30180990b820774023919502960004158814501c249d435580790b5216bc3b882db0181026603c801507a201e400a83c1013204440078015028a03e204cc00f002a052c5d9407980f2023653b801480f300546958015001e052c0a880250052180430185bf0b86064c5d98bd517362fe40ba8bcb07f500a663380290132044405580c1001e005403c8145083a16a42d7877105b61aac13a80cb034e1f2c04640c1802a01e4007814502a2000430185bf0cbe319c0d840ab81320094055800f002a054453b8bf88157120c1fd4099801e005430085c3013200940a8814b177e08e406040998132003c0928bbf0b8615d400a860113920f3c27088d881330f4400a4029802a02ac1e7800f002a05440078125015600a404c80ed1876170c2268885015103b609285c3177e33ec46c40998b8603b444280a901ee02645dc41258296005207bc3cb002903b600a83cb185102ae01485c3001e00940608c3b02a20052014c00f002a18040a884da801f00a40558015079630541e88c1d0782305c1e78c1b0002303c30086030b7e170c2ff8bd70e1a1314054844d04e604fc5e486bf001e11bc13d8a5c8157161405588cf182d02ae60d80251b020e6460a405b802a17042e188408053161400a860100520f4402d8c170a5e453c26e405b802a00a41e88025183617042e1839903ee3052014c60109c1009e1d28024802b18040138015045612da00ac027004a00a402d83a90156106400a81591f6e00cc010919517e102ae014802500b60ea40764015800217fc2c880151199016e01480250b8216fc2e18d81170e01945d7402980b62e3c01385c30b7e00a45c480251b022e1c1cc80f7171900a601380010bfe08d426a802880b702ac01380010b7e170c092805b01ee304202dc0ab00b6049600085ff0051016e01380ab2172016a055c025004e17042df85c306da02ac07683a7073a2ebc61684d51f9a0fca076c0250b82170c1b680ab004e16fc07680f789aa128a055c25907520e8c611405b8b82170c1b68c2921961964602403d95de2fe2013c05b183e2e44013803d17a202ac0a48c3a8157016c0128b910b82170c1d480aa807b000460985c10b7e00f4104854d180e14dc07b8c30807b2f8c0cc80011826161461f825701ae00946c08c2b007a0e741a68c31080e3e9c61a405b804e0f34013842f172216fc2e18c3b0a861afc0008c1317f60824603926300b5047e23d83fa81ef17042e18025073a02ae1b68c2a804f009c5e880ab0292307a055c0ab187503b66118c2707422e1a071c52f0a99009e05580010bfe16442ba8bfb2206009c07185bf0b822c7c59484a525bd038e0948575000217042d485af0b86038c5698b2127261cf446d830705b6001c0df40e38b86038c2e38f870c2e2b5a071c5690b86110456d4027800217fc2c885c117f610240769103015615d42df85c318722e446098c31180e0e8410481c3004a03dc28d80e3004e255a07bc5c10b86172c2f287510e3a27244ac821712f503b620d913a81c717042df85c312f225444bd93930d8a223c36d896c81572fec23b80ab0b86180426c85bf00022a2c2a185c1023e17fc2c884091b520f4c415835905760fec3c640ab98722e440558bd1075600942a1860108ee13640718c1f0002304c2ff814105ba2f041a9803b0b2a301a071c4770b7e170c76c868e815700042df831f18262f4460f82e5057e2f8c1908c20814b09b4501409988fa0fea02dc0010b82180c2ff81c50d2e0772000c0990b82163c00081dd16fe17040ee805b1ade34ac11940998b1e016c2e085c30002077404c836d0465026602d85c10b7e161c2a68bf701c6016c01285c10b5616a430185c307420e9c1d580a5065614ec04c804f04ce0dcc8568033182e0cb41d98668814b038c02d85bf0b8617fc41e8c29013a13cc251802122924b3202dc0a500b60b7400080ec814b029407b8543040902962e0800103ba2fac2a1805b0262180411580ab00020e5c19681490b8207740528be517de0abc5e240ab8b8200040ee82790b7e170c09280ab023e2dcc5f28bd518b213140844131800203b42e0800103ba0f441e08145029603e2092c2dd17d5047e5c18af681ef0a1c02dc11f04ce163c1cb85c10002161c0ee80f7051e42b406680e717aa))) (q (q (ReplayFast.packedGroup 6 0x5c0c884770f1e3f5c154826b00b5002e007823b00fe070c0058223002e08ca005c239046a10f4011823d04d2002c11f8559020e4e32005c2390016057c0828023047a076411a8269069617b408880850312131422692c084730764011823d0b1a08e20e1c1c3001a099a119c023047a01fc11a8269047e09c40bdc1b302f501fe03f82690446010c16f80ae80ff008c11e81d904d208cc11c807f0fdd08ce03f829905fa076413487611fba08cc9a68f91214900a60148844815f00a4057407f805201fa13dc0290f2509e601487c0849700a4125410980520422037c02900dd01a6014806884ef00a43dd41958052065213ac0290d9d0976014825c84e700a4612427180521f0a058c029016109b6014867e83a300a40e8426980525052133c029275d09960148a1484b700a458b4259805229e212bc0291125094601488f2848300a444e423f8052241211ec029150908ee0148b00847300a451c423580522d62119c029165108c60148a08845f00a44c2422d805226d2115c029139d0896014899c844700a44ef421f805228a210ec0291511085e0148b2c842b00a45ae420d805228f2104c029160907de014899283e700a448441e7805226f20f2c02912c107660148b7083af00a446f41d3805222ba0e0c02912ad00f601488d28047008c0e980290079008e0148023003a07020e9c02914720ad4011408580522d64a0a817d001d008e014802316b2010c01481d3120a02bc4ef802316b2023c0428025091e00a458087c305f10216014808506be28e49ef854483a700a4057802316b212c40c8847720fa05da0e7c0291301008e01489df0986005c48281cf243a084401494150045073e0148a39005250549d791f0838700a40e040db8052010c1b180ae80af1aac02b40ad81b602b2053cd2b2232029a0dfc8db022a2b4a0bcc639164100a6014800d06de05e40df8549004a4b243ac8715091906fe0218029837e070c62c93bb210a0bf401482991729072e3ca8296838731640bc875128624dac5b341bf82f21d4462c9431103106de2b484968363151c5a541af84920bb40c441a3893601ca0cfc47b004902be057800e82f706143cf817a81bb03740f040af963e10fc0574193884a00920c2c22523ee49b4337417d887a067a0bbc251004905be3c7800e82c70d7401240b9887e175405c415b86be009202cc05907a600920acc49b004a00848a482ca82a31814635414981da4eda09fc15b09c1047e22284fb023d04ee530813b26c2297a055c35f015504ee2a38a6302f21d449b68a60800300041a84139800206ba09ac00109f904be000812e82670004294413180021952092c0010d250486000852c823f0004164411980021992086c0010439042e00089cc8203000408040f98002472207bc001039d03ce000824081db00041a440dd8002072a045c0010c15019606d8322806f124c132879680533164a18884d041a28ba007c0650a8e019401b800f005203b4012808b084213342128a66811700dc0078a69001e00dc04580dd00d9022e045800f006e279c032802916d2150421c80a314d503760008037001e296c0768025005211ec51d865514cd00de079806500e611dc07680290606009401b82e7211602a45678307084a0a5406e403781da00941ae844b00ca00a418182e3067200dc1b6828903ba39da079c065024200a2060c3690049022e032808b001e030453580ed004a019456882e1006e296c25b83811e2608bc73f40ed8a960192069c5f50ed903062a08064801f003c06e80998bea193200acb690b76126425982ff240a1cbc3fa400f801e50f406e400f801e0054032400f801e2b44032400f81ba026401b80c100ca003c2e8847f0a821a8c59b881115bd030603280ab8a96009204cc0650a8e2cba032c0dd01324eec0324099813200a436e8b3881334e14032c0370429016e2b485f51f5900de006800123c200a606e80370086019404c8b3b15a200542a08b370bae00a402d83090ed5026606e85f500b607f2014c05b00ca00dc0148a6f15a2279c021854114d208ec535405b80b6043402d854700ca00dc4e3856b0131016e03280370182000401b805b0ac247242578ad10a8e037405585410ad2239450c8adf166e0454065c1ef1371016e032802914de15a402d40c18ad20262055c56912c9026e1b0802480cb03740328c5927762ce204cc04316750236000940480cb010c01b405b8a8e29a201bc05b006e151c03288e5165e023450c839501b902362a38b2f03661a8c56f800f00f304546684065806e03742fa80650d4615042a5802503fa158c03c8ae301ba0d8410f88e30e8a239a03ccacf01e6235a032c0dd0bea0194358880880cb15a4032938f1149019601b805b01ba17d42fe87430d8e1c5c03287ef142d019606e92ab0a82484450d405b806e151c01488b514ce29a406e85f514da158c3a186ef00b601b408a920f14b5016e01480370a8e29a406e85f514da158c2fe86b10d464e3c4f34037805200dc537802904ee29b201bc037166609dc5984037806e016c4758029282a2d1400689c70ace019201bc05b11d600a4a0a8b3b168a158c0e98c3311d600a42b1938d060e1b2438885fd0d6219cc0d9803704223a0ca0585070996057c1f4817680cb3b8c0e9405b80b600348ec80dc80b7268c0bc87510d92) (ReplayFast.packedGroup 6 0x3fc17f82228037070c026822701b600a400d817b231217d42cf821703e611e4407417b8386002c2fa86c90ee605ea00dc277003633440f3417b82f6075c0f9922f031d036e06d8226842f17d410b4029842a17d4128822b038600a43248367174e02ba113c04d0382089c10442338bea1b2436181b321460702113c22d00da01f401e4223a0ae042a106c395046105ee08a817a8403428413241fb9e1a057c65641f983f232940c38f0483f306bc0af8ca6806f00dc6cd41f7831e075a0fad22104b907661b2820883a709d410685f503ee49b48f7400b801608220e3ceff03123c0204ec09d03a50696017829f1f82071c0d2816a839f15a47d641cd84de3fa20dacfe90aca0fd40c981b5145e3aec1578f288397041465341a39222242c66b891482e70f6c621810502e506367848ca903123c3a0b7ced513b502fe0cf80be81ff181407f41319f1e008a085c0f3021604c20acd07b09b504c6057804d00464ea43ee82088217003c05780230bea042c17f83d923de3a0c7eb82a3042216941488a42821703cc0268023008602bc9d4899f045903fe08580f3809a005a04ec08f03ed00de62b81891b39002e08a81f2800f00dc003800b0346114413a809d04ee4e3c7eb856d02dd027600581a300250256198863a812709e412b400b808606b400981dd000e00dc13b80af06da02c473b80ff05ba09d2003c4b1060603cc25880430606044404a818d039604c419c8007027249bc01b809d0042013c527809305da3e943b88fe1001643dc05886071d0e131c0c38e84813b0c0c0888095024a12c40c681cb013a02dc0d384c082630a1c2588303031a1d9c1668477051a010c09280950272460404e813102b202ba0e5c4b109ba0c0c079403782220ab4321803721b500961bf802483930dec01241b186b600920d7c39900490646211802483170e7c0124189873a00920c3c3a1004905c61d1802482bf0e9c012412b87520092087c39b004904161d5802481bf0e0401240d388fe0092068c485004901ae068896880cf151c0824037895e00da000c3b90001004602e8010803709040d98224803310847cb812b0a8207342c2858f079e3e7c82d801f0036008402280df00e6019c3cb910d08da00643048f7b0b763de48fe406788423e5c095815f0a8207342c2858f079e416c7cf801f01be01cc012854700d6019c069810f030e1cfc039818902e209f4744836114f505c60b889d2831301b413e89b0830f00942a3847b031601b2087c0730702061c749847b00da09f40874187870239b2087c1f5130d034e01280d3070206a474240d392ea254c1b0847b1d11019e095815f0a820f3c012854700ce043c2a3818712ba034c4b141878a8e243448e8951025b139416740678a8e04ac0af85410b0a163c2108f97039a0f3c82d8f9f003e037c0968073030e019c0c4818b93622bcc13e86231cd5061e2a3812b02be15042c2858f084207341e7905b1f3e007c06f80730406061c0c580251f2e283c0f7835d1cb9062e51689d316c62ad453d4187884204ac0af8541039a16142c783cf20b63e7c00f80df00e600941b0828100d6061c2b493430e4a1a3409d8f651311061e03581f4825b01cc7cf801f04060f3c012812d030e0aec09d8189090a2c4c50686c1136d062656989ab0d8227fa0c3c3cf004a243c4a5895d12b615ac113417186c23a22096d05b039a0aec7498e9f0a3a399206fc203004a01ac23b85f1028e126424f80df0e8e0aea06fc7470a8e05c451681b115e62d8c06f812d060e0cdc53d417182e22bfc50280a91a1e037a0b8d12106c209820afc58f079e057a095c58f079e3e7c095815fa0b634ac0a8808c8257151c0ee854115a20b8409580c522fe39fa095c2e10bba17cc0a3801f040204aa08fc0af09ca4d5a087c913124a25d44a9836101fd043671d85f11c9904261df914e820b152c400408b846e078402881ae809b003403f401d8ae207e2009c297003a004c04280b1011604942b8830105120414084818b049201340f08c690391042614485710b2215d400e80af042214d40114105811649ec21684350f29022e009808b0842021400e80b1001e02bc0118dbd0e461b840b8408b851215c4009801d010a0db407184a30115038e180801d0ae2029c1c3408b8b22038c02c4085856a0c045cb801306020a2400e8571052e02142c8854d0a5e022c436830101220c5c012832f08ba043a042c297060e004c1808289003a15c4210810d062e0214048810901ca061c1588c69233a092c09e810502a90426144801d00260c042b88427052e043404880850046124418a831708420c1c93d8437226a2de4208854d0436092c082810f021216cc2db88fe821f118c2aa8bf4821300641ab811e820b11dc3af810e8027008c009900b085610cc93d81ca8027150c0af829712ce461c14481fb05ba0074057857504ba2014394801317ba0414084415f88563bf414b4105803a02bc273810509860a242b8800f27ba12dc1ec82dd1e31041e1238024820b003c1ec85650496041410b820d087e0a4c271410588261daa042c023001e43c412d402380fe0034011407f815e09a43264023804608f403f823f0446041411a81b304ce09a43648084820b008c11e8269008602bc404869f0d06073a042c6c32146073a03fc00f00161b74057826d03b2)) (q (ReplayFast.packedGroup 6 0x21e001854716a202a404d81b70e461c9437986b1271e0a8c51585a50bba0b84889844e80e700148118168807717e405c4001800600040398a0b0076151c2a08af915fe028c21f800e80e701cc00c943d00d901ce00180010a8e026450140018032000c01d806d0002151c4ac895115a2152c05480d3036610a42b189548003000c0008ad10151000600c80030076006c069806d0366177417085470a8217cc33b87190d8e428c19283070532321c16a9263028e1b4c0008bd9135e47147d640718ad2021a01dc03b01de000a037c5f503f900ee56d8ad70bea4d6a00cc00305c6000c2a380030076152c01e807100e611dc037812300320d6481188bf1cf2193c6c3809d01be23dc7e88af28033000c091803d0a9601cc73b8085003239ec0d78e79021239fa042c0851ced00ee001854b007a01c4037831f014e02ac0ee8c6923e60c0407182891046366c65289ed1dba00ec2ca80088157000c2a580a700de0db473b40a78156000a042c35918fe02140af8c031cf5028604d8218813f03d4054409d80de06fa049c019000502463bb876f0312310a042ce791cee062463f407f81364f8203ac38f018101c69938003035a005a037c2e7000500360068f0c80c70e44060405398c6329c067846f057501360268053196604ac7974053821e062465b404d9e5632c40b88f2680472654001400d995a0624789400b800615041c9400198e6000c0af81891c7e000408640058006152c00186090c0a01342a3800b0be616cc002800d06e2118c204819702b9002e0018547009a12cc2f7800b001a2344011400b8006150435184af0b76116c09780630016014a031c003095e151c3048605014e015625b804a80a74b8c0aa404f8bf204ec53989e90ff629d2026c003095e12dc03986050a82151c43381dd0097000c74a8e9d02e2062c64580191d3501160ad8fac807b1504001402380061504302800d01b2000c002800d0c0a18245d8800f095e12dc2a385f908c60d6412685ef0a96163c1b880ed05de1c3c0e7802311dd0036232846925e6001401e800c8087223c499896d12464ddc4bd403d8026046c30486050b1e0352006c00308d24bcc01e800d0a96000c2f985dd0bb616d403980430c9602cc114811d02d64be2006c003007a11a42f7800d023100f6001801b08ca18243028005007a16c42ed85dd0bde2a640218f9d0121010e02c8bbb072500f6001801b08d217cc0a58059007a04cc097403d8006006c23484650be6052c02c88cf000a4bcc0a086090c0a2ec4007811123fe0a442dc8a990d460bac27a859118f617e40e680591f4e0a9435885f9101206d200dc54b00050016001854b00061ee4010800508d2011400d8541072100163dc804f00aa05442c7800480470f1c74e400580061ee402780490966003c1b58463004617cc1ac80730d46001400185f900e604a49118173039e23f445b81eb1151008e00185ef02b9006e0298051009601642c781508027151c001400b88b23dec02c4003809a000c0098225027601fc2b6821d0086096400d800a8027004c007401b8a9201fa009c2670bf201fc02180f30026096c0eb81b31fe615240c94013887e04c2005c193020d001e6558f0b03123c42001c07f0a7a004c0078003000e152402184b70ade002c0ef839100e209741f08c4d0036008c16e806f01be3c4a005c00b001d008e3e280228037008c13384b7007a1f12005c00700e24efc1338023008612dc2a490210722144c12e81bb001631940ed8047003600f46ab8245032900f6037809d087e450200dc4b7033a161c2c7810300b201bc23b80df07a9002e17d81a4800f000c042825d04da09a408f4003800603cc00d803d00160b740e1800700ea018c0ec823080eb085c1004063a41e11e437a93790d62167c151400780060854003821e8017006c01e800b05ba09d4003c5f5038647c2001c0430216018c217803d013e000c3238375029e01d2001c01b0086042c00981dd015e001c04981c104e60d8c00192bb1b11024e04980430036004c01e81dd000e027c17d810b0f5a028419a8263003e4132049c043015e006c009810b000e024a04fc01b000e010c057803d0216004c09c814b0127000c17c827a80eb461c365805880c7010c00d801303ba02bc00380b106da36248288d1f043209ea01ec01b0026018c0ee801b0026018c04982fb007a06ec0e980750a7a0972049c0630036004c03881dc80c7018c00d801317da070c3a186c90e9246247eb87730e6a002c9c782a305f609d414889d10046177c0fa406381e6018c021801b000e0be405740638086006c0038d87002602bc0e1822d05521ab434e8023272e02c42178e7b01260fc495680628127006c009905104f63472034c85102b100f600d822f0bea070c01e8007231100f60e081e50876006c11785f503861afc93587af0606024a014c5f50876174430e401b805203fc06d801b00d2070c01e809f03e6075c464877e807b0824054820d007901a602680db01fe006c0e1806902f608240548233007905ee155809f03e607dc12840ff81fe08242fa804302f602ba07fc043015e006c0e180ff0bea05ee00d81c31f5903fe04f810b03e5036e10e85f500da006c0e1813b0876036c021859704b1036e2fa81c31f5a02ba00dc029003608742fa81c303a2462200dc01b0053) (q (ReplayFast.packedGroup 6 0x1e8c0098093085a10d4003817f09b5005e00884d30261004601e80410036005c00880250c9649fc81088f5008e000c01a40259cfa062c0138e79204639da008c01b007a00440498041007200fc0738d6f0316009c01240398026011401c800a808b192c023800303c100e604985710b22137c20e8d2b21f6090a008c03d002e01043d180070026163c2b8858500161a1c216817f0119001e0088006804b01ec4568f04801701142748093008200e40c580271e0a00940054039896e13a402280930082062c01e80391e2501162748013007a038c00b810b008216142c587a3002227147bd855522fe04f402981711e2500fe00d858f0082005c0738d6f00f63c2c01081af113d00be0d5812880573bfc76e83211c71005e01580170072072c788402b8056009c0828ca480573c2c0af8caa804b062c78284191e19005e0c58187195500460088ca702563c12008c10f02e23292001c033005e00ac00f80b5016602dc066801701d2039c0708013007a0e3c09c8123040a012c0a58145009a1944022879100920044001803f0049013600b804b02960014033846c8097004c07185b3009600144008464809700bc0598139027a055c01780b3002e03a4019801f00561e44024812702460a0a01fc0270316131401f404989c218243e9811e807f0c1c017801f010e02a41418127007e013402580491b410136054803f009636646c98321055e0362025c19b00d6045443d8d35213e03f201fd0af1bd100960128d671a0237d40268dd8804b01740128ea51b2a34bc0258ec4804b066c12f82af004a36b40c88354804b0abc12f819b035e100402c834506aa1b546b24003804a000c71b8d7f1b8238ac2008255034203c41578342804b009c0c58e450daa3872008c01701c203a406681bd00ee00947298dbf1c52346472580870dca03c412f803f067e07240084025802e038407380e9004a34b46ae8d3719fe0abc190806d01a20362012c01701d201dc00f817500de021c7aa8661004a01840564087833e034c054406f807e05d40cd801701ce03a40de90af00de21ec07880110cb606c433c80fd1dd101be6fe8df3021e37b202ccf431b4e3cf47758e491a9e0136030804b880205d40564045808a3cbc79981af1e5501160228f2d021e3ca2022c02703163c9a00ec06d022a041a00bc0b7006600f41c780b30056007c00b809d002604dc0ee84bf0095005e00b812f0245005e017801f002e0bfc093801d1076048a00ec0131ad202dc019803d071e013402c801705fe00bc00f812705fa077405a80e501d64d9400e81b901222df40998045111d007601e8013002e04ec07182fd03ba02d4174801d03aa046c102401d802e0bfc01782e9016e00cc01e838f002635a402c82fd26ca04dc09d80e3003e049c0ee80e501d603dc08d801d00de03443298d25034501be00088d500de02e200ec1dd010e02a40868133061203ba00bc0b7006600f41c780131ad20164072813701d602cc017801f003a04fc3c0801702d504fe09c8122827702cc0858119188903ae05b8033007a0e3c07580590026200209cc10b0236038a09bc435027e0162099c69b0ca605c40878c80821b2484453811504c5013e0b1806c8033006402740438032010a001c10d0005019e03380028263059400140fb81f6000a097c6a3000504a61c5800282470064114411f803247f208ed2570005046e1708002823317bc001410b8bba000a084c01914f9041e00c88b882070064499406d803201b2080c019116d03fe00c8a7281f3006418e40f5803229ea079c01913d503be00c893081db17c400140e38be6000a06dc0191335036600c89e881ab006453f40cf8942000a044c003038a014463281810bba040203bc0030112033c06a8dab02e231747cd80b3016e01dc32184b91b6901de06786d51b1901260018f9b016a012403b82050a7e35a206ac0cf007a408a067c0031b4a02240958c5d1a56043c6d5854123f604da05fc08f06d902e600c800300da16342a38a028163000444540af80022282055c01908f204ea04ac01902750106001854b0082025478740418082106478f4095800639ec02080b70c9632a4055849906f206240c6831923e501060018547000602bc004805f1cf602ac24c91f3081207747848fb704423c3c060833d028e053469580471bc6367c6a08e3f03c203c40208b0d037a0252057c0031cf6150405e86f68157000c2a08f1d015e02c40558ca8816302bc0058391016e1e2a057cf0f00063c740b88ca9021e3c242a38f9b016602dc09f84bf1e3d02ae09590231e1102763c8821b0da5023e24c80028077005404e803b002e225201dc003013a00ec4ac801509320014047811108ce12dc2d985bb0a8e15042a581dd025e012a047c019126e00544b9809d123206cc0c293e7011e47da04ec03b12b202742138894813b006400189830a8e25ec2b185710076256400a8973126e027407c403b92c600544b9843b08f2004c50e937112f5005650e801312f615a401d8d610006004c4bd8569007602ac00a89588157000c009897b02b6260c2738ad112520a4c4b185d9017d029e24f8002807722540b080030d4624a44b1800f007615044bf409d801e001423b87e4810f000c2a38b5102b6000c0438b190a8e2d44351854112e628ac5ab821322b6037c0f787290a45) (ReplayFast.packedGroup 6 0x1b002600f40028001000e0024006943d0005001e000800d000e2d8c51b938f0d5a1c840db4007801a001400f800b164a001a005c09b00b5000e0018a048013000c57f400780020072002c01b02ee000401e80f4800300340018071000e0004002801300da002409280ab01fd0026003800500120004038801301e607bc28b800b019e0c142b88d61040e12dc767400b800601b4007812501fe013c0688193256d00160098003000a0024000806d00e2040408a900d0d4e000c149806d0a2e035401c801700510016000807100210006009800d0002001c038800500160494a1e88a880170014000800700e2049447e4005801a002403880150b9e00640028003001e280c511860d177a1dcc381917307ce0fac0058a0e802b01c45a8800300e22be400a847916410056001807115f20034004800f10ea28c42fc81e30526045c0898021002a05f2010c1ef0bae10f42fc844f254a1bac37684ef09e23f743598711064e0adc33380bb099100561f783eb27922c82000c003000201c40098015001a28c42eb800f03da13b45b340158006000403885f5002a4044364900d001a004c04040158032004c038877325d6003463c8a0e801301c401d80130012003449140098026040c00c8b24800f000c0388009000e02c401d80130bea223c08a8c412311001e0388013002a276406d8007001a263200ac0710012004c006802100460054518402384fa004c9c7931f0d5a23f434e8b9280430034038801301aa03cc04a85f50032030c00bc4ed0211005603e88a880130034004803b00e2004c4ec80d503d228c2004c071003200240098103001a2c94491400980260054004801900e200344c6827d05720bfc183801705460a44178800f04223e1200bc5f51aed00460098010802b004c0388009002300340794009803217d4038829303de328400982b301b5001e00c800583de0c2497584170eea168c0ff40038022001400a8009000e000c188846c802b006c0088005002600f40468073002a07740088054802b0044002808d0026077401e8073001a04dc32182ad0b1e161400b806902b203140f881a703724edc01381330029005e321858500220014009858f055a023401e800d002e00cc0168031004211142878203005e47fc088835902920a449b28011000a023400981dd007a01cc00682a50d5a1c84012802302f20052013c1dd0047007c0114003811e0014003824f08da000c6b640259b7a4d0c0b74023991a3a5c0b88e9e803f00f400f801900462d7c00c80f50aca1632011c01f0ad20d9200fc0190132007601e8a2c8033004c2bb8019001a00442fa8a2f003a001451785f5011a2e040fe401d8eda281a00cc5790af6173c011801f0612006402f81ef0039007e00f80a30022007c1498439004a01b4002846708ca04441ac92d30a09009621d8094804704b400fc577287a004c084401d803a470c3cc931f0332019200ec62b0ef63fb200cc2930612083a003c14b000d005e08c8006802303b4003400b88f2002a006c11b000d0026003808f000a0f2c2434007800e029c01e8007019e023c011800d0012001c06780848013001c04780090216051c0c18299023a0b5c16a8f71238d00360098019000e023c0678009021647cc0ee840924ea0e4402b80c103f2003405e81430b1e00dc012801f05320bf44178017003e002400384770f6e0044183801c804b001c0048409021631a4047844901b900763eb809f052a06fa00cc007011e13fc63484090892002427f8409002f042c14c813480230774004810b060a025c0458c86801b00240038409021649d402b8c6902a600240c1810b0242022426b4009800e033c00380a7096e00240a3808f007a0044011800c80230e441c98031018e04f2005cff51f89002601e8007019e005c0088013004a002400587f3035239da005c013017e001a004c0250022005c00c8013003a00240b6800703ba10241108571084e03ec0d48ca51bbe002c8aa87871a79002e6528edd04a6035c13f86a5006a22f47bd917726fa03e40058f051e0e10141a740258022005c00c8013000e00940ee84090ae203ec013802b006b030497885908057004c93a8011117a3dec07c828302ce01440a94027800e004c07d828b00c645dc7fc800c804b004c00380bf00220064009801d22d2163c02080c1229e07ea00ec2050406032445e8033100201d200cc007011e0044067801306da00740548025016a039c09182050012020c007836300560062012c007011e0044067801306da0074054864b00f6007c101800901060d8c73b401d8126064c0204017800e023c0098011007a009c00e8035002e00940368001287a2352012c00708ee0a4c01f90f300fe009201fc03901422c8201cc09501960aea00bc00708ee02bc0508017004a283c07981b300f100d60038477016200ec02185f5013647b422a85630dea1ac494c8926803b009c01e800708ee044401a801d0162221c08a888d1122223c2ec80df01361d5200ec009000e11dc00e80af014a00e404d81150426228c45886f901be17447664039822a22aa00ec1ef041650f400e4035840a080c05a801f1e9d009e0678006804b288c9e78b12802f236c45490f311dd004605380068017071c65140078036002c00b8011007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32049 : (runProg 6 (evenMask 217) (s32049,get4 s32049 0) p32049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4482 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z5465 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6411 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),(R Z7291 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5643 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2248,(R Z6798 u18 18),Z2248,Z2248⟩,⟨Z3501,(R (R Z7530 u18 18) u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),Z5049,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R Z5784 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6913,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3733,(R Z7734 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z685,(R (R Z5188 u84 84) u117 117),Z685,Z685⟩,⟨Z1773,Z5978,Z1773,Z1773⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7079 u47 47) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4562,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5487 u109 109) u127 127),Z1076,Z1076⟩,⟨Z2030,(R Z6590 u47 47),Z2030,Z2030⟩,⟨Z3326,(R (R (R Z7408 u18 18) u47 47) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z298 u102 102),Z4956,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5675 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u76 Z2288 76),Z6834,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3545,(R Z7568 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z477 76),(R Z5095 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1614,(R (R Z5806 u107 107) u127 127),Z1614,Z1614⟩,⟨(R Z2635 u52 52),(R Z6952 u18 18),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,(R Z7762 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z722 7),(R Z5249 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z7145,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4614 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R Z5589 u107 107),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z6713,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,(R Z7454 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z328 71),(R Z4993 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,Z5696,Z1374,Z1374⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6860 u47 47),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3613,Z7612,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z575 76),(R Z5132 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1675 1),(R Z5830 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3830,Z7802,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z825 1),(R Z5286 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1854 116),(R Z6158 u47 47),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7198 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z6750 u18 18),Z2177,Z2177⟩,⟨Z3430,(R Z7495 u18 18),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5028 u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1430 76),(R Z5763 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6888,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3677,(R Z7691 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5163 u84 84) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,⟨Z2772,(R Z7031 u47 47),Z2772,Z2772⟩,⟨Z3873,(R Z7834 u47 47),Z3873,Z3873⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6334 u80 80),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7250 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4490,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,Z5471,Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z6454 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3209 126),(R Z7300 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5652 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,(R Z6802 u18 18),Z2256,Z2256⟩,⟨Z3509,(R Z7542 u18 18),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z428 65),(R Z5056 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R (R Z5790 u107 107) u109 109),Z1560,Z1560⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),Z6925,(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,⟨Z3739,(R Z7743 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z699 u80 80),(R Z5213 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨(R u120 Z2914 120),(R Z7087 u18 18),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4575 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5492,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2061,Z6614,Z2061,Z2061⟩,⟨Z3337,(R Z7418 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),Z4960,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5680 u109 109),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6843 u28 28),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z493,(R (R Z5101 u84 84) u127 127),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5812 u107 107) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R Z6961 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3786,Z7771,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z748 71),Z5256,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z6082,Z1833,Z1833⟩,⟨(R u121 Z2949 121),(R Z7149 u47 47),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4623 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R Z5594 u117 117),Z1126,Z1126⟩,⟨(R (R Z2131 u107 107) u109 109),Z6724,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3385,(R Z7464 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z332 71),(R Z5012 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R Z5703 u117 117),Z1378,Z1378⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6865,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3620,Z7617,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5137 u84 84) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R (R Z5837 u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7005,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3839,(R Z7812 u47 47),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5291 u109 109) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,(R Z6194 u28 28),Z1859,Z1859⟩,⟨(R u57 Z3020 57),(R (R Z7205 u18 18) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4667,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5626 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z6759,Z2186,Z2186⟩,⟨Z3446,(R (R Z7512 u18 18) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5032 u109 109) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1481 93),Z5768,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2515 57),Z6892,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,Z7707,Z3696,Z3696⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z5170 u84 84) u109 109),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1752,(R Z5862 u127 127),Z1752,Z1752⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7054 u18 18),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3877⟩,⟨⟨Z921,Z5436,Z921,Z921⟩,⟨(R u38 Z1928 38),(R Z6358 u18 18),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7265,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4500 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5476 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6518,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7329 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z268,(R Z4916 u84 84),Z268,Z268⟩,⟨Z1235,Z5666,Z1235,Z1235⟩,⟨Z2280,Z6810,Z2280,Z2280⟩,⟨Z3519,(R Z7547 u18 18),Z3519,Z3519⟩⟩,⟨⟨Z440,(R Z5067 u84 84),Z440,Z440⟩,⟨(R Z1574 u29 29),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2599 116),(R (R Z6932 u18 18) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3759,(R Z7750 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z703,(R Z5218 u117 117),Z703,Z703⟩,⟨(R Z1815 u107 107),(R Z6018 u47 47),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7097 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4587 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5498 u127 127),Z1103,Z1103⟩,⟨Z2074,(R Z6642 u47 47),Z2074,Z2074⟩,⟨Z3352,(R (R Z7434 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),(R Z4965 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1361,(R (R Z5686 u109 109) u127 127),Z1361,Z1361⟩,⟨(R u126 Z2390 126),Z6848,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,(R Z7593 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z515 u12 12),(R Z5120 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1654 u128 128),(R (R Z5819 u109 109) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2646 116),(R Z6968 u47 47),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3803,(R Z7779 u47 47),Z3803,Z3803⟩⟩,⟨⟨Z768,Z5272,Z768,Z768⟩,⟨Z1845,(R Z6110 u80 80),Z1845,Z1845⟩,⟨(R u121 Z2955 121),Z7158,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4634 u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z5611,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6732,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3412,(R Z7473 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z336 7),(R Z5017 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5754 u107 107),Z1388,Z1388⟩,⟨Z2481,(R Z6875 u47 47),Z2481,Z2481⟩,⟨Z3645,(R Z7631 u47 47),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z592 76),(R Z5151 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1701 65),(R Z5842 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,Z7016,Z2731,Z2731⟩,⟨Z3859,(R Z7820 u47 47),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z853 65),(R Z5297 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1864 116),(R Z6222 u47 47),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3030 57),Z7220,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4686,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5631 u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z6774,Z2204,Z2204⟩,⟨Z3456,(R Z7517 u18 18),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z389 1),(R Z5038 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5773 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u57 Z2522 57),Z6896,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3712,Z7714,Z3712,Z3712⟩⟩,⟨⟨Z654,(R Z5176 u84 84),Z654,Z654⟩,⟨(R Z1761 u102 102),(R (R Z5871 u117 117) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7063,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3881⟩,⟨⟨Z935,(R Z5445 u107 107),Z935,Z935⟩,⟨(R u38 Z1937 38),(R Z6370 u18 18),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z3117 116),(R Z7269 u47 47),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4554 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1051 93),(R Z5482 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2021 71),(R Z6546 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z7382,Z3319,Z3319⟩⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5671 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u76 Z2284 76),Z6821,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3527,(R Z7557 u18 18),Z3527,Z3527⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5072 u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z5801 u107 107) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2625,(R Z6941 u80 80),Z2625,Z2625⟩,⟨Z3764,(R (R Z7756 u28 28) u47 47),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z710 7),(R Z5239 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z6042 u80 80),Z1819,Z1819⟩,⟨(R u57 Z2941 57),Z7121,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4598 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R Z5504 u117 117),Z1113,Z1113⟩,⟨Z2083,(R Z6678 u47 47),Z2083,Z2083⟩,⟨Z3359,(R (R Z7445 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),Z4986,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨(R (R Z2449 u107 107) u109 109),Z6856,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3577,Z7605,Z3577,Z3577⟩⟩,⟨⟨(R u76 Z522 76),(R Z5128 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5824 u109 109) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2658,Z6988,Z2658,Z2658⟩,⟨Z3821,Z7797,Z3821,Z3821⟩⟩,⟨⟨(R Z780 u12 12),(R Z5279 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1849,Z6138,Z1849,Z1849⟩,⟨(R u121 Z2962 121),Z7181,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4644 u109 109),Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z5616 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2167,Z6740,Z2167,Z2167⟩,⟨Z3424,(R Z7490 u18 18),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z341 7),(R Z5022 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,(R Z5759 u107 107),Z1392,Z1392⟩,⟨(R Z2501 u128 128),Z6884,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3653,Z7668,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5156 u84 84) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1712,(R Z5848 u117 117),Z1712,Z1712⟩,⟨Z2741,Z7022,Z2741,Z2741⟩,⟨Z3863,Z7826,Z3863,Z3863⟩⟩,⟨⟨Z909,(R Z5302 u127 127),Z909,Z909⟩,⟨(R u38 Z1879 38),(R (R Z6311 u28 28) u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3034 57),Z7244,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4695 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨Z2243,(R Z6788 u80 80),Z2243,Z2243⟩,⟨Z3471,(R (R Z7524 u18 18) u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z398 1),(R Z5043 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5778 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2542 121),Z6909,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R Z7727 u47 47),Z3718,Z3718⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5181 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨Z2842,(R Z7074 u80 80),Z2842,Z2842⟩,Z3885⟩,⟨⟨Z943,(R Z5450 u117 117),Z943,Z943⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6386 u18 18),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7277,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4483 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z5467,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z6422,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R (R Z7293 u18 18) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4719 u117 117) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),Z5645,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2250,(R Z6799 u18 18),Z2250,Z2250⟩,⟨Z3503,(R Z7532 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R Z5050 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R (R Z5785 u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),(R Z6918 u18 18),(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,⟨Z3735,(R Z7735 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z686,(R (R (R Z5189 u84 84) u117 117) u127 127),Z686,Z686⟩,⟨Z1779,Z5982,Z1779,Z1779⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7082 u18 18),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5488,Z1079,Z1079⟩,⟨(R u38 Z2031 38),Z6602,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3328,(R (R Z7413 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z304 7),(R Z4957 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R Z5676 u107 107) u117 117),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u107 107),(R Z6839 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z479 76),(R Z5096 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5807 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R Z6953 u18 18),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,(R (R Z7763 u28 28) u47 47),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z742 71),Z5251,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z7146,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4616 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1123,(R Z5590 u109 109),Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6715,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3378,(R Z7456 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z329 71),(R Z4998 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R Z5697 u127 127),Z1375,Z1375⟩,⟨Z2454,Z6862,Z2454,Z2454⟩,⟨Z3615,Z7613,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z576 76),(R Z5133 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1680,(R (R Z5831 u109 109) u127 127),Z1680,Z1680⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6997 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3833,Z7808,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z827 1),(R Z5287 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1855,(R Z6174 u80 80),Z1855,Z1855⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7199 u47 47) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5623 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R Z6754 u28 28),Z2180,Z2180⟩,⟨Z3441,(R Z7496 u18 18),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),(R Z5029 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1439 76),(R (R Z5764 u109 109) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,⟨Z3689,(R Z7693 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z621,(R (R (R Z5164 u84 84) u107 107) u127 127),Z621,Z621⟩,⟨(R u38 Z1729 38),(R Z5856 u127 127),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 Z2777 62),(R Z7035 u47 47),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,(R Z7837 u47 47),Z3874,Z3874⟩⟩,⟨⟨(R Z915 u90 90),(R Z5312 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z6338 u47 47) u80 80),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩,Z4429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5472 u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z6478,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7302 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5663 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,(R (R Z6803 u18 18) u47 47),Z2259,Z2259⟩,⟨Z3512,(R (R Z7543 u18 18) u47 47),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z430 65),(R Z5058 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1562,(R (R Z5791 u107 107) u109 109),Z1562,Z1562⟩,⟨(R u116 Z2589 116),Z6926,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3741,(R Z7744 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z700 u80 80),(R Z5214 u109 109),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1791,Z6006,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7088 u18 18),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),(R Z5493 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2062 120),(R Z6618 u47 47),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3339,(R Z7419 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z316 7),Z4961,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R Z5681 u109 109),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6844 u28 28),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3566,(R Z7590 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z509,(R Z5115 u84 84),Z509,Z509⟩,⟨Z1633,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1633,Z1633⟩,⟨(R u116 Z2643 116),Z6964,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3787,Z7772,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z749 71),(R Z5268 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨(R u121 Z2951 121),Z7153,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4627 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z5596,Z1127,Z1127⟩,⟨Z2136,Z6726,Z2136,Z2136⟩,⟨Z3386,(R Z7469 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z333 71),Z5014,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R (R Z5704 u117 117) u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6866 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3627,Z7623,Z3627,Z3627⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5148 u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1695 65),Z5838,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7009,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3840,Z7814,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z847 65),Z5292,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1860 116),Z6206,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3021 57),(R Z7210 u18 18),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4318⟩⟩,⟨⟨⟨Z141,(R Z4671 u127 127),Z141,Z141⟩,⟨(R u71 Z1165 71),(R Z5627 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z6761 u47 47),Z2187,Z2187⟩,⟨Z3451,(R Z7514 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z370 71),(R Z5034 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1484 93),Z5769,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2516 57),Z6893,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3707,Z7708,Z3707,Z3707⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1758,(R Z5864 u117 117),Z1758,Z1758⟩,⟨(R u62 Z2790 62),(R Z7058 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨Z922,Z5437,Z922,Z922⟩,⟨(R u38 Z1930 38),(R (R Z6362 u18 18) u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7266,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),(R (R Z5477 u107 107) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R Z6522 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7370,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z284,(R Z4919 u84 84),Z284,Z284⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5667,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u76 Z2281 76),Z6811,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3521,(R Z7548 u18 18),Z3521,Z3521⟩⟩,⟨⟨(R u26 Z450 26),(R Z5068 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1580 93),(R Z5796 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2602 116),(R (R Z6936 u28 28) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3760,(R (R Z7751 u28 28) u47 47),Z3760,Z3760⟩⟩,⟨⟨(R Z704 u80 80),Z5220,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1816 u107 107),Z6026,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2938 57),Z7100,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4591 u107 107) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z5499 u117 117),Z1105,Z1105⟩,⟨(R u120 Z2075 120),Z6654,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3353,(R Z7436 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),Z4979,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5687,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),Z6849,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R (R Z7594 u28 28) u47 47),Z3572,Z3572⟩⟩,⟨⟨(R Z518 u12 12),(R Z5121 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5821 u109 109),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2647 116),Z6975,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3805,Z7787,Z3805,Z3805⟩⟩,⟨⟨Z774,(R Z5273 u117 117),Z774,Z774⟩,⟨Z1846,(R Z6114 u18 18),Z1846,Z1846⟩,⟨(R u121 Z2956 121),Z7163,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4635 u109 109) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5612,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6733 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3413,(R Z7479 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z337 7),Z5019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z5755 u107 107),Z1389,Z1389⟩,⟨Z2482,Z6877,Z2482,Z2482⟩,⟨Z3647,Z7636,Z3647,Z3647⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5152 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1703 65),(R Z5843 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7017,Z2735,Z2735⟩,⟨Z3860,Z7822,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1866,(R Z6238 u18 18),Z1866,Z1866⟩,⟨(R u57 Z3031 57),Z7222,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨Z164,Z4687,Z164,Z164⟩,⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u47 47),(R (R Z6783 u28 28) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3458,(R Z7518 u18 18),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5774,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2524 57),Z6897,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3713,(R Z7715 u47 47),Z3713,Z3713⟩⟩,⟨⟨Z657,(R (R Z5177 u84 84) u127 127),Z657,Z657⟩,⟨Z1762,(R Z5895 u80 80),Z1762,Z1762⟩,⟨(R u126 Z2816 126),Z7064,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3882⟩,⟨⟨Z938,Z5447,Z938,Z938⟩,⟨(R u38 Z1940 38),(R Z6374 u18 18),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3120 u128 128),Z7273,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4555 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1054 93),(R Z5483 u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2022 71),(R Z6550 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R Z7392 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R Z295 u102 102),(R Z4933 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1276 121),(R (R Z5672 u107 107) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,Z6824,Z2285,Z2285⟩,⟨Z3530,(R (R Z7558 u18 18) u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z467 76),(R Z5090 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u93 Z1591 93),(R Z5802 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2629,(R Z6942 u80 80),Z2629,Z2629⟩,⟨Z3775,(R Z7758 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z713 7),Z5241,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R Z6046 u18 18),Z1820,Z1820⟩,⟨(R u57 Z2942 57),(R Z7129 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4602 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z5505 u117 117) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z6690 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R (R Z7446 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R Z4987 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z5692 u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6857,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3579,Z7607,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5129 u84 84) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1659,(R Z5826 u109 109),Z1659,Z1659⟩,⟨Z2665,(R Z6989 u47 47),Z2665,Z2665⟩,⟨Z3823,Z7798,Z3823,Z3823⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5281 u107 107) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1850 116),Z6142,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2963 121),(R Z7189 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4646 u109 109) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2169,Z6741,Z2169,Z2169⟩,⟨Z3425,(R (R Z7491 u18 18) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R Z5023 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,(R (R Z5760 u107 107) u127 127),Z1393,Z1393⟩,⟨(R (R Z2503 u80 80) u128 128),Z6885,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3656,Z7672,Z3656,Z3656⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5158 u84 84) u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u38 Z1713 38),(R (R Z5849 u117 117) u127 127),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2743,(R Z7024 u47 47),Z2743,Z2743⟩,⟨Z3864,(R Z7827 u47 47),Z3864,Z3864⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5303 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1883,(R Z6318 u80 80),Z1883,Z1883⟩,⟨(R u121 Z3046 121),(R Z7245 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4350⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4702,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1187,Z5638,Z1187,Z1187⟩,⟨Z2244,(R (R Z6790 u47 47) u80 80),Z2244,Z2244⟩,⟨Z3472,(R (R Z7526 u18 18) u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z402 1),Z5045,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5779 u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2547 121),Z6910,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7729,Z3719,Z3719⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5182 u84 84) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1766,Z5966,Z1766,Z1766⟩,⟨Z2843,(R Z7075 u80 80),Z2843,Z2843⟩,Z3886⟩,⟨⟨Z956,Z5452,Z956,Z956⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z6390 u18 18) u47 47),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u62 Z3181 62),Z7278,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4466 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4486,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),Z5468,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z6434,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3207 126),(R (R Z7297 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5648 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,(R Z6800 u18 18),Z2253,Z2253⟩,⟨Z3505,(R Z7539 u18 18),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R Z5052 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R Z5788 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z6922 u28 28),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3737,(R Z7741 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z687,(R (R Z5192 u84 84) u127 127),Z687,Z687⟩,⟨Z1782,(R Z5990 u28 28),Z1782,Z1782⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7084 u18 18),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4567,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1092,Z5489,Z1092,Z1092⟩,⟨(R u38 Z2041 38),Z6606,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3331,(R Z7415 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z306 7),(R Z4958 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5678 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2313,(R Z6840 u28 28),Z2313,Z2313⟩,⟨Z3550,Z7584,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z481 76),(R Z5097 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5809 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2639,(R Z6955 u18 18),Z2639,Z2639⟩,⟨Z3783,(R (R Z7767 u28 28) u47 47),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z745 71),Z5252,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z6075,Z1829,Z1829⟩,⟨(R u57 Z2947 57),Z7147,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4618 u107 107) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,Z5591,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z6716 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z7461 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z330 71),Z5000,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨Z2472,Z6863,Z2472,Z2472⟩,⟨Z3616,Z7614,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5134 u84 84) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1689 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2700 116),(R Z7000 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3835,(R Z7809 u47 47),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5288 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,(R Z6178 u18 18),Z1857,Z1857⟩,⟨Z3018,(R Z7202 u18 18),Z3018,Z3018⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5624 u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z6756,Z2183,Z2183⟩,⟨Z3443,(R Z7497 u18 18),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z364 71),(R Z5030 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5766 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z7698,Z3690,Z3690⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5166 u84 84) u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1732,(R Z5858 u117 117),Z1732,Z1732⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7039 u18 18),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3875,(R Z7843 u47 47),Z3875,Z3875⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5433,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),(R Z6350 u18 18),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7254 u28 28) u47 47),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4494,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5474 u107 107),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),Z6490,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7303 u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4912 u84 84) u107 107),Z247,Z247⟩,⟨(R u120 Z1228 120),(R Z5664 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2264 u12 12),(R Z6805 u18 18),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3515,(R Z7545 u18 18),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z431 65),(R Z5063 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1563,Z1563⟩,⟨(R u116 Z2590 116),Z6927,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3756,(R (R Z7745 u28 28) u47 47),Z3756,Z3756⟩⟩,⟨⟨(R Z701 u80 80),Z5216,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1813 u107 107),Z6010,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7090 u18 18),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4583,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u18 18) u30 30),Z5494,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u120 Z2064 120),Z6634,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3341,(R (R Z7420 u47 47) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z317 7),(R Z4962 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,(R (R Z5683 u109 109) u117 117),Z1355,Z1355⟩,⟨(R Z2320 u46 46),(R (R Z6845 u28 28) u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z512,(R Z5117 u84 84),Z512,Z512⟩,⟨Z1637,(R (R Z5816 u107 107) u127 127),Z1637,Z1637⟩,⟨(R u116 Z2644 116),Z6966,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3789,Z7777,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z751 71),(R Z5269 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1839 u52 52),(R Z6090 u47 47),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2952 121),Z7154,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4630 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5609 u109 109),Z1128,Z1128⟩,⟨Z2151,Z6727,Z2151,Z2151⟩,⟨Z3388,(R Z7470 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z334,Z5015,Z334,Z334⟩,⟨Z1384,(R Z5707 u127 127),Z1384,Z1384⟩,⟨(R (R Z2479 u47 47) u64 64),Z6868,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3642,(R Z7624 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5149 u84 84) u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1698 65),(R Z5839 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7011,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3854,Z7818,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1861 116),Z6214,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3022 57),(R (R Z7212 u18 18) u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4322⟩⟩,⟨⟨⟨Z160,Z4674,Z160,Z160⟩,⟨(R u71 Z1167 71),(R (R Z5628 u109 109) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z6764 u80 80),Z2188,Z2188⟩,⟨Z3452,(R Z7515 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5035 u109 109) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5770 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R Z7709 u47 47),Z3708,Z3708⟩⟩,⟨⟨Z652,(R Z5172 u84 84),Z652,Z652⟩,⟨(R Z1759 u102 102),(R (R Z5865 u117 117) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7060,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3879⟩,⟨⟨Z924,(R Z5439 u117 117),Z924,Z924⟩,⟨(R u38 Z1931 38),(R (R Z6363 u18 18) u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 Z3105 116),Z7267,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4510 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R Z5479 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6538 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z7377,Z3317,Z3317⟩⟩,⟨⟨Z287,(R (R Z4920 u84 84) u127 127),Z287,Z287⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5668 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2282,Z6813,Z2282,Z2282⟩,⟨Z3524,(R (R Z7549 u18 18) u47 47),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5069 u84 84) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1581 93),(R (R Z5798 u107 107) u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2611,(R Z6938 u80 80),Z2611,Z2611⟩,⟨Z3762,(R Z7754 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z705,(R Z5221 u127 127),Z705,Z705⟩,⟨(R Z1817 u107 107),Z6030,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2939 57),Z7103,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4594 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5501,Z1107,Z1107⟩,⟨(R u120 Z2076 120),(R Z6662 u47 47),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3355,(R Z7437 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R Z4983 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5688,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6851,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z519,(R Z5125 u84 84),Z519,Z519⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5822 u109 109) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2648 116),Z6985,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3806,(R Z7791 u47 47),Z3806,Z3806⟩⟩,⟨⟨Z778,Z5275,Z778,Z778⟩,⟨(R u116 Z1847 116),Z6118,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2957 121),(R Z7164 u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4642 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5613 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6734 u18 18),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3415,(R (R Z7483 u47 47) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z339 7),(R Z5020 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R Z5756 u107 107),Z1390,Z1390⟩,⟨Z2485,(R Z6878 u47 47),Z2485,Z2485⟩,⟨Z3649,Z7660,Z3649,Z3649⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5153 u84 84) u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z7018,Z2738,Z2738⟩,⟨Z3861,Z7823,Z3861,Z3861⟩⟩,⟨⟨Z859,(R Z5299 u117 117),Z859,Z859⟩,⟨Z1871,(R (R Z6294 u18 18) u80 80),Z1871,Z1871⟩,⟨(R u57 Z3032 57),(R Z7224 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4689 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1174 71),Z5633,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u47 47),(R Z6785 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3469,(R Z7521 u18 18),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z395 1),(R Z5041 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5775 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2535 121),(R Z6898 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,Z7717,Z3715,Z3715⟩⟩,⟨⟨Z663,(R Z5178 u84 84),Z663,Z663⟩,⟨(R Z1763 u102 102),Z5954,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2825,(R (R Z7068 u18 18) u80 80),Z2825,Z2825⟩,Z3883⟩,⟨⟨Z940,Z5448,Z940,Z940⟩,⟨(R u38 Z1943 38),(R Z6378 u18 18),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7274,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4454 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4558 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1060 93),(R (R Z5484 u109 109) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2023 71),(R Z6554 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R (R Z7404 u18 18) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z296 u102 102),Z4935,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5673 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2286 76),Z6831,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3531,(R (R Z7561 u18 18) u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z470 76),(R Z5092 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1604 u127 127),(R (R Z5803 u107 107) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,(R (R Z6949 u18 18) u28 28),Z2632,Z2632⟩,⟨Z3776,(R Z7759 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨(R u57 Z2943 57),(R Z7130 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4606 u107 107) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,(R Z5508 u127 127),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6698,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R (R Z7447 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),Z4989,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,Z5693,Z1372,Z1372⟩,⟨(R (R Z2451 u109 109) u127 127),Z6858,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3606,Z7608,Z3606,Z3606⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5130 u84 84) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5827 u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3824,Z7799,Z3824,Z3824⟩⟩,⟨⟨Z811,(R Z5283 u107 107),Z811,Z811⟩,⟨Z1851,Z6150,Z1851,Z1851⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7195 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4647 u109 109) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5618 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,Z6743,Z2173,Z2173⟩,⟨Z3427,(R Z7493 u18 18),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5025 u107 107) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1426 76),(R Z5761 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6886 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3658,(R Z7689 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5159 u84 84) u107 107),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u38 Z1723 38),(R Z5852 u127 127),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2744,Z7027,Z2744,Z2744⟩,⟨Z3866,Z7829,Z3866,Z3866⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5305,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6322 u80 80),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3048 121),Z7247,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5639 u117 117),Z1193,Z1193⟩,⟨Z2245,(R Z6795 u18 18),Z2245,Z2245⟩,⟨Z3475,(R (R Z7527 u18 18) u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z415 65),(R Z5046 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5781,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2556 u117 117),Z6911,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,(R Z7731 u47 47),Z3722,Z3722⟩⟩,⟨⟨Z683,(R Z5185 u84 84),Z683,Z683⟩,⟨Z1767,(R Z5970 u80 80),Z1767,Z1767⟩,⟨(R Z2848 u56 56),(R Z7077 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3903 u84 84)⟩,⟨⟨Z958,(R Z5453 u127 127),Z958,Z958⟩,⟨Z1977,(R Z6398 u18 18),Z1977,Z1977⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7283,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4487,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5469 u117 117),Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z6438 u47 47),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z7299 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1217 120),(R (R Z5649 u117 117) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,(R Z6801 u18 18),Z2254,Z2254⟩,⟨Z3506,(R Z7541 u18 18),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5053 u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5789 u107 107) u109 109),Z1553,Z1553⟩,⟨(R (R Z2585 u18 18) u58 58),Z6924,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3738,(R Z7742 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z696,Z5212,Z696,Z696⟩,⟨Z1787,Z5998,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7085 u18 18) u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5490 u117 117),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R Z2055 u56 56),Z6610,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3333,(R Z7416 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),Z4959,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R Z5679 u107 107) u127 127),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6841 u28 28),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5098 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5810 u107 107) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2640 116),(R (R Z6956 u18 18) u47 47),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3784,Z7769,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z746 71),(R Z5254 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6078,Z1831,Z1831⟩,⟨(R (R u57 Z2948 57) u58 58),Z7148,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4619 u107 107) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z5592,Z1125,Z1125⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7463 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R Z5001 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5701 u127 127),Z1377,Z1377⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6864,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3619,(R Z7615 u47 47),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z581 76),(R Z5136 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7002,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3837,Z7811,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R Z5290 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1858 116),Z6182,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3019 57),(R Z7204 u18 18),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5625 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6757,Z2185,Z2185⟩,⟨Z3445,(R Z7508 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z366 71),(R Z5031 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1475 93),(R (R Z5767 u109 109) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u57 Z2512 57),(R Z6891 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z7705,Z3691,Z3691⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1746,(R (R Z5859 u117 117) u127 127),Z1746,Z1746⟩,⟨(R u62 Z2781 62),Z7049,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨Z919,(R Z5435 u109 109),Z919,Z919⟩,⟨(R u38 Z1927 38),(R Z6354 u18 18),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7262 u47 47),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4498 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5475 u107 107),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z6494 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3233 u64 64),(R Z7322 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4915 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1229 u84 84),Z5665,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2279,(R Z6808 u28 28),Z2279,Z2279⟩,⟨Z3517,(R Z7546 u18 18),Z3517,Z3517⟩⟩,⟨⟨Z436,(R (R Z5064 u84 84) u107 107),Z436,Z436⟩,⟨Z1572,(R (R Z5794 u107 107) u109 109),Z1572,Z1572⟩,⟨(R u116 Z2598 116),Z6928,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3758,(R Z7749 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R Z702 u80 80),Z5217,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7091 u18 18),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4586 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5495 u117 117),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u120 Z2073 120),Z6638,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3351,(R Z7427 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),Z4964,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5685 u109 109),Z1358,Z1358⟩,⟨(R u126 Z2386 126),(R Z6847 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5118 u84 84) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1643,(R Z5817 u109 109),Z1643,Z1643⟩,⟨(R u116 Z2645 116),Z6967,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3801,Z7778,Z3801,Z3801⟩⟩,⟨⟨(R Z754 u80 80),Z5271,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1844 u52 52),Z6102,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2953 121),(R Z7155 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4631 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5610,Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6728 u47 47),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,(R (R Z7471 u47 47) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),Z5016,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R (R Z5753 u107 107) u109 109),Z1386,Z1386⟩,⟨(R (R Z2480 u46 46) u64 64),Z6874,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3644,(R Z7627 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z588 76),(R Z5150 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1700 65),Z5841,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2722,Z7012,Z2722,Z2722⟩,⟨Z3858,Z7819,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1863 116),Z6218,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3029 57),(R Z7217 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4330⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4679 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5630 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z6771,Z2198,Z2198⟩,⟨Z3454,(R Z7516 u18 18),Z3454,Z3454⟩⟩,⟨⟨Z387,Z5036,Z387,Z387⟩,⟨(R u93 Z1490 93),Z5772,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2521 57),Z6895,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,Z7713,Z3710,Z3710⟩⟩,⟨⟨Z653,(R (R Z5174 u84 84) u117 117),Z653,Z653⟩,⟨(R Z1760 u102 102),(R Z5868 u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7061,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3880⟩,⟨⟨Z926,Z5441,Z926,Z926⟩,⟨(R u38 Z1936 38),(R Z6366 u18 18),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z3106 116),Z7268,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4511 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),(R Z5481 u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6542 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z7378,Z3318,Z3318⟩⟩,⟨⟨Z290,Z4925,Z290,Z290⟩,⟨(R u57 Z1250 57),Z5670,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2283 76),(R Z6815 u47 47),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3525,(R Z7551 u18 18),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z460 26),(R Z5071 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1582 93),(R Z5800 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2613,(R Z6939 u80 80),Z2613,Z2613⟩,⟨Z3763,(R Z7755 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),Z5237,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u57 Z2940 57),(R Z7104 u47 47),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4082⟩⟩,⟨⟨⟨Z35,(R Z4595 u107 107),Z35,Z35⟩,⟨Z1108,(R Z5502 u127 127),Z1108,Z1108⟩,⟨(R Z2078 u102 102),Z6674,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3357,(R Z7440 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),Z4985,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R Z5689 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6852,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3575,(R Z7602 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5126 u84 84) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5823 u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2649 116),Z6987,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3808,(R Z7795 u47 47),Z3808,Z3808⟩⟩,⟨⟨(R Z779 u12 12),(R Z5278 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,(R Z6130 u28 28),Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z7167 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4643 u109 109),Z87,Z87⟩,⟨(R u7 Z1139 7),Z5615,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z6738 u28 28),Z2164,Z2164⟩,⟨Z3422,(R (R Z7487 u47 47) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5021 u107 107) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R (R Z5757 u107 107) u117 117),Z1391,Z1391⟩,⟨Z2491,(R Z6882 u47 47),Z2491,Z2491⟩,⟨Z3651,Z7662,Z3651,Z3651⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5155 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1706,(R Z5846 u127 127),Z1706,Z1706⟩,⟨Z2740,(R Z7019 u47 47),Z2740,Z2740⟩,⟨Z3862,(R Z7824 u47 47),Z3862,Z3862⟩⟩,⟨⟨Z897,Z5301,Z897,Z897⟩,⟨(R u38 Z1873 38),(R (R Z6310 u28 28) u80 80),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z3033 57),Z7241,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4691 u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1175 71),(R Z5634 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6786 u80 80),Z2242,Z2242⟩,⟨Z3470,(R (R Z7523 u18 18) u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z396 1),Z5042,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5777,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7723,Z3716,Z3716⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5179 u84 84) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1764 u102 102),Z5958,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2836,(R (R Z7072 u28 28) u80 80),Z2836,Z2836⟩,Z3884⟩,⟨⟨Z942,Z5449,Z942,Z942⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6382 u18 18),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7275 u47 47),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4559 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z5486 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2024,(R (R Z6558 u28 28) u47 47),Z2024,Z2024⟩,⟨Z3324,(R (R Z7406 u18 18) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z297 u102 102),Z4954,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5674 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u76 Z2287 76),Z6832,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3534,(R Z7563 u18 18),Z3534,Z3534⟩⟩,⟨⟨Z473,(R (R Z5093 u84 84) u107 107),Z473,Z473⟩,⟨Z1606,(R Z5805 u107 107),Z1606,Z1606⟩,⟨(R Z2634 u52 52),(R Z6951 u18 18),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,(R (R Z7760 u28 28) u47 47),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z719 7),Z5248,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z6062 u28 28),Z1823,Z1823⟩,⟨(R u57 Z2944 57),(R Z7132 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4607 u107 107) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z5588,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z6706 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R (R Z7448 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),Z4992,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5694 u117 117),Z1373,Z1373⟩,⟨(R (R Z2452 u107 107) u127 127),Z6859,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3611,(R Z7609 u47 47),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z574 76),(R Z5131 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),(R Z6995 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3825,(R Z7800 u47 47),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5284 u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,Z6154,Z1853,Z1853⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7197 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4650,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5619 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,(R Z6745 u47 47),Z2175,Z2175⟩,⟨Z3428,(R Z7494 u18 18),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),(R Z5027 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,(R Z5762 u109 109),Z1427,Z1427⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6887 u18 18),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3675,(R Z7690 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z599,(R (R (R Z5161 u84 84) u107 107) u117 117),Z599,Z599⟩,⟨(R u38 Z1724 38),(R Z5853 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2745,(R Z7028 u47 47),Z2745,Z2745⟩,⟨Z3868,(R Z7831 u47 47),Z3868,Z3868⟩⟩,⟨⟨(R Z913 u84 84),(R Z5308 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6330 u80 80),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7249 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5642 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2247,(R (R Z6796 u18 18) u28 28),Z2247,Z2247⟩,⟨Z3498,(R (R (R Z7528 u18 18) u28 28) u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R Z5047 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5782 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2560,Z6912,Z2560,Z2560⟩,⟨Z3729,(R Z7733 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z684,(R (R Z5186 u84 84) u127 127),Z684,Z684⟩,⟨Z1770,(R Z5974 u18 18),Z1770,Z1770⟩,⟨(R Z2850 u56 56),(R Z7078 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3923⟩,⟨⟨(R Z964 u84 84),(R Z5464 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z7287 u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4478 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32049 ok32049)
