import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084360455804573614104) (lf 57349) (lf 57349)) (node (lf 87046201075363972919787536) (lf 1035927976699035702) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 2007219) (lf 999892582073188384) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 1008889886529028120) (lf 1400971) (lf 1400971)) (node (lf 12416491657) (lf 1035951066443415610) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 1130534359360454692) (lf 1695823) (lf 1695823)) (node (lf 3326221) (lf 999917876880851032) (lf 3326221) (lf 3326221))) (node (node (lf 29139004465171) (lf 8486313016404165951532) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 119854284357704) (lf 62126769446929) (lf 62126769446929)) (node (lf 136904298930389) (lf 747672307484590088) (lf 136904298930389) (lf 136904298930389)) (lf 3187075)) (node (node (lf 972878684850667668) (lf 981883680853540916) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 1026940569324912730) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778798116) (lf 675621310113693716) (lf 6778798116) (lf 6778798116)) (lf 7516667915))) (node (node (node (lf 1204363) (lf 8486322012608304431128) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 8486484158687564480566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 1130488178931875862) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712130791) (lf 882806693040783396) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 8486313007608072929308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95669055742090) (lf 1035933474257174592) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510190665) (lf 1130514568553513002) (lf 6510190665) (lf 6510190665)) (lf 3195163)) (node (node (lf 117108257235077) (lf 8412580083304722071596) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 16643915848) (lf 3959873587) (lf 3959873587)) (node (lf 51683154018330) (lf 909828288926007304) (lf 51683154018330) (lf 51683154018330)) (lf 774704907143184412)) (node (node (lf 711654513434574986) (lf 1117004869854134324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576115755) (lf 136354475098208) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892519) (lf 828753600833699860) (lf 1892519) (lf 1892519)) (lf 112157300195339))) (node (node (node (lf 4630683653) (lf 8486367048604578218008) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 105557948629050) (lf 15369412773) (lf 15369412773)) (node (lf 4899512329) (lf 1130496975293464602) (lf 4899512329) (lf 4899512329)) (node (lf 140754267570412) (lf 7969876236634862157862) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1433759) (lf 8043645193033766928412) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 8486484164185122619456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 134705074077790) (lf 14698569875) (lf 14698569875)) (lf 3260711)) (node (node (lf 3691175955) (lf 8043735273822407524396) (lf 3691175955) (lf 3691175955)) (node (lf 99517816152213) (lf 1117018065604477004) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195727) (lf 6272586616372495335436) (lf 123710025195727) (lf 123710025195727)) (lf 981879286095626284)) (node (node (lf 86321998758028) (lf 8486529193584326639668) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576148527) (lf 1130485978969063432) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676941) (lf 828753600967917590) (lf 15906676941) (lf 15906676941)) (lf 125351842578443))) (node (node (node (lf 1122313) (lf 918817894384107544) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 954875276826345530) (lf 15503646887) (lf 15503646887)) (node (lf 927853687049044106) (lf 138003608223776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3260675) (lf 999900284157935664) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 8412697168098940895260) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 954875276826345544) (lf 11879702699) (lf 11879702699)) (node (lf 6376071191) (lf 5534689829625983565832) (lf 6376071191) (lf 6376071191)) (lf 3195205)) (node (node (lf 18143619751945) (lf 1035922479812231212) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 1026937270387376212) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589668568) (lf 7969786150348663422988) (lf 140752589668568) (lf 140752589668568)) (lf 100059450884107)) (node (node (lf 10671579287) (lf 100062672142390) (lf 10671579287) (lf 10671579287)) (node (lf 35738289045536) (lf 1103500665089097736) (lf 35738289045536) (lf 35738289045536)) (node (lf 7449927759) (lf 828753601236353050) (lf 7449927759) (lf 7449927759)) (lf 7822122132363240767512)))) (node (node (node (node (lf 548869) (lf 8264952076524132401176) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 7822338321638029361206) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1130488178797658132) (lf 14161633475) (lf 14161633475)) (node (lf 2023603) (lf 111063023042592) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1026904285038542872) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515697) (lf 1035953265466703930) (lf 1515697) (lf 1515697)) (node (lf 6375989323) (lf 134702523793446) (lf 6375989323) (lf 6375989323)) (node (lf 3260687) (lf 7969876249829001691198) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 819749695013699628) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 123152416637000) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354476007636) (lf 972852292208558088) (lf 136354476007636) (lf 136354476007636)) (lf 774702701744422923)) (node (node (lf 1269787) (lf 8486367063997741006900) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 1117019166055645274) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906676933) (lf 7969669061156398088212) (lf 15906676933) (lf 15906676933)) (lf 105557948629003))) (node (node (node (lf 1597587) (lf 83567716024344) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 1008906379203444790) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182341) (lf 1130494776001740822) (lf 125908377182341) (lf 125908377182341)) (node (lf 141303956299993) (lf 7969849213937586257956) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 385035) (lf 7084369465202851627036) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 7822338327135587500096) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644405983100600336) (lf 138001058758704) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3178785)) (node (node (lf 117110136348821) (lf 918828887084433452) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 954875278302806092) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 7231979435594699227144) (lf 120410684874907) (lf 120410684874907)) (lf 954848888546885643)) (node (node (lf 981871590588432522) (lf 954862084565925940) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34088820293674) (lf 1117019166726733924) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711999717) (lf 972878684514615316) (lf 16711999717) (lf 16711999717)) (lf 136353670062164))) (node (node (node (lf 11074084997) (lf 918817891968155672) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1026926274868150330) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 1130511268944838682) (lf 58829174317131) (lf 58829174317131)) (node (lf 770110) (lf 972878685991010346) (lf 770110) (lf 770110))) (node (node (lf 1187857) (lf 918820090991411228) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 8412724209487914467392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48384216547396) (lf 1130511271360757822) (lf 48384216547396) (lf 48384216547396)) (lf 3244331)) (node (node (lf 819742003801809042) (lf 8265123224305089069100) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9002839869819446395028) (lf 136353132970060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123160269373598) (lf 8191048000041778364428) (lf 123160269373598) (lf 123160269373598)) (lf 94567328989228)) (node (node (lf 10537304204) (lf 1035926877858742324) (lf 10537304204) (lf 10537304204)) (node (lf 96111964126363120197550110) (lf 1103472077786349576) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1957999) (lf 882806692101259286) (lf 1957999) (lf 1957999)) (lf 126450951569419))) (node (node (node (lf 9740205138888510980100) (lf 8412670144302153367576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 1008922871206674490) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 1130496975964553252) (lf 5167996997) (lf 5167996997)) (node (lf 3350935) (lf 7969849220534656024624) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 1008892085552283676) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1035940071326974024) (lf 11745452199) (lf 11745452199)) (node (lf 5906251798) (lf 7969660047360073564168) (lf 5906251798) (lf 5906251798)) (lf 3162443)) (node (node (lf 396334361072549896) (lf 136350985486380) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 135801968320663) (lf 1035944470044786772) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913040483) (lf 999900281742016524) (lf 6913040483) (lf 6913040483)) (lf 136351656796214)) (node (node (lf 14966579351) (lf 7822284278442500816950) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272048) (lf 1130534357481406472) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040706222) (lf 8191120065332397817882) (lf 16040706222) (lf 16040706222)) (lf 702645112269930520)))) (node (node (node (node (lf 286739) (lf 1116991673835356184) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1117004869988352054) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 1130494775867523092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859795) (lf 882809985133166624) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 1035911484695953432) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 126451354222650) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130514568285077542) (lf 14966972619) (lf 14966972619)) (node (lf 3195157) (lf 8191327250706466537534) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235091) (lf 864785690750566444) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 125351439925320) (lf 11879686289) (lf 11879686289)) (node (lf 1117015867454554264) (lf 7231862342004387381256) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 83572212318232)) (node (node (lf 50031738707987) (lf 918833285130944564) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 8486529217773582450784) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 828747003763834900) (lf 1892455) (lf 1892455)) (lf 105560230330379))) (node (node (node (lf 872488965) (lf 1035911484024504344) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 1026920777712959542) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 138001058545686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17249018041) (lf 855785095410728998) (lf 17249018041) (lf 17249018041))) (node (node (lf 81605370723245044590002182) (lf 819740901202378780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309604) (lf 8265096213702441074752) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728595) (lf 1130525564072607792) (lf 1728595) (lf 1728595)) (lf 3326241)) (node (node (lf 7822230220957885309074) (lf 1026915279751938092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 819754100241744018) (lf 981896876067078220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 8191327221019652587528) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 85769423388683)) (node (node (lf 15944730714125) (lf 8486484157588052852788) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 126451354255462) (lf 1564735) (lf 1564735)) (node (lf 16644882660) (lf 7969849205141493235732) (lf 16644882660) (lf 16644882660)) (lf 119856096428122))) (node (node (node (lf 13221601413) (lf 1035911484024619032) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 136352327270458) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 137999715434528) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248821441) (lf 7453340383171314171946) (lf 17248821441) (lf 17248821441))) (node (node (lf 139277) (lf 85769423749148) (lf 139277) (lf 139277)) (node (lf 4228259887) (lf 1026926275673751616) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 1103500669115629636) (lf 119311307530437) (lf 119311307530437)) (lf 3244337)) (node (node (lf 100066162565266) (lf 8412724198492798189612) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638307680295) (lf 981901274113589332) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843297) (lf 855760899175350284) (lf 1843297) (lf 1843297)) (lf 98960878764043)) (node (node (lf 4228128799) (lf 136351522357300) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550622) (lf 1130496974085505032) (lf 105565935550622) (lf 105565935550622)) (node (lf 62129856929839) (lf 7969849206241004863510) (lf 62129856929839) (lf 62129856929839)) (lf 7517061131))) (node (node (node (lf 83572548509828) (lf 1117009266021662744) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879637129) (lf 136353669611578) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 138001058660388) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260681) (lf 999903583229689918) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 1117018062383251484) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1008922871206674504) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 828744803935240200) (lf 5973385289) (lf 5973385289)) (lf 3211601)) (node (node (lf 101715094462601) (lf 7822239241346715402292) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 136353669840980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 7969849200743446724620) (lf 15504023779) (lf 15504023779)) (lf 119852807700491)) (node (node (lf 53328528777241) (lf 8486367065097252634678) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441873584) (lf 1103472078054785036) (lf 140750441873584) (lf 140750441873584)) (node (lf 7584202800) (lf 909828290133966874) (lf 7584202800) (lf 7584202800)) (lf 774702703623634968)))) (node (node (node (node (lf 1138821) (lf 7822239225953552613400) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 954863184077553718) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150469) (lf 1130507970007253012) (lf 55530505150469) (lf 55530505150469)) (node (lf 2040053) (lf 999917870841004064) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 136349643309080) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 16643915834) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1130500274902138922) (lf 16040845519) (lf 16040845519)) (lf 3227927)) (node (node (lf 86321931657349) (lf 136350985044012) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 126451354222664) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 8781415865796572561416) (lf 52232909840411) (lf 52232909840411)) (lf 1008889888743620632)) (node (node (lf 85232590957989897410068490) (lf 98963160629300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1035951066711900256) (lf 16711688377) (lf 16711688377)) (node (lf 1892579) (lf 792714901499150356) (lf 1892579) (lf 1892579)) (lf 123151745351691))) (node (node (node (lf 1409392645) (lf 864774696171208728) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 1117019163639726134) (lf 12148121765) (lf 12148121765)) (node (lf 1884354) (lf 1130534358420930582) (lf 1884354) (lf 1884354)) (node (lf 2105595) (lf 999900283486847014) (lf 2105595) (lf 2105595))) (node (node (lf 1695889) (lf 918820090991296540) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 954868681635692608) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 134703329247300) (lf 14698586323) (lf 14698586323)) (lf 3309861)) (node (node (lf 1237015) (lf 136350985158700) (lf 1237015) (lf 1237015)) (node (lf 3557179412) (lf 1117015866581188684) (lf 3557179412) (lf 3557179412)) (node (lf 794719) (lf 7010429357724455305228) (lf 794719) (lf 794719)) (lf 94561892663307)) (node (node (lf 17594132414476) (lf 8486511179185817124916) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356211759) (lf 1103458883646619656) (lf 35738356211759) (lf 35738356211759)) (node (lf 60480320979018) (lf 828747003898052630) (lf 60480320979018) (lf 60480320979018)) (lf 123152416636939))) (node (node (node (lf 7231862348606289805445) (lf 7822338305145354944536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 126450682888250) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 16443179040) (lf 120410416455883) (lf 120410416455883)) (node (lf 3195139) (lf 855785096081817648) (lf 3195139) (lf 3195139))) (node (node (lf 3288604689) (lf 8486457122796149047324) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1117019164310814784) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 1130525566756962392) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277119)) (node (node (lf 48929945346069) (lf 1117015864433705004) (lf 48929945346069) (lf 48929945346069)) (node (lf 34088551858198) (lf 1008922871877861460) (lf 34088551858198) (lf 34088551858198)) (node (lf 53332622901280) (lf 7453250294686092181516) (lf 53332622901280) (lf 53332622901280)) (lf 1026919677798285323)) (node (node (lf 6375596059) (lf 981884780365168694) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 138001058430984) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 738675003700281370) (lf 7584211023) (lf 7584211023)) (lf 16644137072))) (node (node (node (lf 352267) (lf 981868289167409176) (lf 352267) (lf 352267)) (node (lf 1368201) (lf 119853881704506) (lf 1368201) (lf 1368201)) (node (lf 112713499443340) (lf 1103500666968145956) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195149) (lf 999906881764573252) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 136349911695388) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 116555749425224) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286937) (lf 6125012661583527231496) (lf 5973286937) (lf 5973286937)) (lf 3318163)) (node (node (lf 119309428007061) (lf 819754095744565300) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 1008926170815397978) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 8781559983183671934988) (lf 15504007331) (lf 15504007331)) (lf 126453166161978)) (node (node (lf 53330676293657) (lf 954863182198407222) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644392003) (lf 1130496974353940492) (lf 6644392003) (lf 6644392003)) (node (lf 6577340466) (lf 8191210137324945391642) (lf 6577340466) (lf 6577340466)) (lf 8486276976612030644248))))) (node (node (node (node (node (lf 90117) (lf 810731500642664472) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 100062672257078) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1130525561656688652) (lf 1663171) (lf 1663171)) (node (lf 2056439) (lf 1071950177184858144) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 1008889886931681304) (lf 1663115) (lf 1663115)) (node (lf 1515685) (lf 123152416636986) (lf 1515685) (lf 1515685)) (node (lf 647243) (lf 1130496976098770982) (lf 647243) (lf 647243)) (node (lf 3162383) (lf 1071975470918910040) (lf 3162383) (lf 3162383))) (node (node (lf 29139004497941) (lf 1116991675177533484) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 136354072313928) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493337) (lf 792708304429383688) (lf 123709622493337) (lf 123709622493337)) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 136351521914932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184567) (lf 1117018066544001114) (lf 136902151184567) (lf 136902151184567)) (node (lf 55531914428452) (lf 6493929535256949604372) (lf 55531914428452) (lf 55531914428452)) (lf 9329049658))) (node (node (node (lf 1335435) (lf 819738702581776408) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 981884781841825846) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 137998775877654) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712130743) (lf 972878685588357156) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 810733702350274588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 105560230395968) (lf 94569476931722) (lf 94569476931722)) (node (lf 7583932489) (lf 1130525563669954602) (lf 7583932489) (lf 7583932489)) (lf 3244315)) (node (node (lf 117110136316053) (lf 864785693569187884) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 8043735291414593568844) (lf 3959840803) (lf 3959840803)) (node (lf 50033282596890) (lf 972878683709308936) (lf 50033282596890) (lf 50033282596890)) (lf 85771235573788)) (node (node (lf 8043492070650799079562) (lf 8043735278220454035508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576115739) (lf 136354475147360) (lf 34638576115739) (lf 34638576115739)) (node (lf 16040911075) (lf 8781397857995132813332) (lf 16040911075) (lf 16040911075)) (lf 112157702848523))) (node (node (node (lf 4630814725) (lf 864774698452910104) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 954868679756480570) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 1130500273828397082) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449862207) (lf 7969786166841337839658) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695903) (lf 8265006121918684200988) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 981890278997311552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 138003608961118) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 8412670155297269645356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 1035940071595622476) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195679) (lf 828747003226963980) (lf 123710025195679) (lf 123710025195679)) (lf 1008900880973791243)) (node (node (lf 10537353364) (lf 1026919678603984948) (lf 10537353364) (lf 10537353364)) (node (lf 34638576148511) (lf 1130488177992351752) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676909) (lf 8781397859094644441110) (lf 15906676909) (lf 15906676909)) (lf 136354743484423))) (node (node (node (lf 13745036271621) (lf 1117004867975086104) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875298467) (lf 981896874993221690) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 138004682096672) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3285391) (lf 1071957878195994672) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 981870488190664732) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 981896874993221704) (lf 11879702695) (lf 11879702695)) (node (lf 6376022039) (lf 666607513789169672) (lf 6376022039) (lf 6376022039)) (lf 3227973)) (node (node (lf 48930482233365) (lf 1117019162968637484) (lf 48930482233365) (lf 48930482233365)) (node (lf 100617327796375) (lf 1026937270790029396) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181712606) (lf 882806691430170636) (lf 17181712606) (lf 17181712606)) (lf 100064886734902)) (node (node (lf 12819095707) (lf 100063074795574) (lf 12819095707) (lf 12819095707)) (node (lf 4362469408) (lf 1130522262853320712) (lf 4362469408) (lf 4362469408)) (node (lf 7449927727) (lf 828755800259641370) (lf 7449927727) (lf 7449927727)) (lf 8043483061248158040088)))) (node (node (node (node (lf 155655) (lf 8412526029114077249560) (lf 155655) (lf 155655)) (node (lf 3422904355) (lf 8043699250522946633782) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 137998641659924) (lf 15235375299) (lf 15235375299)) (node (lf 2056419) (lf 118759604551712) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1026904285441196056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 125351842578490) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 138001058676774) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 8191237178713918963774) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 8043600165833586163756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 123152819290184) (lf 11879702701) (lf 11879702701)) (node (lf 123159866671256) (lf 6125057697579801018376) (lf 123159866671256) (lf 123159866671256)) (lf 774702708119928856)) (node (node (lf 50029725442067) (lf 864790091615698996) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 119854284488794) (lf 12953526453) (lf 12953526453)) (node (lf 15906676901) (lf 6051225691885624573972) (lf 15906676901) (lf 15906676901)) (lf 981890277923356679))) (node (node (node (lf 1597603) (lf 918817891968040984) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1008906379606097974) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839618) (lf 1130496975025029142) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712130777) (lf 8781505953182282924068) (lf 16712130777) (lf 16712130777))) (node (node (lf 647175) (lf 7822239228152575868956) (lf 647175) (lf 647175)) (node (lf 26941055131661) (lf 8265060184905422045248) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716463577138528272) (lf 1130507971886301232) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3211553)) (node (node (lf 117110136283269) (lf 954857684640268332) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 954875278705459276) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 7969849198544423469064) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 981870490002604060)) (node (node (lf 1286173) (lf 1117009267900710964) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 125351842627684) (lf 34088820293658) (lf 34088820293658)) (node (lf 1892581) (lf 999900282278887444) (lf 1892581) (lf 1892581)) (lf 1008926169741606923))) (node (node (node (lf 13221568645) (lf 954846689523990552) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 1035933474257109050) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 1130514567479771162) (lf 50032947060803) (lf 50032947060803)) (node (lf 7382745150) (lf 999900283755282474) (lf 7382745150) (lf 7382745150))) (node (node (lf 1140957193) (lf 954848888547246108) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1008911876761583680) (lf 1433647) (lf 1433647)) (node (lf 48384216547348) (lf 1130514569895690302) (lf 48384216547348) (lf 48384216547348)) (lf 3309867)) (node (node (lf 86871620378770) (lf 8486484153190006341676) (lf 86871620378770) (lf 86871620378770)) (node (lf 1098977826827436180) (lf 8265123246295321624660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 8781343810401557757964) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 94565516541963)) (node (node (lf 1302559) (lf 1117019163505508404) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 1130493675550572552) (lf 106115691372719) (lf 106115691372719)) (node (lf 62129856929895) (lf 972878684648833046) (lf 62129856929895) (lf 62129856929895)) (lf 126451354222603))) (node (node (node (lf 9740205143287027277830) (lf 8486457120597125791768) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 1026937269984591930) (lf 11208532105) (lf 11208532105)) (node (lf 5167996941) (lf 1103478676735262756) (lf 5167996941) (lf 5167996941)) (node (lf 3178761) (lf 882809992917844030) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1008892085954936860) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 112157300195400) (lf 12819226795) (lf 12819226795)) (node (lf 6308904982) (lf 675614713043927048) (lf 6308904982) (lf 6308904982)) (lf 3195211)) (node (node (lf 84122774184073) (lf 819754092120686644) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 1117019165652992084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 1071957875780075532) (lf 7181475939) (lf 7181475939)) (lf 105557411708939)) (node (node (lf 14966841503) (lf 8043645207327418089526) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119024) (lf 1130485979237498892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407076245678) (lf 828759098794573850) (lf 131407076245678) (lf 131407076245678)) (lf 1116978479695626264)))) (node (node (node (node (lf 548883) (lf 819738698957897752) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8043735279319965663286) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1130496974890811412) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859763) (lf 909831583300042784) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 1117019161626460184) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438747504683) (lf 136354877718586) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1130525563401519142) (lf 16040714443) (lf 16040714443)) (node (lf 3227925) (lf 8781623061066245931070) (lf 3227925) (lf 3227925))) (node (node (lf 99516339626131) (lf 94562832302124) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 125351842578504) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (lf 954846689523597323)) (node (node (lf 85231410240267290920763402) (lf 954862082686779444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1026943867457142880) (lf 16711622837) (lf 16711622837)) (node (lf 61029808365607) (lf 7010456383720266088468) (lf 61029808365607) (lf 61029808365607)) (lf 105562445267008))) (node (node (node (lf 1409359877) (lf 83569997725720) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 1026920778115612726) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 1130507970141470742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16711884985) (lf 882806693175001126) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187979) (lf 819740901605031964) (lf 1187979) (lf 1187979)) (node (lf 26391299309580) (lf 8412670166292385923136) (lf 26391299309580) (lf 26391299309580)) (node (lf 696403) (lf 1103512762401538096) (lf 696403) (lf 696403)) (lf 3178789)) (node (node (lf 7822230218758660702340) (lf 1035922479140896812) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 1117012568046256204) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (lf 136349911965724)) (node (node (lf 18143888187405) (lf 981883682330198068) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 136354877751398) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076801099) (lf 8191210134026410508308) (lf 61030076801099) (lf 61030076801099)) (lf 119856096477274))) (node (node (node (lf 11074183301) (lf 83569997840408) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 112155286896698) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 137999849668640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303889002688) (lf 7969849217236121141290) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214731785) (lf 136349911416860) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1117018064799170624) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1130534361507938372) (lf 119311307530389) (lf 119311307530389)) (lf 3260721)) (node (node (lf 1253401) (lf 8486511174787770613804) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 981901274516242516) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510338137) (lf 7969732107153134878732) (lf 6510338137) (lf 6510338137)) (lf 918833285130780683)) (node (node (lf 6375612447) (lf 864791188308705334) (lf 6375612447) (lf 6375612447)) (node (lf 105565935485086) (lf 1103478674856214536) (lf 105565935485086) (lf 105565935485086)) (node (lf 7584211047) (lf 7453367393773962166294) (lf 7584211047) (lf 7584211047)) (lf 16643866635))) (node (node (node (lf 1138699) (lf 8265123213309972791320) (lf 1138699) (lf 1138699)) (node (lf 1450151) (lf 1008926169741606970) (lf 1450151) (lf 1450151)) (node (lf 130305886871693) (lf 1130507971080994852) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293449) (lf 1071961177267748926) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1035913683719208988) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 1026937269984591944) (lf 16040583343) (lf 16040583343)) (node (lf 5973385241) (lf 7969669054559328321544) (lf 5973385241) (lf 5973385241)) (lf 3244369)) (node (node (lf 119307280507017) (lf 8043600170231632674868) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 8412724223781565628506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 8191210129628363997196) (lf 15369789635) (lf 15369789635)) (lf 119856096297018)) (node (node (lf 35736342732817) (lf 864791191127326774) (lf 35736342732817) (lf 35736342732817)) (node (lf 1597507) (lf 1130493675819008012) (lf 1597507) (lf 1597507)) (node (lf 811091) (lf 972878684917268506) (lf 811091) (lf 811091)) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204357) (lf 8043600154838469885976) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1117009268034928694) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 1130514567077117972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007269) (lf 828753601907441700) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 774704902646890524) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 918839882200711232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510207049) (lf 138001058709546) (lf 6510207049) (lf 6510207049)) (lf 3277079)) (node (node (lf 99516339658901) (lf 864785691287486508) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 136354877718600) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 828759097586614280) (lf 50033349713947) (lf 50033349713947)) (lf 83572212711448)) (node (node (lf 87421711769747) (lf 98963563282484) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184537) (lf 1035951067114553440) (lf 136902151184537) (lf 136902151184537)) (node (lf 1958119) (lf 101165002129428) (lf 1958119) (lf 1958119)) (lf 125351037042699))) (node (node (node (lf 2483134469) (lf 8043645190834743672856) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 100063075188790) (lf 11611185285) (lf 11611185285)) (node (lf 1884366) (lf 137999044313114) (lf 1884366) (lf 1884366)) (node (lf 2056429) (lf 1071957877524906022) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 981870486714007580) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1117009268706017344) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 138002266783818) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 1677910035) (lf 7822338316140471222316) (lf 1677910035) (lf 1677910035)) (node (lf 29140413874196) (lf 8486529206778466173004) (lf 29140413874196) (lf 29140413874196)) (node (lf 778331) (lf 7231799293808627335180) (lf 778331) (lf 778331)) (lf 864785690750451723)) (node (node (lf 15944663597068) (lf 1008905279691817012) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592311) (lf 1130480481410842632) (lf 4362592311) (lf 4362592311)) (node (lf 60480320978986) (lf 792716001010778134) (lf 60480320978986) (lf 60480320978986)) (lf 123152819290119))) (node (node (node (lf 73735) (lf 8043699234030272217112) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 7114129466) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 16845832224) (lf 120410282221763) (lf 120410282221763)) (node (lf 3219847) (lf 882806693846089776) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 954848890426392604) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 105560633327680) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 1130534362850115672) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309887)) (node (node (lf 18143619768329) (lf 1026915280557473836) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 1008922872280514644) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490649) (lf 7969759128750899150860) (lf 141302345490649) (lf 141302345490649)) (lf 98963160465419)) (node (node (lf 4228112407) (lf 1008906378532044854) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1130507969201946632) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449960551) (lf 101165404782618) (lf 7449960551) (lf 7449960551)) (lf 6715317487938654404632))) (node (node (node (lf 614411) (lf 1117012564556595224) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 119854284357690) (lf 12416589989) (lf 12416589989)) (node (lf 129756131049612) (lf 1103503965503078436) (lf 129756131049612) (lf 129756131049612)) (node (lf 3244301) (lf 1071964475802632260) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 136349911744540) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 136353669611592) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 828747002958528520) (lf 53332287332425) (lf 53332287332425)) (lf 3244399)) (node (node (lf 119309428007049) (lf 1116992775226048564) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 1117015867520712794) (lf 101717107974297) (lf 101717107974297)) (node (lf 1035953273856082082) (lf 8191327223218675843084) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 7114014727)) (node (node (lf 87045020344130017658339344) (lf 981884780365283382) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1614019) (lf 1130500272888872972) (lf 1614019) (lf 1614019)) (node (lf 2056437) (lf 8191327230915257237530) (lf 2056437) (lf 2056437)) (lf 774702706307989528))))) (node (node (node (node (node (lf 155653) (lf 7822230218754297856024) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 100063074910262) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 1130534357749841932) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 104465953177632) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 1117015863091527704) (lf 1155085) (lf 1155085)) (node (lf 1351817) (lf 123152819290170) (lf 1351817) (lf 1351817)) (node (lf 778319) (lf 1103478676869480486) (lf 778319) (lf 778319)) (node (lf 3211535) (lf 1071978769453793374) (lf 3211535) (lf 3211535))) (node (node (lf 46731190542357) (lf 819749694074175532) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 1026943867054456904) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136903762026649) (lf 101164196823048) (lf 136903762026649) (lf 136903762026649)) (lf 16644136967)) (node (node (lf 972878684850667656) (lf 864790089333997620) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639129) (lf 1035947768177016922) (lf 12416639129) (lf 12416639129)) (node (lf 6778552356) (lf 828744804740546580) (lf 6778552356) (lf 6778552356)) (lf 16643473415))) (node (node (node (lf 1597579) (lf 1116992773347000344) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 1117012566569861174) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 1103472078725873686) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781943) (lf 1071957877390688292) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980976582794) (lf 1116991674103791644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95668988559498) (lf 105560633049152) (lf 95668988559498) (lf 95668988559498)) (node (lf 7584096333) (lf 1130534359763107882) (lf 7584096333) (lf 7584096333)) (lf 3277083)) (node (node (lf 99516339626117) (lf 864785693971841068) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840787) (lf 8265096220299510841420) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (lf 864776894657298443)) (node (node (lf 981871590655615114) (lf 8412670159695316156468) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576050203) (lf 1035953265735155812) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577847527) (lf 855785094202769428) (lf 16577847527) (lf 16577847527)) (lf 136353133191244))) (node (node (node (lf 9463472261) (lf 864774698855563288) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 981890277923356730) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973286921) (lf 138001058578458) (lf 5973286921) (lf 5973286921)) (node (lf 901214) (lf 855785095679164458) (lf 901214) (lf 901214))) (node (node (lf 1695919) (lf 864776897476165660) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 981890279399964736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 134706147819630) (lf 46734814781461) (lf 46734814781461)) (lf 3162411)) (node (node (lf 100615582834835) (lf 954857686519414828) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296319140) (lf 1117019165116121164) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123160269373646) (lf 7010456379322219577356) (lf 123160269373646) (lf 123160269373646)) (lf 1035922481624170540)) (node (node (lf 10537353356) (lf 1117018063993864244) (lf 10537353356) (lf 10537353356)) (node (lf 4228341815) (lf 134699301470216) (lf 4228341815) (lf 4228341815)) (node (lf 15906480301) (lf 8781415873493153955862) (lf 15906480301) (lf 15906480301)) (lf 136354743484427))) (node (node (node (lf 9739988966106397196292) (lf 8043735262827291246616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 1026932871938015290) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981897982089117834) (lf 1103473179177041956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3293443) (lf 7231979457584931782704) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 1117012564825030684) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 1008918473160097864) (lf 12819243183) (lf 12819243183)) (node (lf 6308954194) (lf 6493920521460625080328) (lf 6308954194) (lf 6308954194)) (lf 3260741)) (node (node (lf 48929945329673) (lf 94565517049900) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 1117018066141347924) (lf 105015642742935) (lf 105015642742935)) (node (lf 17181712600) (lf 909828289194442764) (lf 17181712600) (lf 17181712600)) (lf 864791188308672523)) (node (node (lf 14966579355) (lf 136351656132662) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 1130525561388253192) (lf 106115691389105) (lf 106115691389105)) (node (lf 110620845065368920025317422) (lf 7010528444612839030810) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 8486204919017992585240)))) (node (node (node (node (lf 286727) (lf 8486313005409049673752) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 8412634131997808754742) (lf 6644129827) (lf 6644129827)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 122058139484192) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 1117018062114816024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 136354743484474) (lf 1515657) (lf 1515657)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 3326223) (lf 8781532989073698357310) (lf 3326223) (lf 3326223))) (node (node (lf 83418980732527781374738436) (lf 819749697295401004) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 136354475016264) (lf 12953460911) (lf 12953460911)) (node (lf 136354006204568) (lf 828752500516749320) (lf 136354006204568) (lf 136354006204568)) (lf 819738704393715736)) (node (node (lf 50031738724379) (lf 864790092018352180) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703129) (lf 136354072445018) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369543845) (lf 6272586620770541846548) (lf 15369543845) (lf 15369543845)) (lf 1008911876090232843))) (node (node (node (lf 873787397950750852) (lf 954846689523875864) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10773348923200854310916) (lf 1117015865104793654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284410613892) (lf 1130500273559961622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712130745) (lf 828755801064947750) (lf 16712130745) (lf 16712130745))) (node (node (lf 385055) (lf 8043600157037493141532) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 918839884616663104) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473472877428752) (lf 1103489672657010736) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3244321)) (node (node (lf 6641530511650192507012) (lf 981879282807144492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 1117009269511323724) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 8191210127429340741640) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 85769020735499)) (node (node (lf 18143888236565) (lf 8265123228703135580212) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820228122) (lf 136354743533668) (lf 34088820228122) (lf 34088820228122)) (node (lf 2040039) (lf 1071957876316946452) (lf 2040039) (lf 2040039)) (lf 1008926172627337306))) (node (node (node (lf 10000375941) (lf 1008889885857742872) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 105560230330426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1130525562596212762) (lf 58829979623499) (lf 58829979623499)) (node (lf 17249018081) (lf 1071957877793341482) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731789) (lf 1026906483658915868) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1117015865775882304) (lf 3288719403) (lf 3288719403)) (node (lf 46734747664404) (lf 1130525565012131902) (lf 46734747664404) (lf 46734747664404)) (lf 3178801)) (node (node (lf 100065759912082) (lf 981879284283686956) (lf 100065759912082) (lf 100065759912082)) (node (lf 1098979476296204436) (lf 8412697198885266473044) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123160269275294) (lf 738667307118886924) (lf 123160269275294) (lf 123160269275294)) (lf 136350985707564)) (node (node (lf 2214846491) (lf 98963563561012) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 1103473177297993736) (lf 106115691372703) (lf 106115691372703)) (node (lf 7584211051) (lf 999900282413105174) (lf 7584211051) (lf 7584211051)) (lf 136354878021734))) (node (node (node (lf 9731907717) (lf 954846691000483864) (lf 9731907717) (lf 9731907717)) (node (lf 1368229) (lf 1035944469373550650) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 1130500274499485732) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 909831590682116158) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 1117015863359963164) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 112157702848584) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 6051207670890045292552) (lf 1777753) (lf 1777753)) (lf 3244363)) (node (node (lf 101715094462613) (lf 7084369478396991160372) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 116555749605460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806339) (lf 7231979437793722482700) (lf 6778806339) (lf 6778806339)) (lf 9328721978)) (node (node (lf 999903581552459926) (lf 8265006136212335362102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 1130488178260787212) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407076245678) (lf 855785094605422618) (lf 131407076245678) (lf 131407076245678)) (lf 6715389545532692463640)))) (node (node (node (node (lf 548899) (lf 7084369463003828371480) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 8412670160794827784246) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1130500273425743892) (lf 55531042054213) (lf 55531042054213)) (node (lf 1728691) (lf 972881979022753824) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 83570400772120) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 7517061178) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1103512761730449446) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 8781650082664010203198) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 981879282807029804) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 136354743484488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 7231871349203642138632) (lf 52232909905995) (lf 52232909905995)) (lf 981868287690473483)) (node (node (lf 85232590831888008332066826) (lf 1026919677798449204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614280857) (lf 1026943867859796064) (lf 136901614280857) (lf 136901614280857)) (node (lf 7382818914) (lf 7453178241490100633620) (lf 7382818914) (lf 7382818914)) (lf 105560632983563))) (node (node (node (lf 2483101701) (lf 83570400378904) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1117018064128081974) (lf 125905692565667) (lf 125905692565667)) (node (lf 1687746) (lf 1130514567211335702) (lf 1687746) (lf 1687746)) (node (lf 9445854497302812229816) (lf 909828290939273254) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302673) (lf 1116992773615435804) (lf 1302673) (lf 1302673)) (node (lf 24741830492172) (lf 8486457142587358347328) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107603027) (lf 1130534360165761072) (lf 6107603027) (lf 6107603027)) (lf 3195173)) (node (node (lf 7822230220957683957892) (lf 94565114118188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 8486511192379956658252) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338139) (lf 6051198665889813790732) (lf 6510338139) (lf 6510338139)) (lf 810742494416699403)) (node (node (lf 144131132739452940) (lf 1117012566435643444) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 35738356244527) (lf 136354877800550) (lf 35738356244527) (lf 35738356244527)) (node (lf 61030076604459) (lf 8191327227616722354196) (lf 61030076604459) (lf 61030076604459)) (lf 136354072313867))) (node (node (node (lf 13221666949) (lf 83570400493592) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 119852807815226) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 138000118136864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3162371) (lf 8191210146121038413866) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 1117004868243521564) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1035933474525855808) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1130525565817438282) (lf 117112149942421) (lf 117112149942421)) (lf 3309873)) (node (node (lf 18143619768341) (lf 1008900881645305900) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 1117012568583127124) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338081) (lf 828753600296828940) (lf 6510338081) (lf 6510338081)) (lf 954862082686615563)) (node (node (lf 2080595991) (lf 100060390441014) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 1130500272620437512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129856897103) (lf 7969876227838769135638) (lf 62129856897103) (lf 62129856897103)) (lf 16644137066))) (node (node (node (lf 106507) (lf 8412697165899917639704) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 1026940568519524410) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 1103489671851704356) (lf 130305886822541) (lf 130305886822541)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1117019161894895644) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 1035944469373550664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288969) (lf 693629111553441800) (lf 6510288969) (lf 6510288969)) (lf 3260753)) (node (node (lf 119309428007063) (lf 8412535051706494795828) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 8486511200076538052698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 8781505939988143390732) (lf 15369789603) (lf 15369789603)) (lf 123154631229498)) (node (node (lf 53330676293661) (lf 1116998272918487094) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 1103473177566429196) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 999900282681540634) (lf 811059) (lf 811059)) (lf 8043555118842196099096)))) (node (node (node (node (lf 1335429) (lf 8264961083723387158552) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 8265123229802647207990) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 1130525562193559572) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007253) (lf 7969759141945038684196) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 1116987276057215004) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 954868679756546112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583948873) (lf 1130507971483648042) (lf 7583948873) (lf 7583948873)) (lf 3293463)) (node (node (lf 117108525703317) (lf 7822284272944942678060) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187619) (lf 7517061192) (lf 3557187619) (lf 3557187619)) (node (lf 51683154083914) (lf 855785093397463048) (lf 51683154083914) (lf 51683154083914)) (lf 136349643530264)) (node (node (lf 120407194837147) (lf 136351522029620) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 1117019166458298464) (lf 16711622809) (lf 16711622809)) (node (lf 16040911015) (lf 855765297221861396) (lf 16040911015) (lf 16040911015)) (lf 125353654517832))) (node (node (node (lf 4630618117) (lf 8265006119719660945432) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 136351656525878) (lf 15369347237) (lf 15369347237)) (node (lf 15436726466) (lf 1130493676758532122) (lf 15436726466) (lf 15436726466)) (node (lf 2105581) (lf 7231979452087373643814) (lf 2105581) (lf 2105581))) (node (node (lf 1433739) (lf 136349911302172) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 8265123235300205346880) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 134704671424600) (lf 14295916691) (lf 14295916691)) (lf 3211559)) (node (node (lf 2080579607) (lf 8412634126500250615852) (lf 2080579607) (lf 2080579607)) (node (lf 3557064724) (lf 1026932872340865100) (lf 3557064724) (lf 3557064724)) (node (lf 778319) (lf 7453160222693544607756) (lf 778319) (lf 778319)) (lf 94567328710700)) (node (node (lf 17594132365324) (lf 1008905280094470196) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592303) (lf 1130484879457419272) (lf 4362592303) (lf 4362592303)) (node (lf 60480320782378) (lf 101165136347158) (lf 60480320782378) (lf 60480320782378)) (lf 123152819290123))) (node (node (node (lf 188423) (lf 8265060162915189489688) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 7516782650) (lf 12282355879) (lf 12282355879)) (node (lf 120410416439491) (lf 138001460477984) (lf 120410416439491) (lf 120410416439491)) (node (lf 3227907) (lf 909828291610361904) (lf 3227907) (lf 3227907))) (node (node (lf 401425) (lf 1117009266290098204) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 136352327614528) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 1130534363252768862) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 48930482233367) (lf 1117018063456993324) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 1117015867118059604) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589668568) (lf 8191120057635816423436) (lf 140752589668568) (lf 140752589668568)) (lf 98963563118603)) (node (node (lf 6375596055) (lf 1026920777309962294) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 1103489669972656136) (lf 4362584112) (lf 4362584112)) (node (lf 61030076833871) (lf 855768595756744730) (lf 61030076833871) (lf 61030076833871)) (lf 702645108646051864))) (node (node (node (lf 1155211) (lf 8412724187497681911832) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 136354072313914) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 1130525563267301412) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260685) (lf 972888582535184458) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 810742495758942252) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 1008926169741606984) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972287513) (lf 7010456377123196321800) (lf 48933972287513) (lf 48933972287513)) (lf 3285391)) (node (node (lf 828746454143238280) (lf 864790088797077556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297269) (lf 8486529214475047567450) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 8781650055176219508748) (lf 1876069) (lf 1876069)) (lf 7114014731)) (node (node (lf 87046200935750735069642768) (lf 1008906378532159542) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 138001058463756) (lf 13624713411) (lf 13624713411)) (node (lf 2007267) (lf 101166210138144) (lf 2007267) (lf 2007267)) (lf 1116987275788779544))))) (node (node (node (node (node (lf 286725) (lf 8043591147639215128600) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 136351656247350) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 1130485979774369812) (lf 1859779) (lf 1859779)) (node (lf 2023635) (lf 107764488110112) (lf 2023635) (lf 2023635))) (node (node (lf 42333143965709) (lf 8486529178191163850776) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416589961) (lf 136354475016250) (lf 12416589961) (lf 12416589961)) (node (lf 909391) (lf 1130500274633703462) (lf 909391) (lf 909391)) (node (lf 3244303) (lf 7453367415764194721854) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 7084369473998944649260) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191824) (lf 1035951066443415624) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930329) (lf 855758700152094728) (lf 136904298930329) (lf 136904298930329)) (lf 702645114081869848)) (node (node (lf 972878684850651272) (lf 8043645206227906461748) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16711622839) (lf 1035947768579670106) (lf 16711622839) (lf 16711622839)) (node (lf 15369789637) (lf 7453160227091591118868) (lf 15369789637) (lf 15369789637)) (lf 16644137018))) (node (node (node (lf 1335443) (lf 864774695634288664) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8412724203990356328502) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 1130493676490096662) (lf 125907840311429) (lf 125907840311429)) (node (lf 136356019617974) (lf 7231979450987862016036) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 7527046286980775231620) (lf 819740897981153308) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 136352327336000) (lf 1417261) (lf 1417261)) (node (lf 7584096329) (lf 134702523875376) (lf 7584096329) (lf 7584096329)) (lf 3293467)) (node (node (lf 117108525670533) (lf 1116998272247398444) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 8486457149184428113996) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 1071957875511640072) (lf 122610245001371) (lf 122610245001371)) (lf 918820090991050763)) (node (node (lf 981870491076804746) (lf 8486457135990288580660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 32439015923739) (lf 1035953266137808996) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 882806691967041556) (lf 16040911015) (lf 16040911015)) (lf 116557561544788))) (node (node (node (lf 10000343173) (lf 1116998270905221144) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 1008911876090232890) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 901182) (lf 909828291207708714) (lf 901182) (lf 901182))) (node (node (lf 927837191354318986) (lf 1116998271173656604) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1062944631225090188) (lf 1117012567240949824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 138004682702958) (lf 48933972254741) (lf 48933972254741)) (lf 3195179)) (node (node (lf 100615985504407) (lf 1117009267363840044) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296319124) (lf 136353132920908) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008928926708908190) (lf 7453178237092054122508) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 94565113888779)) (node (node (lf 86321998758028) (lf 1035926877456089140) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341791) (lf 137997836353544) (lf 4228341791) (lf 4228341791)) (node (lf 130307430383788) (lf 855785094336987158) (lf 130307430383788) (lf 130307430383788)) (lf 136354743804004))) (node (node (node (lf 79791760533807327459983364) (lf 8265096191712208519192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 136353132675130) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 1130494776941264932) (lf 1679437) (lf 1679437)) (node (lf 3318163) (lf 7453340386469849055280) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 8486511165991677591580) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1026932871938015304) (lf 16040468655) (lf 16040468655)) (node (lf 51682952757270) (lf 828743704423596040) (lf 51682952757270) (lf 51682952757270)) (lf 3342661)) (node (node (lf 48930482233353) (lf 136350985437228) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 1035944469642133588) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 972878683977744396) (lf 1859683) (lf 1859683)) (lf 864791193341919286)) (node (node (lf 12819095703) (lf 864791188845625398) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 1103512759717183496) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040902862) (lf 7969759136447480545306) (lf 16040902862) (lf 16040902862)) (lf 702645111867277336)))) (node (node (node (node (lf 286731) (lf 810731503327019032) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 918834387058524214) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 1130493676355878932) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056371) (lf 130854232637472) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1035911484293300248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 126450951569466) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695947) (lf 1103489671985922086) (lf 1695947) (lf 1695947)) (node (lf 3178773) (lf 7969903271426765963326) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190675) (lf 819749697698054188) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 1035953265466703944) (lf 12953460909) (lf 12953460909)) (node (lf 136354476007576) (lf 7010501413119470108680) (lf 136354476007576) (lf 136354476007576)) (lf 83566776221707)) (node (node (lf 50031738740763) (lf 1116998272784269364) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 136354072494170) (lf 136902151184565) (lf 136902151184565)) (node (lf 9003074083391570215076) (lf 6493947549655459119124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 105560230330375))) (node (node (node (lf 1089541) (lf 1026904284635545624) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 8486529194683838267446) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 134702523662358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17249018073) (lf 828759099599880230) (lf 17249018073) (lf 17249018073))) (node (node (lf 647199) (lf 8412535038512355262492) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1117004870659440704) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473472877395984) (lf 1130514568956166192) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3277089)) (node (node (lf 7822122132367603810436) (lf 1008900880974020652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 8265123241897275113548) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 8781505937789120135176) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 85771235967004)) (node (node (lf 18143888236557) (lf 8412697181293080428596) (lf 18143888236557) (lf 18143888236557)) (node (lf 32438948806682) (lf 136354743582820) (lf 32438948806682) (lf 32438948806682)) (node (lf 2040037) (lf 7231979442191768993812) (lf 2040037) (lf 2040037)) (lf 119853881704459))) (node (node (node (lf 11074117765) (lf 1026904284635660312) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 105560632983610) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130534358689366042) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249018049) (lf 7231979454286396899370) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473613) (lf 85769021095964) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1026926275271098432) (lf 3288719399) (lf 3288719399)) (node (lf 48384216432660) (lf 1130534361105285182) (lf 48384216432660) (lf 48384216432660)) (lf 3211569)) (node (node (lf 100066162573463) (lf 1117012565898772524) (lf 100066162573463) (lf 100066162573463)) (node (lf 1499191) (lf 8486484175180238897236) (lf 1499191) (lf 1499191)) (node (lf 122610177917086) (lf 101164465258508) (lf 122610177917086) (lf 122610177917086)) (lf 864790088797028363)) (node (node (lf 2214846487) (lf 136351522308148) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 1130494775062216712) (lf 105565935550638) (lf 105565935550638)) (node (lf 62129856929871) (lf 1071957876451164182) (lf 62129856929871) (lf 62129856929871)) (lf 7517061127))) (node (node (node (lf 10268844169) (lf 954846691403137048) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 116555749425210) (lf 12416589991) (lf 12416589991)) (node (lf 5167947789) (lf 134702523777060) (lf 5167947789) (lf 5167947789)) (node (lf 3227913) (lf 972881985465417790) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1026906484464451612) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 136353132675144) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 6493929528659879837704) (lf 6510288981) (lf 6510288981)) (lf 3178833)) (node (node (lf 119307280507029) (lf 819754093060210740) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 136353669791828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 7453340366678639755276) (lf 7181492323) (lf 7181492323)) (lf 116557561364538)) (node (node (lf 35736342732825) (lf 8412580088802280210486) (lf 35736342732825) (lf 35736342732825)) (node (lf 140750441922736) (lf 137998104789004) (lf 140750441922736) (lf 140750441922736)) (node (lf 7584210993) (lf 882806692369694746) (lf 7584210993) (lf 7584210993)) (lf 774702702684110872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738699897421848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8486457137089800208438) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 138001058529300) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224480056518695862450) (lf 999903577189629984) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 136349643259928) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 16643866682) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 1130534359494672422) (lf 1958095) (lf 1958095)) (node (lf 3162391) (lf 8191327254005001420868) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283283) (lf 94565114003500) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 126450951569480) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 7969741112153366380552) (lf 52232909905947) (lf 52232909905947)) (lf 981868290979348504)) (node (node (lf 85232590957989897477251082) (lf 1035926877187407924) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 1117018066946654304) (lf 12953526425) (lf 12953526425)) (node (lf 60480052543526) (lf 738671705165398036) (lf 60480052543526) (lf 60480052543526)) (lf 116553870278663))) (node (node (node (lf 4630585349) (lf 136349642866712) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1035927976967716918) (lf 125906229436579) (lf 125906229436579)) (node (lf 15436726466) (lf 1130525562327777302) (lf 15436726466) (lf 15436726466)) (node (lf 2056411) (lf 972878685722574886) (lf 2056411) (lf 2056411))) (node (node (lf 1433745) (lf 864776894657544220) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 954868681233039424) (lf 97318390292645) (lf 97318390292645)) (node (lf 745555) (lf 138001461477438) (lf 745555) (lf 745555)) (lf 3227941)) (node (node (lf 7822230220957885309060) (lf 94565516771372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557179428) (lf 1008918473831350348) (lf 3557179428) (lf 3557179428)) (node (lf 6510338139) (lf 828743704692031500) (lf 6510338139) (lf 6510338139)) (lf 819749693805658123)) (node (node (lf 17594132414484) (lf 8412724202890844700724) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592315) (lf 16643915882) (lf 4362592315) (lf 4362592315)) (node (lf 58830516477995) (lf 6272586621870053474326) (lf 58830516477995) (lf 58830516477995)) (lf 136354072715354))) (node (node (node (lf 13221798021) (lf 136349642981400) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 125351037042746) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 138000520839200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3187075) (lf 8781505956480817807402) (lf 3187075) (lf 3187075))) (node (node (lf 139273) (lf 8043735265026314502172) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 1035933474928508992) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130534361910591562) (lf 119311307415701) (lf 119311307415701)) (lf 3244351)) (node (node (lf 13745439023113) (lf 1008900882047959084) (lf 13745439023113) (lf 13745439023113)) (node (lf 34088551858214) (lf 8486511196778003169364) (lf 34088551858214) (lf 34088551858214)) (node (lf 6510288929) (lf 7010528436916257636364) (lf 6510288929) (lf 6510288929)) (lf 981883680853491723)) (node (node (lf 4228112411) (lf 954863182198292534) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 134702523547656) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856897071) (lf 8191327228716233981974) (lf 62129856897071) (lf 62129856897071)) (lf 16643915787))) (node (node (node (lf 221195) (lf 981868288764755992) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 1035947767908483130) (lf 1515687) (lf 1515687)) (node (lf 129756131049668) (lf 1130514568150859812) (lf 129756131049668) (lf 129756131049668)) (node (lf 3178765) (lf 972885284000301124) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 85769424027676) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 116555346772040) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 6051225685288554807304) (lf 6510288921) (lf 6510288921)) (lf 3342673)) (node (node (lf 119307280490633) (lf 819754095341912116) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 1008926170412744794) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 8191264172823892541452) (lf 15504007363) (lf 15504007363)) (lf 125353654517818)) (node (node (lf 35736342700049) (lf 918834384642572342) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570650179) (lf 1130494775330652172) (lf 5570650179) (lf 5570650179)) (node (lf 679987) (lf 7231979445490303877146) (lf 679987) (lf 679987)) (lf 8264916047727113371672)))) (node (node (node (node (lf 1597573) (lf 8412535036313332006936) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 8412697182392592056374) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 1130534358286712852) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007221) (lf 7969786163542802956324) (lf 2007221) (lf 2007221))) (node (node (lf 6346382602072256233604) (lf 8043591149838238384156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 1026926274868215872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7584096335) (lf 1130511270018580522) (lf 7584096335) (lf 7584096335)) (lf 3162395)) (node (node (lf 99516071190661) (lf 8043645201829859950636) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 16643866696) (lf 3557187603) (lf 3557187603)) (node (lf 51683154083866) (lf 882806691161735176) (lf 51683154083866) (lf 51683154083866)) (lf 774704900767711243)) (node (node (lf 120407060603027) (lf 8412634130898297126964) (lf 120407060603027) (lf 120407060603027)) (node (lf 9150449853405433594008) (lf 123152819372128) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2023655) (lf 972858889278324756) (lf 2023655) (lf 2023655)) (lf 7114129419))) (node (node (node (lf 2483200005) (lf 8412580072309605793816) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 136351656575030) (lf 12148056197) (lf 12148056197)) (node (lf 5973286981) (lf 1130494776270176282) (lf 5973286981) (lf 5973286981)) (node (lf 2007277) (lf 7969849215037097885734) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 864776895194464284) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 8412697187890150195264) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 138003206307928) (lf 14698569923) (lf 14698569923)) (lf 3227943)) (node (node (lf 3691192343) (lf 1117004869317263404) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740181) (lf 1026932872743518284) (lf 101716973740181) (lf 101716973740181)) (node (lf 778271) (lf 6051225687487578062860) (lf 778271) (lf 778271)) (lf 954857688331354156)) (node (node (lf 86322065875085) (lf 1117015864970575924) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 1103464381204840456) (lf 4362592287) (lf 4362592287)) (node (lf 58830449360938) (lf 972859988789952534) (lf 58830449360938) (lf 58830449360938)) (lf 125351439925259))) (node (node (node (lf 319495) (lf 8412634115505134338072) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 16643588154) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 138002265882656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3252619) (lf 972878686393663536) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 8265123215508996046876) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 136352327663680) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070629994644) (lf 828739306377019400) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178821)) (node (node (lf 48929945346057) (lf 1035922479409578028) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 8486529211176512684116) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101313240) (lf 8781415867995595816972) (lf 15101313240) (lf 15101313240)) (lf 136351522578484)) (node (node (lf 6375858207) (lf 1035927976698921014) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 1130514566271811592) (lf 4362584096) (lf 4362584096)) (node (lf 7449960527) (lf 909811792090497050) (lf 7449960527) (lf 7449960527)) (lf 702645109585575960))) (node (node (node (lf 1269899) (lf 8486511163792654336024) (lf 1269899) (lf 1269899)) (node (lf 1450149) (lf 1026943867054456890) (lf 1450149) (lf 1450149)) (node (lf 129756131000460) (lf 1103512761596231716) (lf 129756131000460) (lf 129756131000460)) (node (lf 3293453) (lf 999910180299456586) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1026940568519524424) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 738665108095631368) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 972861642219094152) (lf 98960878813236) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 1026940568922259546) (lf 12953526455) (lf 12953526455)) (node (lf 6778798148) (lf 5682272796012252938260) (lf 6778798148) (lf 6778798148)) (lf 9329000506)) (node (node (lf 87046201075363972919820304) (lf 1026920777310076982) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1130507969470382092) (lf 14161584323) (lf 14161584323)) (node (lf 2007251) (lf 1071947978161569824) (lf 2007251) (lf 2007251)) (lf 6715425574329711493144))))))
set_option maxRecDepth 524288 in
private def p29194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40b581c28d1b011402381c68cd302c4334868c9f031a1c0584f7f80fa079c17582a107ae0aec1ae828e9eb7080c1524f598412094a784cf091e8b3d145ea80d318ad3d161468ca89e5b18e4307860306e20fc41e74f099e3e3dfc0068c8705ba3c240e581e703c6310c03b8f589e133cb403e800d190e3c7c7c48f4519323d6c0628f871e123e027c3c2091efe0b7402f86371efa310c7c582530b223b0c7c38caf016216d4342865b0dd63d84658851908ae0fcc21b4f8b9efa310c7bf82dd00be1afc32f8687016207647b08cb09eb700346438f1f1e5a3d1464c820900fa3e247bf82dd00be183c30183d307ae0dfc1a78f5b06e209440638f7d0d7e310c32f86870162076424a8cb09e8b18e41758f449f1301dc03c8c4319323e1677882eb1f07009c1524f819efe0b747accca905060a347ac4f0980fa3c22796cf1f1efe003464382dd00be3d045fd8f1100ea32647968f811f0a3e0c05883d7017a3c2662b81cd039e310c7848c2c9f0f18dc7be8c4303b2153c6584f85841201d416e86370d0a196c3638ec3195e16d414c82ad18da0a0c6544f819f022fea796c00d190e3d047888c9904122fec78f8f7f05ba017c1a782510d7e197c3438f2d1f0701d40e58f829e5b321c7a08f111932082416e805f069e094435f865f0d0e2fec03a8f7f1e5a3e0e0588f81819a315a7bfc63709163b0c6574f2d9e5a3df462181cd18ad3df603f8f089ec318dc2a74f2d985a073c62b400d85de00340e58f46815725842ed8964801b3c7c7be8f2d05de18e400683f1079e0f4c1a7836503d6078c6548079186209e47b0400d85b201e47a08f1105de09a41ad8275079e0f5c1ec81eb03ce02ac7ac800d17de2fac5f98f6517753d6662b8c6d17aa3d94616400d80f20aac067800c815718dc055848b1d863d627becf2d1e823c447ae4f7b8d32050a7bcc0eb1d713dde032800502853d9e7b380b09eeb16d465d4f7381160c0c7b8c6790d9f1c0c3674f6f9ed602c275cceb901613db637f869895af2b6c2ed8ad69ed71a647b4c6ff0d0d3d865ec805d05a6035462d8c451ec2056c0758eb98d123ae40a14f2d84da3cb27b3c68b060e199e33386d4801b0b4c31b83031e0e1b34006805d0cae30ac3628ec3053216d461a4f4d80ee01e46204f2d85de18e47968f4c9ebf31c41548c9a9e5b18ec177807d1eae0b0c78f80b5039607ac0f381e31eba01e416c8f5f18da309c61e8c5118fa03642468f671e5a056c638827517953d9e03e81ab035a027c0268c0e9ebf3c7c177807d1eae3d7416c807903ce07ac0e58f5f18ae30b4658848d1eca3d9c5ea4f2d80ba3cb27b3c27519513d9602e803501a6056c7b1c0651e0702c4781866a9ebf3c7c177807d1eae3d740f381eb03960aa413b80dd05b201e47af86cd0cae1a0c7b0cc311986017424680b09ebf0b642f783049ebb09dc64d46a58dfa1a927adc639016a3bca7acc2d900f232bc63b8c5f19aa0aa406c848d1e0d3d5e10b82a49eab0f947a9c35b079d3d46167805f01623c1c34383d90cbe0f3c35f834f04a13d3e78683d9069e0f3a7a6c3d707a60d6c1f84f4b83aa050a7a4c7010d753d1e31c8f4587ae0f4c1bf83f09e871c0c3504f418c760b14164808105d63cf279fc2c91e7b08441524f3b8e061a1279cc6a903f93cae0758f2a9e6f0f4c06383d9090207ec0588f030d513cd631b8f3380fe069277ecefd035e01f46024f3187ae0b941f84f2f8cae19ac0324f2d81d602c4795c6830d0a195c32d86a90d4207f429a81949e1f078c778466381b23c3c02f81fb0d521ab435786570cbe198c341866f0da602c4035849d06113ca61288f278d361bf43604f2582860194791c6970e0219aa790c6ab0e061a4278fc3b10c8d3c7613983f09e2302047884f1b8d3a08241288f198cce1b0a78bc56b0b713c5606d81fa9e271b0c05886670d153c2631b8f089e230bac1504f0f839618dc0e681cf189e30e403f8f089e1b08241284f0b8a9e3372784c0f503513c1e1818f0581621b34781c7010d053c0631b80dd06061b3432b86830162120c77b4eff84fe0fc277ec1ab035a06bc60f8c051df7013404f4ef98c6e122477bcec319ad3bd605a80b707ad3bce1f883d29de318dc777c07f03510f4624a854e879f0f4406083ce8437030c1e942198432086c30b4eed86260fc219ac0ff04460cd2775c1f10ab13ba60c681b69dcb187c7724ee78966132a772c327068d3b8e0f583d3018a1532770c6230c32193c1c186349dbf12dc28f4edd827e0d6276dc64f0c320e6431a4ed98c2e3b5e01380290af53b5604a81c49da704fc27341f7860207dc1f14ed185d20a7a767c5c1084611da1abc3bb06ad3b362788ecb89661322764c01b005210b2763c2eb053d3b162018eaa9d87020c247840308c93b0630f838b06893afe35d87010d993af605a80b90a8d3aee24a81e90a8d3ae637e869a9d6f16642cf8616842b02fc01642138426085430b4eb5891e10d2759c499018d3ac624184ac9d5f03b40974ead821e08cc01645eb85ce17aa755c083091e117a754cbdf0a322f92753c6510c8115261fd84368a8b152406185449d4b092c11b802c9d47113428e45ff8c1a17fc750c5c50c813a7e25d84bd0059173e2e785d101613a7619083b307513a6e10b82e904c92b3656684f5154d3a6625184a71671) (ReplayFast.packedGroup 6 0x1a3c7ea828318893f5661e82a918863f4e1448c448d1f0f141d883b71efa183c30186390d1e3c261b783ed13e51a3e7be86390d1e27cc348c28907dd1a3e3078603064b09dc1ba429387560eb4192832106360a4c348868f1e122f0c6228fc9850e0a0462182a918791a3e1538c4717b63df46198fc917fe3f3c60c8c5d02aa3df46198c5d039e3f3c60c805d02861a5c34d87010dfa1a3c3608fd31e1a00fc646826b18e53f2615682ab18e609f465546919f92311c62e8f7d1866034c0ad86909efb07847be46919fa2016c15380650cd619b438087030d761a447868c8d1fa62ffc15682ab18e6099c6554fd380fe18dc7e78c19021606ac0d281a7016a006c04f4fcf80fe18dc7e74fd180fe18dc018803317fe30647e7c0ef037e069a7e4c05b00f23f147848fc907a6072c0f381eb1842313461d80d302b6050c34d86fd1f9b1a247e5c48501613f266228fc786fe0e2c4bb4f099f8a078c7d58f0907a53f1617280a49e13078c7be8faf0bf6183c3018f09061a0f941eb834706e209844e689c71f87174c78f4fc186420f141d54fbf82b6055c6054fbd86360eaa7ddcc410b6a312a754cea917853ee62cd85ec9f6f0b341678c829f6b12247794fb383ce0d741eb4fb181be3e227d7c0ef1e1d3bee05a80bb1df5303e6078155184d3eb606185e89f4f079c7d34fab85ee02927d4cc5f039e30d27d3c35d02913e8e18d83369f433e8461081cd18453d3e0e58c55039a073c6208f7d18551b1638086c497e73d3c5f98bf89f3f18dc7618ca09f3b1bfc35f4f859856304c5e88f5182ae050a7a7c2af055631a27a0c6ad1e5b1bfc3374ef580be3bd2367c07300ee01e461f8c8303c63e1232fc63709163bca32bc0e501d63d02052c0a5001a1b3c7ce40a5814a003479682830cad196e1e9837f07ad195e02f865b0d9e029478f8f0905a618dc1468ec3186a31dc5ef820501aa00d47a8865f060a172c32b465f80be1b4432f866f1e9d3d4615382a91e22328232bc2530d76195c3358f4f80ca056c62f4f419e1e30fa32dc00d0c063c243678f41079e183c05283710cb63c7c3468ca11922020417582a1054a0f4c153820318be072c0f581e301b23354625848d00ee3d427a0c6cf014a003431b8f411e9e30d461580831f3d3d3e7a086cf014a3c240068f1f0c6e3b0c7a74f9f85d60a940158f2d08ca0dfc7bfc0c307ad3d3e6508c9101020bac15082a5054e009c1018f2d18be3c3c1bf80d9039e312c1eb807703d63d442468cd49e8300340528f2d0cb71b3c00686370cb63bce7618c908cb73c2406e828300f21b3c78f82d30c6e196c1548ad79d8631da367cf091f3e3e8c78f8f410b6a1b3c7cf8ef3091601ec78482d31efe073c32d82a91e9d2b5656a85d315ad3d3e1418c508cb7082402f82990d8a1b1c32b865b0d9a1af47a783029f4b0e5c1c283ce9eff017c16980b10d061a1c32b865f0d9a1afc7ac8f7f1e193d063678f9f1e3e122c03d8f0905a63d047888c551f4a0a345e84fa5839e3d941418c689e833e7c31d8f4105060b0a7a0cf4100fa0a9c3678f9f1de63c7c245807b1e120bac152802704063c3c7d08f511f47036406a828d178d3e860e781d518751b3e7cf8ef31e3e122c03d80a51e121b3c615808105d60a8415282a7004e080c6118f0f01b230840e68f508d9f01ec16985b504120a341418bc1184e03541548f910532174c36386cf06093e7e00680a51e592fce1548bf29de700347798c8a9deb00cc0324ef3801a314c78f800d1e120294614848b00f60b4c0e7828d05062f3c7b28c66814b0034779800d1dea02947cec68d19213e6638186789e0b3c14182468d8c6e3b0a052c1e71efa029477a8f9d0d1a3d3478f8f0905a6037424385ef0bb6082402f863717162a547cc818f0cae02c436686870612197c1ec86bf079e0d3c7864f9d8c6e3e6e7618c4a9deb1a340f38f7d014a3c7c31b85b51dea3e5462685d30a762e2a77ac3b11dea19227ccc6830d8a02c40c7829c9deb029478f868d0b6a18dc28c85d317151a360f38f7d1e9a029478f8f0905a6003431b8c831882017c7618f950d1a3284651848b03b2146405886830d0a1a1c32b865b0cbe1b3437586bf1dea09447bfc34f079e0f642e983089deb18dc7618ca1091600542ed84568bcb013c04f40a583ce3df478f8f0905a6003431b8ec31f2a17947798c8319463104650848d00f61a3402f81e71f2a328c0ec80a501623c1c34383d90cbe0f3c35f834f04ad1a3606c8c54814b079c7ca8ca30a32076403d805f1efa0a9c05280b1019203540678bd117f21a347c440a5854e01ec02f86850d0e196c32f86a10dd61afc12b8253069e004400a8ef507ae065422980bd0356119c04480a517f13bce04082eb05423dfc0f3863b0c720a1414682c305d63bca7c8c07900be08247ac8f6985321af43e7c7030d8d179678f800d1e12079c2f785e48df73da435f45e59f2a3df41698f91091616d42f286fb0cbe1afc3e78c931f2f017c7ac47cf8c6e1f3c5c58f590a3230fa7c8c0791f2a18dc7618f7d05a6312c6488cd500be3d6424681d90d7e197c3438f9101613e5624a8f609f27104c2c24f9181b2317a055c5cd01553e3e0e681af016202347c6c6830e0219da7bfc08105d60a847bf8f409f17033c15783049f1301f4022809e9f0f1734547468d8d1a)) (q (ReplayFast.packedGroup 6 0x407605481e303ca072c05d805b0c6e3f4462e8ccd01a6056c032866b0cde1c0437f86970d5a050c07285392039408e31b83b713b140867618c5ea03f1abc34d81cb0176016c31b815b0286039429a901d834e06ac0fe501b8dfa1b6280ccc55056e3142809c1cb0176016c31b815b028607ec0729012815302a47abcf7d03c630cc0608f56a02f17a461c4f2f9e5e1a0a80ad00117d5404631b84891d8630d2054c1e3018202ec02d863706aa3f4462e80d302b60194335866d0e021c0c3418679202202a416782d5195632741e39001054a0a9c5ff80270116404e0d581a6a023078c62e80d303ca33340e5805b0c6e3b0c665807b091202c2807ccab06aa30b2806c2e50bf5402e4198a4c9e77005c0588f3b0cb11b2e37c86ca9e7b31b464c80811e7940261ae865aa00f03b48035005a00a313a15bc211056d401e0f4814aa00b0e9465246e38dfe1b8a801c0ed1f4d400603e82b905413ffe240865f192e3ff617385e89ff73e340584ff98d0a02c27fbc0d318a53fd607480e7187e3df46144ff399320e946554ff181020ba25fec1ab035e17945fe42b781020adc1514fd582ae3f527f7cf4103f53fae02d80cb1fd53fb606980cb18ae31442f28bee9fd7022c0338fe99e5a19ea7f3c0eb02853f9625b85350a3d3f8e0f18fe185ca0f4a7efcb7d089a2cea7eec079052d3f6e1db83dc9fb31a2c7e54fd780b6034c0e781fb02863efe7b686ac980f3bc40778f7d1f7e301c7eac16118453e9637b86dd0d01179603e80e1057a1792334c6690ded0ba610b82e905493da637c86649eaf3df406181e50bd230dc486c6431871196e1f283ce864b1a2c05842fd988e3df461942939efa3112133c31b0671069631b829304ce0c94486865b1efa0bf46558c3300ba31740e781a50182030c0f28ccd1f4a32741528f5700560844646846518e60b3c665807b09123da27d2cfa51f8f17a46674fa5891a3f520d2cf7d05fa30cc62e81cf00ba32ac486863703520694013802901de07247d28c9d1f8e3f246678fd50902122c2328cca9fab0b3403c80d901621a1465b87030d8e09dc14c820919193f2624b85e89f8f32ac64e82cd018a3f1c1788c8d0bce3e427e3c2f51f8709dc65b4fa59efa30cc0e78637078e0a9415d809d018a0b2c1768c7308c6333c665807b09163da67b28a8f996e0a345ed497798e609a465b4923854a327217ecf7d0c720bf4491890d0c1e180c31d837506de09747ab826906fe0b0c48b42fd921a183c301863b07b2245c419837506de09747ab82fc8cb70c94623865b151e20ce1ec883312ed2a3e31c8267064a311c32d892387de3c2232dc65b0182099c6218325188e0b44149834f04ba30fc54782ed189e190c7ca8c4c875f0c6c1d74917922e0edc4914a8f80be31047a682091ed23c3232dc32504ce0a4c547865b187d2a3e623890d0c723d5c5478fa5122e0edc491837f07d53e9631d8fa4951f311c31d8a8f1f4b0b0c1348c449e1320cc5264a8f951e245a32dc267064a18e412783ef0cb5243631d808100fa0b143a4465b98760c9461f805f04ce310c62382d1052607441ed80d9149a1e441818f07078a1b4424086ff0d7e095c2f485e1189d0c961338f091f56310a17ec2690585099e149860f0c060bf47e282671efa1a3c0f1865b07a60dc4187826112ca3f0c4af426785260bf413383cf07ca3112133c29305fa099c1878f1112ca31041398c3f05aa3f0c7c8426785260bf47e2860f0c060f4c0f3826705120dc2133cfc507a607ac62681e71842072c05d8c3b04ce09c47ab8c3d17863c7c6208f4d091a0b647b242fd85fa183c3018325188e2434187883305123f52486c325188e0bf43078603076e0f14491890d06fe3f52547c3c5121920ce1e283b713e50c961448f7d05fa183c301836f064a0c3c419890c864b183c301836f05fa0c944f98833878a32da192c2fd076e32da17ec60f0c06245c187830b149a0bf47e98f7d05120dbc7ee42fd87a6078c41942938c1e180c14983251f8a0bf47be868f03c6196c1b88261152a3f0c54742fd864a0bf41498833988a30ec7e28fa5050e3ecc7e38832864b0bf414983251fa525de1dd89e08ef7099c1b643258c1e180c7be828906de27841928fdb14990c9631c83ec85fb0a4c30786031f923f647be8fdf05fa32ac3bd832514991dee31c83ee85fb18e47eb8fdf1efa183c30182fd064b0eec19289e085fb0bf417c82a7078e3df43be877b186632744bb82a9055632346398bff04120a047e7829d17b630643648fd102ae1bfc33780649fbf3df430786030c720fac1b78a4d1fbb27847edc3bb196d3f6662182931f9218e454a82ff1faf0fbc52645e78b22179a7e4c2a71e223f147848c41188a3e947d98fc9106630ec7e3cc2102b62f0a7a3c1e706e13c267e281e31e8d3b0629c8648931732dc4bbc26904de31cc1548caa878f01fc1e3468f9f8a17ee0f183d6878f0a8c150802701823bc2191c20305450a4e307860305260ec434783af06460c8418d83c71efa0edc2fd897704d23f1c1ba89f292ef3df430786030c723c222fdc60f0c0617ec7e38ec106de25da2fdc5fb0c1e262c4f9837906890f1e15386371882020415182a10056085c06282cb05c20bb42328c3f1886313c625805f04a201ec24586c30df21a2c06e83c701613f56139836c8d1f) (ReplayFast.packedGroup 6 0x5040ad80d30396030405d81fb0cba1abc1e083a50dfa320c36982a120020a9c1818c86921b003c61f80770282056c06981cb018202ec0d781fb0cba1abc1d286fd190619f415082a70062022a32fc0770396030c06090010bca320c63382d7074a081c32e81ad18223bec15382970bd21b1c64b87030cbe3fe232ec0eb00ee3dbc0c943b5801e056c06981cb0186016c31c8355188e32dc491807701d60ed40d5890d03f60fbc35686ff0cba3f1c01a827b18e50ed60078355188e01dc49180d30272072c05a80bb00b63fd47fb802f006200d401b8bff18e6332404f80a10bca0a9c238900f19960b3c2418f068283056c0698139001e072c05a80bb00b60f640a0834f079e0ed41aa8c4700ee24347fa89231fee00bc0188035006e2ffc6398cc901421794238900f19960b3c2418f0300d53fde0078c4701d601dc0ad80d30186016c03386558cd61c0432a8fc7802e0fcc21a4923818202ec1018209124524361a783cf06aa056c06981cb035624340fe86ad0dfe19bc7e38ff5818611046648fd587f610d2486c00f069e0f3c09c81ed0c6e24327e3c15b1f6f034c7bdc05b00d53dbe31b86a10e061aac0fe890d8aa215121dac3d902820d3c1e783bb191905060ad80d3001e072c02d814104d230fc03b8fe70d2e1a6c38086fd0cd61a241da80b1121a319c779c03500c9243606980b50176016c032802f00622fdc2f2809f190e0aec7db45a7806224321dacfb5192607ac64683db1ffe321a134c15b01a6003c0e58f5d04d2310c2d38c3d056e0ed462045a782b6034c00781cb0186030402d8205049e3ddc16e86f9189e1b0c779426983963d74134815b01a6016c7f386970e0219ac2d38bfb006201927aec15b01a60b3c12745a780b6056c0e58fe70d361bf436086970e0219ac06980c30182169c127806505ba001c01a86a31de709542c885ec921b06bc04546a3994a0adc64045a782b6072c06983b585aa093a0a0c141001e0714134c05b02b6072c1348fe70d2e1c04335869b0dfa1b040ad80d30396030c060805b049e019416782d505ba001c01a8f3d04aa40042c885ed194909a60ad80d3001e072c060824f059e0b5462190011881050600781ab02b6034c09c81cb00b618dc61f807701d63f9c34d86990dfa1bfc34486a30326065477980770396183c3018519192607ac1ba8c8d10660ed422780b0801f072c06180c1017618dc30786031efa078c0f2800f121a050413483751fee32346498c53203a40ac64183c7054a0a9c013802b034e11940d58c9100f6169c1ed9023190e407c80086fd17ee19f404545a782b640747fb81fb1fae1abc7fa86fd182219f47e7808b17ed09a67f8826918fa3d742d34c7d80f201ec7cf45a79fe2050448681e30396016c2d38c9d18aa034c0ad8f6f01621a1c63e86ff000a3dea7b7cff10186030416f85e9194931f64868ff118aa056c06986788b4f24340f18f7d039602ec02d863701ae31f47ea815b18b631741dc8c0b05ae00c407780b1034e1a0c0d587010cee022c15585a698fb035c0a0890d03c6072c02d8c7d000a3f440a182d71edd3d9602d8f629e5f0b5c1668caa98fb078c0e580c30182016c06b867901620b5c16c8fc68cf3016c79743b997de3f3c60542699fe2050448681e503c6072c02d8ccd18c2328c069807905ae09a405886830d0e1c0437f86a90d32404c1ed8cc304de32c2134c1e50c6e0ee4107cec319a90506486800f03ca078c0e580c30176016c31b820f192633346308ff101a6056c6518cc300f20b5c1348c7d006a081c7b280650cd61c0432a83b919aa11941f98141002d0ee606180c10916167466e420f921a003c0f181cb0186030405d805b0c6e083c7fb8c8d18a6056c7da901d2056320c1e382a5054e009c01581a708ca06ac648807b07721c0c33c808b17ee400464383db05a23c1a1dcc6850d5602c41dc81faa057003c80e8fb5121a314c0ad81e3191a3fdc0e5805b00f20b5c7b1501d806200cc5fb8fcf18213ed631b8fb4841f083c7aec48d1eae3be256bc2df1949169e1378c56841f083c2d3826d0c6e2b5a2d3c1e3041e40747f885a71eb9407631b8c699d86332a2d3c079121a072c16b8f6504ee316a107cff1121a06240d281e3039601ec10785b5193a315416f8c9b04d23d94634420f869e407410785a7205332041348cc6841f030c06082650bda083c640501d80f63fc448681e30396030c060859d199e318c65282d71ec924367be81e5186e078c619800f18523d5c4864f5b8aaa12ba7abc0c3018216762ce85ec8153030405d8f0d04a23d6c615400f9eae003c0548fd981a6037462b40a9815207947be81cb00b6407416d824f1faa056c6058c611f9e2fbc03a8f250d861be47ec4f25818202ec78682511eb63152127c05b1eee1be436182510022001c792400f815207940e580c10176016c80e82db049e003c630815b1eee1be43618f0d04a23d6c6514f7780b619cc34e8f76849f407416d80a90396030402d80d301962fbc7e79001181631540ab80e71e1a3c9c0a1400fa03a0b6c05481cb0186030402d824f0dfa1a24360825104ae003c2c880b10bda409e2468ef8849f4074054824f203e409a37dc6fb04ad409e06180c10c864092127c6af0d3640740548f7d03c6183c301824f06ea030c06090230c86404c812c5e918c5))) (q (q (ReplayFast.packedGroup 6 0x175411681670b2215f46638cdb0c6616c22d3c00f189e01dc0e5805b1df202c434287030d8e1a8405a8637074a082414b82a71dfa065c28c8ef68283035c03181e700d6003c31b81411926333462685a719460e94337848b041d19be2d38ca30412003c62680770396016c31b80b10d0a1c0c363829d0b6a083a2d3c00f189a01dc0e580c3018202ec02d8637054a00ac101846519aa122c32b414181ae018c0f385a70cde050434681e70c86248a346c48d0396016c03b81e70baa190c2c880c3018202ec64e82a5005610f2337c06303ce003c3218c468b4f18e403181e70b4e0fbc246800f039601e43468c3f188e30ec621820907b619ba2d3c48d01ae003c31b85a7034a30fc34b8ec31f751a5e00781cb0186030405d805b054a4004015820317da01d432bc6570ba9169e24680d700c6072c06080bb00b601dc05886830d0e1c0437f866b0d7e1a342d38c5318aa406415283b5004e3c940a9834f0299169e24680d70396016c03b80b10d1a1a0c380867700c6079c3218077018202ec64e82a120020a9c2d38bfe8d1b035c31b806303ce12340e5805b00ee02c434287030dd63b0c03b848d0c6e190c66585190b6a29e422b80a9874e02a21a8c3510bf1126e31b849b18b9173e2da8a788937317c1d285b50a3229e2031c06b00c6003c0e580c10176016c6108c29186e01dc24d90110b9e30ac152802b0cc630e416e868d0baa0354065901518591a3606186578b2210f22eacf1304a5173e03180c30182405c0318c2905aa01ac61b9011001e308403b81cb00b618dc3468c350a3216d453c83a71846034c05886850e061bac22b80a987ee0fe42fc406b80c607a40f58c33184601ac61883db051230b2035c06303d230a424d800f184201dc0f58c3305b6308c069860f0c060dd40e580c30182016c31b806b04a616442e785ed185a30e47618c35091602c434186850e021c0c33b86c7015230ac1d285b50539173e24d800f184201dc61981cb0c720bdc1f78f090cc630e42ee866e8937030405d820304120a94615406b80b6018c0f481eb1866003c6108c291846034c035807705b6183c30183750396030c06086390d861aec37c87010d161b3424d900f07de0c2478485cf202d126e0f480631846034c0078c2100ee30a40f58c3305b6072c02d86c30df21a2c05886bf0dfe1b2433f80c3018202a46158209074a0a742ef90168153003c0f48c2100ee308c06980c101760a8480082a70b4e2faa035c07705b6072c06180c1017618dc05486c30d7e1be437f868b0dae02c41e483a518560a940158465186a122c80b40638396030402d860f0c0604e4035849b0cae018c1d882db06aa0dd434b86d3019617547928bef0d7e400437f8c550dae1972369c1cb06aa0b6c34b80770186030402d8f250d861be434580b1204a1b3e31b848b204117561aa8697076218e41f781ed0baa27ca353c2a705411a5e0078c3a80c7018c0358c5c8cdf0b7402d80d501621a0c34387010dfe1b3435f830904a6172c2c88ad48cc7030c06085e880c701ac3318c61001e30ec0318c5b07ca029232fc2a518a9195e035800f0cae198c32f8c3a8cc707ac62e465f80d6195c63083d918ba018e24d806b018603041e7834f00c60b74812406380b603ac3468c5f0a32122403b81cb01863c9436186f90d16199434e86a701623f9c0ca80dd00c606ac7f682051f8d195e24d806b0272003c307860307620d541ba90231066175461d46558512330a2eac35505b601dc0e5805b0c6e3b0c62f844f01ae02c434386ff0d7e3c9224dc06b18a509a61dd902283db18dc4f583c5148905063218c8c80d705040f6806b04d2126c1a7865b1915126e134814103da01ac0f58c931f6a195c367800f187e056c06981cb0186030402d8fe71fae1a6c0d786fd17ee1a2480080b119060b642f48c9684d302940f6406b82b6034c02d82690cbe01ac35686af0dfe1bf433786bf0d121b4c032815b0186030402d849b1e7a0b547ac85910875126e0188007000600bc06981cb0186030402d82cf09360c240588253035617542f486628937072c06180b5018202ec1678303061202c412982a70baa027c2f48c0480d7072c069815b03f6080413481eb001e016c34b80770caa1b4436a85390dfe1be4658866f0d160b3c035849b01611a5e29c8c4c8cbf09a40ad80d3001e072c06080bb076a19bc37f86ad0da208040fd865518860b3c18182a705520a846204655835607ac0d681af0a7232c46018c1d059e0c0c1538efa84d309a41a781eb02b6034c00780c300b6196c6228cc300ee03ac32f8c71006a081432a83b48cbf003c622807702b6034c0e5805b056e2ff464d8f2b05aa3f2a1dac05b1de507b60a0815b01a6003c0e5805b076a07b47ae865f188e32ac0758fe71fae1a5c0d581af0e023fd45ff866b00ce179401a8c728cbf072c1da81ed02b6034c16d824e83db0ed409c800f03da05040ad80d30396030402d8c3f191a03ac7f3890d1fae1a645fb81ab035a1bfc60886d71df6319c64182d70cbb0e941e443b58272003c0f6814102b6034c060805b076a30fc6468353121a2fdc32e81ab035a304477d8c670cbe003c61f8c8d19060e946088c8b0c7218ec1f782c306860ce44be4c67854e016c80082bb190e319c16880350606019479686d08cbb24345fb800f187e) (ReplayFast.packedGroup 6 0xfcc2a746a381020b8406343f98106118a1f9c495074f062c03b805b0c6e0e9c32b83f9199a32340ec8ec319963ff40a08ccf01621a1438186eb07e6115a32bc637090a120c10743f9874e3ff40a08fc70c6e3b0c03b81d700b602c434287030dd6062c32b86a307f1195e03b81d700b60fce1f980150cad1a8e5fe806a87f31a1438186eb031601dc7f686a287ef016c05886830e0219ac03480070ba90e9e0c5807700b618dc05f80c509023f5c66681d91d86125c6658141199e02c434186850e021c0c33b86a10dd6115c004801307ee0fe40cc8bff074e32725ffc59305422ffc153846b011d115e22b8453193a11ac2c98bfe9faf12040c5807700b618dc0eb8497028202c434287030dd63b0c7d98fd71fda2ff622b8bfc9fdb190c66a8ca308a6164c2358c029faf016c24b848100ee075c0a080b11f8e1a1c37f86bf07e6005421c859104a53ece34287030d8e1a840eb807712461a8c1068fb29f8f324c3218c969f671a1438186eb0d42075c24080b9017e062c03b89230d46114c1d2846708d211ac0cb8cd3180a06ac02880a080d718e42b1818b0c6e337463186a30aaa01aa7cfc189039a3e8462e836507ad3e1e31b8f6f81061192548c5d315213d5e299864895233e1c5484f4d86aa27862da89e09e7b0b8c063420b8d8e082a795c44109513c4e1ed8a4c98cf016c633420b874a0b5c03b820a8b3b1264178c2f10b393c0624c85e8917f0f6c45f4cc9801e3d820c5c18b001e3e52351c6870dfe1afc34187010cd6329404082e9192e0ec40a0800f00b61a8c1708205076a0a941288153004e0d3c1aa814918712b5e16882db190d1b5e31b800f0cab12642a7418b8c6e3b0c29d818b01aa1954658459385c240020c5c53b19aa062c666853b014a0a7600782e50dae0f4a0c7c1cd18c1062e0c7853b19ba122c03b805b03ae0b7c05886850e061b1c0c58ff115ae328a0c5c18f0a763374245807703ae016c16f80b10d0a1c0c3638c930316328c2da83a504120a720c5c53b1926063c66e848b00ee075c02d82df0162146c0c58cb106a317bc1a8444b8b6617e21a8c08105be02c434386ff0d7e3c1415382a304061754128859306a1062e04086850e06196434187010cee14ec03b805b05c2400415082a518060a9c10180311992022c225818b002d3bf61fe80e108fd3be61448cc6999f3c7c6674cc98062023a639c0d318bd24363218cd6831f18dc761818e8d933cb4364451780b6179c2ea418f8a2e335428d818f00ee016c06b84831f920b2c17882f305da324c6668ca30412075c05886850d0e1c0c37f86c70d7e0a7478685b706a11b5e1f28cc28a2f3f24179890d1f920bc416585170a3207640c780770c6e1b5c761805b1922035c24282090162175434286870e061bfc36386bf053a09442b783508daf3f2417685191f3d19be155866e8323054c0a5418f831e06340c88c730dae3be41798cc919993be661b800f199233341eb83d3069e0f6436a8c608daf1b5c77c82f312193be677986d70a3231cc0c8818d001e262c66582f307ae0f4c1a783d90daa317a639c18f18e6332466682f31f66330a664c077074a328c04082e905da33241528c9319aa080c16d805b01ae120c2ea8ef78b22125c2f64c738dae2434179851918e63bce24985e898e7332c1798c7299b70bcc2f44c739f6632ea36bc519031e01dc1d286d701020ba417682a5040631cc664c08105da0a94015863709261192639c05b1922125c06b848505b617b4633c5910ba930ce17685e897fb190c66a400f81ae003a56bc3a5041716d428d820b0539262e61b8519186925de4bb82d705b2167466749779fe232742ce869680c71a5c03149238c6e3bda486c637199a3b0c28c8cca8daf3e7c28c8ca280c7327416c8cce801f018c139800e8da706947dd8c4e88af16d422b46cf874617e234bc2d715ad0d4e79686f2841b0b5c1d28013002a0664228829c801f003c03182771951003e0318f570d2e018c0068c5d041a018c7f8800d0d2e003c31c8c63187631541f783a506a62932106c69718c6016c00780630d2e00347f8865f18ba083462a83538b6a18dc810429b86a617e2106cf4d034a31540e583a5041a1b1c38186850d9e02c2106c29b05fe2a52105c20d041617e21d3c3a70bf11a5e031800d0d2e0f6c7e1469780c6030c06085e9001a18e41f786970da63fc432f800f1e9a072c02d8f01001e018c7f88f4d0396016c2ec8f068da7018c7f886d3193a0aa44bb46d385fe030c06085e900c63fc400786d3149a3c24802826115a91b4e06180c10bd2018c7f885cd194a0aa481446978c72018c06180c10bd200341f78ff1001e18dc34b86d3158a293c56d8295194a310464e8643032206341e28ca303d230ac36ac15b1fad1b4e7f883db1316327234bc0631fe2030c06085e9001a197c31c83ef001e072c02d86971e9a3d9c5278adb0bbe4014667469787b6333c243800f00c63fc47a681cb00b63c12346c683016119be1ed83a51221197e79782d11939018e06180c10bd2018a2d3c0c10176080c104865e80d70e94539406380c6079c035814182820b7416f8c8c8283325c16d8cce80d7035c03181e700d6003c0e580c10176016c0a08c97189e318c6678cdd1df201dc05886830e0219ac35985a7194a0a94150820304220a9c6408035076a)) (q (ReplayFast.packedGroup 6 0x18a0c8c0d5000a06440768c091dea058461d41918102001402d8191076a019461e802f006e084401683fb1891064600781908a2f0f6c0fd44638dd630e21fbccaf193216d465a424f892e0bc424b83f7092e003c31b854f0316125c28b807f1efa003c7ec8637035203bc7dc82ed15ae016c1278c83203a30a46088c9300f2055c7da8f62849f062c24b851700fe3df40078fd90c6e06a40778fb905da00a456b824f087a118c104807900b616446338f5909121b0c61b8c1d0df20d540ab8f76849f304c1278c2a8a2f2b5c002800f0c6e312c61f854f000a30cc620820900f6310c06a8309189a121428b45158a2a17e2232cc9108c730d460d824f86aa055c12743f7800a003c31b854f06110c8e797865f1931062e00281a50c6e195c0c58ccf064616d4634432383160c8c1708c9c8317195c00786370c760fdc0c58ff105c6115c618808308c6119477e8f3c831718dc761865702820fdc00786371992115c2a7818a993f016c61c8ca5192e076c1aa8f1b17fd062e17080050612327c34d864303151a6e31b807f001e06a407780e51efa00140d2805b00f6122c2da8c83182630ac0ab835502861a6c37e86890162034c62a4c9f800a0c2431b807f001e06a407780e51efa016c6528cdd17fe01e4813869b0dfa1a2464f80b09993003c618808105c20a84188c311018d327e0698c6288af18dc22b4c31800a1b4a4bbcc2b0daa31521fbc273000a125418486570282035c06280bf001e18dc4bb8f7d0352009c07280ef054a3b0c2408005034a016c1fb807901621a1c37f869917fe16d46488c350dae306a5ffc05b1872307c36b8c9687ef120406280bf00b601841fb8c83185601ec1aa80b11ed63e124bbc0d70902031405f8005034a016c31b8c4f1d863eec62582b70b260a8403d8c3d17da0a9c058803508d63e34047492383b630e461a86eb8b6a30aa36bc3551ea1115e03f8f35035203bc22b80c68caf125c7fe45e78066173e0ab806488af03840e44323800a003c31b8c47193a01fc19143f7800a003c31b8c4b19420c8e7c181a88613076c0ef8c371efa3132002c0d700090a761ed8a44841f153c66641ed84d207b2106c3db03d9062e31b820e81530e141b6406b890230ca031c2a3054e3c12002c005090e120c32b86d71245001603580a507ee062c00786370bce02a40028ff11862018c32185ce80c70fdc0028ff100c601dc02d818b0bce30c40eb80b10d0a1c0c37586c70d421a0c380866b031218dc10640058152003c31b829d07ee05042f3818b00ee016c0028ccf191a30c42f784570102164478285d5054e0c8a002c3f7028201dc02d80b10d061c0436685e7031618dc00285ef14f60edc184400592ee02041fb814100ee016c05886830e0219ac2f380a91246325c002806908823f54669400580ee016c05886850e061bac350818b005e002400280070062114c0ca8c9f180a119c0d582a7014d25de1fb81410c6e02a4007854f12ed02a62f383f703162ffc7f880631862075c0544c318c6e333c64e85ef1d8630c2054c07700b602c434287030dd61b1c35086830e0219ac7f883f70316062431b849501512ffe24a8bff0c6e062c1fb85e71d86050406280bf00ee016c6648ccf199617bc5c58f050b6a0a9c1508c9c99930fdc24a80c5017e25dc15282a104060a9c7e38c9f80ee016c05886870dfe1afc0c58f0704a20d3c134497780ee016c05886850e061bac36386a10d061c0433583f70316062431b80a98152190c106c923194a4014106897714f6128c22945e780d60fdc6558cb5193e33242f34c9f80d612542f343f787ee125c66d43f787ee10de24b82f087ef003c31b8497053a3d5424b807707ee323461982cf193a082428b43f78b92062c31b83f7074a29e42cd8a770ade16521fbcf5505a2125c61983f70b36110421b83fb193d3d562e4806b031601dc31b8cab03ae3b0c24b8c33195e0bc464c8ff3190e2b5c1048a7918ce16dc2ca8a7688af17bc22b4f0d996a179e3218cb087ef01dc64185e707ed30c666585b5171525de0c5807700b63c3222bc6371716176c5c3418f8ade16ea035c18f00d61204243848305e2248a035c18f05c6003c03581d71f3d0a762a78bfe80d701ac0c7800f05c60f5c1b2834f1eaa0ec422b8ff118620a72035c457031e003c03582f112ee3e5466649779fe2062c00786370b9f153c054c6371946337476183a50b9e3352035c07700b6115c0c782e312ee02c434287030dd63fc40c586371ec202a4299864300d53d860c782e30bd2115e0c782e31fe2003c22b83b107ae3d547cf834f06ca3c7c618c07700b6326c16c80b10d0e1bfc34c8c311fce056c62d4b778a722dda22bc457092a2ffa22bc18f1fe2125c031818b00ee016c31b80b10d0a1c0c3758f61015332746678ec3199616d422b80a914f13d860c78ff1092e018c03b805b0162062c31b8fb30c863d841d28a790bb6168453b4f61892a328a786c199000a01a25ffc1d703b233320c7c00f031e12047b08656874f173478f429d8bd2333a0c7c00f053a3e540c7429d874e3c7c172800f07a60f94645800f1f2a3c3400782e507ae0d3c31c856317fe0a72786c00f05ca0f4c1f28c5a97ff01dc02d82dd031618dc2aa8b770bb61bee37d80b0831f07640c74bfd85aa3c321f9c7030dd50e9e1d3800f0c6e) (ReplayFast.packedGroup 6 0x16d41d28f128327003c035863907de0bf428a829d15ae064c1078c92811332d43218f95196101ae04482ed01020a84153800f15ae075c03b866f192232bc62f805f07b603640358f068cdf003c04482ed1f5a18ec04082ed05420a9410882c9054e2b5c0eb8077000a01ac3378499018e037c33c8bd48cdf18e41f78ad703ae01dc337867901be125c0634679800a2f3c5e380dd00be0f6c783466f8c6e18e462b8cb10a32158c2aa8abd076e29ca044c66301111956629866f17ed0bf631c800f07de0bf2044c00f0112195232fc0dd1f95195665083a5195e18dc31c83ef18be0f6c32a85cf8c6e291429d8cd482e308340a0837502e201c228ac63b058a071428a83a50b9e195c28c8c610cde300a32bc637148a24541ed82ab17dd173e31b8c5717f632c40d785191175145631b8c9917f2315465181af07b61464460429d800a18dc5e88bd5178e3aa41d2829c8113022464183a5001e321c31b863907de314c1ed8a450a32195464943a18a320a340a0c60f0c0618e41b683eb03d90226007814115ae18dc31c83ef011219540c9c0df00be075c03b82fd074a082425586850e061a843638297054e3e241d081ab032e064c075898a8957120c05880dd1e890e8606f8f89038603b40b5814a85fb18e42b186371932315465183db0a32155455e40898c72003c1f786370c7611ec0e286550c760b1431b86390ac60bf41d284ab0a3222ec5318a73148a245404481f517dd0bf631c856319322fe462a8ca308d60f6c2aa8aaa828300145e883a50c6e1954232400f801e02ec06081cb0282311c6258c3f00f6017c16d86630da6313c15b85930542122c61e8bed054e00ec235835b019a30ea0a0c3a1028200145ef82871975050628a81410c1e180c2e7837505fa0adc2c981c5051601dc0028637179e2f045f48bc717962eec02f8355091600ec0d780cd11623e3c22688ac85fb183c30185cf06ea145417e45e78b6a402a2e7c515001e07a4145844a841f146410745158cc6003a255cc0318c206bc23588b888cb18e42b180050c6e3aa45f28bc70aaa29ca1d0c005000d0bf614582fc86cb0e944f042fd800a2f441d282fc801f3f4c002800700ee0e84007808105c20a841538593056e075c145800517be00145f4848b179e017c1b24457896e3a8a225c00517d20e8e3218be48743003c24b82e10bd10d960028bcf17962eec16d803b08d603441adcffb011d0c2645383bb116d0bf60028bcf17823d345f442f18746146c225419187421452007c00f0cae0644369420f8c72083a134c30d018d083e2b1820e83230a2c0c8420f8c6e0e943218a730aaa318a0c8c0050c6e2f6c5ef8be9074a16d453c8f951d51062e00280db178d003e0028bd1050e326a003c28b17b500160078007041e062c17783d307ae0f641a78365000a06447d082690922115a002c0070316003c17783d706ca3fc40028f1e85271bf434a4005841e00140d28f4f0b6a3ea2134c63700fe003c0d480e51e6a06ac7be820f04d21b540ee8c6084d3308c0e98c36841f001c0c5800d000e083c06b818b001e0bbc1eb8365069e0f4c1ec8ff1010618dc1348f3503520a4c0d580e50611083e0038005034a003c31b818b1fe20bbc1e983d707b20d3c1b282f118e6083c03f8f35035206ac07289770b6a3c7a178c0070316003c17783d706ca3fc4178863705fa01fc00781a901ca3cd40d5800707ae0d3c1e983d9061325dc16c8f1e85fb3f2461842f1800e062c00782ef07ae0d6c1e9863904d20fc4149c63700fe003c0d480e51e6a06ac0038faf05de0f5c1b2834f07a60f647f8805b08ae301c4bb80b9090201e479b80b1181600cc33c4269800e062c00782ef07ae0d6c0028c44849f3f8c80683e506e1083e06980051875062e0c58191814a001a0c5c007000a003c307860305ca0f4c1eb83e505260dc2003c637000e31a4002800705fa311c31b807f001e06a40778c1902ae062c7ec8fd1034a01ec0c88c8d1fe2327419185b5199e083c7b281dd0b3a3332107c48105e10646002800705fa06440e78c5c8323062c0038cab000a0bf4623863700fe003c0d480ef1832055c7ec8ef50cd61c0434182cf00f6016c05884810912083a031c5ef0955001e31b8ec3000a069412780071fe230c47be8923049e001c7f88c310c6e01fc00781a901de062c7ec8f7d0d2e016c0318c3518363284019815700f219e40588481204e153c66a4063849e001c7f88c310c6e01fc00781a901de062c7ec8f7d0d2e016c03d806301621204244848b1e15018e00281a51fe2118c02d86830e0219ac03185b50bce304a031c6830e0219ac02d85e7183d001e002800f0c6e001c1e88308800f062c127814100c618dc03f800f035203bc7ec8f7d08ca093c0a0818b00c63df4307860306ea064424183c700f618dc03f800f035203bc0728fd91efa016c05886830d0e1c0437f866b0d322ffc32f8007203a30a42e78c10800f01ec02d80b10d0e1bfc35f86830e021b3433b82a7000a06941828f070b9609a42ea8257089a001c1028355011e309c15d8bea8cbf016c6168c150dae321a0c8c63700fe003c0d480ef01ca3df434d8c9e80c700140078c4f1862310c6258c3f00f6122c0318f950611018e06a8081000a069402d80b10d061a1c38086ff0cd61afc0c88c2106aa1bec12885cb0406)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0a14bc00517b50a1e2e08640850305b4107427582a6083a127cfef00c9083e076814c841b1714161420b85a203641ed83028407075c0c98fbf03f506a62e284768327075c02f83551fcd064632f84850aaa1a0c38086a90dde080417f84ac81cb02e42a6406b8df21b6a007c0070c1e180c0078f7d049d003e003800f0cb6064a007c28b02e20a1c1a7800f000e0b941f283d303d60bdc1d880050c6e3aa41ee8ac2801f003c00382e507ca0f4c0f590091f4201ec03582b70b263c441538287000a2f0c5e38ea917962eec075803b035e033404581950cee02c6380869e80d7001c17283e507a602ec8048fa1050e00145e78bd105aa16d40358be8801f001c8048005050e2f02003c0e51976039465b800f000e03940b8807b0312183c3018f7d06de069431c83eb03da113c0588ff104d60c8c0c883231952316c0ed805d01b20f6c7af8f06832301ec7be8c23185a08341ed82968163003c072800702e20a14058418b80ea033c157803b01150396007800701ca00145ef827519220a0463b820519962b5c7be8c3500ba0d5412886bb0e021b34307860306ea32bc0c481a50c720fbc62f80d907b6274c1818295054e0f1c65040e5851a0642058c63907de3df40c5860f0c060dd40c8807b0312069456b81ed089e1144226820d03b6039406080b50352315c6298c5106aa169c79286c30df21a2c33280b1019e0ee407382028353076c56b8f7d031606a47e7829b01b20f6c0588f070d060a9c38083c71f121aa40d5829c8353083c10581a907b62fcc78341a997f631b464c82ad00760d6a072cf7d03162b5c106807f0c6e06a407280ef05c6314c6288c0b06aa081401f8251002e3da436142e38c6e01fc0d480ef1e6a06ac0ed8ad71efa062c14d80d907b602c47838683054e1c041e386a9053b07ec0aa8c0f0552304a14dc18b190e3054636900f040a3ca4137420d9efa308c6168c2703a203641ed8f07054e0aa41e38c2a832301ec0c481a51efa01fc002860f0c0618e45ed8bd517820b4402e81db07de03745e3819107b60f1c17482a706ea3c1c227820c852f3fc43c7843708c5064603d8f7d000a2f5406e8bc1178e01740ed83db03222ef40738155052e07945f2848901621a0c34387010dfe1aa434c820102860d3c29a81ec852f00147be8bc100ba01ec31b8f35035607ec35786fd0d1202c424084890a9e2f920c8c00517a22f5431b863b1f9e03bc5dd82c51de20aac48b891f03ca24442db819117c909be07381550285001e002800704de09c45ec4203807e005a0c9c28b02e300145ec4007800a001c007828b02e1062e02e805f185105c60c481a51efa01fc0028bcf17be2f1c5e082db03a20d540358be90b6a2f4417082a5004e3bc40f283a280d701ec02f800505ce062c24180b10d0e1bfc35f806b04b2080c10482a517a101ae1738ef6801f0014007806b178609d4622406b80d63f0c007406b8c7201ac1f7800f1fe205c46578c5f19420f6c1d28a4d0b9e16740c98cd6841f03640668bfa82e3003c035863907de09e47f8800517aa0a742ce820e80d7003c002829b001e001414b8171001e09c40028be9000a3fc45e883a50b6a18e454a8a9104de09841f6806a82e3003c1718f01001e00140b8829b84e22f6a14bc27117bd05c60078ff104e200145e883a508c9003e0078c45000a0a345e1400f801e05060028a8e81130bb42f6406b874a179a007c06b001e2b5c0eb80770c1e180c31c83ef011202ec0608141192232bc66b8c5f00be0f6c06c890d19aa07a41ba8c351e120d544e983a50bbe173465086a71ecd050604480c1017618e400783ef00d600140a081e902e20a8414b8bc7051a316a14bc2a70c1e180c1ba81ed0a362b5c0eb807705e20f6c06c8f09089e0bf42d982f518520a6c14b42fd992e0bd602f8f0685e3183c3018375190e32d4807829710660edc2e689e2852f07b428d82f11e1105c6307860306ea18e41f78ad702e20a5c6298c5518c6308c1aa8364852f07b428d81d700ee0f6c06c8f09089e118c02e80b10d121bf436c82f50b6a16cc6418355052d0bd60eb8c97194a0d5432e417187ee3fcc8054141801e01ac0b881411e1905c631c800f07de01ac17e83a502e20bd4631849b18c10bd61ed8f0c82e318dc5228a4d0a3216d466e4089801e01ac56b81d700ee18dc0448c91195e317c1ed80d905ea243466a854f090205c217accaf18be0f6c66b863907de32841d28a4d032717345274089801e01ac0c980891f2a0502178c5b3052f1b3c4e9417180be020406282a1054e3c1a0a0c00f00d60a5c225817102823f1a0b8c3a118c1050606f80450c720fbc3078603028205c406c851b0916017c0eb807706a1050606c805f15ae075c03b8cdd204e14640588141041a1a1c1a786ff0d7e0a04128820519010a5e31c83ef038a0a5c631864318c10a5e31b83db052e190c1788c02852f18dc66e8c050a3206bc460425380be094a105c0810c763cfc15041938c72003c1f7806b05ea02240c9820f041601f406f8495018d082e007806b0c720fbc044863b058a071428a8655001e01ac31c83ef0112071428a83a50c760b1432b820900be2b5c0eb807704161c0c34284aa84170e9403b86c704160a5c1558c048a2b18dc6528c5517f20f6c178c1af118222dc17888c4841f00145f48bd1178e) (ReplayFast.packedGroup 6 0x1ce1cc807298a3041c19c4c4f86321ea23dbc3190671071e03e807f038d1ea608183388f4b089c7d1471d9b2e06bc69a4087810601fc04343c3896613cc26540738f0e01cc1e18733031a1edc3b48321010601fc228844f0a6612c425c87a908921c741c6875f0e0b042419c4449827e13cc27343c38ed20c8403e807f07161d7c0e380ff06710f062b58295089a16fa039c07d00fe01cc0e28732810f12e4227407380e6021c0d5807d00420064040807f072e0e2c38e812d0ebe040c6998d8b055a3632043c1ab00fa008400c808100fe0e5c13d838b0e3a04b43af81031a66363c1558d8c80e71da419083ab07820f0c1cb874d00fa0204626871d0e9a06ac38283d9010601f403980210032020403f827b04720b14096875f0b8a040c3ea87a51a6636546c7808708923c1a626c30f05811d9e1e283b70ecd31161908c44989715ac2c04c3d80fa01fc61dcc3d187636740d88d50987b30f46ee4c4984fa0fc2623c61f0c8131160c683aa988701f4620c07f038930fe01080bb02a130f66c981b31a8930ee0d681af1a7130e629b8772986f176c3234c35852a0ea210fc21d043e185a618ce11035e37da616c2db03be3e02615c205045530a608f834c984f11a42378d6e9847038415c80a29843110473b4c1f892e10ea60ec02917f63a7c0974c1b809201c260cc4150b0930562b5858298270bfc1ee4c11806211ac0464c0f8a32114a605c44508823752604c0530265301e342867a980b3fa4045469380821a4a601c08105d6031a5ffc0fb1ddd2ff610382ad1fb92fee2bb86250c2d2fde0f080f502a12ef62478bbc97e7188c1be83a097df0afc5f6c0e101452fae14a85cd1cad2fa61e2864897cb0b941eb45eb893217aa5f1c28b03092f7e25984ef09952f6e2b4858097b3141c2b04bd5861e0fc25e8c11b068d2f3e11c83449797048c1c68346978f193c320413781de0682098c137003604c25e1c5cd0c8d148603b807b0a411f2e25c83b88f9301ec03c87c90b7a1f2a5e0c64f07360e825dec40308792eee20a8ecc95af18dc320443380ea01e415ac227056910ae215801f08652aae3098436952b12e42324a9189720e8a1d6c3b707590ace03a807905652a3e04e81c894f30e341a64a7388460e8a527c31907760d62526c423086d16f62e685bc948b0c5c19c45218a6e1482453c07700f6229a4f1c2eb07a52786206857e93a7049c1d1498b8aea15cc01649778972112a491c12906950ace17f82b2923f04240dd491784820d12486c39707e1230630e86409177084414f48b980f601e445848b7861e0faa0dcc07700ea07d40dc48b18ad616fa453c4b50a4517ee17585fa906701ec24585928f1f3b54063807d03890f2602880a080d70b441ed832500d60f22381c04501411c060f080f503411bfe2e2847c8dfb02e405b85e88d87022c36181fc8df703ec0d041db83b60d540a1466581aa0b5410486648df3068479980fd089516960f3814a8b47168c2d286168def12dc27246eb8a26153a374c407080a185a0c9c35503263c9c12841d7a036075a373c53503f91b8619383448dbb12142c946db8062110423780670db33fa404646d78ad2160a36ac0cb00620192369c1eb05e51b3e097813701e20d12366c0ed02a11b2601484348d8f07f404686c39f321aaa35fc40108611aee24a843c85e70bcc75946b9892a10ea35bc1e70cb51ad67a081fc8d5f0fec353c49508691a86237808c8d3f155c0fe469b86360ea234cc0b7016a0f4a34bc32107551a562c98f388d27131c0864665855600c4332468d83ce053a109c21304991a2e79680688d1303b40a44687804e03dc1a3824c8d0b3cb40324683839a06b4019824e8cf31634337c3fb0861199614c86c900c9100620083ff0c2d19860ec859289b3019479184d88cbf0c6419b465d859e1966067803b055e196232dc0ed02950dce7ce84da86d70dac3048372832303740c8465980ea3dca1adc07506b5175602f85d48caf017c37d4655823e3ab231ac0d71e55179e2428f5a8bbf01d47f5426f839e09ba2e7c1cf1eb916de16a8f9080d3016c034406580b60192033c05b00cd094602f8250811f01d4047429980f20a620cac0770329066603b8198811701d4045445580f611520cbc077032d095602f825484b3017c12c425780be095a0a1c05d0285114e03d8452811b01d4046409180ea02422d3c6ff0d6d167637f86928b271c04346458f8e021ba2298c6dd0ded14be36e86e68a5b1be435c452b8dfa1aba26ec70309b9146e38186e08a2b1c0c35a40178cca005a26fc661002d137632c8016849f034c02d824e83af0e940eb82d70791136e02f8bfc89b303ac02e8f4a89570204768449b81023b1a22fc08308bd029e03e80a6814701f405143498c3e0d221a5c61f069511860418460854b0204152429f81020a7a150c08105410a8e04082a288cb187426d44638c6e14b2228c6370a5d113e31b8530889718dc29540a180fa028204fc07d013d10de30d858e87ef187426f43b98c3a13621d1c61d09b90d1e30f8346869b187c1a643458c3e0d121d0c6190c69068e03f81a2834301fc0d041a780fe069a007c447001d05b60b6900286cb100c75a4351800a2fa2191c00517c90bf60028be285eb00145ef42f1800a2f52174c00517a10b8e0028bc6853b00145dd429b800a)) (q (ReplayFast.packedGroup 6 0x10245f14fa98ade176c2dc457b82123c32205c40b0af53e9e11185849e1b3c342664fa18966105c2644f9f8a721562247c403091e11826a4cd451a96190c6a44f9b912e13e458f4f978a7619227cac62f0c813e460fa87e693a710944e94f8f86fe0daa7c6c61d15ad0aee15d82b9051d3e260138029054a03147b74f5d8182030c7ae4f8585d63e0e0f183d29efb03fc1334f778052007c0994f738bb62df21d4c3b707513dae07f84ca9b2718646c94f698a762fa27b3c4ed09953d8e0c683ae9ec304241334f5f89260bb47aec2a500563dba7adc1e101ea068a7acc5690bf13d565b685d316cd2c662e685db16310e6e1cd83ec973717342ed8b9a9ea317342ed8b689e9f07d42ac4f4d8a6e1922610cc211a45096612c81849e97078c0e24bc78c322f1a7a2c3b715193cfe1db8ec09e7b3aa458e4f3982122f7a79bc1090f6d3cd608484ca884f109c12484369e5f17d419c4f2b91f604245b84f298ba6191a793cfa3152d3c960fa8ade9e4704242674f1b876e3ef2789c4cb1e1b17dc19c468b81ae1a2a361c0cd0d853c2e0f481508d0f03b43434d8d819a3632376c3f50dd93c26209876c985b017c616419385b6064a179c07d05e535fe01d8d7e8a3b173428e419983b20662615c03518551a8606886a08db7034436d468382c21a0a2f3c0db0bcd177e01885de989b120c6264cb783ca32da77ec1e51b21363e01c8d8e8bdb0e6c2f64c7781ea31da137c05d04dd3bde03b863700f63e6a77ac637034e00a479980c31ede078c00340fd83ca03f276ac11b0edd1efe027824c8f470fe423084b907fa0e8a3cfc07700f20eba219c79f0fa21d443cf84328eb7126417680c6886710cc3d184670b8e01ec03c85bf0ade1d6a3d1c5c311721f023cfc7510e8e10cc251879e8f4303fc19e443380f601e421985c10ea71e842de87a2886710cc3e087bf0e8f01ec03c85bc886710cc3a385c50ea50f0e08383c28e8f22e43a347598c7a1d623a9c8b90f411d463a887529da314041d047518ea2128c3ae475b8b561f223acc3b90c0e0e823a9c7530b821d6c45c875884b3053c36681868413082412c4ec780a604d2759cbdb0b0215ac5a14ead8a76115a754c5d30b9a2c5a602cb6b082e2d12292c031180903f607e852485e7037c179470381be1c0a751c04701da05ac0974e9d8972118a73fc1e5026d391630b84011bef15e40164c4d87ea11a422944ab8b36313210bc217095530160658c0500c932de2488cb69bbb03d47d34dd58a2a1af26cec4f309ee2d726cac04b00e117e618c85f89b27193432045a78cf6169c1164d8d807236326c8c52703450e7e7428e7f0b6a392a045c2af040a0b3c32c808b07b219ec2d38f9d18560944199834f073d022e157808a828707740a14d8f836603340464d8d83661b1a6c3c6110745361631e85629aff0abc0474d518b2216c269dc669095934e610282509a6f0a5474e4d358ba61652699c5d319bb0eec32345d58412175266bc2270679335616a8f9689b300c426c4cd3855e3c12143c61b050d33362d58430999700c47b14cc99b92056c7034cb78a4e152a65ac5c5013a11fa641c205190505e60bc84d70a2112d625a84c89963089c2c24caf827e36f2655c3b11d8132a61d886489947170c3204c9f8a36106a64ec5d30c893266691815d19e1325e0aa8cf09927324c0ad81611b09324e6cd81571b7932460ad8e0c991b0eec3244c878b86091c555caab0689320e16785d49903184430a822098ef0784639c17302951a2e254868b0de531a602280df00e11bb6241846908a6106c37186ec98bf085421e4c4d892e10f222fc3fd08bd14962928eee833314640cc4be38816185a3d8c5271d89096616a82588f4f03e40a84783831a147a3bfc6230ef30e1c1d04777882a1dce2b5857e8edf0dec772451d8a3a17cc2dc476d8ad215fa3b4c63d08fd1d8e19581170695147629b851c8e93171404e82c48e8b0fac3a0c2f70be11cfe7168e350b6a38ea397c0730e5e088c11e877718961dfa397c07300fa020462647218e4201ca391c07d0102170c12382c68e4301f4040830f0e3708e4160470b84720d322f6c64f0a0a0e82039c70b0f0e1c2c03987830eea129c3b644498bb6373a039c763187e020c010801900fe310c39180730a02141c3b7812f0e2212cc082813f089235fc6c385330a3211443b9407380e6193c3b18c3f017e02f405d83a10c421de42f683d70efe176c6e7813f0e222f8c1f4470b80e630fc3b48c5f0ca2310c634871b0e160e8439787488e171c840418021003201fc2808507025e1cfc38584b3020a04fc2248d7f1b0e14cc28c84510e811cbe05f80bd017618843a285ed07ae176c1e28e728e3701cc62180bd0176020438d872f052a0f5c1e28e448e3701cc05f80bb00fe1c6c289818d0a9e14ec6fa471b80e619441e28c73052a020c03f87b1010e114422787a70a6612c430384490742141c38d4c7386420ea2636c105078531a63b480bf017a02ec040874d0fb20f5c2f48c570fa9319e1908c61878a30d262fcc610a66317c041807f08a1318e23584691a7531863b48073017e02f405d83d70a9a0f147384c5f8a7614e43d64c5d810601f42e0847a98b713dc2ac47698ed2193c03980bd01760f5c1f64c57878a2faa62ac4170afd17262e4864698a7366c6c881af1a6d) (ReplayFast.packedGroup 6 0x1a6a461c8e71185446e2e987451e5123ae1d8911a91cf23ac47685ad11ce174c3a091368e8b0ec43a2513791da16b41cc864f11ce0fac1d88f2911d544d61c083e8a2670ddc772513186ee1b82783c0dd090a3c1a861c11d218544be28c8de080c7037403144df87ea010c26f512d81d207340ca512b81ea3bf26c1c16102b6360a894ce3706aa39ba893c32106b1449606a806889b3032c26c5123870a0daa648cdcd192234927f2c18d1fc93d0606981fb1e82019a890c3970309447e309860506e1447630e861709a60d2a88dc2f707d50e6e327839a8dff027437f51198ca2158a213c5c5084d29362e08a4c85e707ac1794d7f819e35fa5ecc64d17b1445e311864d0712443a60ec02b1839022e065808a8323074c0c84eb980ba3ae2035c1d100d54456220803700cd444e30e850d197944460238070a21f141c1d0510d80aa10b2885c32b068d4426281846487c30bfc1f0510786361ea2882c1050995197672f8e231ace197471b5103876e191a23ec07d010611f2880c14506e143fe06f80a299df05840aa8ceea1bf3d0c33650cb81761532409c3b710253d2e0f583d2885310a48654e439e96278a6c4c0550265339e12590de992f07240e281131b112fee1938bfa85630a541584c939926341464b8ce685530aa41ee4e1f8842387625d83a29b1301fc0164d619cd639e43218e7a9ab7020c6c44d539aa6390c6b082ad1c3d354e6a982a9055e356a6a9cd5305563872482c3bb076e241287ec3b7075543ee1788fab000d25f60cf897ca1f30b8415050f78a9a114287ac1e102951a8601e86a0a1e708441514dbf83c203d40a44d9f852a0eba6c4c3fd005933a66df8d9f19d2056c6c44dbf9a1233cc0b08dbe9a1305540ab8d08a1e30bac15250d7a1ae240a14cc5b505313c3e01580270c6e3bbc78780c321df3e1c00350ed86e216941b650eb8a7614e45bd507f816a41fa874c36d02ea0dd20cdc19b0385439e1db83dea1c713040cf90e321cb40dc22750e38896118c230819f042943860ce84628b9f372c6918e5f1c6e173c70550df9d4a434c86f50b38c4a433430b49f5a16627d286fc113068d27561db89d4a1bb0fec86950db9cd238a41548e52a1b30dc407cc0f90c2d435e4c18295139d4356089802ca1a70ca4195802ca197108486550cd865a4332868c93912b213ec4a350cf83d20612866c32f0059432e09490c693eb29441e289f4969714e45a550c9876e1922861c54521861532863c76306960ca401649f393e6176c4f850c582520d32861c19d0385430625b853b09c942fe74f802d022a119285ec09d08f542ee08d834ca17339bc72f83db1c152d2e29d8b4aa16f14e429d8872a08b13bc82250b594860f144f450b387760edc4f250af8c4642ba858c0f101e6185a857c32f06d942b61c4836ca15703bc0e250a3876e3ca24bec4c108c525b64b683c512f921b6851886ca153088c2068584a14f18541dc50a389e613c442950a1a14613cc850486d90da13e457b50a5a07e27e2851c87109f22bea850c4f110ad427e3288564a13b27cc09f8842a1372fdc0e150998bde34ea84bc64d0efd0f5605b80b507a942561fd84389da714ec7695093827e372a848d07106893b4e25b8ed2a0f3105c83c497b939e274481f897aa11f172c2ca508d9f4a12b2845c969044e27422aec5330ab942267d08b46a10f17345b850858b8e364a841c38f07d942061f986f09a6b15a469a507f8172153a83ec5ad169d41ee2d68a20a0f3105457750778b9641aa6fbc5771bed41d67f9802ca0e710741d15071845e08fc016506f9f4a12a2836c58f0ced41ae62585f105524142834c23f069540460c49010a0cf304c3fe4aed882e10545765065882e1054572451f831212dc29d851ea0c70eec50e50618132072282bc5ed0c0e415a82fccab07d941762778fa0a0b714d462d505984da0dc282bc11d20ab14142325053844e0cde19b85f50b0141462b585baa09f041c3db504d8b8e190221ec6e90879412e07f8f66a093070c0e29047809a04ca822c4f509ee212a821c4f109e62132812d025089d410625284a115f140fe2e68cdca07b174c2f8503b8c7a0fc281cd011067140de2488460a06b0e5c0c3503383f20f8a818c41f086d40be03e808308f540b6816902e9b3b40bc2778d9d10e140be5ae84f1161940b627784f515f540ae0a5836aa05315d41188436a04f15bc2e585ba9fef3fdc1dc50258922153213dc3ed04f60fba70bc5530aae385a811ce150aaa3a42810c2e1053d407e1fe8460a03b113428e4f7980ba3de280dc5cd0c893ea62268fa89f6718947d950198b9a404a80bc2a90be140562e68fc2a02714ec3224fff8a0a3ffa808c0ff0385403e17f85f0a017089c5ed50098a723baa802c3fd1d55400e2e98fc2a003013404f4fff823a0fda7fec22712953fde1d1811d0a1d3fd65f1894e9fe718942bc86169fdf01347f6c0e1013d3fae0df83a29fb30cec7ec85828377040c0dd4fe989720ee454a83fd00aa10ba7f3c0ff0f6d3f762768f9e9fb3103407f83a29faf03646414e458c4a39127e9c05700a60e8a7e8c3bb07b93f3e20b841515d53f2e2ed86449f8f105c7864fc38a7219127dfc56f0bb616527ddc3bb1d813ee6259853909c93ed631283709f67098405446d7844e1b5a7d6c04f014d2f8e113865e8813))) (q (q (ReplayFast.packedGroup 6 0xabc01d80750d7a00247cc851509ba062c080822a98b70dec89d811f1dc92cae2bc82a4925f19446234867a08a410c57884f910cd226e26b8f768ef30cc437441b78ef224240db8fe711f91de60db877912363b841c1864f1136140482f892e913723f407f892b1dc213b47894779836e226c3bc892b11fa0f0c3f8477991361fc4311892d125e19342808778925b07e429c8c5a913724dc88b892f0b5a400c49945599bfa37040ad8d1289e70a3c1778264836f06dc07f8559125613cc259889a86fb0df4370489b899624aa39ec3931b95156649b8559123606dc49587f1072a244c39e83b71d8224bc3269117074224243108d3312651cf6259904a8ab306dc49584b301fe193c7b391c6836f03fc39e812b0252048c44d87f1036e18f4657891b071e471c1a284ed0a02244c869892f03e224dc7748559125a14cc595845b12ed32be091812911361fc40f78393149624241078caea38f0e3c4f0505b83de3ba24f0c3450c120e820dbc1230fe204a444d81b70c1a12e44968d93125e07c482d41b78b5e24c409187f10252226c07f89130b5a24cc2b481b7125e14044f083b8836f07c43b68ee9081a24b43e581b709da06242ac85331d3947162b48c54a38710343b64b2b894e1294494452f807a106c297808c95db2bb457c84131655310637e8c40a383073c0fe4c4198821b4a841c64f210506860d081a703ca112a6e9cc631ba53dde02a8f7708613446018803b007a34428dfc6e90869007600e8027025d264e4ca8991082e264a8dec125022637da790c0550d7d1f963f28f21020a04244064f2190d6040c4d3469f82c61a7c7908692981f12246075027852a409a8c2c3910246119430a84bb097a461283ac393179d2fee1938bfb20e946ee07781a2a373013405051b786fa3b928dac6e9087143862d6850e8a87150c8704e5b80560a8a68dcd1b0882396a7b9c39121752dfe7b98b7ea367434c1a551b1884a0e8a8d7d13100a644ca1a4c32706f6047c1a451ad8b8a0b223bdc32722620ddc3bd83eaa3573c5c2348772a35300a400f812c914746a40828107114546a646d81031351469e29c8b74a34b14e45bc45d58ca20fb216ac2d50ba9291e64c8a46866b17d42b38423149a0cd41d14fc59f8a0f4a8d1c40d088e1bfa84dd09b02f90916122812b069546860168e9f20e5467e31e8476a17b171485e519da1d61912413c4712009204e40983bb078a209a8cdc1b30cb11b7606d86dca333171423f4069806e1104034452d8b36307a116c205006a01a4116852d0ce5465e1fd84aaa32b00a421c519381a6059c033429985b20a628c8c01f00e1463e061843aa31b087c152518b83ce054275fc48308ab0fd422a40f981ee03e26dec1d105a2164a6c0c59b1779314e008825080d3035c03445d580f2175212bcebf04ad27be1a28ee500a604ba4efc3211869005600a8c5292233d145694907920e27bc1e28a48920f0eec1db89dc89d313a41dd83b713bd24164828907078a2442523ce0b1a0a057c6de49ed93da0f14523416582be05940b38d80a3132aec4638109131d33266648d1e980b30145d44eb981ce3ae28c3c04d026945a602a81348dcf0754352852b0dce06520c9c2050325236606b8445095e0d4c03348a180a245a23f2c7e511b2041c4504813902620524edc3b70776276a4eac3bb13a946168388348a307141c2a24c978252071a23ec5c1084611f2043c08700fa00940108019004604bc64b8132a1ef02fc05d808300fe43da6ecc07d010218f41634d979c0a056c6e34d8b82ae369238ec71d1b1535366a68dd90362365a8c0c1af03f9432e05f90caa2ff2ef423d4331805600a4198517d847242ea6c3c4231b0e2932351c2c70d460b228bdc029097e360e2278d83089545e6163857581c2028211ac575046a293218fc2390585040618f8101067145de0e9824ea2cb17348b24255840a09528bac0dd060545ce14583f099670b741678cb2a2e308148b7c2cf04a545b61418bd6a2d73e64046511581ae4452476c8ed02122d728b4c61b0c3a19ba8b3c811044e2232452c8dd020e22921bac62506e945961e28646a2c70e6445b50d986da0dc40f390d9029545862278e7f0895457e06a83b4a1ff108c1dc4e45a19a391218ec31d0671376e2aa81fe8cb30f6c16886589a9f011487f4d43a1de0ff400349f180aa0ee22b6c5cd0b7500564f88ddb1a850026157801500121af47cc85151afe08b42b6840f0afd295607780f308c5292e1bc86e093e306cc6a145f785b6095a274ca4b078a27c2226c29514a6113452a42ed85da0a921acc3590bee13a26a1cd4f035a350a6edc1b11bb51d7e3e3874d044e1d7a2d3c03b055e169c6bf4c999932059c0ad8dcaa2bb0094217515b81d606528acc21f053d117e248852708bd455e15582cd0605455632883ee85373bd414d51538062019a8a8c88d0ee6225a8a7c1a12297006c8a54d8383ca0682677c1e9029d33966c18cef19c9453603c80771a81452e014842e880300ac0148331080145262c8820504a514be2978680a1eb19342b2469f81b61a7a811ce17204503d607a90f4a28f011c0995145803601c281bc3fd206d450e1cb830f07d6450631e82c2a27f31a4147513d82460d3289dd0d3005a043c1a35139820a133a89bc1291dc92fee30f8bfa91d723ac5e148e78522) (ReplayFast.packedGroup 6 0x458292cc35d06e1039605a80e4a4af187431b84b90c2d2cae02383a285d70bac5954c1d803e30721aec32706ba052c07683468f0704ac3c15255a4a611941dc841d0241494e25d8e9f024210941fb5251823205f24f8c9f108c9493e2a78562a2030a547244655822e19523c1c11700590e1625b853b0f050d263128261070a410430f834917f5410619791008a83150488c437581ea0dd23b7c0ed06e105160a2802c869308fc1a44655a0e244c21bdc3270ede0dec32a834495c34104570524d872e4832925c3c51e99492658f8c67127133be6778dcaa39314ec8e451df992e477a921c129192e490a2b0cf570ac1491e04e81c4a48b0c841e28edca487477c2325241861e4552520c38b0e15279e5908a0714be0f145e18b1e93ab27544f389d5078a290291fcdd11a56056c70a421f843e0a8a8c2c50323091cbe091872ea47b46c4016431186160c4291dc05117dd10be217846b08d2358a217ce7508de3592200c401085d48e67f48976a46f03d40e1509b850a426a198c331237d48d630a91bea46731a40e44269862609a2918c41710912bbe5908aef094a2c32917c1091dcd48b614a85ba88a31be4228522b8b8a2f1a914c30f23f9489e8088fbca44b187c75052238b8a02741635041a0822bc21d5c3b10755488630c85b0a43f038418a521d8932153283ccafb20f22c5290dc4171539486620e83b8a1ab049486a40f981f2052a90bc3b11ead423e2b7908ea42b2fbc0e4521384fe44c2908c38d0ba9483e12382c89a7f34fc1a3520d8ca20fc2900d2010695480e0949202924704a469f8922a41734142aa8d24a41334fc1a5520782520e8a892cf490cd64492902c0eb0a260652901c923240318541d151ff82520fda8fec09d235947ee07f8ee6a3f3074c0fe5129a252372a854c1291f270e8c30a8346979715a420a857e94f318841d0472f979629e4854832b20e22f2c30a90731f621414281872f172e2d042508b148e5f2f2c30a9073072e3ec428185051dca1cbc5168a110942281a397c72f1f62141453c8bcb0c2a41cc281822323f23e4c4dd8b38a3f33ec428285030e5e26ec58651f7872e3bb2854c123071a3b943904fb182462f2c69fc61508c91cbe8718bcb0c2a048c1d1812314f2015c7d8838d1dca1cbc5e5832b1a7e42a4016812317961854839842114ca128452b50a9824642a453c4fb1979618242f68a869a7f0ca45e5471d9a7e1c726a6c53b11bd2696381899f83523ec24c9c993134a10444cf4d3f9a9a06cc0d68d3e935b14e429d89aca3eb0fec05c8434a3e713c455d4d4780ea01ec6a34f7980ee3de26b4ce0d1ad206bc6fa4fa581760f4a047c48308d612a47d2808e9ba73a7c1d14d3d8c6e185c260c4c1097e00b2631cc631ba611bc69e51f18b9a3a4a257c4870bde12ba8f7cf1f000d3b1e7639169086d439e44c8a9921ce2b7a896cba309de2dc2339c6730cce082a86fd12d21be47a26c5cd8b1a3947b65cd8b9e89bb055c26e4f11842e3c441b64493892611823adc0810eb5198603b86609677078c37d4b2795d22c9c20a8b3a8fd3228c3f48109101d47ae02382850d9d47a601980d302c201928f3c2850699479603c82cd1f01478e58684f710ad47861bc8ee4a3bf185425d84bd20e2248a7c3c1e509223bc40148f8680df01bc1474f8ba1fe18445264f719afe3dc47c5515d80324572670c18d1f8105760ae8ce0987b30f439951dd804204b2454c029003e04d233cc0570cf10c2618483b7078a22a2452d1dd114a041408189aaa3bb21c43f58109102125ae1dd83b712d5314618d8c509cb339642f78e72a1cf07bc87351db882a3c8a4e3c2731fe20b0216bc2db05ae38b2474c9c7159623a40f78880a3b3220c42281f50fd13c965d18f2511f5475e0d690e6a3ab07d487346018c1218043078615231903de07b918aa3a703ec0d351d18b562e5a272d1d10a0614141b28435092a25dc27684b721d613928e8c43506ca12544bb8505160610d41b2849512ee14142818b7b0a0a0d9421a849512ee129c5c751cf96e6104c5974121822204840164e45828a39128c0c1cd230145ee2788fb8a2af116c8bd40cf819e455a75fc0d51ef5018e24380629a13009c684460588d23afa2fec5fd0c0947360bb9110a2fb0e448be51538196454a619c493186544b60d6912ca29b01d48a651cb8c6e3b0c0034c1d804a3072871c503213d01ae06c806a9a13006c871468780361a1a0acc1591a113fce1968ff29c3b0fec70e51c98a722bf28e3c36508f546060669180a24f04b409880550f95420624484690aaa31348408634a09700a40a64369805205341b183690dd1314e8cf856483b73db47ce8c5303b541161458e5e99a7033c6694f9183c6300a7b3c3e70c81181630286130c1646d24e6c64f238d271e4e381f103f223124e3cf911085175e17d85d70be10bb610882ec93770f147604999933227344e384a71375273e1c185d4938f273c2d68f670a66273464e89c68f4f140423246cd8f4e1b34232504386fe17527c7c57114993d9e2b1864d139d3cee1308f8e827b0edc7cb413b827a04ec79d4ca38c36328a789c4b322093ba609f91269c1f17144604d6b9c9a35ac1558e629b2f365c5da85db176d365e2e685d31765332e6cb8d1c995f383c6e7815b1a4d137603a805b0196332a004c20500be)) (q (ReplayFast.packedGroup 6 0x5425984f11ed52b3e1c6920d0ca2445c28389e104fa4482565c38d159640b42848acf15b62c0458685cd0a723a0c740866324392c065808b5d0eee4742580c4a715b72c845d1917b16e12b3e1c68509205a1792565c64f071a2b2c77f9130959716b44674ab78a76469247bca5d140a492c58048cf8736231621d8881818a3dfa436c4411c0d19961ca899880a70d141a380531d5d17966cb8e9a872b0e540f8872f0bca199458f84f116dd1996276872f071a193c77089cd1892448432ac65515ee13bc584465589e213d45ac45e5871a179432a8665112a4834908920f0516437a2f2c65511f22dbc1c68509241a48448fd8015869a49e42f280148ccb19545d68b6f17762c7a32ac6550a0a3ec232ac655071a2f043048347023e2734327815323ee41d413f826d050a08bc04f8e5f07de38dc6918d670cca126c72446558a0e19545848af71dce03fc8db8a5b1376280a32ac5af0b5a141c32a8bb117562f2c5b64655894e2d645dd8b9283e30e540f88f9b09da0e3c32783a110da180c55b41f1872a22041c587d5118a32fc0f888f7125e162c7f884bd0b8e11941dc841d0caa233a2c5c58b0b122a0e853834491ef23e444b8f1316dd233e44b8a3d2076424a0f8c8f9112e2e840f88e0a918b1f5428688c5112a44c489991af050a134c08b817117f624bc2c585b0918b28f444b9245152d22565d08b1f094e2eda440c88111ee23145cf90091129220644088cf118a2c24804885291032204514c623064e44c4327838f0ef60f341369258910323142538881145249145414a41861e290411c871b0d9d132620a84c90be615fa462c64f071e23144e68cbf07421824310834713de2ade1c7864f074218241a38607139a3b841dc8117188e1634390831f045e49fc20e85c693df014c8ca812e918b140439e838f1087193c1f883ed17ca1e4e0f585628e7b0e3c8989133064e188c4f780ed20b10e5656e839515461cf43c984f515951e4e3c984f1230a2ada39ec4f910850e5656d864d0e7a0e5428383a10c422b5474d473d918a2b6c2d7884315462b3c39e8ab7082a44e239ec64d0a022fcc84e927b0e792b6e5518adb094e2b2a11acd8708fa108c2e08e1f08fe013c6e98235013e02e47b78ecea1cb222c847888695133efc54449e9897243941fe844e915737dc859419f833e00b2391cf1b23ae099a213c9e91156275c509818d21f9091e2138723048e321c1a2811f251140a62819028a367142471b50318afe17cc26642499b0e108c11a82491ba5109e12385c50696109c3099030884f091c391834b2366184c21352778df649da90dc4132435494e05c91b8a053170423e842321fe40a4929528b88462a42944c41f21a54a1e6ed8346a1cb12e48728e9ca50b1ef4930c1b90e61481e5d58d331749477e5b68d3316cd44fe5b38b291e122bda451d261025d1fa63f488a310dd3a6e60f8e828bbb477c90345958ade17742ca4237848208da0cdc2c305923a6c89f414f829a066c0a7527d8d72158a518ca33145e423c5185271887210141dc4ddb8c2a49f2257c0dd095d10a606d8dda846f10a464b82369247325c491516383c63cca6a3c64f22c534260148d0886c301dc6a340f786c203da839c4bb20e504ee02e813a811700c40454bfb8c3e2fea4f7c32713dd1b9e07586e69b7b03646de46dd83a61b726edc1d31bb5137e03d84de99cf339c86a472f871649c4397510b84fe483281dc20f221605327f8c30f07161c2c11c871b063e1b3a214cc970851097e12f830b051d271e14491fc8e37013402389c7051d0c7e1878a41071604ac38d8ff120760c7a940c2c924bb41a4163514fa44647f4834c30b05493c8630a833f25011c6e5e78239051e31a4038871b016e1802230d25b08c2030c09b925c9bab37541294859882a104c42c4cd38186453a530c4150826298204cc09900b11afe30f8f2120d21afa515c07519a5092e1258a1892af255c5cf8a2b18ce2a127d2c0bd1f490d76130836d06e2079c1ae4c81990200b2941c23f00aa0d32940d07324f949fe3c19071069949f619487832362434a7edc2ff1fb523ae2e688eb0be129be1c890d314dd12f61c58615097a49ae25d909094df44ec013909084972db44a28c6714dd08de09492030746092c11b4beda4d60af615e8beca4f7053410784bd08c91a3634683eca1bf061486f918aa2430e44908825903ce448292fc30f2499437e0c380ed030920fe40f83bb107d057e6e3815f1a3937b629c925e94d737b47368d1d1ce238146d2851921bd250e5358a1516c2250c69b8ab2a34f14ec8d352799676078c93bc137068d290e86a823f045e290a86ac345069a04948694a43a1aa434c1a3491d923a290c6338ab69d4b014c0164237846e3a7a491c1291c3e248c23284bd1d4949d692d8a949ee709047b9527388420ca43c15271848244f2524c1e50a9924864908acf18ce2922937c1891b3d2cfe2088b3e9517319c545526d81720c52935c04f00a60722934c4bd0461499e260844aa4cb02e404f520f8482292a6fdc37f1af70c3c90642438b863a9a118c243046200b265dc5c3241d136652390b71af634c46eb84d91bf5003e0078cbaa4c7348c6d481611c15498676b90b09fbf3f7c5d24889911221d47d4885ea4bf14ec5b9525d9d3a124492d514f9522453c74e525b8972) (ReplayFast.packedGroup 6 0x1ce2348ae4802b01cc00a828b173d00561c58073002a049484f920d04fa431485d850c824b12f4092838b00e60054899834d068e09f419583e90392462c0c08c68824b0e2c03980150236049403880b7016a0c4c1f4828522620f5a039c01500e615cc2c5864f02fa0e3c390850b0c9e1cbe2d6927c8e43325c45790a88b1700542b9838f0b161c84906834d17da0722390c573071e162c9069213002a04942b9858b071e442c1c785d5241a0d143078d9317de40340e2458b802a15cc327817d00e6142c327838f02520d1c3078c4721524a0c90a8b9e8ae701cc00a838b097a194490685d502fa14340949137201a070a25ec5090e5e143a039c07317f62732210cc0b19e508b664b812910d501ce0398015071608b4210858d083e317486a4421845a0054210838b0b62286c81d8721103e10844f38a47112e22343bb8870845b0054210838b213e2144039822d124616341a680ff097a0c7c773884a897b01cc00a8923084244c476483e7829a291a116d243085501ce1f3920f07ce00541c58c8700e6339c2b9822d0c7a090421b422d802a47fc84f902d05fa0f9c25e83e7002a0e2c643807319ce007c01591ff213e40b42be858b048216ac55584f305462fbc1398d231c4639246b38e37055a08b22c5c015071647fc84f8afa897b170462342218c3e044c092833f237e23dc06282a10441108608d903487cf0f9c31e842106ca11da210c3e7071600548ff865115f62bba1f3c01523fe05f485085b10716286c61089e682fb046c0be4015871600520f8c855109212944264015802a1cbc0f8873d01660c4c2c584bd173e143c232811707ce00ac194909087cf005439781f10e7a02d418980b307d201b405b801d07ae005439781f10e7a0c4c1f880b3097a162c5cf850f0772108423286390c3e0c9c60e85b0872b1614446431f90c2220c251885c861b12944fe41f1802a0c7c1f38a8322620d141a680730c1e0ca4095892f003a07c420e92730b8d07c61b28b1915060a3c18683e7002a0d14307892f0ca20c7c1a6812b118a18541dc84ed06520a8c397876307b2360c4598fc90b561ae40f88479073e10bc1ca8ae2988b11e46224c6391f22a5c6708b8c96330f9c3288f1c91ab318c46a8a67127e2ccc14a818d1b6d286e1308a1a9507442c1f344498a7621ea1f3c01508920d14194834d02560c7c8988073003a0a8c307872f20762a0c26b83fd24e610744e6925b0b8e029c4288c471632354c1f382732252291c4124b19929e24644ac8fe511392a0e2248b1915060052622c42f1421112664c844918891fc63f88852993300543978b190aee21441368a1b207632ec42b8b0d19323e7a65dc0150e5e2c642bb839510a321448f1431f802a1cbc18f4b19802a1cbc28784498892005253ccb191e790076869801c90c3128425388608aef193c53c439587b215dc1ca4c49a1d63a02622c2410b612b8e29d8ae297f709fc5cf4bc1888a10fc68a4bb19d322d242508ba2973f0e3c468438d80aa10c20bec38d02fa0fb2580cd170882390257dd02d184127be8c191c91ce237341aa8e388ccb170c4f7401587b20ccc00a866495b723e454b8c45171911fe23f83f8959f00a400f812e95971b3c1a64a418b3e46fa514c5c1083e2aaa054c6250151286e193862506da0f34193862524b127be1a6811f0c3e091c65d82c3014202dc8c649098b3e23de3748215237d23ce47b8b0a82fb0d1c07b817c8fe31fc442a44f389e60faa468c64f07e115de00a8449071615da459c5c71fda11e239ecc1b00e204ac1a6458b8ca23bb22bbc73d0ca245cc39e865102e2311c459858b0aee16c2459c73d0ca205c4623872f063e22cc1b288d108f2171c2d58c1f1b2e349c2208e7a91a3194403e84bd074604ac462ceed013d22ce26b85891dca171c03988af89ae21ae20e92868e7b1cbc39e885189ea13e4442481f897a0ee4232841d022e1dee6ed90908e7b0e2c397850f0aee17922bcc205001245ba2bbc72f063e32fc1b2859b0b3e39f474185b51c92020430f84bd043d11462e088c08893420c39785ad14522312082c6130aee15e400ec783068d005600a84510ca2007427690a1139a0e3c4f783a0803b1124565838b003a1144224850d0ca217942d58105064e18943bd83cd04c24962082d03b1b961cf4082813f14351cf640f8870820b04fc3bb8a34803b1124286838b16e2226447d81051b5200747f8896915320a8c88044498b5a21ac224838f0e7a40ec60f8ea91b9e3aa41c785af14821fc409f890920d627fa3f8c8510fe241dc427486b90d6112240fc8af0eee207a457c77722ca20ba435c5ad183e16bc1c7873d207621ac46885af096622cc3bb9105115d22ce09f85cd1b9d21ae1c785ad0e7a40ec4358acf027e22ca468c77721c922ce8478a1690d720b41c785ad148221ac81387f28893112442a88d118da2be2224c73d15b60e3c81d8afb160222cc09f85ad183e11244794b018e7a2b6c6368afb8b5e1ddc4454adb90de0e3c81d8a19027e16b4567cc1f1ea2373a228c38b15b62b3c433850b074e0fa42e68e830cc60b9c7798f011d0211448754adb959e226447d8c6d16e12b3e285864f074227844f7c6090c4227bc1a34acb91a62bec7898856802b2b2c90883b1159e00545e18b20802b48441d39211071a483456788fb16e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3408f810f036200541e789f508fe1fbc15184cb1d32286c2d58a29097a365c60f913b1cae1d3414a87868997281c9248a5e88ff00544fa89e70fde0c2474c845d943612f43bb857287cf319c5d643d5951a30d44ae430987ce251a0d8c015079e01b4091913d068e08bc30a832b20aa27d461e927f20e60c247d691d321d615146fc8db31ae606c47cb88e4861341cc6c1845d0f45057e0af8e6e8293225c41b889917d61ff2072c6490b0215a48d340bb8be615a4265893a810f14e45ce406d81ca24bc0368149010e039449780bb0abe02e403680b501660a141a683450c2a299486992190612153a05dc0e5125e01b405d8149850a2b2a082ca791ce502ee072892f017200541ea8c6908fe02dc071861f01762f3c11c86150c12248a05dc0e501760a141a240bb81ca479c072892f0c2a005463480b300da434c05a9277010e038c08288130a0202ea082c0b50172135c0a480ff07aa140405b840322c217a44fa8e59020a23ea0a4d1570ed2493a072c0e5004a02fc21a40e58292021c07283470c12134c32683a081cb039456783c109a700540728149079e42843ed44079d1e394c2da8e9287cf2dbc61a8a70878316b421c4149810e05241d9c64d0e5d0e5648384e90ad215fc784841514c228241d98aa8853b27d46cb8e7282931434072c08701ca08e40a4829d068319344f0429d81ca05243858bcf0c2a0ee493d8a4714ca10348a8414981ca021c28089e7002a1404385820f179e0ca43c183cf13ea332c3f5883711320e14251887b22ae218a072c0e51a7e021c072811706820ee40958149072a0c2400a927b148e029c14e908507810e569398916868318549354149883a1dea072c087002a1404072834d068e3e4c1118241065610340a683cf13ea21ac1ca40e5810e135c095811701ca09042d5898b086e18f493e40e5810e134c08b850101ca0d048388015079e187c2018407000e185c2cf862681cb021c28084d709a604ac08b834521a616c4072840324b503961a2860f0c3e182410f81a7071e083c20183d71fde22cc23d8c4511aa0f0205dc89920ce211a043c01501ca02cc7d2892f0292021c61f80bf0176152c1f38ccb19221d9c61c877487cf1c3438c871124961c5a0a4cc3f00fa01fc649881318761c1a072c01501ca2f3c11c870b0c120ca40a486cf009a0f9c3ee83a10e3618f492e43e78a1605260728bcf0c1e08e430a860915560ca4385812b0f06052490c83e70b5a0e8431e819b061615d415282c687cf185454143099fd2496a0a4c0e50e162f3c19487830c1e08e430a8609155600541e7832b09ae053440b840324b615140a490b710263a2c2208d2c82931c2c26b850f179e0054195814d102e183c0a485ad0c5e10ec912925282930f3c66584032332496c2a28c91156e16b427484a7211e22ba072c0e50a9a18a41a68347050a08fc1958615002a0f3c13f826d07ce05244338814829336fc785814908c602d404f83088c5347ac31447dd9b3a0f3c3edc9f51cdd18a600a83cf041e291c40986290b5a307c4338e151d2623a42e691d88c531ff441b882513be225a2a6c0e50a150c261e788130fda30ec3f387dd18ce1f6a171c2ad103d0a761e7829705360b8c14e81af061104162a68c27020915365338b3320b62aba082cc311ad90396072828501ca08bc11f801d020a08bc11f8e9f048200548258a470fe10416072822f047e00740148e9f002a153408290731926029c3ef8a911ab6360a082c0e5048208fc30f84d7020a180c48285b10c5219042e38adb24ca10ea482c6210a1d04160728341002a0904117823f003a3a7c11183cf0c3e041448282970dd1241648387f797b613a2082c61f020a1fda2a6d04b0039039600a83cf0c3e0d341a287630c2a183c304832924fe087c0728a650fe22b8c4978c6901c602d405c86fd0df60ee420e89e90a9a2bc44ea890509f2354a571c20f148d299630a927307711fc61f085ad14ca1fc21f0c8130ffa1fac44c8885108e07d41f040e5868a2b8c4978c690c1e187c30a8609043e02d437d801501c60f3c37e80b501ca24f45788309120a35a43218d6a95e3396455b8e70902f0f3c4ea8ccb1072205c7dd884c95c70d141948ae3051e0f5c13280c508752b8e00a90e1087603149364125824a34aa56dcbbd08f12aae30f892f18d2038c05b89228d0f1a1c0a6486d90da3412545c643195d205685c912910292a0e014814d0a1e291c42b8a65a4320c7a3efc813079e069c61d831f0fbd0f0644b887b106e223443183c10ff9286e8ab90f70059283662585851d662f6c20b8b6693fb312c2b949cd83ba37d246ac13f11a9256e2a28c4892a309fc052493da04a118a49dcb571e9a2d3a3fbc1710c2d1fbe4b48bb71532319c51f47ed8fda1fbc3fb924b0fe924be60d8071008e0d32491d18d058123de0bb8070918b2c5c7948b1c915f10bc59b486f94ca283459e8c67127921ae6c58dc690c34194578458b8b16256a42eca2714fe2e4c62b89508b17162c5194849967e2d8a40fc413082a24ea39ecb6108222cf2390c413082a2c922c5ca8b175511fe31b863b000e350c23f457391e22e0c5468ce1146912f656d8a3c87af1684147438f98c628f2186ca05061a27da1c5cbc1160106068aa8fab05e105e60bc85111e420d2a0bec88b082a21ba092c4411d11) (ReplayFast.packedGroup 6 0x142472d8329080e3a2420a8b6e814f01b408f83fb21520f9c00a83cf080a00ac11b85af014e0e5405d8341000e45f411c8bcf0c122aac38585af2152142c4f0863d250206fc22782ad07ae04945bf8105033613f444442ad960a2c445738b13203a2bfa0cdcfdf174a2e9c28e8b90820b2d7c2e98b6281770054036840507f642a408f834107ce08dc2d780a722fa1c2c07f8395079e001c11c8bcf0c122aac153802b0176278431e819b250209cc15c81bf089e04141fd83cf07ae0e2c15684150eee393c3b685b6855b44fc2ed893a81770e5427686b9089602ea053c06d06820fec1f3840500560a8c1858015079e01b408f82370b5e42a41ca80a704460a1450680ab0b1621744a184fb0249029e1e790a9069a0d1485d8317014e109c31440a7879e029c15681bf089d109e2138e8d1d123a1c727831f09fe16d427e8b58861701b408f834107ce005411b85af0b8e0f3c003830a884f10545308413103e30d459443e78b5a2ec44f340a7879e29e41f38e8d1cae029c0558fcf08d211344944237802a0f3c4fa85b11b2e08dc7b985111b3a3a4a1f3c9d5079e29e405380ab1e2e3a3420b8aea87ab42ec433411f80da047c12fcc431485047e08f84970b5a10ea08fc06d07f642a42028341002a0f3c4fa825f023d0d06041840314850ca65468a3507ce2572132cb4b0c95097e225844f09322922123c58505c502ae5878b1313fe34cc54f40a795ea2be454e8d3313f101b603680a701561b3c11c82470b860f545e783290c12183c30a90690cc902ae03680a7047244f45e783290d9e02ac1a08265097a109c22e8015179e1c2c12f8c1f065208e41e784e909a60a2c10682a5018203142a386551c2e2e6c73944e9983e005474984d302d60a2c13c9129217227ca269d18f04b1132e20a830c88bb029c5e780ab04ca183c3179224884f16b4055430d920e1db4274426580da029c11c80ab179e0ca438586cf04ca278431e83d5054a02dc06080c523721a8a132c01500da029c11c913d0e162f3c05583410b5a0cac194861502ee05bc07f82a706ca10ec06280b904ca46e4276825f08560f3c0a98d830342117421389ef0619109e12f8c1f08560f3c21383d688bb34a46b68c310a49109e213873d0b9a2122213c25f01750f5e69784411d190d062838340861718bc623425f920e043c4ea8bcb09d102ae03680a7047244f45e7860f015648943678dd914de455c00a857313ea1c2c07f83cf13ce097c1c78e730e0e421a12fc9f50b9102ae05580a700da08e489e8015079e10ac4f389f501ca16c45e783290c12183c30a870b04721b3c0a9861f0666164412f830b1c4d097e213825f07ae248a12fc63d04be05dc2b2430b854e0c2c2ba82a51ada393c01d820704561acc28a8f490cda335436a8e3d04e234a2213c2c907af1c0c1eb43d5a2f20b0a055c0a700da08e489e8bcf065200541e786cf015612f408f801513e9047e284902d0a8a43ac74840ab80da029c11c913d002a0f3c4fa842b13ce02ac072c4cb09a62d92055ce991e4a3842053c06d002a1b3c08f80a70b5e090451489f5068a29bc18b87d50f0e30d43a640a780da029c072801507aa06dc28383410446109c4a180ab161e2c4452b8931204e2c4a055c907183e0f3c5188921240e2a2469b84f101563a4a213c7f7189616142c088c5082a15a45b341b7802a06da1eac5ad002a01b405389f507aa03944fa89e7084e088c6258bbb16dd109e1a6834501fe0c5c3838308823f005408f85af13ea06c62d58d970c8d047e03680a7023e06c400a89070c9214cc5ec42e3951a2ebc56990a3175106c600a811f120e0f5208fc06d014e039400a811f036206dc1a08223141906de6cb89f50c8d06c603680a701ca00542d689f513ce132c7d3834d068a03fc18b90310611047e03680a701ca13b428389e709961dcc2a540e58a060392087d0b5076e0eec4eb40e5824634fa053c01508ba16bc2d680a7120e189c22e85af014e162c00a85ad183e0f3c2a68426814f117403686cf002a029c2d68c1f079e03944ea8a79021e088c171410f999e187c1a68345036e38ac08786150c120ca450d821f11e6405c72b40e580da1b3c0d8801508ba029c2d6811f044608bc072411f869a0d1407f810f062e0ca450d811f0e0f105481846cf847e30a2313cb0f186e2c422a6d0f30a99109e1e7861f068a18543078609043e1532072c4bd01c9092e8e48a791d2903965ed84e901c9047e1258427123a40fc8ef40a788ba16bc0d88015079e029c11190f30b5a307c1ca811f0b162174252886e823f047c171cc4b1189047e2c08bdb0ad62e642508b42814f11742d781b1085600541e7806d0c3e0d341a2811f0c2a183c30480a7043e189c2d68c1f072a0ab417186298b161536253885c85c7153417184a704950ab660f8a79036e38ac72b82ad1ae90b8e17184fb0a9b15344ab42e39c5235c472982e31d11189e22e83450c1e16bc30f862f20990e561ca89d48a9b128c390876d166902ee05d857f15da3ca449d8c55164d152e8448b6e87ab2a3451a8bad06420f5225eca1b22ae008489d447f97b630545d9445d802a11fc12089e7036208fc117822300da27d43f78e9908ba0d1c0878a1b13fa12f222ec9f5062e0cac22e830889a7104420a8b408997104c20a8b2c88ff0d14194831700da)) (q (ReplayFast.packedGroup 6 0x23e068808e8437031410d41b7a4ea2a543e583fd08c1048e25c812324ad057e09381c882371894150811b043d05260f48e9c828f0c3c052412981c60b22091c6fb1279045e3288ad68227469c2e98ab6815313dc804404f809e0af200ec245068a08cc00e406da51608d2029c4f11dcd00260948053002a187c0368009064e18941308fb50152051c7d28fc507a6046c1a4406d8252014c00483270c4a0d72029c15f0726014c00483270c463b548f0837d022606da029c0090442045c029814902be188c19383930b5e01b400a861f0dc20dc41b6822f02de3e944a88c5b0d7e2fcc204919e80a70024110811700a6057a08bc15f0c460c9c1c98117024643b4136837c80a7188c1c9814900a508860af91b70011057e004920f0b6102ee260845b089e06fc23d409984d608b4038406d81760264094801500da0c9c9078ed523c2292c07f81130446092c31181b6829309b452540bb813204a489b8008813304a403680bb0c4616bc04c8637064e187c12f823902be08bc11f88a3222e43dc26081491a7902ee05d812900da0884907801502be088c12342218246099205dc0bb04ca2b3c21c40bb81320054094806d04ca045c0af826d0972088406081372056485c231405380da0c9c0298370813302ec094806d013216bc31183270482445c0af822304da28341b68ded1951090614e837c817704a403680990c4609941938117024643b4136815e8133057c1208223055a02ec04c8413168a3efc5a3409981320a5a171c0e520f10ab623f80ba8497092c171429d8c460c9c0299058848f091c6028bdb05c50a5e8098b0284cb04a412fcee500d9092e12585830be615a42668b6a821f043c5d6424b97b6301211cc4610812496a0abcce51b32340c0ab8dba83e30c7c0f8422d8d320db2115c54509b10886110902b06d607a43808e9c84433e0c7a5846280df01bc06341b784da43b20afca4b001105262059160825715a42cb412986f20022092c9db13d9047e8318abc820b3fa493a40bb975a2d045d48fa91705026658f85db16350026004806d072606da004c5ab0011022e2a180c6801301b41c985b100da0a3400440818b9a2d1a004c0090116020411c80990696071c0e4809721b902660458239001202040368129138e10aa045c009010201b41c88393002a0a24141808b038e0d2c0e4805121b9022e30f833f02520e341ff83fd21f6168c28690a1079e396c4fa840721b6259a004c081002a01b40048239054e17742c8839306660a2413b91fd079e279c4fa80e51a52389c71e8e65185608141678dd480130204004808b002a1774036839107260a0c30f834b0c2a183c304821f13ea0f3c0e3859b029202ec04c90d30806143462940bb93ea279c1e780e50255022e040806d002a0e4c13b8343079e02ec4fa8297237a167c110408180da0e441c9801505120a0c045811f024a480404084d1229645740828d83034208ac4fa83cf09da0d2c86e80511876239476988b4810341cc0408425218d04ae6d78d2902c23842092c06d07260e44286808a823f022c0368283002a0e4c1c8833f0a1a0f3c4fa82970b32167c88e408b80da0a0c144801507260e4409292090115046e06292348117022c4fa811e8117279c4fa83cf0696185418b832b010204ac10685c50592180404d80c121ba052c850811b19d2022a095c9e713ea057c1b28d82824b0024092802b086a12542af4125802a0f3c036839307220a0c19f812513ea0a5c3b1812b0c3e2422040c081041a02ea115c8971132112480d4179912e173444c412593ce08b4850824a8117223420a8870801301b41c985b100da0a342c8806d072600541c88289050609dc12f81791b3a144417e865306660f3c4f380090356311c4fa8e3f1cd238a4695808b1ae211d40924009879e27d471f8e691c2a38a469582cf040a00d412986bd1e92002428a866b1ae208ac8f4915f054e36c40ad8efb0d1237420bcc2652406490c8fe817884cb194c1e78265244a27d414b42658a1e0f3c1f080bb13ea3c841a58851041e48fa0bcc0bb02f1097e036839304b32ec4577424b879e27d40924237909648c4427422d959e0e3205ed0cf04b102ee05e80bf0175057e1c785730eee0c2208fc42b13ce0f3c072811b8a1a4284744410f951a0a544ae4105a00a40dc66987a2814f2a2c648406d814e0414326806d24f904160368c1f002a0f3c14e406d80da04141a38129179e0d142d58bd10d0e00541e785ad050a09b4850850d22520f3c4fa815f10490416036810f020a097a05dc5e90175043e08d909b217504162d6832b002a0f3c036814d07f616842cd90a92142143489483cf13ea28f48f88a3e814f01b4053825e817702041e787d50e9a1e1c3ec89f517d502ae6338a38814f029c036802b023e041472d80bb002a0f3c11b841f0156047c053806d046e02ec116840d021e00541e78e7314f2066c2c284c904460f5211bc06d014e00ac08f81051cb602ec00a83cf046e16bc12580ab8b16217425380aa8497043c00a83cf1cd610140368341023e02ec854810f002a0f3c35c844b04ca1054125426584ca066e7a88f54821f02ec00a89f50b5e043c206830c821f005403689f513aa16bc48380bb2152132c08741058472453a05dc0a70b5601b400a811f079e16b44f389f506820fec37f90a9205a) (ReplayFast.packedGroup 6 0x22940d58cbd1c6e0d3c12c865308ce3a8406a87bf1ace032c046811b0cf60dcc72440d59c46498c0ec403f8b6200b4104803e817742ac8a340a782920884771836a80cb46a409690cd0edd016628785ad041200b4287803f8876031406183d3069900b605d803f04c216c4311827904e609b402c8137005a142c1d0863d03e20b2482380ed148d00b6130840704b609842d8803f04f2016409b8115024e00b431186190a8a07c460f86e906d20d7c0538cca80b309e41308059235210e202cc5b10c3210e41b48104807f09842d886230c32096c139826d23fa00fc09891ad009a3a7c12b812c807f09cc13691fd04f20a9c13080590a16219c7058da924c6388c6918e5f0fca1fa401f80d500ca19cc794405984da09e412d81a702be01620d3c26104e609b48fe83790b62188c30c825b084a3a7c12b802c8177069c104826104f202ec2858867057a10ac73b8c2103e22b841e18992834f09842d886230176142c1d0863d07fd041664981f08177041405d413783e248dc64941058c3a09842d886230c2a46d205dc2610b6209e405d85c7020a04dc0ea81a70f9507560a4889b148e07c209bc1a715290416130861d0b62188c0828257183e097412d829f0a8a04dc07f8127005a2ef43748a45042904de30e85b10b8e3e54232410584c216c4311827304f218742e38257026e04140d3c62f1f1904de311854503aa069c5de843b087242543748369018646a468d886d06be04dc1ed8a6a8177097412d829f04c216c4311861d049e274c194862f04ae00b48d0841d017603fc60f86230c3a15142fe8617062e0b54460847304550b5620e8ada84af0cbc76c424f84c20de421c422b867208564cc89ad073d082606782150b5e082412542158b5e0dfc28788510b561792104c0cf04120dfc2d583fc841316bc28783d704b1016602c8dd283b3459c3fe41d78c0e076209bcf330899033e06781d7026e0d0406741d786fe483209bd043019f08541bf83d90a1e214406781ab03ae0f342d885910c4a0984013813718d20e3c7da832f0392451c093807106260a1432e413786fe382c1048e371a4604dc069830f204209a4724848105a908260e781cd1b9603d46f94137869e0df42e740cf842a2144287837f07b20d3c09b8c691ace08ac1e58e0b019a16c42c8862504c2009c71b80cf054e0c3c72f82cf04ad033e1bf83d9069e0a7c72482091f3a1b4406790448457214428781d783ae16c209bc21510a2143c2d8837f197a0d3c3128261004e075c1e681371c92126c175830f01f2173a09bc1d7079a0dfc1308e371a460d3c26d8f490cd6382c8f48da90606196c09b812d224e013411541d786fe098471b8625004e16441ec834f1cde3cec1f485f701ea0c3c81086c11be6075c724421586fe0d0c091419f8fd2174c3f2412386fe188c2d6864f1dc2186428583d507960f3422483090246230477680c706962f540cf41d58a8a307c53c91c91d09067e1bf862306e20cbc2d68c1f1dc2142c3278eed08b606ac013861907b2067c2e3854517fe08540ea889b049e42dc8d38ab70ba632ba127cd251cf2383464883e082470dfc3278bd506fe112431183d5079a18642d6834b06e20cbc18b8ee10a16048c799854507b2109c189828b089a03fc800812d005e093c19c89ac849f07546928e0d1ad23244127445b80e23654595444d8a8a324c85b8d251c1a37d43418daa889309cc213c37f11a10f561bf83d4858b278c7f082c4881724447cb44098a723f2a203c6b9177a10e4202844a87ff2ef484a8476846708cc27543938c460e4a1fec5d50b5e0f9e6cb8f1e87c300dc12743d7847e3e2c93490fe84630fec11843d58c9e0fb2131c62504c50e5647c810916dd0e4e3268ed087231dcc8d185b8833f2b5c0cf85c6871f196c0e4438ba3523872011c07d0032008c03f875f049a1c721bec65b246d0d2e07c8ed70295048e1a5812286f346a4839436f88123aaa1aec4f71dd50d36857902a8697184488f80f512790d061e68340869309a41a2c4950ac5085683991b104290d0e328920d06560d0613484952231067e25c832b13a602ec49e841d033d0cfe2808ee086570f341f643098c4618640ecc6110c2a43620a4c0f502920c2205dca910972274c08a802d08b602ec22781d908f10ca611f90bf084a049c1fb4303865e03b4181430d89f63b2a15ec009057a2bb41228569061a21842c0903d065224ac82e89288653089c17f8984861b400c39042bd801228343b982bc848b15f4593841704890c2e2828ee0857b266411382bd12c90c2625c893c860709847da42bd92be400c4aa42639f6a03b487641458c4a4334874836f04c605120afc09b1ba5025e04b815e84af095c18141218c6e187425c91571fe6048491e42ad98962662013c027065a096c876429d86a63dea14dc03b019a1b1a14bcf3107d9076623a8fea83ab07544e68db883ab07540ec8dcc8407036c101426b9de642f2132c11920c1097e913826682db05b46ee81c28497143484f424785121752045c4b9011506de28181b6831b063414d424588262bd2120c85f10d21044427423790b208da0edc35503b508fe25d9218801b00341388f5302e1084e004821284730f1c8ac42358c7a1e4a119c1d51ef1076e16d81da8117310c2a0808a845f17ec0e2422d85a64262110cd5b24cd))) (q (q (ReplayFast.packedGroup 6 0x1ec47168e3509064792031c1ab0d5e38cc0018dfd0686184c30482ed019202d46448c8b01c6037c7178d55007a11bc35083210cfa19fc340852b0cce14c40318e3b032638c41ed82d103fe07ec1838153093e03e4189835a869738bc6fe8e3107d222fa1a2c1af0df637821a1c1d1039e38c41a0c0f71b810b560d982d4865f3224645815301f21562194c51306510c8600186090c2a02dc64482a705560c82194cc4d1c690c8611c8e2c8623344c1768fb685c7120c71a42d585c63682166c52d1c750b268dd8de0857b378422f8e3484230ec41ed8dbd07d21e22047cdfd0592344a001c003017232246458a410d71000e0018e390aaa37f2001ce390006023c71a84030422355406f80e11a2638bc16982d51c761bcc2498f2d08e20c82108ce390006023c71a82ed042219ec3408f2d0a620b5471780e31bfa344c8a982bd02c23682108ce390006023c71a840301660c4468980e31c5e37f416982cd1c7638b424984671d8635fc6c78e1b1b4229541088ea4862302b417680c91bfa0c446d0816103661ad48a94311890a0bb406480b9057a19d429884a908de0c4215ec06105da02d41979152811f121417680b5011e1bcc3788f2d07e63e641948e2f01c2038c6aa8dfd1a2611ac6c782bd22a50cbe0a9865b0ab10ca61688e31065235541978331a3ea38ca197cc4d0d42144c28c81ab22c63782194c2ed01be344c6fe8ebf23d2054c2ac86b71b410c860348e32811f0bb406484a908d611a46aa8e3301c238bc1698320800738e4176808f1aaa037c0708d131c5e000c25782d51c7638d48cb80d51c65000e689805b1bfa121417680c90dde000c33081530ab203d46f0400380b61bcc3778f2d0dba000c03342d585da12bc16a408f811e37f2190d1971c75023e03a8e39090a0bb405b83210dba016c0008d1301c638bc1b28e35011e0a9c15782ab1c3622ec716432185da032437784a908d60c5e1b28e3485db02e41768e37087e0c42189c05d1b810bb629680b91c760bb4188cfd51c650bb61888e39090e03242208d1301c6037c7178d551bfa17bc23782ed0aaa4232188c487019202e405a86af06ca38cc71a8435088201ec23480291a26038c06f8c731bfa38bc6aa8dc105da0b4c02e81cf1ff50c266f08c771b810c0e05c846708d6407c71a42ed9afe0a1470d411b823638b2175c6af1c650b8e0d581af1bc203bc6c842d59b0238ea15bcd131bfa02d415b42c982a615640b090071b410ade0a9855902c20ada15ec1530ab20ade32d8da084d737f4689855902c21a246d0425d8ad60e4212dc5ad16ad095e15080c521dd095631190ac847b08f4173826a847b47f4176874884070edc5e141478ade165a052c4450d1500362e1860d0c06182c3078637047a080c0068007104e0b24145828902e100363078603028e02947e283cf001a0a247a340aba48e01fc11e91fd0156067485e8459062102ae0559247151e03bc7778f5d217909367ae8ef0810f021c54942159efa2a3a055c23d2445021e10a808715b20edc12f88f5010e1c8c56c40878156365c04340ab87ce4904055422b8106158a055c96317662a4c055825512c62a4c115824d1daa272c18d833901fe070c0c48d9f17650956549822b049a3b544e5831b061e40e489a81890755093610a824d04ce2a4a127c37f17a9093607f91330f9a09345c4863704110936115851f038508ae5498bb3049a258c14a8d9704560dfc60f8e4c849b23d41f3800913962a4c18d822b06723e8c08182232286224a115cbb5049a272c148822a849b0ddc8988211056e43c41f4422b9766173454988f506361c145b5822b1126438c043c0870c8908ae47a8bb30b9a040c110cf2f0b75085600489ca8407186c21b863b0c2d07c61fa846d181e41b404641db89ae36220ecc03f212a10e4014814d0841020e1458c430105064e1798c408107020c1cb830f062612540c9826883ab12940ae419383d607940f483ed24a218f40e280a30d5e11da041c3970106124413481eb03d217541cd90c303260184284818483270a2c1ec81ab072e020c2488269039607ac0f281e90baa09cc0a981d919e2064c67a8cfd19f23c540ed86ac8327075478a8d07032634020ecc083092209a40f483d903d607941398153035609fc6878d0b19da33dc1018cfe83ab1aac7a180eb032a069e289854480df09a403741658a0e427a0b1c1eb1805057e326910e82bb2c840af815d1d822c2a0aec64d02be158452e815d140a0c840af85071dba21520afc5af1626057c50283bb154a00544cd816317c624da0b1c15f140a0eec0b1415f82be29720b1c3b11a8e2a920afc15d16163cfc552864f0706417a0aec15d02b22be20aec0091336445c1e1885482b30e1c1c94149954e0edc52f414381ce050a09bc2cf1a7102ee05d81c8824f3484692851919f5046e1088009049904563288286820b0cc421a40d5890611a431a40a799d20594053815902c633aa053c16502ba338a02cc345237d00fe21d843901724642017c38b087100b60168209069e016401f85910c4a16b401388511c6e256c65e81d701aa0c0c89381ab014e3ddc0998c09208e39dc0178e231ace0b8c2338105228e348a082c255019645ac35e40a793e2029c7fb40d58b5a21444ad8da9152a229491985ad10a2256c31280271b52348c01985ad152a) (ReplayFast.packedGroup 6 0x38c424a8bf70d6e03dc1b38119087a1ba407e88aa815f37f403f803d0356019c2a88003000211bc04686770cfa163c29581fd015e074c0e88e391c6212543d88f910da638d439f84548163019c01e81ab0aa2000c05b808d016219f205bc46d062d02c629591c11bf902968a980cb0db100c606d80030062454c33686711f3214ac0468c112302119c15e403b81da011c0b5803a80e7125465b81e51c6a02dc2a340679bfa01cc05280f300cd02960528e33012b000423391b908de3552033c0a51c6602c407880030002473468980a51c6600dc06980670cda146c27680ff1dce106a039c00101e247346898073014a38cc00181ab012a1b6c6aa4095812a06ac000804d037e378403b81cd02ba23dc06d8003000232246458d1300b600dc88a8f410cd619c41ec852b03fa127c2c982cb05f638bc18a82bf1f2901ce07880730a1103ce07880a5012a38ca078c07301e240b471b40f181e216b435c40f19c7238dc6fe80a51c660d9471a80f11a26110c8e48513210103c6039886702d613846e040eb82ee3652052c05500e63224645866f014a02cc84a85712162188481691b280cb03cc07883fb1912322c03240b3801245a2052c07300aa0fec216866f18ba029403980550cde161c1fd8c89191642c42cf8438814b01cc02a866f07f6339c21680ab0166378403b8467000604cc0758e37232e38ec052816b051637f42d786a71b8238bc8688e3900ba0b4c0c840a58462386c71b83fb08ce344c01a86a71c7212142a980a481d701cc0d580b31bc2000c00086af239a05bc71c8d131b8237f406986e7018319e433880d300060ed470d40b380e6023e02a866f00fe03bc4c583fb085a170404781bf0b5645fa047c0550cde0fec21685c100123b1a039c003011e38dc0608dc1019201cc05981851099038e27080e2816702cc1fd808f1c6e154c071c6a71c7102ce0398d13011e38dc71980b30006037e88a86750a62035418b4073811e38dc0608dc1019201746fe80db0aae073c3cc80e31c66037c201823f00e638d2071c08f1c6e03046e080c91bfa155c3cc81cf01b601741fd80df851612ac7178e3b095e121c169866881930174000843f088a38cc68984d5050a0a2c8cb845b1c3638bc71d811d1bfa037424382d30bde155c0e78a2b1aaa0f2423384711a7601ec71a40c1811e38dc00080c1087e11147198d1309aa05ac22d40c1811e38dc0648e390aa6000c426811d06ca0302064c6af0f963aea060ce351c7225dc57e8f5b225d02d64cf84788167155c6fe40b187ea0c5a04ac00108824734689408f89ae38cc2618003000247341b28d131c6a110401b911508d20fd464f866c8007000c6fe40659d6e10e2001c1530002000c68980651b8205548888da080cb054c07a80031a26054c0008065011d0246000808fa28a36840008de1035a306c6348e1b1aaa0a2c71786590b4a38c2032c1530006344c023800100e1000e0a9806102c215646d080ed000605340a58263231d018e237852e800701840b38e37011e38e40b08da10ab203b40698153000635540188063064e076c71980f51bc206bc0f8831680c701840b08da104ea156201dc0090265000e030808f02c236842ac80d300b6054c001820f03c237840f38e310182013471c81d301da0cb4193812d035600ec71682d70a760e9403b81970d4a3f3201dc2bb053d000e3098609065d000605980b5000618246fe80011aaa037c6898095035600ec0a9816104d63684193804d00c900ee0008d5501be344c02d80e11c5e018c71c8dfd03a61554058848500060bb406480b51f6e19ac33886750a5614c45ff82010bce378417d86608003018c71c8dfd0aaa121417680c900ea03ac25486f10dde1bd47cc852b01c610a40468001007600c436e8e1b1a2609f471782f90121038e0718da11bfa02c405a81ab035e0b22075c46f060638ca071c0631c7237f42aa848505da032401c81b301c638cc181906f011902c603180030c2a118c001809503562cec0588e30812b37f404a8d5500c638e424282ed0192155419880e388de41bc35040b180c638e432186fd1c7502560318e39090a000c17680df01c2344c7178dfd00b6025407b8e3107b610a410886a8812b018c71c8dfd0aaa037c0648dc10ab247043568f2d0621018e00182ed019237f41a186af1c66025468982b7222a00dc335866d0ce202c47cc852b01f2378403186a11e8207f46aa855101c23af4717851307b6065471880eb0681018e83f80e31aaa37f407c8de1035a3684026800301e21abc7198095056e344c88a866b0b1e018c0598513189a38d420190d3230e04b427287ca81f31abc7198095056e344c88a866b0b1e018c00180b501f6068c77e832881c71abc7198095056e344c88a866b0b1e018c6fe8003016a06bc16a8de11c6a03ec0d180b78a26313204ac0631bfa000c05a80df1aaa0d143578e3301be355403180031bfa0d0c35086770162025407b8b3b20fe37049028de0812b038c03182ed0695018e031809501be071204ac0631bc206ac3578e33000637f41a182ed0192344c15b9115006e1b6c33586711e823554058852b01c207f4717855107b63af4718851301ee06540758dc080c706ac3578e33000637f41a186090c2a032405b8c8900c6344c15b805b222a1b6c7968d5501c2024c04a8e2f0472)) (q (ReplayFast.packedGroup 6 0xc671c801d0d5e125421a840500621ae42d68495086a101400e86af07461422009c01d0026368201cc28b1c5d004e0d9801280630e8c018401380e638bc0338d13002600e402b801d1b42018c0748de101ce3704001858d0102177c15382ab02350206689805700fe3224645844507f619e471b843901ea2fdc2688e4480e709fc01c4067850a00e60338e1b003a368403180e91bc201fc0738dc10026034401c800300020a2c6ca8e2f02e60abc0c58e371bfa19fc2ab86c32336199c05681d31c620c1471c86d30109019e689801d1b42034401c800300cd018e1b280631c6e004c068801d1b4200e40018e3508d6023433d86810b3a14c408680731a26020427d8eb10516465c71780858bde38ea040c01d1b4200e471b8e3508d6034404686810a62120c27784a880e71114052406381a200746d080390006018c689806786ca38d46038c1080cb12840ea4063802637f40008d9502e637040e7801d1b42000c3578e3906ca155471a846b1b19004e00e8da1007202140018e330db61a84689867b0cee16747b6858f002610fc71b80630a5a0d94086810b1c7638d423c84c3098a181401885b3063e05cc6fe8dc10bf209ba009ce330d4219dc2c7800308de00746d080850026130c01883651c6a11e46268ae5119214d40e080731c71018e00e8da101ce03a418440138d4219ec2ce80d10072018c009810c8097036428b40479c5e38ec2f7815c806300c41fd8047009610c42d59094808f00c41fd83651c6a011c68980d7003a368401985510006019475886850de5019601883fb06ca38d402384ab1c76425421a849500ca019c21585a90101019e6c291c680cb0fec0288ccc808f119c235842d00a2355201ec01d1b42000c0f481e51b8237f46f081ad238100c62a880031c6600c4023803d0396030c7198551003a3684001800106ca10d471a801f00f6120c23480711bfa05cc06d8d8d1b82355402e89a50356470434a86ab0d620fcc2988605095a17443318e3a808f00c47198551000637f401e801d06ca011c6e08c7702e60242023ce331c6a11a4241807b01b6154400e8da10006000402e81cf1b1a355403e89a50356470434a86ab0d620b2c1f98531018e181425684970ba238ea01ec0df1a2500ee88a835301a900c600e8da11c66010471b84c7087e00c46e080e71bfa157c0e784950d3e06b46f081e5007500c67198e37087e00746d084c70082157c24a81e90062070c01dc54f0a26149c3768e348063157c6fe8e331c6e10fc00e8da1098e00c40c388cb003a368400081b3035a35546f08045014244ac05a4031803a368400180f50fc206b46f0401d8002019c018803d00ca38cc00e8dc101da02540238ea31a2602bc01d8d55090a120c03e804d2002461c71c8e35025e100c1bd80bc808f1f2c2af81e907a1007600e8067007a157c24a86c8803b0194719803d1c6e10fc09c8065007a00c40338c89191602c46f0801d1a26011c00481350772181c30a855f092a46fa00ecdfd00ca38cc01e8e370062019c2a880030002018401b81850ce214ac8c08d5500fa013480091b9025e04b411f8ddb003902c60588e39007a138471b40b1806239fa01bc0372325019602a803d1c6e00041fd80651a2601c40b580e31b8101960588d5500ca0fec057846b1d6a38d2057c003007a38dc22291530cea14c4338852b019600c40338551095212142418e391c6a3bf40578de0816300f471b80030166344c06b8445053a02c2059c03107f60154032807d000200f471b80671912322c03880b302d6157c87a84d51b821aec0648df72166279a058c031000246e401e8e3700ce154406b8445011d00f618b8001006247346898483007638cc26b8065016500ee01880670aa2000c04a911506a618d2018c0670aa2000c00081ab006235540df8dfd1bc2073401e8e3301b607f43568f2d222a344c01d91cd1c6d00ee03380311aaa02c4001803d1c6637f40df8de1039a15440d580db03fa1ac429884ed087e00ec05b8ec5095211a471a403b800600f471980311aaa37f40df8de1039a019c2a881ab01b607f43568f2d222a344c3558f430a261f2c8ad803b1b8102de241848f1c6902c6001803d1c6600c46aa8dfd037e37840e680670aa206ac06d81fd0d5a3cb488a8d130d6214c43558f4308ce02c471b855f18a610fc25484871c760bcc6198e311c5a0e940cb85131d8502c6001803d1c6600c46aa8dfd037e37840e680670aa206ac06d81fd0d5a3cb488a8d130002473201ec0311aaa0134033800107f600f468980eb0abe01c435d811d0b5619ba01ec0311aaa37f40df8de1039a019c2a880030356036c0fe86ad1e5a00f47db408f88ce11c417184a8807b00c46aa8dfd037e37840e680670aa2000c0d580db03fa14ac2228e3709ae0302018c06703561544042803d1c66023c6898dfd006202c4222863d07f638dc26b91c7221900c6065800322a600c43388e390a5647e2058c6af0ac5023e01e8e33000202140e28055011e0474038403d807a03346fe403d807a38dc0d580030002473436d8d12807b10346448c8b09da02c46e0803d016e344c01d816b24f6075c1dc40b79bc2019c2a880030886454c338852b015f46046fe403d9bfa01fc0588dc101da00f40d580670aa2000c6448c8b015e119c046867d0a5607f40e981d11c72) (ReplayFast.packedGroup 6 0x2eec801887c81bf03ac0748ee1213e037c50c90030015037e84f80e301d6039c770810701be2072075c0e901ce15dc7708a17020e038c41040e98c9e0e8430380ff08c9039e32783a101fe181c2328ee10c9e0e8430480ff068e25c4770864f074218241a3896f177616bc4ba40e38c9e3b841cd917321bd037e0838ee12006208c655839a81ab26d4883887a81a700244e840d184ce018a066c00900f9032e0838f0c8037129480a80d10196006c1c289bb0f5e03345a840d1803640541c28b8c8197405400d80d10c4214e406585ed06ba0e1443b40cb9e7e0e14561401b81a2032c0d585390aa2455c87b86490c8a26ec1d883b70b9a02a406985ad0972187431b8179147a2b7409083811fe6006c0a2925481a702a429c86450b9a26ec06987d3006e2dba069c5ad01a33cfc0689003010e14e432289bb0b9a28dc0548ad50616223a068d0030f9214e432289bb0336033605480368197032c2d6855104b1032e253900315d1032600489a681832e6c5cc40b5906e16b44188835016a400c03140bd8c460e1c2d7802d0c720e8205ac0b5017a20ba05ac0c10012012c0578837016a089c66b858501fe103420a882d0a020fda05ac0b5106d0306057882b094620d205ec5af106d02ee2e58146816f0e1c004802c816b02d42e285ad07fd02d63fd85ad1a6a1fe2059c5af011902c61ee8fa305ee088c47382c2815f214c42b80af0c9e0e64475815c815f20e40ae85cd0c8e0edc414408587763f441ef8301010902b631b824c814b11f412440a188fa0f5a04cc1e317fd01260248098813f439c47d4035806a3d9204ac1071f8d024601a9125026d023e2e68fc3161902360468a9f002a265452b831b0672023454f8015132a023c4ff8b1501222bcc3cd8107109e445c01b8b0481232c540488637011e27fc0468a9f002a1e74185833f0245024604789ff011a2a7c57f80910a8a0cfc58a4091962a023c4ff808d153e00543ce830b067e0e0c5828537198600b2047c091011e14cc58a808d153e00544ca83190a722c145ec8edd109d02460478b15011a2a7c1d88539160a0e642ea408f97d2295a046c009132a295c18d872321fa099c80888cc810b0c6466e8c8d0cbe0d5c24681d3190501f64df85af00fa26e44db8d35137902065dd800a80fb16b44df40738992002a031ca870b5e2a1c2d6806280cf13b4264406394fe2a1469a8a8080bb0f0c005405b876e2b7a02bd1a90a0622a2028c7fd1206041c4a3404f888e16e2026c7a911c9012e401880f0096129c404404b90220134280804b101616b4406804f0c0e470c1dc404f90220134280864d0b5a1dfc3ff880d101e3b6c699880080970134408804b101d01364088803009a202c5dd8804809b201440184f10b52101c86088068097193428080470b522032023c55d19390116402865f10310106004899c807b24641db89268077173412e4039841e053a01bc539096613bc7cf8ee70c8a19240e880db090e0b7c75c84e6806731a405d40318c36090a00ec3b12085004e02680ef037e04b2005cb5d0016004c558400b87b200740058b56803b16b45ae401396b6193c12d8399223500462b785db2459002e5ad8ab1214629a2001c337055900066fe80131aaa0044719800b0aaa14cc000805d00b637046898c6902e6157c14591971c5e38ec2f787ba8003002c2aa80db06ca38d424481d300f600746d0800300021a540d581ad1bc200447198365001614cc7ea80c30df100060088e33232e38ec1698e2f0596004c6aa80111c6601440008c8919160b7c16c8e311c5a308c15c84751ece0c52008c0131aaa002c2aa80db06ca38d424481d300f6000c234803b1a2631a4008843f1c6e05cc1458dc11c5e017411682cc8023103406d84a90dea14ac0fe81ab1349002e1b28e350016122c166400b806238e402b80111c76011c71881d1006238dc71c83651c6a01ec00e8da10002002c689803301a6464c01b867105ae14ac3ad85570079002e0238e31009e002c02282d10071002e0188e371c720d9471a801d1b4201740058dc10d5e38cc26384690081011671c80111c7612640238e3103a20d9471a807b003a368400083250cce004c6aa807d008a012c0d581ad013e378415381e5018e0b9c1058e2e809707441b28e3500f6164c3548003009600e201bc05b1e06464a008c0111c661abc71c4011808e38c416f81d1006238dc1b28e3500f600746d0840d098e00dc689801100c60fdc3cb404186ca38d41fa801d1b420104001841b0dbe1b942c7829308a6043428981ab035a3d6c6f04063881a018a008c3651c6a01ec0188e37008e38c40e882df006e344c206801100c738c40188e371c72007414583f71c5e0fa435c83db0b5a47ca008c3651c6a01ec0188e37008e38c40e882df006e344c008804f81b200e2008c3651c6a01ec0e882df006e344c1fa801d1b42131c02080031f023fe4419859d0dc61f3c354841b08ce11b46aa80450e06353c0d582a700961a4c717801118460a64716403780b6110c0698f03006d011e0188e371c720d9471a801d1b42000c000801301b6155c6aa807d0da638ec0238d13006600ec222919311b238cc33586750bde014436285311c5e023c0518c23009e0a9c7168e1b040e0a62023c28b0062004c6aa8e3900ae000403e86d3008d015e71b843f05d5)))) (q (q (q (ReplayFast.packedGroup 6 0x1e03c802b000e01d40dc874280eb01e4015874b00f2001c015807700ea022438481ef00f5022603c802b0216445c39b85ad1a661f2203dc103036901e603d810b00ea01e415982b501f501ee00482b30eb9001e01980070e4a00ac38f82b30e6100ae0858007024200ac044807b01321d1c08687b8813312940dc872680f702243e88099021603f4003812100f601e44588ca30f8103f632687bc8133001c9304089806604b2015c03300f601e401587910b7a1e52015c10b000e04842e28d9300561d1c39681b90f7100ae9428007800e1f4c07e80078066001c04c838701120264015807700f601d46b28df1037e46dc08c4089813200ac044838700ee01ec03c8df11c8e3e141db8e6c81130264311802b011201ec03c8063022e0ec41c38e47042e38241b683db043a408472e411780ee01ec08d8df10712045c6ef411b80f601e408d8f85070e391a08dc07b1cda0e24709811783f202d204cc02b011201ec03a8079079e026408b87390ec20eec7288d6f0f020bfc73382e1243d045e091809980ee045a015c077013200ac08bc76b1f821d92015c02b0a6602640918c8d0ec1026601585330112002408c8117013104663b5879f0e9d045e0948089022e085c0158cb700ee048c3c082ff07ba40cc1d8870f071209546f5821d2041045e0158cb700ee01e408c81170ed601dc03c83cf0eca0f146f24119805632dc03b8079015a04641e7876107763792056c533219100ae09480790056046c70080ad0ed607e4387811d079e1d841dd8e54823b0e2472540ad823601e401590c9015a0e1c72540ad80f20f3c3b283c51ca9026639d90c90e7100ae01580890c320f1c0568529043e18845de402b8112026415082a3018a00ac21a411b8a7204a204cc07700f237a408d861900123bdc04c411b8252154c3178de6823301e403b8117870e378a04cc4330c81022608b811b01320d8403a807b00f235640448d6f0d323e42044c07b013201d408d80891af204cc08c40898236026408b859b00ea01ec03c80891ab1045e08d8099026601d403d80c506c23e0c6b7849700f601d408e4099822e04d404c823d1d89026608d914d00ea01e45fc81170c3204bc7f183cf01321d24311836e825f01d408d80791abe04cc0974135822e3d7c09a89e3015a04cc08d807700ea352209ac1171eb904ce08b8544825f35743218d56823b35e408cc6431aed045e00481190236171408e819d058a01ec03a823d026a045c6b781331af1045e08c8135022e046c08e8cb7025d04d603b80790efa0ebc4cc412f847a1714055811d033a0b1403d807500f204bc6ba85cd11621f02097c23d00ea04bc2e685391af9047603b807500f20d846a08c331c86352c6a28643023a04ce2e6812f825e1e5208ec77d21921e4208cc12d02320472097c3b70f0104b603b80790ed60ebc004874e82531e3408ec07700f2047208dc07b00f2046c04e8118824701dc03c83ac823b0eb4031411b8f7216f43de4119823201dc03c84a50f2a0eb43c0411980f601e43a941178232018a003c117000e0432056cf5d1f123bba003c07b00ea01e431b8ef7000e2fe40568c00800f3bdc7878637013a31f487882a5000e03141fc41178c9a01ec03c810d1dee0f1c6508f870ac50436004811681f716bc3e0403381f6043406f85070a02005408d803300f601e408b86371dee0ba417a80ad9f1202b208dc0fb021a005408d8121023a1d445e3411d81be005428386510239048677a8ef6823b18642198ad70786229c38a411b81f6043406f85070a02005403b80750eaa1c4c0dd8728822f10cc6c9410d82361f1430d810d01f601dc03d81170f6a12dc291411b91721f4a07dc11b01f6002429087570f3e1dc208dc0fb0f5612dc03b807b0a4503ee07d810a82331e7c03e410d801210ca085c7d301fb1d1c3eb40fb801210cc31b8bc681f300648ee40d181a201f2026c04d10f50126024817081eb31a4094807081e7229419c40f1932e0f0c57a40e99f4602d206fc39901bd038e11782c081bf03c400480e301be15dc7708979009604fc0ae84f903b1038e00480df0b5e270c4cc80e302ba1ddc204807d21c626a206fc0df01e2038c2d7909f172a10245d540df81e2037c77080e901ce335c48740f181e2038c2e9874081e3038c2e98f1f0c9e0faa076c7450c8d03a606f87b681c716bc327857701be038c84f80e901da03c407989610a7232a445b40f38c9e15dc071909f01d23b8406f80ed01e2129c3db8a0081e32e444a98b07116e0ec47cb8b7517761f2c00540ed81da335c5c840ed99ae03c2074c0e7081a427c07185770b5e03a407680f1974e14e480d8ba481db32c43b9895e81d32e44658895281cf193c5ea40e3a13e0024327905f00f9037e32783a10c1203fc1a380e70aee037c4cb80e70c9e0e8430480ff068e15dc07480df134e13c42d784c91381037e07180de81d713d474040df81d2039c06f8577213e03ac43f89bb106103ae083800b137629b2073c64f01ce03fc1d08607213e1194005900308122db2073d09f01ce03ac08380e3098602bc2d7888302fa0c32075c0df0c9e0e8430480ff068e3b8403e84ef0a7203ac025813f19de3a02075c53909de12cc06f80ff09ce04e40c1864906aa09e471b40e78c9e0e8430480ff068e039c801807c81cf041c07185af015e) (ReplayFast.packedGroup 6 0x289418c804d008202a40948b33001226d4472812b16f640a45aa810900a504ae253811a8253046c091c4a30081046e0548b8e81e3441c53e40a981be02a42838501016603c446b8a13189e2192078c0a90966037c27685070a0202cc1e18f350fc502ce004889f009602c663689a28153010400480a901fa02c44d18bbb0b5e26ba058c0a9016202cc07280df09da16bc91788e081cb03f45a685a916a6400c5a740b3816202a407e804100ce129c5a940678082019c06f40b1815203f4004807d11be287479b800a815315143278009016214e4054897301ca012a054c0b10a72151432780a90166040c45680e5827e0e643468dcc816701042538878815302a43db881a815302a43db88ac8163002403e88df143a313c439406982360104034843f028e32e2034c06901620a340918173016502c609180b100d2186c30c861d0c7e1abc1b2804108ee14340bd80e5197102c630d86190b621644034828501e202c4146827918de33146178cc1194e000424681dd02523162091c069051a32f208dc28d00d103c630d86190b3616c206ec43f008101a6020806901e2186c30c8149179a03745ee811b179216c42c8857911422ee208dc14922d903760a4916d0292186c30c85b10b362f9c2438591087e2f8403480dd01e22f34058828f1792048c095811a829301a4078861b0c3a11040a48c8f0856228433c919708ce2fd46328c9505a617bc7b84149888205241418cb90c3a19e20a4c069059e111422080f10162186c30c861d051e16c40a48c7518f20fec45091970d5e048c1c68bf118fe31ec6128c0d090e077426e41498b22111422080d70c3218748b88f490cd60ed40a981470a1a3342034c0f10162186c30c861d17a63214034866b1e9201042208cad0cf2465c2d88c6b19664522034c0b100d232b40a3c61b0c3a18fc21588a1238d04ae5df81cf178903c62d080f08247186430e81750a1904768438b6e81e3186c91040b1816218fc1b280f1238e228423b40f18c3618742158289197202ee22080408167186488940b185120a2c5eb40af9532173454b40558bb60152046cba50b9a2e9a02ac5d31755010600480bb0082015406f8507015e140404685ad01e101560a5808d15420474046805514b20edc05980b1126502ce02080b30f4a0476046814b132d03b60048208817705740a580bb1d523f0a05dc08d02962c1a04ac387198d02360a4808d1a6a0572048c5690bf2293c2718c8c80d7174c323864503be04ac2f882db02390156035815d0b86015400489990b9a17144c891ab011901ae0768055001226144bf88fd076e304c0ae4055829a0154076806b02ba015404880410b5a24cc85189128123403c1138fa30b9a296a035d053123501562e2815d00aa01ac57584a5161101ae02a815d0b8a01ac80a8ae480d705742e691aa80ab015404a806b00820e1c2d68393162e471457b406b808205742e6809500aa445c0578623069e17142be80ed0c7a0e1c2d683a10726307c276842b1cf63e8490d8419081e09143cb8bdb017608940fb85950bae17c432390a3024601ac0488168812b01040ae85c501da2a6c2d68ae92146294a02ac15d0b8a03b402a89f715d640fc54d4055808205740a3805509da140428380af01da010404a903f0266486c7654055828e01542b580410afe053c206839d0eb1053e0ae856b01da15fc90d84172149015605780ed00aa02540b3814f2435059e0768041029e032c099414f800e057204ac09513f10156020863b02ba15f40a385c506661864756814f13f62a5491c87cb00aa14cc2008c9d0c4228020a7c319015e03b44ea8edc828f05740768a03000e2a8a076c63d01da01041cc8bd481db051c00a899902920234076814714062f8c49a414d829202320a5c5ad0081051e0a3815c829316bc02041478c7a01041cc88ea81db01040ae85ad1d520e0c31e80ec811f31a488881c88083023c02040079a66001a047c14711a6023c52f814904bd051e52f808f0e462a9a047cb1f02ba023c00a899d14be194458f89e7003a093c49c401d8636007461a41458106243209dc5391a9904e666e8c8d091a0eec18c83dd07be197c1ab80d903a6046a09acabb026704cc2d68ab482672aec0998d35157104ce2d78ab2825f09847d9837480632d442e68b52801b003401840498c1e01246384085894e002a003c007010900de0038036806b001c01a412d800e1a52094c0071fad048e003813a8243001c7b2411d800e3c1a08dc007190504660038c2c80d7001c0354117800e3e0200bc007002d043600386568217001c78240fd8a0a037a07dcffd136103ce2d7887481df13ec26440e98b5a26c204cc009019d02261338a9880f723ec2e688f880db05e40198fc3110900ce01988631132128c057403380f600cc4238009009601b491487fd0112026444640898066211c03d86510c360a1c2e08ad70c1621ec526843710e2103404484b480db20dc036800904ce012a036c7eb00f600cc42386510012012c07f88a500da223405a87a50ffa17142ff8e0f1f1a46c443d80f5031902663d280b4811313b484f407b84460024074804a80f3409c03a4077863603ca019c033106d01d62d580868067002402580330e461faa019c3b70012097c025402b88ea07140e480ef03b5001e019812d005601e400380090e69)) (q (ReplayFast.packedGroup 6 0x2b4c6fd801c81d3183c7888c9a803b2b4c004895d138a2eb400e8a8c81cf2ebc80a8bac81a3171404040bd947a0f1454b40b79cf239d428c8dee80d301a420040b180d21de202cc06900b1025e0348104812b01a48da408580d23a82040c0691d4d01c6034821880d73ef403140659a32380c0ad8dc4809301a47e9821280730e5c2ea403180d219442e28a8f1d4202749238f0f1f5e09ec940401180d616bc0088049158a00440248abf00d634d42d68ac0802300c400880410072128c5bc403980ca0046008803180d602041cc88428023004403580810b5a037c467850a802301ac01890570c9e02542d785ad07323bb4038922b012e00e453d8b8b170e00444a64039983e0054040808500723274510894b170a29dc18c8c60807300c4040806b20ae00e45bb91a70b962f6c6e7822701f901c6018860d13a6151460f80710646044c1a84097812e2dca042c081010a25ca04bc08114ea26ec50f40958102282c53189bb165d020603580090b5a16bc0408b7d136229dc04a80fb1f45025604a806b0706039a040c06b012a0e0c2d7864f001202045c089b317aa402c4a640818ba6025403585af0b5a0e0c00480410062400c0408097067e415c3b687ad005a473c31d83fe81030254020806b2006174c04b8f2901020ec44e7409780d602542d78b731e3e273a04ac06b008201240688ac1012a04cc2d78bcb157d0256024806b070e2b140688ac10726400c55e40498012012403580e9009226cc7948049076e2602042c8ff1332319c4c0405d8b9a2662024c04900e603c2024c06b0092017488b8085071203c4020806b16f2151455b84f51d0214140778b52810b012402e80f1012e025417f806b222e010404280b11d9a41f403540b1806210342098415164632d44a040858eda1054042409780d60e2488b80310a0a3ffc2a2840d0b5a01043b68b75234e03aa04ac06b009203c402e91170712054c1f183dd0be2036c1de83bf0c86174c2ec810d00020cdc11481210a8a39841388d2480bb0124511806b20f601748018a1c80bb01ac5ec85ad0a66288c64e8a20809303c482980f3009207e47ee80bc8093025407983d9021602c404a80310236310c079806b0092088c02e8387016e18ec0b8809701e901260358623012a0f640188c4301620e1c02480b6817b02541998031188601ac05e8095025203cc1ec810b943a047c0854129925a03ca08dc09512923cfc48a4095812a03444a5894d1e520edc48a409580d616b408d80f1012a0104035864d0efe2e2c280877716a50256020806b0c9a307c3bf8501012a2e143bb8b4e812b01a4020806b0ba6128c04a8ea116621ddc591411b80d201ac32683d902363a840f683cf0281046e020811b077604a208dc041023604a651184a31415046e079810b86323b72079c06b01e6042c82987f4821721dc018810b10b621e4055803b10e9042e091887881fb242c09f87f481e302c40188a7501ab0edc12f40d18b5a01aa058c5af00d502a6209804080d72e3c0358123166501ae5c7803100d62e0c05580a9083e17045c685cd129e29f414a80b10b56307c78f8257194902c602080690b9a02c47539103158d02a65c685cd006201ac5c180ab129e02a42b3922d14f902a653e806b1706170421b8223015102c62538b7a80d700c40358128815300247d189b480d700ec5c6404d88220102018c04d00622394035872314f9013601880b1009a445c0548a230b5a288485189d881530134058806b063202a4471870516a61edc07f87a7073a181c0af40a98062001c035c009016201344da9117015100c60188009130e02c40268ac70a0e01aa058c0b1009a00cc07980b110f2002401880b1009620ec068800710350346058804d0066056405888650fc60024025857b016b105402040b1808202c405a80f1001202c44da40b591ca02c605890f5009901ae2d6803115821e2c026864d0b5e1dfc5628abf13d62f8c03540b38b4e06f2058c04d0162140405981ef11ae16bc5dd88e0816700c42d785ad158a2afc69a8ac0816302c4026850101aa054c00481310c66366a058c009009a227c0598501016102ce0599097009902ce00480a992e600c44c389b30b5a34cc4d8409181b2042a039c09102710136026807314f600c456291d511c501ce072804d801201f40188063157a1c8c46f40318152002401880b3009a03f402080df09da01cc068857d01690346018804d00e6034453d82670212238a039c031009a03f402080df09da01cc06880e511be3d8403140e5894e0102068c0fd01ca002a039c4a700e502d64718b5323b62e02026c04d0082046c01883830b5e02d42a2814701a21cac09d812a81a3002408184a701a1051e2a287b3156e04ae66180b6816b21e443980b500361f8a08dc031001202ce44f898100fa006c4d9403181be013428091170166013406f84ed0a02445c02085af023616b460f800902620e0c06a8c171b5a08245bf803123b61caa08dc009009621d443291db0fc50356081810711ad02a608d80a924be29f4472800901a9046e4728a7d16f6006c5c740a9971e253c00489b501522e0c5c685ab010e409c53e40a9844e3e8c53e404d801202a44da8a25009a2e0c7fa80a9144a046c4728009136a2e342e6919d24be1edc081806c825300244da9053129d01360548009136a) (ReplayFast.packedGroup 6 0xe400b805314e1006e01c8052802f0c6c00b83390046001c01c88ec802f008c199807702a6008c01b801700362372011c017000e008c018804300460854011800700620962011c00700461944077800e804701d402e8017004601e40a0405d802e010e07280628047010c00e80070666005c02e800f249a0bdc01185f080bb00741138919128e01744ac409da1163e8a00bcb711532005c5d1800913a201766288036802f00240038a9900ba2742003c007002e2dc40698f2b00a5010e19b801c807b04340464017807a005c00480072312014a00bc007007a005c004811a802f01d402685cd02120cf432383b7077a1e14382857b02020c7411085f5008616e41fa84df002e1a943658bfd123e0664322405b860207cc1f1404d80ea080c45e403d94e2002409a800711ba1c8c4d54007801200f4026800713420354533404d800e2abc01ec1230099001e0048007007a0854006403d80ea001c026803d00b602742b580d0813b001c02685cd2459016e03a9027010d00f601e80b8800f00240268007123202bc8078a50800f0134055801d000e021c2e98bdb04461d048fe40079306001c3d08a8e800f02744c180070446488c7218a8f01fe491c522812e809b034c56f8b711532016c0748b4918a2099c0368133009903a654c831b042a0ea47d182a912d1001e4fa800704be03a2003c0e91532294400389e481d303a4004897a806f26ec01b4127824e018a008c1a1002101365b8912d009a3b2a093c1f5117902de05b80bb024d05064b480e512b104ee68e813b0176030c2a48e6a8277381468e8ccb02c21a246d241398236263a038c071051d04ce01c8adf01fe070c0c48a9900b61a5c51f8f1b1daa2742098c7a50039027e54c809f00b644247cb8092822b23ec56f8723153103e6871800e81eb22f40848a7081d300244c740b9818e191a040c0090019003e007911880bb00e41334059a22205c2007d21722aa003c328805906fe0caa02cc3b3061e00e400480808047017406382270265003e02c8651048e0f940118c4304d2158c5f2849104c2003c076402380b20c3c1d980090ca216ac1a4873301f2008a040c0eb01ce0ce202cc059076602e46cb808105120a2c2c48d27017639ea040cef9010102e62f5911880b30ecc2d8405181ea090201cc05100b2194401c83990b5a059400483ed033e3c7a01cc00900b20144452924d00720ec405c864680a319442b180ff0386062432881e501d2014434885d481d319440a2803118860dfc9068269092203b430181a523de3dd407440a782622742028c0ff0ca205140e1868f076601b46df8031039201446a780a700b21432028c3b30ca205140368009006201640288115003a03ac11381071f4629c2099c075018e0ac405741318246268202cc65100b2158a096c5cd169104ae03a81298ee6007202cc65101fe1abc1d186070c1a185402c41218312004208fc539021e3d3a075c05d01d5047604980828237003448189d100ba403a020c49d0081044e27e8040821f13d4020410d89f60102085c5131ddd00462278010820b116400840fd897e004207dc637002103d62be8236801b2744020805d001a007403a8f17088e128c3b989a1081a06a2006c05d01e600344c78647076e260a079c07d01ca2742075d0d700ea03cc03a90d70b5603aa079c05d031e021a078d10900d903ae828801c81cf0c6c18c89e480d701ac03e40d98ee601d2067c21514a101d6004899900ea033c47c407580ea2b743918a9681a316ac00e40cf80ea2b7454b83b701b102f6829801c80eb2a5c05e801100ea0e1447c40bd817a01d400480eb133102f605e807580ea00c444a40bd976e2a5c47c80e711f201d454b863701a206dc00a80ce80eb00244cc896700ea00741138f2680eb2edc07880bd00e903c65db80f1076201d6794807481e3410c44a40eb872a099c54b40e780362e82067c0cf1331038e27c804081b3097c54b40b98012017418780c701720074113811d18320102063c9690b9a259a05cc5ab1b2d0236264804080bb01744e8405580aa0232049c4b90021023e76588da81172a44008408388960042032ce9d002100ce0198639051a2f52019c30f0c720bc47d583ee80630034041830f22aa0ec401880c50172022c7cb8010806335ec328824f061e4554018809301c500c66bd83990ca2093c18791550762497c0198c43011e05b4153818119b6020488c823502c6031c2a782cb05de00c46a88064806300c4684800924be427c0ed8d7b0ca2093c041830f22aa0364071c28301c501961ec815722ea1b447ce80e700ca33546ff8da302aa370a073c0af0bde3ba451f40d989722a440098365089d020e6bd925f0732092a00ec0e7003a020c00883d90815033e883806c80a7014c0204083951a020c47880090e462712041c0cf151a020c56983b70c9214fc29e808315a60edc2a88009138a06ac3e183df07ba191c06c82d3025a054c7de853312fa00240c48e9d2091033e0418ad3172e3d147604083801203ac079810f175a033c0788a3507022a344e2831b172e257461a83b107d2020c87c85391c9503c607580f1151903ce1ec801c81d703ac073c0e7172d033e54686370f8e033c51a80f1938a0c6c4ae8c611759007600e8a35175a2ebc8b28a8c81df08ac92640eb975a2ebc1d39240803b))) (q (q (ReplayFast.packedGroup 6 0x18c03d4023810200340098e77004610ec24b80331d050206006909480f7125c24a8d60801f003c10d4079801e20fa03bc00f024901d60078812800718c400140718c9a000a037c62d000501b6311800280d3003c09a4067801e2ab2031c00f07a5017600783ce80b7003c5684059801e2b2202bc00f1089014e007883c80a3003c4c4404f801e2632026c00f1081012631980028087003c49240418a0a000a01dc39d000500e6007896b12d900ce02a80b5033500c60428050805f09e4000401d8d5e0072011d09524e1005600780e5131900461c38002801f000c1cc8023005e004405a8031001e00540098f3911dd004601180e5000600443278bd5001a00cc00a402f8006193c5ea8011001a0054017803100672da44a2801320162d8a018c0e5004500be0118003002a037c2768f230006004400780df09da03940474023802e0044005802300a500ae71080bb1a19008e01c800f002a00441ec800b0212230a00fc4ed0119006e05a876c801f000c32783f104fe000c32783f1061e000c32783f10516000c2d780030c9e008c0a28153001e16b41f8801b035600441ec842b177a10bc00f80bb1ac6381c73c8d1122ed007e6928d0d1a0a482c66f81d30535006e00180e10146007c1e0400f8006003c001801b0b5a463a00dc0030c9e0a5c001864f028a0fb41f882e500360a841328623065609fc139828b208205c45e3802b005e042c0e2847508e602da017c0bf020a020c07e8c808057000c32783f104e609fc19583ed05ca1e3c03f806e8047003c001401b8006193c0198084802b0054004801700fa004c07289c2802f0ecc001400f8022003c06f40158006002400a804b02ca01f407280030012004403389a8802b000c00880df02a6003e007850a802716bc0014011800616b406f8011002a141401740118006004c06f86330b5a18ac0088015016210e2009c00301be18cc0088505188603b2008c0030022037c282864f0c1a0e8c77680588023000c06f85050c9e00445e386331dda36540b84011800616b406f862b0c6618ec26b81c709a20054282864f1dda03b46ca801300220724015923a8027000c06f85050c76135c0e380ed0b1218ac26880150c9e012411d8e0f00d10046001864f00e213ca006c5ad0005001e001850121ea000e0048013001a000c008857d000e01d400b84670156029408a80ff0b9a0cf411082670be2081c52888bd17860f6c05940178006005c0208011076e06c2009c0090006004c0118aaf15be249c00880070846263c00d809301160cd403a80ff0ada173480b833c804701d40098003124e2b7c003898f20363ab4299806524de2942009c0130082029c0118f1b000e062405680648027008c07d8011000e108c0498a7321fe114401885030ed2156c00980648063000c3294023804614ec809807508ae04b2011c0070022028427690c0803b0d9408e40118012007400880a6803b008c01880110076007449f8fdb1691007600e8123013900ee008801d1232299c0548cb0804700440068023007601065338123153100ee00680d50061008e01880230062004400e8723008500c60018011002f2abc0918ade802300ec0188011002e0edc45e4017802200c400b83b7023e018a008c017002214ec0018acd0ded00c601d8011002e01b41ef813d024d004601d80070126005c00e80750ee6103404583b90a1e04441b28010802f010401880168083020402640318076017400dd01900e9005e02680070012003400b803b003a024c08e8075088e3c5c057801b00f5005e2998ca9000e013c00e8009002e024c01883b8802f00ec03680230076013400e8533001a0174036804f00ae171419b805b04460104817807705220b1c106809b05ee005a036c003118e0e1452840178006008c1ee83e313ea07bc866806d1f66005a03bc04d007600740068077096e430476f80e300e619241de823280ef000c4638f6314a101760018007013e03fc044404f809e0134003855b1c1d015e003823f20e6002402b404f81f6472c001821b03d61baa026c009000604e405e89030006249c01d889d0e46246201dc03b009a0024075404d810200ee027803b009a0edc09880b8809f00ec48c804d153202bc807403b842a00ec00e404d8006294400e804d0f4a249a026c003019d010e0278a6680772a6401d8074806f1924299853b00c9008e02688fa8037001c18d833901fe040c0784003800e03e40018023003600dc7b48a2c806f03949258a3e8047010c54c401b8006006c0048007004600dc12c807501d6039c02e840d084604a202ec00700ea024c04583b901fe143c19d8111044600447c78447003a3c5c11380c6806f001c0498ff7081a0964211812a8047006c0688003006e008c027c0a901b100de07d80071c1e0024006800301ce001c04980750ad63f64111830f22820a4482885bf015e111c09083ae8063103406c4003800600c42e282588063006c2d580308007096400d85ab205e0dfc00180990a1e214465f4003806201d4004830f001a00740018223041a0a4489a905107621a6c0574031803a0504004905301e5008e59c8a111376299a00dcd9700ea021c00d856f000e14ec299804f0239006e6cb8644802f001c05085b0800f001c00480171356006c0798017804600c400b806301ea2f7c5384031800e) (ReplayFast.packedGroup 5 0x34cc50a4007801a001c000800f0192002c089804a801f005c00a8005001a004401c805d1cd2003c003890105fe2722003c0050072001a007c0050072003c00b805d1c7e00647148205002239a416780211a5600341538c2b0d663d241298023183e3a4a00ac01500fa01c40278017001a011c028401d911601cc02b40078046191a000c005002e009400385510002017400e81a720450006012801d0042001c08785350aa2069c70c80011b6a336400f80091a62058403a817f0d9a030c04b4001800e043c00080211bae34c40ad8026804b001c2a883b9012600840d3810f0a6a34c405d8e96800f00940038076804f002c03a4025800e033402e83331eae005c01b80070312408c0354023800a008c2ed85d31475008e00480250046174c027402580460024005804b077604fc0718358804717842e985e30052009c1dd802300be00945274027804e3d6400b84b100c6009c2e980b5005a044c015402d899e041c015c00b00ad00a65f180278ba6009c009805a804b0f7c01283dc804f0c642e9801300160eec76e888a804b073c048402386320d5a000c2810001008614680008007000c000401f80de000200cc2830001005e024800080230a24000400f84ee0002005c03b000100160088001802e003400c801f0002425406b80bb001601840a98dc9087614b435c84811cf639e400781dd224639ac13682df006a00aa000c023003205bc00f8005001601b405d80d7212a369c703843b012a1ae48f4848106c603dc73c8f2d00020464735401f8d72307c00f82851a4e004c010401f80160d3c00f828b1a1a34946938273091a000402f820505ba09447ce8d0503a6036c08b401f8016008c00c8153069e007c6938e631d0a38940b981771b9e36b40a1869d1e3204dc01740218046006402090950066347a00fc0130032008c0208055010200f40cd40198026002c0368009004e007c0148019005a14ec6614019803200840128c5e8053008c285800b001203ec032807f0059007e0058009034e432c07d802c8017002c0068439087600a406181508017004c00b800b001a008c276801f007e01ec04680831a662e5201fc02309da3ee200fc02309da007c072808d00b5007e00f8058801700fc00b8069001614e40728c8d143100fe00680170046010401f80531122039443f4053810e014c7dd8d331105021e411882120062072029c04d00ae400c029403f801a008c020803f0012008c020800d1926226c66480bb0d7210ec60f8d251a4e2204321813a803f007c0114083811a289a040c0c10ba647b203dc08d1721018e0348fe708c9008e00680810046037421d80c50186)) (q (ReplayFast.packedGroup 3 0x40098005000e005c0018021001e0bf400a8011146628642b480b518aa1b5c5078085121d004600a80170042003c17e80030026001c008801900b62f8c0428042802300040038011002a004c00d83c316c5006e00080150ad200640348c5500cd00660118cdc8023004400ac01b0032005200dc0010032005c010800f05fa000c00980050016001c0228869044e1db401887f2803334d400380230026006400290a319ba277200cc001078601a2007c00f022600440078113002b004c002800b003601e47944011802600140058007003a208a007c001000a1644034800f1432066c66e400f800201a400980051a6a) (q (ReplayFast.packedGroup 1 0x54443904f145d00560058007000602d400a80cb104100560078073000d00060008a16802300045af400f800201a40018007001a002c1e1804c8007) (ReplayFast.packedGroup 0 0x24009800d0016000c008800f000e001403980008017001400580070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29194 : (runProg 6 (evenMask 217) (s29194,get4 s29194 0) p29194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h99 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u191 := (R Z3882 u208 208)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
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
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s29194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z783,(R Z5449 u100 100),Z783,Z783⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2953 121),(R Z7431 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4885 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5567 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z6400,Z1977,Z1977⟩,⟨Z3380,(R Z7763 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z446,Z5203,Z446,Z446⟩,⟨Z1202,(R (R Z5684 u100 100) u120 120),Z1202,Z1202⟩,⟨Z2280,(R Z6780 u80 80),Z2280,Z2280⟩,Z3866⟩,⟨⟨(R Z595 u80 80),(R Z5332 u93 93),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1426,(R Z5825 u120 120),Z1426,Z1426⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7038 u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4411 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z5483,Z859,Z859⟩,⟨Z1746,Z6172,Z1746,Z1746⟩,⟨(R u121 Z3046 121),(R Z7523 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,Z4947,Z295,Z295⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5593 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u40 Z2041 40),Z6472,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3443⟩,⟨⟨Z481,Z5241,Z481,Z481⟩,⟨(R u57 Z1248 57),(R (R (R Z5705 u60 60) u100 100) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6842 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4056⟩,⟨⟨(R Z646 u93 93),(R Z5371 u60 60),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1458,(R (R Z5848 u60 60) u117 117),Z1458,Z1458⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7097 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R (R Z5509 u93 93) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1831 40),Z6248,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7608,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4983,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),Z5627,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6558 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3503⟩,⟨⟨(R u43 Z509 43),Z5269,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1322,(R Z5741 u60 60),Z1322,Z1322⟩,⟨Z2429,Z6920,Z2429,Z2429⟩,Z4224⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5403,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1564,Z5964,Z1564,Z1564⟩,⟨(R u126 Z2815 126),(R Z7217 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4856 u120 120),Z141,Z141⟩,⟨(R u84 Z952 84),(R Z5532 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1920 u117 117),(R Z6340 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3323,(R Z7694 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),Z5030,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5653 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2196 43),Z6731,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3633⟩,⟨⟨Z557,(R Z5304 u120 120),Z557,Z557⟩,⟨Z1379,(R Z5775 u117 117),Z1379,Z1379⟩,⟨(R (R Z2503 u80 80) u110 110),Z6988,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R Z5427 u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6014,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2842 63),(R Z7322 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5454,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6108,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2957 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4890 u117 117),Z267,Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5572 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1992 7),(R Z6410 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3386,Z7772,Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z5210 u100 100),Z459,Z459⟩,⟨(R Z1207 u20 20),(R (R Z5689 u100 100) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6789 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3983⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,⟨Z1430,(R Z5830 u60 60),Z1430,Z1430⟩,⟨(R u116 Z2598 116),Z7049,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4814 u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R Z5490 u117 117),Z884,Z884⟩,⟨Z1758,Z6184,Z1758,Z1758⟩,⟨Z3103,Z7535,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z309 7),Z4953,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,Z5598,Z1077,Z1077⟩,⟨(R u40 Z2052 40),(R Z6496 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3469⟩,⟨⟨Z485,(R Z5247 u100 100),Z485,Z485⟩,⟨(R u121 Z1270 121),(R Z5713 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,Z4083⟩,⟨⟨(R Z651 u93 93),(R Z5379 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5855 u60 60),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2694 116),(R Z7133 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4838 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5515 u93 93),Z909,Z909⟩,⟨Z1874,Z6264,Z1874,Z1874⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7648 u28 28),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z334,(R Z4991 u100 100),Z334,Z334⟩,⟨(R Z1128 u94 94),Z5632,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6572,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R Z540 u67 67),Z5285,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1338,(R (R Z5750 u60 60) u120 120),Z1338,Z1338⟩,⟨(R (R Z2450 u107 107) u127 127),Z6929,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5409 u120 120),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1574,Z5974,Z1574,Z1574⟩,⟨Z2825,(R Z7249 u28 28),Z2825,Z2825⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4862,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R Z5544 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1925 40),Z6356,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3328,Z7701,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R Z5038 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5658 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u43 (R Z2213 u35 35) 43) u59 59) u171 171),Z6744,(R (R (R u43 (R Z2213 u35 35) 43) u59 59) u171 171),(R (R (R u43 (R Z2213 u35 35) 43) u59 59) u171 171)⟩,Z3661⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R (R Z5310 u60 60) u120 120),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨Z1387,(R Z5780 u120 120),Z1387,Z1387⟩,⟨(R u57 Z2509 57),(R Z6998 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4364 u60 60)⟩,⟨⟨(R u71 Z749 71),Z5433,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6028,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7340,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4797 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5462 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u121 Z2961 121),(R Z7453 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R Z4895 u120 120),Z271,Z271⟩,⟨Z1023,(R (R Z5578 u93 93) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6428,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3413,Z7791,Z3413,Z3413⟩⟩,⟨⟨Z470,(R Z5222 u93 93),Z470,Z470⟩,⟨(R u84 Z1220 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2294 u100 100),Z6798,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R Z3996 u93 93)⟩,⟨⟨Z618,(R Z5352 u100 100),Z618,Z618⟩,⟨(R u84 Z1434 84),Z5838,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2613,(R Z7058 u28 28),Z2613,Z2613⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4821 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5495 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R Z6196 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z3115 116),(R Z7588 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4962 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5610,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,Z3475⟩,⟨⟨Z489,(R Z5252 u100 100),Z489,Z489⟩,⟨(R Z1282 u93 93),(R Z5728 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),Z6878,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z4111 u120 120)⟩,⟨⟨Z657,Z5392,Z657,Z657⟩,⟨Z1553,(R (R Z5863 u117 117) u120 120),Z1553,Z1553⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7141,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4844 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R (R Z5519 u60 60) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z6296 u80 80),Z1888,Z1888⟩,⟨(R u126 Z3306 126),Z7654,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4999 u100 100) u120 120),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1137 7),(R Z5640 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z6614,Z2164,Z2164⟩,Z3547⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5292,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1352,(R Z5764 u117 117),Z1352,Z1352⟩,⟨Z2454,(R Z6937 u80 80),Z2454,Z2454⟩,(R Z4267 u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R Z5415 u60 60) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5984,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2829,Z7261,Z2829,Z2829⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4866 u60 60),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u84 Z1002 84),(R (R Z5549 u60 60) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R Z6364 u28 28),Z1957,Z1957⟩,⟨Z3355,(R Z7738 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R Z5045 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5665 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2244 43),(R Z6754 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3690⟩,⟨⟨Z580,Z5317,Z580,Z580⟩,⟨Z1391,(R (R Z5786 u60 60) u120 120),Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z7005,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4391 u93 93)⟩,⟨⟨Z771,Z5438,Z771,Z771⟩,⟨(R (R Z1658 u80 80) u94 94),Z6046,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7356 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5470 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1731,Z6136,Z1731,Z1731⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7483 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,(R (R Z4901 u60 60) u120 120),Z291,Z291⟩,⟨Z1046,(R (R (R Z5584 u60 60) u93 93) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425⟩,⟨⟨Z477,(R (R Z5233 u60 60) u93 93),Z477,Z477⟩,⟨(R u57 Z1239 57),(R (R Z5699 u100 100) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6828,Z2310,Z2310⟩,Z4024⟩,⟨⟨Z625,(R (R Z5359 u100 100) u117 117),Z625,Z625⟩,⟨(R u84 Z1438 84),(R Z5843 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7071 u80 80),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4826 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z5501 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),Z6232,(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,⟨(R u126 Z3195 126),(R Z7594 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4968 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5614 u120 120),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z6538 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3495⟩,⟨⟨Z493,(R (R Z5256 u60 60) u100 100),Z493,Z493⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5736 u60 60),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6892,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,(R Z4199 u93 93)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5398,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1558,Z5954,Z1558,Z1558⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7178 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z87,Z4849,Z87,Z87⟩,⟨Z943,(R (R Z5527 u93 93) u100 100),Z943,Z943⟩,⟨Z1899,(R (R Z6310 u28 28) u80 80),Z1899,Z1899⟩,⟨Z3319,(R Z7688 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z342 7),Z5016,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5645 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z6692,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3610⟩,⟨⟨Z550,(R Z5296 u60 60),Z550,Z550⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z5770 u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6976,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4291⟩,⟨⟨(R u7 Z720 7),(R Z5423 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5992 u28 28),Z1606,Z1606⟩,⟨(R u63 Z2833 63),(R Z7293 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4724 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4880 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5562 u93 93) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6386,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3373,(R Z7745 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5052 u60 60) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R (R Z5669 u100 100) u120 120),Z1184,Z1184⟩,⟨(R u43 Z2251 43),Z6766,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3756⟩,⟨⟨Z588,(R Z5324 u120 120),Z588,Z588⟩,⟨(R u84 Z1422 84),(R Z5820 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z7026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4404 u93 93)⟩,⟨⟨Z777,(R Z5444 u100 100),Z777,Z777⟩,⟨(R u1 Z1678 1),Z6056,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7367,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4787 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5450 u100 100) u117 117),Z811,Z811⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6092,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2954 121),(R Z7433 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4886 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5568 u93 93) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6404,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3382,(R Z7765 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z452,(R Z5206 u60 60),Z452,Z452⟩,⟨(R Z1203 u20 20),(R (R Z5685 u60 60) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2281,(R Z6782 u80 80),Z2281,Z2281⟩,Z3868⟩,⟨⟨Z596,(R (R Z5338 u60 60) u93 93),Z596,Z596⟩,⟨Z1427,(R Z5826 u60 60),Z1427,Z1427⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7042,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4412 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4810 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z5485 u120 120),Z864,Z864⟩,⟨Z1755,(R Z6176 u80 80),Z1755,Z1755⟩,⟨(R u121 Z3048 121),(R Z7527 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R Z4949 u120 120),Z296,Z296⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5594 u100 100) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 Z2042 40),Z6484,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3445⟩,⟨⟨Z482,(R Z5243 u117 117),Z482,Z482⟩,⟨(R u57 Z1253 57),Z5709,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4068 u93 93)⟩,⟨⟨Z647,Z5374,Z647,Z647⟩,⟨Z1459,(R (R Z5850 u60 60) u120 120),Z1459,Z1459⟩,⟨(R u99 Z2651 99),Z7106,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4834 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z5511 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z6252,Z1833,Z1833⟩,⟨(R u63 Z3231 63),Z7639,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4984,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R Z5628 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,(R Z6560 u28 28),Z2136,Z2136⟩,Z3505⟩,⟨⟨Z514,Z5271,Z514,Z514⟩,⟨Z1328,(R Z5743 u117 117),Z1328,Z1328⟩,⟨Z2431,(R Z6922 u28 28),Z2431,Z2431⟩,Z4227⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5405 u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1565,Z5968,Z1565,Z1565⟩,⟨(R u126 Z2816 126),Z7226,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4685 u60 60)⟩⟩,⟨⟨⟨Z152,(R Z4857 u60 60),Z152,Z152⟩,⟨Z958,(R Z5534 u93 93),Z958,Z958⟩,⟨(R Z1921 u117 117),(R Z6348 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3324,(R Z7696 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z366 71),(R Z5033 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5655 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2202 43),(R Z6733 u80 80),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3635⟩,⟨⟨Z559,(R Z5305 u60 60),Z559,Z559⟩,⟨Z1381,(R Z5776 u120 120),Z1381,Z1381⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6993 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z5428 u93 93) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6016,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2843 63),(R Z7333 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z828 1),Z5456,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),(R Z6112 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2958 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4891 u120 120),Z268,Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5574 u93 93) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1993 7),(R Z6412 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,Z7773,Z3388,Z3388⟩⟩,⟨⟨Z461,Z5214,Z461,Z461⟩,⟨(R u84 Z1209 84),(R (R Z5690 u100 100) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6793,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3984⟩,⟨⟨Z606,(R Z5348 u117 117),Z606,Z606⟩,⟨(R u84 Z1431 84),(R (R Z5832 u117 117) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2599 116),Z7054,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4437⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4815 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z5491 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u100 100),Z6188,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z3105 116),Z7538,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z313 7),Z4956,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1079,Z5601,Z1079,Z1079⟩,⟨(R u40 Z2053 40),Z6500,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3470⟩,⟨⟨Z486,(R Z5248 u100 100),Z486,Z486⟩,⟨(R u121 Z1271 121),(R Z5714 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),Z6852,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z4092⟩,⟨⟨Z652,(R Z5380 u60 60),Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5857 u117 117) u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7134 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4623⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4839 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R Z5516 u93 93),Z910,Z910⟩,⟨Z1876,Z6272,Z1876,Z1876⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7649 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4992 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5634 u117 117),Z1129,Z1129⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6580,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z5287,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R Z1339 u94 94),Z5761,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2451 u127 127),Z6931,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4243 u120 120)⟩,⟨⟨Z705,(R Z5410 u60 60),Z705,Z705⟩,⟨Z1584,Z5976,Z1584,Z1584⟩,⟨Z2826,(R Z7253 u28 28),Z2826,Z2826⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4863,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z999 84),(R Z5545 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u40 Z1928 40),Z6358,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3351,(R Z7733 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R Z5039 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R Z5659 u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u43 (R Z2215 u35 35) 43) u59 59) u171 171),(R Z6749 u80 80),(R (R (R u43 (R Z2215 u35 35) 43) u59 59) u171 171),(R (R (R u43 (R Z2215 u35 35) 43) u59 59) u171 171)⟩,Z3663⟩,⟨⟨Z574,(R Z5313 u93 93),Z574,Z574⟩,⟨Z1388,(R Z5781 u60 60),Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R Z7000 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u71 Z751 71),Z5435,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1654 u94 94),Z6036,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7343 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4749 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4799 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5465,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z6124,Z1724,Z1724⟩,⟨(R u121 Z2962 121),(R Z7455 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4896 u60 60),Z287,Z287⟩,⟨Z1025,(R (R Z5579 u60 60) u93 93),Z1025,Z1025⟩,⟨(R u71 Z2019 71),Z6440,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3415,Z7793,Z3415,Z3415⟩⟩,⟨⟨Z472,(R (R Z5223 u93 93) u100 100),Z472,Z472⟩,⟨(R u84 Z1225 84),(R (R Z5695 u100 100) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,Z4011⟩,⟨⟨Z620,(R Z5353 u100 100),Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z5839 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2626,Z7059,Z2626,Z2626⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4822 u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R Z5496 u120 120),Z895,Z895⟩,⟨(R Z1764 u100 100),Z6200,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z3117 116),(R Z7589 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4963 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5611,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6530,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3488⟩,⟨⟨Z490,(R Z5253 u100 100),Z490,Z490⟩,⟨Z1288,(R Z5730 u60 60),Z1288,Z1288⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,(R Z4116 u60 60)⟩,⟨⟨Z663,(R Z5394 u120 120),Z663,Z663⟩,⟨Z1554,(R (R Z5864 u60 60) u117 117),Z1554,Z1554⟩,⟨Z2731,Z7142,Z2731,Z2731⟩,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4845 u100 100) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z5521 u93 93) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R Z6300 u80 80),Z1893,Z1893⟩,⟨(R (R Z3315 u120 120) u127 127),Z7656,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5000 u60 60) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5641 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z6628,Z2166,Z2166⟩,Z3548⟩,⟨⟨Z546,Z5293,Z546,Z546⟩,⟨Z1353,(R Z5765 u120 120),Z1353,Z1353⟩,⟨(R u40 Z2459 40),Z6955,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z4271⟩,⟨⟨(R u7 Z714 7),(R Z5418 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5986,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2830 63),Z7266,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨Z194,Z4876,Z194,Z194⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5559 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1960,Z6368,Z1960,Z1960⟩,⟨Z3357,(R Z7740 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R Z5048 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5666 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2246 43),Z6760,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3691⟩,⟨⟨Z581,Z5319,Z581,Z581⟩,⟨Z1392,Z5817,Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z7006,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4392 u93 93)⟩,⟨⟨Z772,(R Z5439 u117 117),Z772,Z772⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,⟨(R u57 Z2945 57),(R Z7358 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5471 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z6148,Z1734,Z1734⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R Z4925 u100 100),Z292,Z292⟩,⟨Z1047,(R Z5587 u100 100),Z1047,Z1047⟩,⟨(R u40 Z2035 40),(R Z6456 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3427⟩,⟨⟨Z478,(R Z5235 u100 100),Z478,Z478⟩,⟨(R u57 Z1242 57),(R (R Z5700 u60 60) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R Z6829 u28 28),Z2313,Z2313⟩,(R Z4036 u117 117)⟩,⟨⟨Z626,(R (R Z5360 u100 100) u120 120),Z626,Z626⟩,⟨Z1439,(R Z5844 u120 120),Z1439,Z1439⟩,⟨(R u116 (R u99 Z2645 99) 116),(R (R Z7072 u28 28) u80 80),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R (R Z5503 u117 117) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R Z6236 u80 80),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,⟨(R u126 Z3197 126),(R Z7596 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4971 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5615 u60 60),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z6548 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨(R u43 Z497 43),Z5258,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5738,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6909,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z4203⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5399 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),Z5956,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7191 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4661 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4851,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R (R Z6312 u28 28) u80 80),Z1902,Z1902⟩,⟨Z3320,(R Z7689 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5018 u120 120),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1146 7),(R (R Z5647 u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z6700,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3611⟩,⟨⟨Z551,(R Z5300 u120 120),Z551,Z551⟩,⟨Z1372,(R Z5771 u120 120),Z1372,Z1372⟩,⟨Z2486,Z6978,Z2486,Z2486⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5424 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5996,Z1614,Z1614⟩,⟨(R u63 Z2836 63),(R (R Z7297 u28 28) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4736⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4881 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5563 u93 93) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6390,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3375,(R Z7747 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5054 u60 60) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,(R (R Z5670 u60 60) u100 100),Z1191,Z1191⟩,⟨Z2253,(R Z6769 u28 28),Z2253,Z2253⟩,Z3821⟩,⟨⟨Z592,(R Z5325 u60 60),Z592,Z592⟩,⟨Z1423,(R Z5821 u60 60),Z1423,Z1423⟩,⟨(R Z2556 u117 117),Z7031,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z779,(R Z5446 u100 100),Z779,Z779⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6060,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2950 121),Z7392,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4781 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5451 u100 100) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6100,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2955 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4887 u60 60),Z247,Z247⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5569 u93 93) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6406,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3384,(R Z7767 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z453,(R Z5208 u93 93),Z453,Z453⟩,⟨(R Z1205 u20 20),(R Z5687 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2284,(R (R Z6783 u28 28) u80 80),Z2284,Z2284⟩,(R Z3966 u60 60)⟩,⟨⟨(R Z597 u80 80),(R Z5340 u100 100),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1428 84),(R Z5828 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4413 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4811 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R Z5486 u60 60),Z873,Z873⟩,⟨Z1756,Z6178,Z1756,Z1756⟩,⟨(R u121 Z3059 121),(R Z7530 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z297,(R Z4950 u60 60),Z297,Z297⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5595 u100 100) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u40 Z2044 40),Z6492,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3446⟩,⟨⟨Z483,(R Z5244 u120 120),Z483,Z483⟩,⟨(R u57 Z1254 57),Z5710,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,Z4071⟩,⟨⟨(R Z649 u93 93),Z5376,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1461,(R Z5853 u117 117),Z1461,Z1461⟩,⟨(R u99 Z2656 99),(R Z7128 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4835 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R Z5513 u93 93),Z907,Z907⟩,⟨(R u40 Z1836 40),(R Z6256 u28 28),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7643 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4987 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),(R Z5629 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,(R Z6566 u28 28),Z2145,Z2145⟩,Z3517⟩,⟨⟨Z522,(R Z5274 u120 120),Z522,Z522⟩,⟨(R Z1336 u94 94),(R Z5745 u60 60),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6923,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4236⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5406 u60 60),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1566 63),(R Z5970 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2818 126),Z7237,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z969 u67 67),(R Z5536 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1923 u117 117),Z6350,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3325,Z7697,Z3325,Z3325⟩⟩,⟨⟨Z387,(R Z5034 u60 60),Z387,Z387⟩,⟨(R u71 Z1163 71),(R Z5656 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u43 (R Z2210 u35 35) 43) u59 59) u171 171),Z6737,(R (R (R u43 (R Z2210 u35 35) 43) u59 59) u171 171),(R (R (R u43 (R Z2210 u35 35) 43) u59 59) u171 171)⟩,Z3637⟩,⟨⟨Z561,(R (R Z5307 u117 117) u120 120),Z561,Z561⟩,⟨Z1384,(R Z5777 u60 60),Z1384,Z1384⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6995 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z4319⟩,⟨⟨(R u71 Z746 71),(R (R Z5429 u60 60) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6020,Z1637,Z1637⟩,⟨Z2848,Z7334,Z2848,Z2848⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z830 1),Z5458,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u121 Z2959 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4892 u60 60),Z269,Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5575 u60 60) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3390,Z7775,Z3390,Z3390⟩⟩,⟨⟨Z462,(R Z5218 u117 117),Z462,Z462⟩,⟨(R u84 Z1213 84),(R (R Z5691 u60 60) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6796 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3992⟩,⟨⟨Z609,(R Z5349 u120 120),Z609,Z609⟩,⟨Z1432,(R (R Z5833 u60 60) u117 117),Z1432,Z1432⟩,⟨(R u116 Z2602 116),Z7056,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4443⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4816 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z887 u20 20),(R Z5492 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u100 100),Z6192,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z3106 116),(R Z7568 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4958,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5605 u120 120),Z1082,Z1082⟩,⟨(R u40 Z2054 40),Z6502,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3471⟩,⟨⟨Z487,(R Z5250 u100 100),Z487,Z487⟩,⟨(R u121 Z1276 121),(R Z5715 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6853,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z4107 u117 117)⟩,⟨⟨Z653,Z5390,Z653,Z653⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5858 u60 60) u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7136 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4842 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,(R (R Z5517 u93 93) u117 117),Z915,Z915⟩,⟨Z1879,Z6284,Z1879,Z1879⟩,⟨(R u126 Z3302 126),(R Z7651 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4996 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5636 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6592,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R Z5289 u120 120),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R Z1340 u94 94),Z5762,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6932 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u7 Z707 7),(R (R Z5412 u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,Z5978,Z1585,Z1585⟩,⟨(R u63 Z2827 63),(R Z7254 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4864 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5546 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,Z6360,Z1931,Z1931⟩,⟨Z3352,(R Z7735 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R Z5040 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R Z5660 u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6750,Z2242,Z2242⟩,Z3665⟩,⟨⟨Z575,Z5314,Z575,Z575⟩,⟨Z1389,(R (R Z5783 u117 117) u120 120),Z1389,Z1389⟩,⟨(R u57 Z2515 57),Z7001,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R Z754 u80 80),Z5436,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6040,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7353 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5467,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z6128,Z1726,Z1726⟩,⟨(R u121 Z2963 121),(R Z7457 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R (R Z4898 u117 117) u120 120),Z288,Z288⟩,⟨Z1032,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6446,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3417,Z7795,Z3417,Z3417⟩⟩,⟨⟨Z473,(R Z5227 u93 93),Z473,Z473⟩,⟨(R Z1232 u120 120),(R (R Z5696 u60 60) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2306,Z6810,Z2306,Z2306⟩,Z4019⟩,⟨⟨Z621,(R Z5357 u100 100),Z621,Z621⟩,⟨Z1436,(R Z5840 u120 120),Z1436,Z1436⟩,⟨(R (R (R (R Z2634 u35 35) u52 52) u59 59) u179 179),Z7062,(R (R (R (R Z2634 u35 35) u52 52) u59 59) u179 179),(R (R (R (R Z2634 u35 35) u52 52) u59 59) u179 179)⟩,(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4823 u93 93) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R Z5497 u60 60),Z897,Z897⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),Z6212,(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,⟨Z3120,(R Z7591 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z320 71),(R Z4964 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5612,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z6532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3489⟩,⟨⟨Z491,(R (R Z5254 u100 100) u117 117),Z491,Z491⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5733,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u43 Z2402 43),Z6887,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z4191⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5395 u60 60),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1555,(R (R Z5866 u60 60) u120 120),Z1555,Z1555⟩,⟨Z2735,Z7167,Z2735,Z2735⟩,(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4846 u100 100) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R (R Z5524 u93 93) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R Z6304 u80 80),Z1894,Z1894⟩,⟨Z3317,Z7657,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R Z5010 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5643 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6664,Z2171,Z2171⟩,Z3550⟩,⟨⟨Z547,(R Z5294 u117 117),Z547,Z547⟩,⟨Z1358,(R Z5766 u60 60),Z1358,Z1358⟩,⟨(R u40 Z2463 40),(R Z6961 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z4275⟩,⟨⟨(R u7 Z716 7),(R (R Z5419 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z5988,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2831,Z7268,Z2831,Z2831⟩,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5560 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,Z6370,Z1969,Z1969⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z5049 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R Z5667 u100 100),Z1177,Z1177⟩,⟨(R u43 Z2247 43),(R Z6764 u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3692⟩,⟨⟨Z582,Z5321,Z582,Z582⟩,⟨Z1393,Z5818,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z7008,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4396 u93 93)⟩,⟨⟨Z774,(R Z5441 u60 60),Z774,Z774⟩,⟨(R u1 Z1666 1),Z6050,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),(R Z7359 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5481,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z6160,Z1743,Z1743⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7508,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,(R Z4935 u60 60),Z293,Z293⟩,⟨Z1049,(R Z5588 u100 100),Z1049,Z1049⟩,⟨(R u40 Z2036 40),Z6460,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3428⟩,⟨⟨Z479,Z5237,Z479,Z479⟩,⟨(R u57 Z1244 57),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6839 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4044 u60 60)⟩,⟨⟨Z629,(R (R Z5361 u60 60) u100 100),Z629,Z629⟩,⟨(R u84 Z1440 84),(R Z5845 u60 60),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2646 116),(R Z7073 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R (R Z5504 u60 60) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6240,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u126 Z3201 126),Z7597,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4977 u60 60) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5625,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z6554 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500⟩,⟨⟨(R u43 Z500 43),Z5262,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5739 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6911,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,(R Z4208 u100 100)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5400 u120 120),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),Z5960,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7192 u28 28) u80 80),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4852,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1908,(R Z6316 u80 80),Z1908,Z1908⟩,⟨Z3321,(R Z7691 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5019 u60 60),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1148 7),(R (R Z5648 u60 60) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u110 110),Z6708,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3613⟩,⟨⟨Z553,(R Z5301 u60 60),Z553,Z553⟩,⟨Z1373,(R Z5772 u60 60),Z1373,Z1373⟩,⟨(R (R Z2501 u104 104) u110 110),Z6979,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z5425 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5998,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2837,(R Z7298 u80 80),Z2837,Z2837⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5564 u60 60) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1975 u110 110),Z6392,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3376,(R Z7755 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R Z5196 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R Z5680 u100 100),Z1196,Z1196⟩,⟨Z2257,Z6770,Z2257,Z2257⟩,Z3823⟩,⟨⟨(R Z593 u80 80),(R Z5327 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1424,Z5823,Z1424,Z1424⟩,⟨Z2560,Z7035,Z2560,Z2560⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z780,(R Z5447 u100 100),Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z6064 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2951 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4782 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4791,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5452 u60 60) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6104,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2956 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z262,Z4889,Z262,Z262⟩,⟨(R u84 Z1013 84),(R (R Z5570 u60 60) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6408,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩,⟨⟨Z456,Z5209,Z456,Z456⟩,⟨Z1206,(R Z5688 u100 100),Z1206,Z1206⟩,⟨Z2287,(R Z6784 u80 80),Z2287,Z2287⟩,Z3976⟩,⟨⟨(R Z598 u80 80),Z5344,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1429 84),(R Z5829 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2589 116),Z7047,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4813 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5488,Z882,Z882⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,⟨(R (R Z3069 u107 107) u127 127),Z7531,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z298,(R Z4952 u93 93),Z298,Z298⟩,⟨Z1076,(R (R Z5596 u60 60) u100 100),Z1076,Z1076⟩,⟨(R u40 Z2047 40),(R Z6494 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3447⟩,⟨⟨Z484,(R Z5245 u60 60),Z484,Z484⟩,⟨(R u121 Z1265 121),Z5712,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R Z6847 u28 28),Z2336,Z2336⟩,Z4079⟩,⟨⟨(R Z650 u93 93),Z5377,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1464,(R Z5854 u120 120),Z1464,Z1464⟩,⟨(R u99 Z2658 99),(R Z7129 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4836 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5514 u93 93),Z908,Z908⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7646 u28 28),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4989 u60 60),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1127 u94 94),(R Z5630 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z6568 u28 28),Z2151,Z2151⟩,Z3519⟩,⟨⟨Z525,(R Z5275 u60 60),Z525,Z525⟩,⟨(R Z1337 u94 94),(R (R Z5748 u60 60) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2449 u107 107),Z6926,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5408 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1569 63),(R Z5972 u80 80),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7248 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨Z163,Z4861,Z163,Z163⟩,⟨(R u84 Z997 84),(R (R Z5540 u60 60) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z6352,Z1924,Z1924⟩,⟨Z3326,Z7699,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),Z5037,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5657 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6738 u28 28),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3641⟩,⟨⟨Z564,(R (R Z5308 u60 60) u117 117),Z564,Z564⟩,⟨Z1386,(R Z5779 u117 117),Z1386,Z1386⟩,⟨Z2507,(R Z6997 u28 28),Z2507,Z2507⟩,Z4320⟩,⟨⟨(R u71 Z748 71),(R Z5431 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,Z6026,Z1641,Z1641⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7339,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4747 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4796 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5461 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,Z6116,Z1718,Z1718⟩,⟨(R u121 Z2960 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R Z4894 u117 117),Z270,Z270⟩,⟨(R u84 Z1017 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6418,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3412,Z7783,Z3412,Z3412⟩⟩,⟨⟨Z469,(R Z5219 u120 120),Z469,Z469⟩,⟨(R u84 Z1219 84),(R Z5693 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6797,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,(R Z3995 u93 93)⟩,⟨⟨Z615,(R Z5350 u60 60),Z615,Z615⟩,⟨Z1433,(R (R Z5835 u60 60) u120 120),Z1433,Z1433⟩,⟨Z2611,Z7057,Z2611,Z2611⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4820 u93 93),Z35,Z35⟩,⟨(R u84 Z892 84),Z5494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),(R Z6194 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z3114 116),(R Z7578 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4960,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5606 u60 60),Z1088,Z1088⟩,⟨(R u40 Z2055 40),Z6512,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3472⟩,⟨⟨Z488,(R Z5251 u100 100),Z488,Z488⟩,⟨(R u121 Z1277 121),Z5725,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),Z6855,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z4108 u117 117)⟩,⟨⟨Z654,Z5391,Z654,Z654⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5860 u60 60) u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7137,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4843 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5518 u93 93) u120 120),Z917,Z917⟩,⟨Z1885,Z6292,Z1885,Z1885⟩,⟨(R u126 Z3303 126),Z7652,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4998 u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5639 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6600,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3546⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z5290 u60 60),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨Z1341,Z5763,Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6936 u28 28) u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4263⟩,⟨⟨(R u7 Z710 7),(R (R Z5413 u60 60) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5980,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2828,(R Z7256 u28 28),Z2828,Z2828⟩,(R (R Z4709 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4865 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R (R Z5548 u93 93) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 Z1937 40),(R Z6362 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3353,(R Z7737 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z5044 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R Z5661 u60 60) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2243 43),Z6753,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3689⟩,⟨⟨Z576,(R Z5315 u100 100),Z576,Z576⟩,⟨Z1390,(R (R Z5784 u60 60) u117 117),Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z7003,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4384 u93 93)⟩,⟨⟨Z770,Z5437,Z770,Z770⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6044 u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u40 Z2888 40),(R Z7354 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4801 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z6132 u28 28),Z1729,Z1729⟩,⟨(R u121 Z2964 121),(R Z7458 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,(R (R Z4899 u60 60) u117 117),Z290,Z290⟩,⟨Z1044,(R (R (R Z5582 u60 60) u93 93) u117 117),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6448,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3422,Z7812,Z3422,Z3422⟩⟩,⟨⟨Z476,(R (R Z5231 u93 93) u117 117),Z476,Z476⟩,⟨Z1235,(R (R Z5698 u100 100) u117 117),Z1235,Z1235⟩,⟨Z2308,Z6814,Z2308,Z2308⟩,Z4020⟩,⟨⟨Z623,(R Z5358 u100 100),Z623,Z623⟩,⟨(R u84 Z1437 84),(R Z5841 u60 60),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z7068 u80 80),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4824 u60 60) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5499 u117 117),Z899,Z899⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6224,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4966 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5613 u117 117),Z1103,Z1103⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6536 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3491⟩,⟨⟨Z492,(R (R Z5255 u100 100) u120 120),Z492,Z492⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5734 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),(R Z6891 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4195⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5397,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1557 63),(R (R (R Z5869 u60 60) u117 117) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2738,Z7176,Z2738,Z2738⟩,(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4847 u60 60) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R (R Z5526 u93 93) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R Z6308 u80 80),Z1897,Z1897⟩,⟨Z3318,Z7659,Z3318,Z3318⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5013,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1143 7),(R Z5644 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6672,Z2177,Z2177⟩,Z3609⟩,⟨⟨Z548,(R Z5295 u120 120),Z548,Z548⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z5769,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u40 Z2472 40),Z6973,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z4283⟩,⟨⟨(R u7 Z719 7),(R Z5421 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5990 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2832,Z7287,Z2832,Z2832⟩,(R (R Z4723 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4879 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5561 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6380,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3372,(R Z7744 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5051 u117 117) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5668 u100 100) u117 117),Z1182,Z1182⟩,⟨(R u43 Z2249 43),Z6765,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3696⟩,⟨⟨Z587,(R Z5323 u117 117),Z587,Z587⟩,⟨Z1421,(R Z5819 u117 117),Z1421,Z1421⟩,⟨(R u121 Z2547 121),Z7024,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4400 u93 93)⟩,⟨⟨Z775,(R Z5443 u100 100),Z775,Z775⟩,⟨(R u1 Z1677 1),Z6052,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2947 57),Z7362,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4807,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5482,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z6168,Z1744,Z1744⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7518,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z294,Z4944,Z294,Z294⟩,⟨(R Z1072 u117 117),(R Z5592 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 Z2038 40),Z6464,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3441⟩,⟨⟨Z480,Z5239,Z480,Z480⟩,⟨(R u57 Z1245 57),(R (R (R Z5703 u60 60) u100 100) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6840 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4055⟩,⟨⟨Z632,Z5367,Z632,Z632⟩,⟨Z1443,(R (R Z5847 u117 117) u120 120),Z1443,Z1443⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z7078 u80 80),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R (R Z5506 u60 60) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z1829 40),Z6244,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 Z3204 126),Z7601,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4979 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,Z5626,Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z6556 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501⟩,⟨⟨(R u43 Z503 43),(R Z5266 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1317,(R Z5740 u120 120),Z1317,Z1317⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6918,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z4216⟩,⟨⟨Z683,(R Z5401 u60 60),Z683,Z683⟩,⟨(R u63 Z1563 63),Z5962,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7198 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4853,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,(R Z6328 u80 80),Z1919,Z1919⟩,⟨Z3322,(R Z7693 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),Z5029,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R Z5650 u60 60) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u110 110),(R Z6721 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3632⟩,⟨⟨Z555,(R Z5303 u117 117),Z555,Z555⟩,⟨Z1378,Z5774,Z1378,Z1378⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6981,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,(R Z4308 u60 60)⟩,⟨⟨(R u7 Z725 7),(R Z5426 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6008,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2839 63),(R Z7301 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5566 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6398,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3378,(R Z7756 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z440,Z5200,Z440,Z440⟩,⟨Z1197,(R Z5681 u100 100),Z1197,Z1197⟩,⟨Z2260,(R Z6779 u80 80),Z2260,Z2260⟩,Z3854⟩,⟨⟨(R Z594 u80 80),(R (R Z5328 u93 93) u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1425 84),(R Z5824 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7037,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z782,(R Z5448 u100 100),Z782,Z782⟩,⟨(R u65 Z1694 65),Z6068,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2952 121),(R Z7422 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29194 ok29194)
