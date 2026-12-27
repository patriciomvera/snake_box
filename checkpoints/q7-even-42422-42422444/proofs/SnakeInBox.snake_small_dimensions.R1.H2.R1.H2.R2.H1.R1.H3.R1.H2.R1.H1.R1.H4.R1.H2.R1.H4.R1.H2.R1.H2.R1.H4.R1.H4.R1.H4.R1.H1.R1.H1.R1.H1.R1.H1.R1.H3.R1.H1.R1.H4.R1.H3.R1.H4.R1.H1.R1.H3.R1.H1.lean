import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s39422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517784) (lf 7969930271034297679894) (lf 90117)) (node (lf 26941055131685) (lf 8412580074508629049372) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 9372062998708729348180) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 855765297221763080) (lf 8523800631) (lf 8523800631))) (node (node (lf 80999653353768227677749252) (lf 100064618692662) (lf 828755801064947750) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 94563771940908) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 137999849668616) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 111063023042568) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747780) (lf 1026943867054456843) (lf 891817192172601406) (lf 116558702747780)) (node (lf 1581121) (lf 100061598629942) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 1103492969447112726) (lf 15101305049) (lf 15101305049)) (node (lf 3506491) (lf 7453223273088327909388) (lf 3506491) (lf 3506491))) (node (node (lf 15033958556) (lf 6040387608) (lf 15033958556) (lf 15033958556)) (node (lf 44535120437257) (lf 1144019866924957760) (lf 44535120437257) (lf 44535120437257)) (node (lf 893029) (lf 1103492971191943216) (lf 893029) (lf 893029)) (node (lf 3441003) (lf 7674638249566820237332) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 954848892238331932) (lf 909828290133966874) (lf 1204363)) (node (lf 97318390243469) (lf 8486457122796149047324) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 1117019159478976598) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130777) (lf 891795194289242120) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695889) (lf 125353386082376) (lf 7305793449980110340134) (lf 1695889)) (node (lf 101717107859607) (lf 94565114232876) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 138003205521416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162391) (lf 1071964470836232200) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 1117019160754192486) (lf 936859785516154954) (lf 48929945329673)) (node (lf 5570601027) (lf 9150593966940080570422) (lf 5570601027) (lf 5570601027)) (node (lf 1603340847750594596) (lf 1130514567479771162) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3408201) (lf 855785093665898508) (lf 3408201) (lf 3408201))) (node (node (lf 15235113123) (lf 123151745466392) (lf 15235113123) (lf 15235113123)) (node (lf 6241787979) (lf 139646433149000) (lf 6241787979) (lf 6241787979)) (node (lf 16040911055) (lf 134705074077790) (lf 16040911055) (lf 16040911055)) (node (lf 3375481) (lf 8191246162823429537812) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 864785690750451723) (lf 828755800930730020) (lf 10000375941)) (node (lf 7449485359) (lf 1144000075715526684) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907479) (lf 136347495776346) (lf 65427317907479) (lf 65427317907479)) (node (lf 1126034063100707004) (lf 855774093314916360) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14026940557) (lf 116557561544788) (lf 972878685991010346) (lf 14026940557)) (node (lf 136352328261814) (lf 9150611975841031946284) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 6051198665889813790732) (lf 3522845) (lf 3522845))) (node (node (lf 51129237069837) (lf 1144000075715018776) (lf 8191264200311683235902) (lf 51129237069837)) (node (lf 6778593349) (lf 105560230395968) (lf 6778593349) (lf 6778593349)) (node (lf 13208400242012121219142) (lf 1130534359360454692) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 6272568606372032331796) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 1144037459110920216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 126450951569480) (lf 7449747535) (lf 7449747535)) (node (lf 1712305) (lf 1130514570432561222) (lf 1712305) (lf 1712305)) (node (lf 3359103) (lf 7674584207470803320854) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1677860873) (lf 94567328989228) (lf 7969849213937586257956) (lf 1677860873)) (node (lf 16040583343) (lf 819749696221659180) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 1144039658134257764) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 999890383049900040) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 139646433148939) (lf 1071957878195994672) (lf 12013756563)) (node (lf 69823350956087) (lf 100061330079798) (lf 69823350956087) (lf 69823350956087)) (node (lf 17047478478) (lf 1130514567077117972) (lf 17047478478) (lf 17047478478)) (node (lf 3522861) (lf 6493929530858903093260) (lf 3522861) (lf 3522861))) (node (node (lf 14832345229) (lf 1026920777309929496) (lf 8191327255104513048646) (lf 14832345229)) (node (lf 98530627489893313900199942) (lf 1144019866924793920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 1103512761730449446) (lf 2040037) (lf 2040037)) (node (lf 3408225) (lf 7305649324896429572116) (lf 3408225) (lf 3408225))) (node (node (lf 2617548809) (lf 8264916049926136627228) (lf 2617548809) (lf 2617548809)) (node (lf 16040845519) (lf 116555346821204) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 666609712007053320) (lf 2056403) (lf 2056403)) (node (lf 9060286488) (lf 7969786155846221561878) (lf 9060286488) (lf 9060286488))))) (node (node (node (node (lf 286739) (lf 7113736203) (lf 7453223280784909303834) (lf 286739)) (node (lf 59926403964941) (lf 85767678918684) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 7114276950) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 936830091722391560) (lf 17114800375) (lf 17114800375))) (node (node (lf 774698310208405636) (lf 105559156588555) (lf 7453277330577507614758) (lf 774698310208405636)) (node (lf 20669825044) (lf 1035922479140896812) (lf 20669825044) (lf 20669825044)) (node (lf 16644776148) (lf 16443179016) (lf 16644776148) (lf 16644776148)) (node (lf 3293453) (lf 130854232637448) (lf 3293453) (lf 3293453))) (node (node (lf 47832447000599) (lf 123154631311456) (lf 999903583229689918) (lf 47832447000599)) (node (lf 12953575613) (lf 100062672371766) (lf 12953575613) (lf 12953575613)) (node (lf 1859683) (lf 1130525562327777302) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7969741114352389636108) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 7114129432) (lf 2617548835) (lf 2617548835)) (node (lf 12101460469257547055112) (lf 1008922871206674504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941677) (lf 1130525564072607792) (lf 1941677) (lf 1941677)) (node (lf 3244399) (lf 909828289731313684) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597587) (lf 85767946993675) (lf 7453340374375221149722) (lf 1597587)) (node (lf 103915460010125) (lf 85767947468828) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 1144050653250650198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089211) (lf 999881586956746760) (lf 2089211) (lf 2089211))) (node (node (lf 1695879) (lf 9329000520) (lf 7969885243834116915238) (lf 1695879)) (node (lf 135802505322663) (lf 1026915279752085548) (lf 135802505322663) (lf 135802505322663)) (node (lf 761947) (lf 1103463281961631756) (lf 761947) (lf 761947)) (node (lf 3293463) (lf 999907975236206600) (lf 3293463) (lf 3293463))) (node (node (lf 1261056275853246472) (lf 136348770959466) (lf 972891881070067792) (lf 1261056275853246472)) (node (lf 6644392003) (lf 9371972910223507357750) (lf 6644392003) (lf 6644392003)) (node (lf 15369789637) (lf 1130534358689366042) (lf 15369789637) (lf 15369789637)) (node (lf 3440973) (lf 936849886958714892) (lf 3440973) (lf 3440973))) (node (node (lf 6778298403) (lf 136347495612440) (lf 6778298403) (lf 6778298403)) (node (lf 5033730061) (lf 7114276936) (lf 5033730061) (lf 5033730061)) (node (lf 140203773452495) (lf 1130511271360757822) (lf 140203773452495) (lf 140203773452495)) (node (lf 3473785) (lf 8191327227616722354196) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 94567060389932) (lf 7305703376888051138596) (lf 13221666949)) (node (lf 4228243495) (lf 1026906484061798428) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 1026943867457142880) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640414) (lf 936838887815544840) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1204243) (lf 9328869462) (lf 7453367404769078444074) (lf 1204243)) (node (lf 4228210715) (lf 1116987273641803820) (lf 4228210715) (lf 4228210715)) (node (lf 53332690001951) (lf 1130525561656688652) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 828743704692031500) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873654419468) (lf 954857684640038936) (lf 8781623061066245931070) (lf 1279072873654419468)) (node (lf 125908377182341) (lf 8265096213702441074752) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 138001058676774) (lf 15504007367) (lf 15504007367)) (node (lf 3277145) (lf 7305586274501646270484) (lf 3277145) (lf 3277145))) (node (node (lf 3691372583) (lf 1144039658134208536) (lf 3691372583) (lf 3691372583)) (node (lf 6375989319) (lf 139646433312840) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 1103503967784779846) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 7231871356900223533078) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1138699) (lf 100064618414134) (lf 8191237164420267802660) (lf 1138699)) (node (lf 3288702993) (lf 819749697295401004) (lf 3288702993) (lf 3288702993)) (node (lf 66526426865737) (lf 9372063008604333998182) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 891806189405683720) (lf 3252619) (lf 3252619))) (node (node (lf 1946361877) (lf 125351037190155) (lf 7453367408067613327408) (lf 1946361877)) (node (lf 8523341871) (lf 1035927976699035702) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 1130493676490096662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 6051225687487578062860) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 105557948629016) (lf 2080595991) (lf 2080595991)) (node (lf 113263053914246) (lf 105560230543424) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801099) (lf 138001058709546) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 6494001592850987663380) (lf 3375461) (lf 3375461))) (node (node (lf 162730271342600) (lf 819740898920677404) (lf 162730271342600) (lf 162730271342600)) (node (lf 6510223433) (lf 8486511196778003169364) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 101164465094664) (lf 1728691) (lf 1728691)) (node (lf 116557561364504) (lf 972878684648833046) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 1106053) (lf 774704907143184412) (lf 7453232287984164061210) (lf 1106053)) (node (lf 97318390292645) (lf 1035913683047874588) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731860) (lf 123152416637014) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114783927) (lf 693636807732150280) (lf 17114783927) (lf 17114783927))) (node (node (lf 253963) (lf 1035933474257109003) (lf 891813892429758502) (lf 253963)) (node (lf 1396180759832092710) (lf 954857684774584364) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 52233044189211) (lf 138001863180296) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 936853181466918920) (lf 3244303) (lf 3244303))) (node (node (lf 100065692762246) (lf 1144037459110920203) (lf 936856486981271620) (lf 100065692762246)) (node (lf 106115557171377) (lf 1026920777310224438) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7453250294686092181516) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 116554273030168) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 1117009263874179144) (lf 6107521091) (lf 6107521091)) (node (lf 61030076833871) (lf 134703329247300) (lf 61030076833871) (lf 61030076833871)) (node (lf 3482023) (lf 7453340371076686266388) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 7674755346455666966554) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 85769021210652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1144037459110920282) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 882790193923571720) (lf 2056413) (lf 2056413))) (node (node (lf 1140957193) (lf 116557292945492) (lf 7969930279830390702118) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1144008871808548908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 1130493675819008012) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 999910174259494920) (lf 3490073) (lf 3490073))) (node (node (lf 6107160603) (lf 85766739034136) (lf 1071978769453793374) (lf 6107160603)) (node (lf 15235326147) (lf 1144014369366818870) (lf 15235326147) (lf 15235326147)) (node (lf 15906676901) (lf 134702523777060) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 7453340366678639755276) (lf 3244369) (lf 3244369))) (node (node (lf 3020201989) (lf 126450683035672) (lf 3020201989) (lf 3020201989)) (node (lf 12249052440094292082700) (lf 1035951066443415624) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040960209) (lf 1130517868430622782) (lf 16040960209) (lf 16040960209)) (node (lf 3219847) (lf 7010456384819777716246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 94567328858156) (lf 882806693040783396) (lf 73735)) (node (lf 11879702695) (lf 9371981903129110954012) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 9150621011627589025888) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 792724797103849480) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812127763) (lf 125351037157387) (lf 8781623050071129653290) (lf 1812127763)) (node (lf 21072527386) (lf 7822284278442500816950) (lf 21072527386) (lf 21072527386)) (node (lf 105785658228184424664121374) (lf 1130493676355878932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 7453151215494289850380) (lf 3457321) (lf 3457321))) (node (node (lf 14832345243) (lf 1035922479140667416) (lf 7969930296323065118788) (lf 14832345243)) (node (lf 1026937276495052932) (lf 9150539929242110165056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 6125012668180596998164) (lf 3440987) (lf 3440987))) (node (node (lf 127005875298467) (lf 136347495776280) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 1026937269984608340) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267)) (node (lf 126452897726475) (lf 7969741119849947774998) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 614411) (lf 100064886964278) (lf 8191246171619522560036) (lf 614411)) (node (lf 11879702701) (lf 864785692227010604) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 134700106678280) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 882802288551657480) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 9329000538) (lf 7969885249331675054128) (lf 83418980732527781374738436)) (node (lf 140200686117047) (lf 954863182332723254) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401323098192) (lf 1103478675795738646) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359031) (lf 7010456379322219577356) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 1008911876090232856) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 8486529200181396406336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535475754) (lf 1130514568553513002) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506533) (lf 7674593213570546450452) (lf 3506533) (lf 3506533))) (node (node (lf 7181017131) (lf 8264961085922410414108) (lf 7181017131) (lf 7181017131)) (node (lf 15101206673) (lf 8486529211176512684116) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 936825693675814920) (lf 2007253) (lf 2007253)) (node (lf 9060433944) (lf 8191210135125922136086) (lf 9060433944) (lf 9060433944))))) (node (node (node (node (lf 1597573) (lf 85770967253020) (lf 7453250302382673575962) (lf 1597573)) (node (lf 95119232770189) (lf 954848888681562140) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 125351439925334) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 792716001010696200) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 9328836680) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 9371900847131911159852) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 138002265882632) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178773) (lf 909834881834975240) (lf 3178773) (lf 3178773))) (node (node (lf 100065692762246) (lf 1117018061242564708) (lf 936857586492899398) (lf 100065692762246)) (node (lf 869299194305118384) (lf 1144014369366687798) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 828759097855049740) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 116555346771992) (lf 11476983971) (lf 11476983971)) (node (lf 13826089098) (lf 125351037157448) (lf 13826089098) (lf 13826089098)) (node (lf 13503516619794991923246) (lf 138002266783818) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473779) (lf 7674728321559367811092) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 828753601907441700) (lf 2483134469)) (node (lf 1433647) (lf 1026906483659063324) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 1144039658134208602) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 972862187813158920) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 1008922874092453972) (lf 7453277332776530870314) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 9150593961442522431532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 134702523580428) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 999917870841004040) (lf 3326235) (lf 3326235))) (node (node (lf 85772310036618) (lf 1026906483658555416) (lf 7674737351848366751806) (lf 85772310036618)) (node (lf 14161633475) (lf 105559156654144) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 1130514568150859812) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424597) (lf 8781559983183671934988) (lf 3424597) (lf 3424597))) (node (node (lf 94569074278532) (lf 1026943867054456856) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 1035953265466703944) (lf 1695823) (lf 1695823)) (node (lf 16040730801) (lf 1103490773510832196) (lf 16040730801) (lf 16040730801)) (node (lf 3441021) (lf 6272631657866327261206) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1237127) (lf 1035922481355735084) (lf 972878685588357156) (lf 1237127)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 9372063005305799114848) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555360443678942) (lf 891803990382395400) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161191059) (lf 9329000534) (lf 909828291610361904) (lf 14161191059)) (node (lf 105565801250972) (lf 8486367065097252634678) (lf 105565801250972) (lf 105565801250972)) (node (lf 15034212558) (lf 134702523645972) (lf 15034212558) (lf 15034212558)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 100060390408216) (lf 7969903275824812474438) (lf 10537312397)) (node (lf 56629748359235) (lf 1026926274868330560) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 1130517866820010022) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 6493992585651732906004) (lf 3277151) (lf 3277151))) (node (node (lf 1035927981061849222) (lf 774704902646890524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1144030862041071700) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1103500669920936016) (lf 2023651) (lf 2023651)) (node (lf 94560952975371) (lf 7969759134248457289750) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1663115) (lf 1008906381418037302) (lf 8781559996377811468324) (lf 1663115)) (node (lf 11879686289) (lf 8486367059599694495788) (lf 11879686289) (lf 11879686289)) (node (lf 103971162662587912732344344) (lf 137999044263944) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 972874282441244680) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 139647037456474) (lf 8781560002974881234992) (lf 954848892909928580)) (node (lf 139650863194294) (lf 8486457137089800208438) (lf 139650863194294) (lf 139650863194294)) (node (lf 123710025179345) (lf 1130507970141470742) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 6125057699778824273932) (lf 3359035) (lf 3359035))) (node (node (lf 15101075613) (lf 1116998268757737496) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852103) (lf 1035933474525855808) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 138001058758704) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 7969759133148945661972) (lf 3424615) (lf 3424615))) (node (node (lf 95669055742090) (lf 9150404801462079504412) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 1035944469642133588) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 747678904554258440) (lf 8121147479) (lf 8121147479)) (node (lf 123151744958475) (lf 7453376400973216923670) (lf 123151744958475) (lf 123151744958475)))))) (node (node (node (node (node (lf 155659) (lf 126452897726488) (lf 8191327228716233981974) (lf 155659)) (node (lf 26941055131661) (lf 8486367050803601473564) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 123151745499222) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 882786895388639240) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 100064887128118) (lf 7453250308979743342630) (lf 95118293082253)) (node (lf 100067571941522) (lf 94564040376364) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007636) (lf 138000118136840) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178765) (lf 114361557975048) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 909831590682116158) (lf 1237015)) (node (lf 175926223028272) (lf 1008906378532274230) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 1130514567211335702) (lf 15101305041) (lf 15101305041)) (node (lf 3522875) (lf 7969732107153134878732) (lf 3522875) (lf 3522875))) (node (node (lf 123158188490896) (lf 123151745351704) (lf 123158188490896) (lf 123158188490896)) (node (lf 48933166948361) (lf 9372062987713613070400) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1130514568956166192) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 7969786154746709934100) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 85770967367708) (lf 936849887898239002) (lf 1335435)) (node (lf 130304007577765) (lf 954848890023739420) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 1144040757645852758) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 909809593067159560) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433739) (lf 126452897726536) (lf 7674728331454972461094) (lf 1433739)) (node (lf 135802102669479) (lf 1116987273641639980) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 134705073340424) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 909835981346619400) (lf 3211543) (lf 3211543))) (node (node (lf 1261021641035644936) (lf 1144040758250029158) (lf 972888582535184458) (lf 1261021641035644936)) (node (lf 6644342851) (lf 8486529194683838267446) (lf 6644342851) (lf 6644342851)) (node (lf 1603336999258325028) (lf 1130517866014703642) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 882806691430170636) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 125351037157400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7315529803) (lf 123151745499208) (lf 7315529803) (lf 7315529803)) (node (lf 16040911023) (lf 138003608961118) (lf 16040911023) (lf 16040911023)) (node (lf 3408249) (lf 7674755343157132083220) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 94567060275244) (lf 7453250307880231714852) (lf 11074117765)) (node (lf 3154468903) (lf 8412724189696705167388) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 139646433312858) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 882795691481792520) (lf 2089087) (lf 2089087))) (node (node (lf 1450129) (lf 1144030862041055243) (lf 999900283755282474) (lf 1450129)) (node (lf 16644513974) (lf 9371972904725949218860) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 6124985642184786214924) (lf 3211559) (lf 3211559))) (node (node (lf 1279072873654468628) (lf 819749693805658136) (lf 8781560010671462629438) (lf 1279072873654468628)) (node (lf 55531042054213) (lf 1116998268757803072) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 1130496976098770982) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424599) (lf 6493929535256949604372) (lf 3424599) (lf 3424599))) (node (node (lf 125355869642884) (lf 1035953265466703896) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1117019159478976584) (lf 5302214727) (lf 5302214727)) (node (lf 130857723101360) (lf 1103496271203270726) (lf 130857723101360) (lf 130857723101360)) (node (lf 3383707) (lf 7969732112650693017622) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899086345) (lf 1116987274916986924) (lf 7305793448880598712356) (lf 4899086345)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 9372063007504822370404) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 792726996127137800) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 139647305891926) (lf 7453340386469849055280) (lf 14161240211)) (node (lf 4228309039) (lf 100061598515254) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130525562193559572) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7231799293808627335180) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 1035927976698888216) (lf 8781623065464292442182) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 1008911876090445888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644882660) (lf 1130534359494672422) (lf 16644882660) (lf 16644882660)) (node (lf 3440993) (lf 7453223277486374420500) (lf 3440993) (lf 3440993))) (node (node (lf 3288653833) (lf 8412490002516081475612) (lf 3288653833) (lf 3288653833)) (node (lf 8781650092566125297862) (lf 1117009263874228308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 738667307118723080) (lf 2056371) (lf 2056371)) (node (lf 9328721944) (lf 891813891356016662) (lf 9328721944) (lf 9328721944))))) (node (node (node (node (lf 548883) (lf 136348502523928) (lf 7969732114849716273178) (lf 548883)) (node (lf 26941055082509) (lf 85767947354140) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076821) (lf 136347495645270) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 972858889278226440) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907479523466) (lf 105562445135936) (lf 7969786164642314584102) (lf 774704907479523466)) (node (lf 20669825044) (lf 94565114118188) (lf 20669825044) (lf 20669825044)) (node (lf 16644833497) (lf 16845832200) (lf 16644833497) (lf 16644833497)) (node (lf 3326221) (lf 882809985133166600) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 1117015861950873696) (lf 1071961177267748926) (lf 84022336846697872777953286)) (node (lf 106115691389105) (lf 1116992771199778870) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 828755799320117260) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 136347495497752) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095304) (lf 1026937269984591944) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906676909) (lf 1130534360165761072) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 936849887495585812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 85771235835932) (lf 8191210137324945391642) (lf 1597603)) (node (lf 130303739076749) (lf 1008892084881113116) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1026943867054456922) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 893021) (lf 747682203089190920) (lf 893021) (lf 893021))) (node (node (lf 1695919) (lf 136348502523976) (lf 7674755353052736733222) (lf 1695919)) (node (lf 135802505322647) (lf 1035922479141044268) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 1130484879725854732) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 1071965570347876360) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 139647037456490) (lf 999913478834339920) (lf 1269787)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 1130494776941264932) (lf 15369789605) (lf 15369789605)) (node (lf 3457357) (lf 972878683977744396) (lf 3457357) (lf 3457357))) (node (node (lf 368677) (lf 139646433148952) (lf 368677) (lf 368677)) (node (lf 7315529797) (lf 136347495645256) (lf 7315529797) (lf 7315529797)) (node (lf 140203773452463) (lf 1130512370872401982) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506553) (lf 6051225692985136201750) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 94563771711499) (lf 7453277329477995986980) (lf 13221798021)) (node (lf 7449468967) (lf 9150611967044938924060) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 9150612004428334268512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884563640382) (lf 972867685371379720) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1543675923) (lf 123154362794070) (lf 7674755355251759988778) (lf 1543675923)) (node (lf 21072691242) (lf 1144008871808679980) (lf 21072691242) (lf 21072691242)) (node (lf 69825364451415) (lf 1130534357749841932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375401) (lf 7010429357724455305228) (lf 3375401) (lf 3375401))) (node (node (lf 10537361557) (lf 94563771711512) (lf 7674737355146901635140) (lf 10537361557)) (node (lf 125358554259650) (lf 8412670166292385923136) (lf 125358554259650) (lf 125358554259650)) (node (lf 15504007335) (lf 1130507971215212582) (lf 15504007335) (lf 15504007335)) (node (lf 3342681) (lf 7453160227091591118868) (lf 3342681) (lf 3342681))) (node (node (lf 6912663591) (lf 126450951569432) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 1144050653250650184) (lf 7449731143) (lf 7449731143)) (node (lf 203417570787410) (lf 1130525565549002822) (lf 203417570787410) (lf 203417570787410)) (node (lf 3539327) (lf 7305658333195195957270) (lf 3539327) (lf 3539327)))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 7453376408669798318116) (lf 106507)) (node (lf 4362477585) (lf 9150404810258172526636) (lf 4362477585) (lf 4362477585)) (node (lf 48933972287513) (lf 1144050653250650218) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 909820588183601160) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 125353654517850) (lf 7969876242132420296752) (lf 46731190542357)) (node (lf 8523341855) (lf 100062672257078) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 1103473178237517846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 954868679756480536) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 1116998268757950528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 1130507971483648042) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 828753600833699860) (lf 3391845) (lf 3391845))) (node (node (lf 162730942431240) (lf 7822239228152575868956) (lf 162730942431240) (lf 162730942431240)) (node (lf 5436416017) (lf 1008922871877861460) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056518695862450) (lf 882782497342062600) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9060401176) (lf 999900282413105174) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 1138821) (lf 819740903148535836) (lf 7969741122048971030554) (lf 1138821)) (node (lf 103915728511147) (lf 85769021095964) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544182333624451366932) (lf 1117015860944044118) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 738672804676943880) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 1116998270033264704) (lf 909828290939273254) (lf 385035)) (node (lf 1396180759832092694) (lf 8412670155297269645356) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 51133398212635) (lf 134703462531080) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 972881979022753800) (lf 3260687) (lf 3260687))) (node (node (lf 10134634630) (lf 1144037459983581280) (lf 972885284000301124) (lf 10134634630)) (node (lf 12953559225) (lf 1035927976699183158) (lf 12953559225) (lf 12953559225)) (node (lf 15369789635) (lf 1130500273828397082) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7969759128750899150860) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1008922871206674456) (lf 11476967587) (lf 11476967587)) (node (lf 7181393995) (lf 1144030862041055304) (lf 7181393995) (lf 7181393995)) (node (lf 61030076833839) (lf 134703463465030) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359091) (lf 7969849205141493235732) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 1035913683047514123) (lf 7969903251635556663322) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1116978477548617756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 1035953265466703962) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056381) (lf 891797393312530440) (lf 2056381) (lf 2056381))) (node (node (lf 3288473613) (lf 116557561380948) (lf 8191327237512327004198) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8412724198492798189612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 1130494775330652172) (lf 761941) (lf 761941)) (node (lf 3522841) (lf 972891874627551240) (lf 3522841) (lf 3522841))) (node (node (lf 85232590831888008332066826) (lf 954848888546885656) (lf 7305793463174249873470) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 9372062982216054931510) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 138001058660388) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 7453376395475658784780) (lf 3342673) (lf 3342673))) (node (node (lf 6778363941) (lf 7114276888) (lf 6778363941) (lf 6778363941)) (node (lf 12249124504285802479628) (lf 123152416637000) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040960177) (lf 1130522266477199422) (lf 16040960177) (lf 16040960177)) (node (lf 3375485) (lf 7453178242589612261398) (lf 3375485) (lf 3375485)))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 891813892295540772) (lf 188423)) (node (lf 12819243183) (lf 1116978477548781596) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 9371981940512506298464) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388927) (lf 101166210138120) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10134659219) (lf 125353654517846) (lf 855785096081817648) (lf 10134659219)) (node (lf 12953559213) (lf 864791189785149494) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 1130494775867523092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 7674512144379207122956) (lf 3522857) (lf 3522857))) (node (node (lf 86322065875085) (lf 94565113888792) (lf 8191291225207982391364) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 9371900858127027437632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1103492970520854566) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 7453178241490100633620) (lf 3473755) (lf 3473755))) (node (node (lf 127005875364007) (lf 139646433312792) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966989007) (lf 1035944469373567060) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251)) (node (lf 85770966892568) (lf 6494019608349008805910) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1155211) (lf 100064618561590) (lf 8781541981979301953572) (lf 1155211)) (node (lf 12953460911) (lf 864785692495446060) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 137998641561608) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 891809487940616200) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 136347495645195) (lf 7674755358550294872112) (lf 117108525670547)) (node (lf 140200686117039) (lf 954863182601158710) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212121) (lf 1130500273559961622) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408183) (lf 7453178237092054122508) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 1026926274868150296) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 1026926275271098432) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535279146) (lf 1130517867088445482) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539301) (lf 7969741118750436147220) (lf 3539301) (lf 3539301))) (node (node (lf 7181033515) (lf 8412535038512355262492) (lf 7181033515) (lf 7181033515)) (node (lf 123159329751184) (lf 1026937270387376212) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023543) (lf 972854491231649800) (lf 2023543) (lf 2023543)) (node (lf 6039994379) (lf 7305793441184017317910) (lf 6039994379) (lf 6039994379))))) (node (node (node (node (lf 1204359) (lf 85771235688476) (lf 7453277323980437848090) (lf 1204359)) (node (lf 103915460059277) (lf 954848888949997596) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530389) (lf 1117018059967332438) (lf 119311307530389) (lf 119311307530389)) (node (lf 25233924214) (lf 101165136265224) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 9060433992) (lf 1071957877524906022) (lf 1187979)) (node (lf 105015777091751) (lf 1008900880974135340) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 134704133701640) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195157) (lf 936856480001851400) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 126450951569419) (lf 972886383511928902) (lf 13745439023113)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 1130511268944838682) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 7305703363693911605260) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 1117009263874179096) (lf 12013854883) (lf 12013854883)) (node (lf 13624688778) (lf 126450683002952) (lf 13624688778) (lf 13624688778)) (node (lf 13503584176538181550126) (lf 134704134553680) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506547) (lf 7969876226739257507860) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 1144000075715018763) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 3288719403) (lf 1035913683048022044) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 126450951569498) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 765702099425329160) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 1026937269984591883) (lf 7969786166841337839658) (lf 5436219409)) (node (lf 136902151184567) (lf 9371954890327439704108) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 138001058463756) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 1071975465952673800) (lf 3375389) (lf 3375389))) (node (node (lf 10403070090) (lf 1035913683047514136) (lf 7969885257028256448574) (lf 10403070090)) (node (lf 15235375299) (lf 1008911876090298432) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1103496268921569316) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 5682272796012252938260) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642914) (lf 1035951066443415576) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 125351439925320) (lf 5436465227) (lf 5436465227)) (node (lf 1941713) (lf 1103496271069052996) (lf 1941713) (lf 1941713)) (node (lf 3473789) (lf 6493992586751244533782) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1368199) (lf 1035922479140667403) (lf 999900283352629284) (lf 1368199)) (node (lf 16040452267) (lf 819749695013699628) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 9150621013826612281444) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443678910) (lf 909818389160312840) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403111059) (lf 136348502523990) (lf 936849889374634032) (lf 10403111059)) (node (lf 1564735) (lf 864791191127326774) (lf 1564735) (lf 1564735)) (node (lf 17047486687) (lf 138001058529300) (lf 17047486687) (lf 17047486687)) (node (lf 3326251) (lf 6051207673089068548108) (lf 3326251) (lf 3326251))) (node (node (lf 12684861589) (lf 954863182198259736) (lf 7969930297422576746566) (lf 12684861589)) (node (lf 56630687899719) (lf 1035933474257289280) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 1103500667102363686) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652230) (lf 7822194192156302082076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 1008922871206723668) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130525566220091472) (lf 2023635) (lf 2023635)) (node (lf 94567328481304) (lf 8191120063133374562326) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1155085) (lf 1026920779659116598) (lf 7969930278730879074340) (lf 1155085)) (node (lf 12953460881) (lf 864785693569187884) (lf 12953460881) (lf 12953460881)) (node (lf 103972048137830297584173080) (lf 134701180551176) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3211529) (lf 104465953177608) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747794) (lf 139646433181707) (lf 7969930285327948841008) (lf 116558702747794)) (node (lf 139650863194286) (lf 954863183674900534) (lf 139650863194286) (lf 139650863194286)) (node (lf 15101321433) (lf 1103489670912180246) (lf 15101321433) (lf 15101321433)) (node (lf 3391803) (lf 6272631652368769122316) (lf 3391803) (lf 3391803))) (node (node (lf 15101075601) (lf 1144019866924613656) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453641) (lf 9150620994035402981440) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 1130507971886301232) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 828759098391920660) (lf 3457383) (lf 3457383))) (node (node (lf 94569476931722) (lf 864776895194464284) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 765693303332175880) (lf 8121147447) (lf 8121147447)) (node (lf 123154631229464) (lf 7674737329858134196246) (lf 123154631229464) (lf 123154631229464)))))) (node (node (node (node (node (lf 286731) (lf 126450682494987) (lf 6272631660065350516762) (lf 286731)) (node (lf 59926672416811) (lf 864776897476165660) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 125351037190230) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 891794094777597960) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 105562176553024) (lf 828759099599880230) (lf 6346382602072256233604)) (node (lf 2523172) (lf 1008900880974020652) (lf 2523172) (lf 2523172)) (node (lf 15034163412) (lf 134701985955848) (lf 15034163412) (lf 15034163412)) (node (lf 3195149) (lf 118759604551688) (lf 3195149) (lf 3195149))) (node (node (lf 47830433718291) (lf 1035951066443415563) (lf 936853188446388286) (lf 47830433718291)) (node (lf 21475369022) (lf 1026920777310191670) (lf 21475369022) (lf 21475369022)) (node (lf 15101272273) (lf 1103496267982045206) (lf 15101272273) (lf 15101272273)) (node (lf 3277119) (lf 828753600296828940) (lf 3277119) (lf 3277119))) (node (node (lf 15033958544) (lf 125351037042712) (lf 15033958544) (lf 15033958544)) (node (lf 48933703852041) (lf 116554004594760) (lf 48933703852041) (lf 48933703852041)) (node (lf 892973) (lf 1130517867491098672) (lf 892973) (lf 892973)) (node (lf 3539307) (lf 882806691967041556) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597579) (lf 85767678558219) (lf 972878684917268506) (lf 1597579)) (node (lf 103915728511117) (lf 9150539909450900865052) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 136347495776342) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711884985) (lf 936831191234035720) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 126450682888203) (lf 7969876236634862157862) (lf 1695883)) (node (lf 100617327796375) (lf 1144008871808516140) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 138003608223752) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 936857579513495560) (lf 3227927) (lf 3227927))) (node (node (lf 1261056275853262868) (lf 1144040757645852683) (lf 999910180299456586) (lf 1261056275853262868)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 13134568224772871192612) (lf 1130522264061280282) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490121) (lf 891813890684928012) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 126450683002904) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 125351037190216) (lf 5436432397) (lf 5436432397)) (node (lf 17114718415) (lf 134706147819630) (lf 17114718415) (lf 17114718415)) (node (lf 3424633) (lf 7969930269934786052116) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 954857684640038923) (lf 7969759141945038684196) (lf 13221601413)) (node (lf 4228243499) (lf 9150593952646429409308) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 1144050653250650202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975227999) (lf 891802890870751240) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1712273) (lf 9060434006) (lf 1071957877793341482) (lf 1712273)) (node (lf 136352328261814) (lf 9150620983040286703660) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1103496267310956556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 6272559594774731063308) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873654468620) (lf 864785690750451736) (lf 7969930293024530235454) (lf 1279072873654468620)) (node (lf 6778691653) (lf 1144019866924679232) (lf 6778691653) (lf 6778691653)) (node (lf 13208400238163494748198) (lf 1130500274633703462) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 828744804740546580) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 125351439925272) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1144040757645852744) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1130517868967493702) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 6494001593950499291158) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4899151881) (lf 1144008871808172043) (lf 7453367401470543560740) (lf 4899151881)) (node (lf 3288719405) (lf 8412535047308448284716) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769429) (lf 1117019159479009382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 101166478606344) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 123151745499147) (lf 7969849220534656024624) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 1008906378532159542) (lf 4228309023) (lf 4228309023)) (node (lf 53332690051153) (lf 1130534358286712852) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375413) (lf 7453160222693544607756) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 100062672109592) (lf 8191327260602071187536) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 1026926274868363328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084363) (lf 1130500274902138922) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 7674584206371291693076) (lf 3490145) (lf 3490145))) (node (node (lf 3288637449) (lf 774704904928591900) (lf 3288637449) (lf 3288637449)) (node (lf 1712209) (lf 1144030862041104468) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 765688905285599240) (lf 1859795) (lf 1859795)) (node (lf 116557292929048) (lf 909828289865531414) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548899) (lf 136347495104523) (lf 828753601236353050) (lf 548899)) (node (lf 11068532859376786292772) (lf 1008892084880998428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972254741) (lf 139646433181782) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 999880487445102600) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907278172292) (lf 1008911878707740736) (lf 855785095410728998) (lf 774704907278172292)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 138001460477960) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162383) (lf 891817184522125320) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 1117015860944044043) (lf 891820490707484740) (lf 84023517438318590189256710)) (node (lf 12953575609) (lf 1144014369366655030) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 1130493676758532122) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 7010528436916257636364) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 139646433034264) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039078920) (lf 1035944469373550664) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 134702926594110) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 972878684514615316) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880637963) (lf 7453367395972985421850) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1026906483659030556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 123152416637018) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502253148) (lf 101165404733448) (lf 25502253148) (lf 25502253148))) (node (node (lf 927837190414745734) (lf 136348770959432) (lf 7969903258232626429990) (lf 927837190414745734)) (node (lf 135801968320663) (lf 94565114265644) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 1130488178260787212) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 936859778536783880) (lf 3408153) (lf 3408153))) (node (node (lf 50029725442067) (lf 774704900767711256) (lf 999917876880851032) (lf 50029725442067)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130496975964553252) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490125) (lf 999900281742016524) (lf 3490125) (lf 3490125))) (node (node (lf 6778363941) (lf 123151745499160) (lf 6778363941) (lf 6778363941)) (node (lf 5436383245) (lf 139646433181768) (lf 5436383245) (lf 5436383245)) (node (lf 1144045712428351662) (lf 1103492972131467326) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539321) (lf 6125012669280108625942) (lf 3539321) (lf 3539321)))) (node (node (node (lf 882795696851353733) (lf 94567328825388) (lf 7969786163542802956324) (lf 882795696851353733)) (node (lf 7449600047) (lf 9371972895929856196636) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 9371972933313251541088) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 999889283538255880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812111379) (lf 123151745466379) (lf 7969903260431649685546) (lf 1812111379)) (node (lf 21072691226) (lf 9372062976718496792620) (lf 21072691226) (lf 21072691226)) (node (lf 69825364451407) (lf 1130485979774369812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 7231790286609372577804) (lf 3408169) (lf 3408169))) (node (node (lf 10537361549) (lf 94564040146968) (lf 7969885260326791331908) (lf 10537361549)) (node (lf 116561454579844) (lf 8486457142587358347328) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577847527) (lf 1103489671985922086) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 7969669061156398088212) (lf 3359067) (lf 3359067))) (node (node (lf 88859811120685952352403462) (lf 1117019159478976536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 116554273046612) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1103512763877933126) (lf 2023669) (lf 2023669)) (node (lf 9059893259) (lf 7453232285785140805654) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 221195) (lf 954863185889493046) (lf 7674737337554715590692) (lf 221195)) (node (lf 11215908654132681342992) (lf 9371765739143089799212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 134699569741832) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 972870983906312200) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 126452897726554) (lf 7453376415266868084784) (lf 5704458261)) (node (lf 96114251527134608588390430) (lf 1116992771199664182) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457348688) (lf 1130494776001740822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506485) (lf 6493947545257412608012) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 105558888153112) (lf 6375596059) (lf 6375596059)) (node (lf 126457193447558) (lf 8412724209487914467392) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076604459) (lf 1103489672254357546) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7305658332095684329492) (lf 3424613) (lf 3424613))) (node (node (lf 1400875) (lf 819740899860201500) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 9150593983432754987092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 891789696731021320) (lf 2040053) (lf 2040053)) (node (lf 5771558923) (lf 1071957876451164182) (lf 5771558923) (lf 5771558923))))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 8191102050933888303130) (lf 1204357)) (node (lf 97318390292621) (lf 1116978477548503068) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 1144037459110920278) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144050661371723958) (lf 747680004065902600) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 385055) (lf 116557292929096) (lf 936849888703545382) (lf 385055)) (node (lf 1396180759362191382) (lf 954857686116761644) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909840411) (lf 138001997414408) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 999903577189629960) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 1035953265466703883) (lf 999906881764573252) (lf 100065692762246)) (node (lf 12953559217) (lf 100062672404534) (lf 12953559217) (lf 12953559217)) (node (lf 15369789603) (lf 134702523695130) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8191120057635816423436) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 1026937269984591896) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 6040502344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 138001998348358) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 7305793440084505690132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 85771235967004) (lf 8191264180520473935898) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1144000075715493916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 125351439925338) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 909811792090447880) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 116554273030155) (lf 828759099868315690) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 8486511174787770613804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1130496974353940492) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 999913472794427400) (lf 3162395) (lf 3162395))) (node (node (lf 85772310036618) (lf 85767678558232) (lf 7969876249829001691198) (lf 85772310036618)) (node (lf 14161600707) (lf 954868679756546112) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1103489671851704356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375445) (lf 7674755338759085572108) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565667) (lf 136347495645208) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285399777292) (lf 1117015860944044104) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1958097) (lf 1130525565012131902) (lf 1958097) (lf 1958097)) (node (lf 3391869) (lf 8191048005539336503318) (lf 3391869) (lf 3391869)))) (node (node (node (lf 319495) (lf 1008900883859898412) (lf 909828290805055524) (lf 319495)) (node (lf 16040468655) (lf 1144000075715657756) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 1117015860944126048) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310257855) (lf 855775192826560520) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 126452897726550) (lf 882806693846089776) (lf 10403094675)) (node (lf 12953559197) (lf 864791190053584950) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 1130496974890811412) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 7969660049559096819724) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186381) (lf 1116987273641295896) (lf 8191327254005001420868) (lf 103914386186381)) (node (lf 125358554259588) (lf 105559156768832) (lf 125358554259588) (lf 125358554259588)) (node (lf 15503777959) (lf 1130514568285077542) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 6125057704176870785044) (lf 3490139) (lf 3490139))) (node (node (lf 819750800901554310) (lf 1144050653250650136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 116555346788436) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219)) (node (lf 85763786211339) (lf 828755799991205910) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1269899) (lf 100064886997046) (lf 7674755351953225105444) (lf 1269899)) (node (lf 106114751766673) (lf 8265006130714777223212) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 134700240912392) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 909823886718533640) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 136348770959450) (lf 7969903263730184568880) (lf 117108525670533)) (node (lf 140200551833775) (lf 8265096208204882935862) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212113) (lf 134702523662358) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 8191048000041778364428) (lf 3424567) (lf 3424567))) (node (node (lf 12953297041) (lf 1035933474257109016) (lf 12953297041) (lf 12953297041)) (node (lf 48933166964805) (lf 9150611986836148224064) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355929156955920744490) (lf 1130525563669954602) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359079) (lf 6494019607249497178132) (lf 3359079) (lf 3359079))) (node (node (lf 90068884478223274941366282) (lf 8486322014807327686684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 675621309442588680) (lf 8523817079) (lf 8523817079)) (node (lf 9328869400) (lf 7453367393773962166294) (lf 9328869400) (lf 9328869400))))) (node (node (node (node (lf 1335431) (lf 954848891969896476) (lf 882806692369694746) (lf 1335431)) (node (lf 130303739125901) (lf 8265096193911231774748) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 1144039658134208598) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 855766396733407240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 6040387595) (lf 7453340380972290916390) (lf 1187975)) (node (lf 105015777091735) (lf 1026915279752052780) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 138002668584968) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227925) (lf 972885277557686280) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 1117019160485757030) (lf 999907981276201030) (lf 48929945346069)) (node (lf 4765294659) (lf 8486511180285328752694) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1130512368456482842) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7453277316283856453644) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 1144030862041055256) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 7114244168) (lf 113263322349706) (lf 113263322349706)) (node (lf 110621361574202983892762670) (lf 138002669437008) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539315) (lf 7674737328758622568468) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 1144000076588236828) (lf 7453232293481722200100) (lf 2483200005)) (node (lf 3288719399) (lf 85769021243420) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 1117019159478976602) (lf 65427317907527) (lf 65427317907527)) (node (lf 1941693) (lf 792723697592205320) (lf 1941693) (lf 1941693))) (node (node (lf 1187981) (lf 1035944471588290644) (lf 855785095679164458) (lf 1187981)) (node (lf 12886417590) (lf 8486529189186280128556) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 1130507969470382092) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 5534689831825006821388) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 85769020735512) (lf 7674755366246876266558) (lf 1286173)) (node (lf 1613893) (lf 1026926274868215872) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 1130517866685792292) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490133) (lf 6051207677487115059220) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 123152416636952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1117018059967332424) (lf 5436465223) (lf 5436465223)) (node (lf 1941681) (lf 1103500669115629636) (lf 1941681) (lf 1941681)) (node (lf 3506557) (lf 828752501456273430) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 1071957877390688292) (lf 1630343)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 9371981942711529554020) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443547838) (lf 936839987327189000) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013723795) (lf 136347495612427) (lf 972878686393663536) (lf 12013723795)) (node (lf 4362592311) (lf 9150449851752004452406) (lf 4362592311) (lf 4362592311)) (node (lf 139653010940110) (lf 1130507970007253012) (lf 139653010940110) (lf 139653010940110)) (node (lf 3440941) (lf 6124994649384040972300) (lf 3440941) (lf 3440941))) (node (node (lf 14832345237) (lf 100061329932312) (lf 8191291226307494019142) (lf 14832345237)) (node (lf 56630687883331) (lf 105560230510656) (lf 56630687883331) (lf 56630687883331)) (node (lf 16711999717) (lf 1130522264866586662) (lf 16711999717) (lf 16711999717)) (node (lf 3342687) (lf 7010501419716539875348) (lf 3342687) (lf 3342687))) (node (node (lf 8486322024707295297670) (lf 774704903586414620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1026937269984641108) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 1130534362313244752) (lf 2023603) (lf 2023603)) (node (lf 100064618266648) (lf 828759098526138390) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 24740957921293) (lf 1035927978913873974) (lf 8191327236412815376420) (lf 24740957921293)) (node (lf 864788446912544912) (lf 9150449846254446313516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103972048106303450790821912) (lf 137999715434504) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227913) (lf 107764488110088) (lf 3227913) (lf 3227913))) (node (node (lf 116558232961156) (lf 139647305891930) (lf 8191327243009885143088) (lf 116558232961156)) (node (lf 1144019871287656622) (lf 9150539923744552026166) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321425) (lf 1103490770423824406) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 6493992581253686394892) (lf 3440955) (lf 3440955))) (node (node (lf 12886179984) (lf 116553870278680) (lf 12886179984) (lf 12886179984)) (node (lf 48933166964745) (lf 9371981922920320254016) (lf 48933166964745) (lf 48933166964745)) (node (lf 893035) (lf 1103489672657010736) (lf 893035) (lf 893035)) (node (lf 3359083) (lf 7305703368091958116372) (lf 3359083) (lf 3359083))) (node (node (lf 95668988559498) (lf 864776896133988380) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839151171) (lf 1117009263874359380) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 792714901499052040) (lf 8523800679) (lf 8523800679)) (node (lf 125353386082328) (lf 7674755344256643710998) (lf 125353386082328) (lf 125353386082328)))))) (node (node (node (node (node (lf 548875) (lf 126453166161944) (lf 6493992588950267789338) (lf 548875)) (node (lf 24741897609229) (lf 954848888547246108) (lf 24741897609229) (lf 24741897609229)) (node (lf 116562394103954) (lf 126450683035734) (lf 116562394103954) (lf 116562394103954)) (node (lf 7986667575) (lf 909808493555515400) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 105558888153099) (lf 7305703377987562766374) (lf 702640716170477700)) (node (lf 2523156) (lf 1026915279751938092) (lf 2523156) (lf 2523156)) (node (lf 136354476007636) (lf 138000520839176) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 122058139484168) (lf 3244301) (lf 3244301))) (node (node (lf 47830836387863) (lf 123154362876000) (lf 972881985465417790) (lf 47830836387863)) (node (lf 21475369008) (lf 1035927976699150390) (lf 21475369008) (lf 21475369008)) (node (lf 1013431976714764496) (lf 1130517865746268182) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 126450682888216) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095364) (lf 116554273030216) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941733) (lf 1103500667773452336) (lf 1941733) (lf 1941733)) (node (lf 3162479) (lf 891813891221798932) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 85771235803164) (lf 999900282681540634) (lf 1335443)) (node (lf 130304007577741) (lf 9371900838335818137628) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 139646433312854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 972859988789870600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 9060565064) (lf 7674737338654227218470) (lf 1433735)) (node (lf 105015642742935) (lf 1008900880974168108) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 138004682096648) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 972886377069330440) (lf 3277079) (lf 3277079))) (node (node (lf 10330573011789929414664) (lf 136347495776267) (lf 1071967774337515594) (lf 10330573011789929414664)) (node (lf 5570650179) (lf 9150611981338590085174) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750348836) (lf 1130525562596212762) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3195211) (lf 909828289194442764) (lf 3195211) (lf 3195211))) (node (node (lf 303139) (lf 7114244120) (lf 303139) (lf 303139)) (node (lf 7315480645) (lf 126450683035720) (lf 7315480645) (lf 7315480645)) (node (lf 17114718383) (lf 138004682702958) (lf 17114718383) (lf 17114718383)) (node (lf 3449251) (lf 8191291198819703324692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 954857688331354156) (lf 828759099465662500) (lf 11074183301)) (node (lf 7449468971) (lf 9371954881531346681884) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 8486529217773582450784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 909817289648668680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027202705) (lf 6040502283) (lf 7453340383171314171946) (lf 14027202705)) (node (lf 16644571321) (lf 9371981911925203976236) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 1130517865075179532) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 6493920523659648335884) (lf 3260711) (lf 3260711))) (node (node (lf 10478164980977407000588) (lf 94562832187416) (lf 8191327250706466537534) (lf 10478164980977407000588)) (node (lf 125908377182403) (lf 954868679890862144) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 134702523793446) (lf 16040911075) (lf 16040911075)) (node (lf 3178841) (lf 7010438369321756573716) (lf 3178841) (lf 3178841))) (node (node (lf 6912532515) (lf 1117018059967332376) (lf 6912532515) (lf 6912532515)) (node (lf 7449731147) (lf 136347495776328) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 1103500669249847366) (lf 974931) (lf 974931)) (node (lf 3441023) (lf 828753600967917590) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760533807327459983364) (lf 1144008872681259052) (lf 7969876235535350530084) (lf 79791760533807327459983364)) (node (lf 4362477613) (lf 8486322023603420708908) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332377) (lf 1144040757645885542) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 882798990016725000) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 123154631229530) (lf 7305793455477668479024) (lf 1220629)) (node (lf 8523341879) (lf 1026920777310076982) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 1130488178931875862) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 7674521151578461880332) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 1144014369366392856) (lf 8781623070961850581072) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 1035933474257322048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084331) (lf 134702523826218) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 7969732111551181389844) (lf 3514795) (lf 3514795))) (node (node (lf 162730942447652) (lf 9150359765465805717532) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465225) (lf 8412724220483030745172) (lf 5436465225) (lf 5436465225)) (node (lf 1859763) (lf 792710503452475400) (lf 1859763) (lf 1859763)) (node (lf 116553869885451) (lf 936849887629803542) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647305891864) (lf 7305658335394219212826) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1026906483658915868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200349672429731908) (lf 1026943867054456918) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783975) (lf 1071938082556772360) (lf 17114783975) (lf 17114783975))) (node (node (lf 253969) (lf 1008911876090232843) (lf 882806693175001126) (lf 253969)) (node (lf 34638307581975) (lf 1144008871808401452) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 134703328296968) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 909831583300042760) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 1144037459715145824) (lf 909834889216999492) (lf 84023517546408279781031942)) (node (lf 12953575601) (lf 1008906378532306998) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7305676342096147333132) (lf 3506497) (lf 3506497))) (node (node (lf 6644097059) (lf 116554004594712) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 116555346772040) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 138001461477438) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342703) (lf 999900282278887444) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 7453376403172240179226) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1035913683047989276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834291348) (lf 1117015860944044122) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056429) (lf 855768595756695560) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 139647037456456) (lf 8781559997477323096102) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1116987273641672748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794717) (lf 1103472078054785036) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 972888576092618760) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 819740897712504856) (lf 1071975470918910040) (lf 6107144219)) (node (lf 14161584323) (lf 1116992771199942710) (lf 14161584323) (lf 14161584323)) (node (lf 15906676933) (lf 1130500274499485732) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 1071957875780075532) (lf 3178833) (lf 3178833))) (node (node (lf 827429) (lf 125351037190168) (lf 827429) (lf 827429)) (node (lf 12249124504285802479684) (lf 1026943867054456904) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958125) (lf 1130514569895690302) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 94564040146955) (lf 855785095276511268) (lf 1105927)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 1035951066711900256) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 1071946878649925640) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5570207763) (lf 123154631229526) (lf 8191327239711350259754) (lf 5570207763)) (node (lf 172627486654490) (lf 864791188845625398) (lf 172627486654490) (lf 172627486654490)) (node (lf 69825364451359) (lf 1130488178797658132) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424553) (lf 7305577262904345001996) (lf 3424553) (lf 3424553))) (node (node (lf 12684861595) (lf 1026915279751708696) (lf 8191246189211708604484) (lf 12684861595)) (node (lf 125357547602052) (lf 954868681233039424) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1103490771497566246) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 8191029990041315360788) (lf 3391835) (lf 3391835))) (node (node (lf 127005338427555) (lf 1144040757645852696) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448523) (lf 1008922871206690900) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 1130534361642156102) (lf 2056437) (lf 2056437)) (node (lf 9060401163) (lf 7674593214670058078230) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 352267) (lf 100064618528822) (lf 7969885242734605287460) (lf 352267)) (node (lf 106114751783085) (lf 864785691287486508) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 137998104625160) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 101166881308680) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 126450683035659) (lf 7674737344151785357360) (lf 5704491029)) (node (lf 106115691372719) (lf 1144014369366540342) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 1130496975025029142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 828747003226963980) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 105559156588568) (lf 4228112407) (lf 4228112407)) (node (lf 126457663250566) (lf 9150593972437638709312) (lf 126457663250566) (lf 126457663250566)) (node (lf 13355938164705535475786) (lf 1130512369530224682) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457381) (lf 7453232284685629177876) (lf 3457381) (lf 3457381))) (node (node (lf 58827026571307) (lf 819740900128636956) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206735) (lf 9371954912317672259668) (lf 15101206735) (lf 15101206735)) (node (lf 2007269) (lf 909804095508938760) (lf 2007269) (lf 2007269)) (node (lf 9328836632) (lf 7969849206241004863510) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 1335429) (lf 864776894657298443) (lf 828755800259641370) (lf 1335429)) (node (lf 130304007577771) (lf 1144000075715379228) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544200349672429617172) (lf 1035953265466703958) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039929) (lf 765694402843820040) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 9060401224) (lf 972878685722574886) (lf 647199)) (node (lf 105015777091763) (lf 9150539918246993887276) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 134703730999304) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 891820483057057800) (lf 3326223) (lf 3326223))) (node (node (lf 12215050374) (lf 1117018059967332363) (lf 909835988728627270) (lf 12215050374)) (node (lf 12953526449) (lf 1116992771199811638) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8781415867995595816972) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 1035944469373550616) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 123151745466440) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826438291535) (lf 134703731900490) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 7453367392674450538516) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 8781559990880253329434) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 1008892084881145884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641470535) (lf 1117018059967332442) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 936833390257324040) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 116557561413716) (lf 7305703380186586021930) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1008900881645305900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761885) (lf 1130500272888872972) (lf 761885) (lf 761885)) (node (lf 3195163) (lf 1071971067906097160) (lf 3195163) (lf 3195163))) (node (node (lf 10470252682) (lf 85767946993688) (lf 7453376422963449479230) (lf 10470252682)) (node (lf 15235342531) (lf 105558888218688) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8191264172823892541452) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 139646433181720) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285802430476) (lf 1144037459110920264) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1958065) (lf 1130534361105285182) (lf 1958065) (lf 1958065)) (node (lf 3416479) (lf 6125057705276382412822) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 936849888569327652) (lf 581639)) (node (lf 11745452199) (lf 9372062967922403770396) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 1144037459111002208) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 882796790993436680) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 126450683002891) (lf 891813893100847152) (lf 12013707411)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 1130500273425743892) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230797) (lf 864791188308672536) (lf 8781623064364780814404) (lf 121506572230797)) (node (lf 1630279) (lf 1008911876090413120) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1103496269055787046) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 6272631656766815633428) (lf 3539291) (lf 3539291))) (node (node (lf 1035923583015338118) (lf 6715389547731715719196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1117009263874195540) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439)) (node (lf 85771235328024) (lf 7453250300183650320406) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1400971) (lf 1008906378532012043) (lf 7969903257133114802212) (lf 1400971)) (node (lf 12953460909) (lf 8412580083304722071596) (lf 12953460909) (lf 12953460909)) (node (lf 103972048137830297584173128) (lf 137998775795720) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3383707) (lf 936845484885409800) (lf 3383707) (lf 3383707))) (node (node (lf 85771907383428) (lf 139646433181703) (lf 8191264192615101841456) (lf 85771907383428)) (node (lf 105565935550638) (lf 8412670160794827784246) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321437) (lf 138001058545686) (lf 15101321437) (lf 15101321437)) (node (lf 3522871) (lf 8781343810401557757964) (lf 3522871) (lf 3522871))) (node (node (lf 15100780689) (lf 105560230330392) (lf 15100780689) (lf 15100780689)) (node (lf 40136939708425) (lf 9371972915721065496640) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 1130534359763107882) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408231) (lf 7453250299084138692628) (lf 3408231) (lf 3408231))) (node (node (lf 783720904639398026) (lf 819740901202378780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 9371972926716181774420) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 738671705165299720) (lf 8121147495) (lf 8121147495)) (node (lf 123154362794008) (lf 7674728322658879438870) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1597575) (lf 954848888546885643) (lf 891813891624452122) (lf 1597575)) (node (lf 103915728511141) (lf 8412670146501176623132) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 126450951569494) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924184) (lf 882787994900283400) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433745) (lf 123154362794056) (lf 7969849215037097885734) (lf 1433745)) (node (lf 135802505339063) (lf 1035922479141011500) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 134704670638088) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277077) (lf 999906875724562440) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346057) (lf 1117019159478976523) (lf 1071965575314260038) (lf 48929945346057)) (node (lf 5033730115) (lf 1008906379203444790) (lf 5033730115) (lf 5033730115)) (node (lf 1603340847750594628) (lf 1103492969715548186) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3342663) (lf 7969786150348663422988) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 6040502296) (lf 12013887651) (lf 12013887651)) (node (lf 5436432453) (lf 136347495612488) (lf 5436432453) (lf 5436432453)) (node (lf 17114718439) (lf 134704671424600) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 7969885233938512265236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 819749699509993516) (lf 7969741127546529169444) (lf 4630683653)) (node (lf 4228259887) (lf 1116978477548650524) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 1144040757645852762) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 101166075904008) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 1035944469373550603) (lf 909828291207708714) (lf 11879456909)) (node (lf 136352328261814) (lf 1026915280154820652) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160135106716) (lf 1103489670241091596) (lf 123160135106716) (lf 123160135106716)) (node (lf 3490077) (lf 5682263784414951669772) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 1116978477548142616) (lf 7969903271426765963326) (lf 15944730714125)) (node (lf 5704851525) (lf 1035933474257174592) (lf 5704851525) (lf 5704851525)) (node (lf 61029808136231) (lf 1130525563267301412) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 6124994653782087483412) (lf 3539285) (lf 3539285))) (node (node (lf 125355399856260) (lf 1117015860944044056) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 1144039658134208584) (lf 6376005711) (lf 6376005711)) (node (lf 15906513073) (lf 1103512763743715396) (lf 15906513073) (lf 15906513073)) (node (lf 3539325) (lf 7453223278585886048278) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1677795333) (lf 94565113888779) (lf 7453340379872779288612) (lf 1677795333)) (node (lf 16040452263) (lf 819749695953223724) (lf 16040452263) (lf 16040452263)) (node (lf 48934106505241) (lf 1117018059967381604) (lf 48934106505241) (lf 48934106505241)) (node (lf 1148555359906676926) (lf 972868784883023880) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161207443) (lf 139647037456470) (lf 999900284157935664) (lf 14161207443)) (node (lf 8523358271) (lf 954863182198407222) (lf 8523358271) (lf 8523358271)) (node (lf 139653010940110) (lf 1130512368053829652) (lf 139653010940110) (lf 139653010940110)) (node (lf 3457325) (lf 6272568601973985820684) (lf 3457325) (lf 3457325))) (node (node (lf 12684861581) (lf 1008906378532012056) (lf 8781587036667273412678) (lf 12684861581)) (node (lf 56630687948871) (lf 1116998268757917760) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040039) (lf 1130525563401519142) (lf 2040039) (lf 2040039)) (node (lf 3375457) (lf 7231862348601457147924) (lf 3375457) (lf 3375457))) (node (node (lf 3288653861) (lf 774704903854850076) (lf 3288653861) (lf 3288653861)) (node (lf 16040714439) (lf 1035944469373599828) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419)) (node (lf 100064886702104) (lf 7453277321781414592534) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 3020136461) (lf 1035927976698888203) (lf 8781623046772594769956) (lf 3020136461)) (node (lf 12282388643) (lf 954857684640268332) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297584074776) (lf 134701314785288) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260681) (lf 108863999754248) (lf 3260681) (lf 3260681))) (node (node (lf 954848892909928580) (lf 1026943869403299936) (lf 882809992917844030) (lf 954848892909928580)) (node (lf 139650796011694) (lf 9371900852629469298742) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709890961617) (lf 1130512368188047382) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 828752500785184780) (lf 3473723) (lf 3473723))) (node (node (lf 15033663632) (lf 5771952152) (lf 15033663632) (lf 15033663632)) (node (lf 48933703852101) (lf 1116998268758081600) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 1130512369932877872) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 7453277320681902964756) (lf 3391851) (lf 3391851))) (node (node (lf 1417261) (lf 864776896402423836) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1144030862041235540) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 101165002031112) (lf 8523800663) (lf 8523800663)) (node (lf 125351036649483) (lf 7969903249436533407766) (lf 125351036649483) (lf 125351036649483)))))))
set_option maxRecDepth 524288 in
private def p39422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bae03c8398a5d30a14973d2230c354a6603886292532344404c868f0cca1adc099849509c235d2972d25d016e320a971c07301114ace3148d172566368a970c13d02654b7e1008cb0a5674acc93752dd8c52178c2eb926d056a0bfa96dcd550a7e370296cc7b10d094b5e6878d210a7e473468e51958b9618b48ca87928cef19dc32652d59b8a4b3c6ed52d38a4249962e592650ed11b0e36192d18f621b52967c3dd25754b3634687af0d054afe1e792bea5970f1c1e58dc08cdf1c7c04c866f0d2d4b2633492c78d220262962c79f0e314b0e02a80571aa14b060c381fca57f01cc1cc52bd864a10fc1b352bb8c52138295cd23d04b24ade01381fca56705e426e52b1878e0f2c948cd83239a35fa945d1cd1b9532ee945927b24ba4a4465d8d68a55f1a94085528f8192034491e8d1099774abc6d3928b252249ec12e862905f60bfc1538cbb19ee016c947816900a602cc1018301048e01bc95892b3015a4ad61dc86e2a56718bc06285c2a56301e4430856d1b314a3e68b923d002a009c0dc928ea55f4a446bc529380f20f3c056529184ba49b2945c25d00b64a440c8929325154aa69548098a55b1e7c35252ab8d4a1e7c34852a98d264a6e8dd810aa517097405e9291032201cc945805b1b4e18a417d82ff015a0c041539281253607fc94f81d72552345c6bc82410772155467b8053255602dc37152ab80a60ee464a8c8325560f3c1e991a9193232942b6843f18114aae120929d0dc7026434a826d0cdb19b437152a999ee05a468b52a7a33a170a952d2a31a4e05c467352a382d205b468452a18ada340a94fc06d00de344294ec0bb016e327294dc191008606e294ccd1102d233ba929c07302b2494a350c7af0d41495692a8678a52f10fc087529584ba016c949c29b03a94a4612e862905fe0a6c947cd33251b35e40f28c8aa51706640fe5289835e303a943c62906160a6c17c528580e6021a941c16902154a060a6926ea4ff49c493d527d8f621ada93dc6330c5e08cc11b807704b249da93cc23724ef064c0fe527587b2138238ac7af0e2949ce3d8868ea4e318a4934c253061e0bea6d3d2691b4d49be03a8136a49b178c2eb805900b60ad49265269a4d249b6314830d05f504460698110a4d3094c6c5825d24d2358a935c6a70f161b1a934c1e3194d499e3d8869aa4cb1f0c3c9525d80ee49728d7c079235d1b2633686c8a4c71f143bfc7b70efd498614e8110a4bf1b2404c866d0d29497612c81f8838746746ef41bb8376005c0e1525b8c520a7418682f8a4af01d492b525989c2377a92bc0db027549563d7868ca4a70104042525187920f14927cdcf239a375a926c629014e0bfa925c6292493027c17f5247884603f28c0d1810c31491602e832b06d9490e00c802b037149062fe864b0cef1f0433b87b38f6618b291fc94b08ba251a91ec075027548ee1ee84e0a473117455251838bea460a91bc3dd0a0d48d6314923384c20bea37bc59f0cb519d633a86f6a4630b3437c86770f42186a905d20b0df106760cd819d0bd5481e2579206a45f17c4320522d896213aa915c5f70c3148a60978142a44f17d432651f3a3e61be2912c28724471e8c910c7b70dcd487e3b186718ce21e9430c521d8f4a19c43868302a4371e8430e52198c060d6c222520f8c5a13b490787b4a42f18342f682bb0c4d19ce3b286730e1e0c12384c6770e1148560c980430379484e300864c8de31f0c378521189d21cdc907c7b70ec11ba637483050ce21c32906c7c124171f0c3725209850e46ce31691b30dd1481e1f484e8a40b0424149520383960a423cbc7970b95480635e87398f4e1ce23a6c74d0f861aea8ffc6290c12196a732ce7b1cca0b2471651fd8dda04a4358c6730d6147ee032845f1c4d47e63aa87670e0147de39a91f58f861d328f9c7c30f4147c6061827ca3df1cd43a0c7c30e8147968f285eaa3db1af48f5c7a70dd147a613d82730159479e2d78640a3cb009c014851aa3c70b5432051e184ae07da8efc61923bb13a48edc7a50f4e1d8a8ecc60105c20a428ebc45123ab0fdc20751d3802a00a41a651d180920d528e7c0d701ed473603c83d706660e728e5c0d301ed472607b8027037d471e05084d8a38b18a48e1c2d30c814706050817ea37f01741b451bd8e3646ee3c586a68aa715242a985eaa3730294054802ca36f149c8dac62d0eda46ce3d387b8832b06540cb85eaa36301e465291af87b20e728d6c60909b546ae312848c9f430f4c26c4f4f9f523d3c21a8fa0a35318a48ce91a2a34f17b43048626a34b140c32051a39932125465251a182fe13dc320439780f20cb41cb519f87a20dae02e832b06d5467627e83d309b90e5e1e78396a33718b418187b50f6e1c2a8ccc5fb08e618728cbc4a9072615f424c862d0e9a46563e187b2a327096c0fc51918c3614848c7c7a30ed71edc3b5518d895216148c5c20d231318b436f87910f75133626684a1078e19228c3c4a90726127a8c2c5f50ab216348c1c61b0c9646063d0917f8f861f028bec5f908c2187209ac0e3026945ee237861ea2f317ec30e517788061014016517585ba0b2a8b9c19904ae07728b8c4a509860fec24c516f88ae0fa48b44b5796ae116422e8b3a96af2cdc2378b56a2db45b4570846f160545b622c845d15c945ae5af8b6f08ae2d0a8b4c35b070d) (ReplayFast.packedGroup 6 0x39c314931f13a620244e886c70f6e1b9e3d193328d8f014437a828d0dce1bec14282cd05a2069c0d581e105d20bac0fa8d0f0dae0a843cf8ce70d4a1b1a98fc11b19ce0a8418b92b39a1e078c68951d989c6136a6d9c25103a9333630d8b158c5a1e8c3db87b492571bac440c7910da11bd658a91d90dea22045c086330c5e24ac6679257247a4a04666802719560a3c66d8cd3062e075412b8cd725663352495c6f505ce22045c0892b24ae48f494080271b664c7c18b8c8b023633da98fc629263e31dc0328bc8a63f18cc317811b051e31bc6438c8103aa095c64192b38466080c98f492b8dea36cc44081171256042467352558c5213748ce83b907ba348c68e80b906f6476e04c925500cd2c568ed8883162a18a459891d90dea22045c092b3199e48f409b802702f2336c58f8317098a335c67181e309ba334c05581d4a5671bd46d991db11022e0408d8cf7062e4acc08b8ce6a567220c58a86291662495c91e8cf3026e009c0f1817919da2c7c0ea84c50156137468451db8dea18a45988883162a2e0463c813702f22c7c26284db1949476693091d8925718a458482e7184d2206314892b05ce22028ecc6f50222339c6d98c79023e345c6928625058536ce314896505ce274a088c05902211be68ed84ea8deb1bd40d292f68deb1be431491d90dea36cc17f825915b60c2c319862f045e29a40d592f69b671be48ec86f515b618a499682ff01564aca37ccd8f26521bd43148b31059a1be43e186e50f420a1c9998b2f0c4a259408e8db2a66717d430d5331a4e248f49408027002a49ec0dc4d5d9aba351298ec7c524631edc3a746f5a63a180491882cd0df21bf438187c30f4e1c4c37286f50f960a1414881af03964cc4999864ca663484c998855d1876132c60f5331986a132c60c52318c0248c298ec629263a31ac997c5fb24614c7631482cd0df21f0c372931d1b1e0bfc12e82531a924cdc6bc531d8c62173c31485e113a60a1c07380ed17fe189421451d98c524cbc16686f90e061f0c38986e50f421f2c998933523b20a140d7856118c1476616686fd0f4e1bd437c87c30dca4c748ec933783be0a1299ac62918d6484c999c62918d631042658c24a66317ec30d532f8c520c0417c8d1900ea4ca44b2813b01aa337408d8c8ca65b2c543148b3109962c2290fd21f09d51e963d387a4a6571a5404c53299a32495c67c4cf799ee4c9e92b8d168e6f1edc39b53258f6e1bec166531f8c524c7a991cd190bc6175c15c8b80a6430c2c68b531f95960b9c5344b818c524c7c16e82e717014c7e3148b3105be2b6a98ed2df0e130c0c38486f8a63717fc263864ca63336bc1e38db6a62f01d40fd9315804e48f2989c1ed062e4a043348cb7040e34ba0a9c07502a54c1e03a802f006232f466e815381aa054c09c52df85ce0b32929c0bd24a54ad63e187c1244d1a6e34d87b10cf54a76688856d1a410246131929d1976024495a529d81224a7495acd4903c6322a8d1d1a318f14a76130862905fe0244926925d054e15442d681d707720f541f08027247a4a7c952862905fe0a9c17d830119ee014c6b48d9d047602ec371529787aa02b2947c23b047a350a8d4c0531aea35bc9478171252d024613180912352357294dc4cb1a114a66314829d05fd34ae0f28d2aa4c3035491e525b80b249828d8c629256a16b2048c0912353098493644cf873a0c7e1e785c2812309ac048823d00aa497431491a9155a2b2c0f193090262133c6418c79031a48f40fa8027002a00a406480d50dae06f48d88c730f3e14cc64c866719220c7c01f800ea35309ac6d3925d24b649b405180ab2352078c64151a98ada078c63b8c9902d20e7463c8029247909ae131826a8b2f4a6c2cb46c7821603440658cce8b2f015434986c70132165c0e64669a60e4b7c65a46659ae247346b7426b9aba369c982824124da0c3404f80a3015609640be813d253219a493d92810732199498980b7253a320c63c91a90ada09ac5b45313a53e4c4a332d29f1a42340c64c80d1016e199294cc62907820f1c1e683991ba246746ea46698c520c3417c828d24da096405580a300aa090494c838f073a4bbc014923d253e026434886690d8a078c64192b92623063429f81cca5334a640f18c98a5cb1e7c3625299827a18a418682f9051a49b412c80ab260a0154120807126224a0494c856d25ca4c4e0f18c7718f2034433252e5816e4a7463c91a904d22ab2332c0550c52026434781e30cca31e427086b7234604ca94cccef251e4b9494c531180e204f402a82412616026434786910cca19a436a86a5262233bc947929902964c3a988c071048206342b681e303ea080c637530f99de3354641930d8236042a985c0b7016631ba984c1df03c631f2983c20b040634b2982c29d25d94bfe3cf867ca5db016408b52b99932473464a4d5da4b632ec95c92ed0c5e18a467692ff1ab94ae6034806d00de343c95c8d42a5db02dc6404d5d997633b49768da726020904317862924da0c3404f80ab05f20a3497e84e1030a357c2198d5d0a0a170a981c56d1aa94c061e383cb1aaa47346a852ff82e24a9c6af52fd80a60264955810ea5db032406892eca5f718a421f84e11abd4be605d8098a5ef0a1490582cca5eb1f0c37c52f3818a4bc62828184a5df02dc059929d257e31ba976d23d1a1d)) (q (ReplayFast.packedGroup 6 0x4e9e03b81fd003a18cc317807703f207f40568193274d4ea61df80b900a20dec1f684c306c94e8e9d193b104c24ea46da53b1a75236d49368da2a75f007c05653a3a73e4e8a9d6c20101214e8e9d184951b5e09849368d98a7570e9466453a9859235d403b931f04b634fe0fe8d5f0326078469f53a7818208da9d2c07704b607f401583db07394e8e1648495273e4e866b88077263e096c9ce539f80f20f6c1cc539d83fa35540c9939b83c234e29ccc2c91b694e5e2aa836ea72b155c6bf85b91b894e4e28283f2a723377c21f8d0aa71f18a46b58cef1aea35dc21f864718194d9e6da8db1197a12549b3538d9aea32d46b98495257e35c29c5cd6f059236aa34bc69701314e269c48245048e36ac2ab8db6a7131d3c6b58d6f0aae4d3a9a6d34f26994e1e6d58db5239a12546d753858cca12546ba534d9ad6091c6db4da9873a4d341968da8a7074c541648cef1aea191c21f84d4a7030dec08d8066a6ff046c086537d887e340a9bdc13726f34a7469453778ada0e529a7c245269d4d36348879f0e320c6c015805106ee4d341b15375851a07528ecd1d907d94dce9438da28aaf18a42ab5371a5d637029b7c64701a212542b485650266134426a84b1088210e48ca536da39a37529b5c43f25f94abe3cf92aea5974b2c6e783c31bad4da63468098a6cf4afc6d75365a6a208fc6b553638a9e35fa9b0d361049609346a553619ac609246db528ba51637529afc5c11ae534ce6b486fb1a654d762b68d6aa6b7189416047958f6e1e542e55359874a36ba9abc2c91ae94cf616e933ca6ab011c07b53538a6e16b26a0cd770df635029a8c245047635ea2abc5570b59054e01780311966054c669534f849a35da9a6c53703ad4d162a885aca4a30f34928533d8c520b7c58c533983fe09f2996cd7b051e33ca939c00f013249cc33146d98eb61b62990d2711ad534be6978d6524ef01dc93b5315a62a34a237dc1930df5045602c8114a62b0b246bb5313861a0b1a966c19304654a361278d42a4b7034c92d527f81a6495602c81128e3f1c1c38f522380e608540fc4d2d82b2472a692d33319b7488c1424cd1a59a0262667c0430432064c0dc49998d1e026242fc317058d20266b287c1859235ea3a7c077263d1c2605f827c8df701dc10881fa8deb064494a46d3825e26ba363c05101621b1a368c11b19b51b1e040806725fe1a1a200c0d102150ffe25283fb0986126a0d3c4c3189904de37a85cf034e0ffc09b931524ae01d431985e30bae18bc91e9281003649fc15982b9038a4c7c1198263062e09440eb855f03ce1b4c36787130f4e1eb4386933305d62dfa09bc401034e34cc2e79257034e10046748075026e052c668811b0b9e4c5c696895326264ce2200c5cf08024c540dc44cd84ce0c1a200c075002a04ea1ffc5cf250218a40d3925700ea1bd41ff8acb0c66178c2eb862f25ee0a1416d86eb05721e440e2931f0da208cc13181e687ff48f400a802700ea04dc0a592570c5207fc0dc8ce919a2046c4e941a78b9e01d431481a5034e48f494080270d8e06ac56542eb85be0c0a0d3c1ab0b9e01d40d29281247a009c363840126661e843e187c10f461edc3a786fb0bea00cc0288aad10be069c16682d105d60ba40fa83ff00c2254a200c1a50b9e495c03a86f50c5248f49408027099a06ac3638acb1592100415d8a7a8d8f18cc3178237046a093c0fe44cd8bc6175c15992712519100616f86c687ff1b5c36a879f0f62199c3478099099a0ffc200800e8d8f4bdc16681e50e1119f63db86fa8b9f31e468b86c70c52173c312867d184a4d2c613467d9a2e173c312848b0cfa019431484fb1a4e2f242658ba88cfb19f468981e51a1a1b1c667804703c6343c0c88d17037e14cc68d80350dea4cf468c82a119ce05bc11f80510c52274c40489b30996349c27d92548b9f19f468981e51a1a1b1c667804703c6343c0c88d17037e14cc37a82a119ce4cf468c86310b9e17846928427023e04044cc932d134e05e422789bc8cfb31e433e93210cfa1bd42f185d7268a0c5c159534b850e1bbc38987ad26654d1633e86f50bc6175c9a29323862e0ac233ec6f50cfa49c499193450bc6175c15893498c4a0b1a9a2c6f50542345a991c67d24e24d1402f806126921b1c667932304a2030c13e81ff030a05f4271850509f604f40ac8d231a4e32b41df83ed00d6020439987070d154d263148065268a4d1e12982faa68b3464996c629265919f669292710cfa0e141be83831a46347468d934380ba0f4419583688cfb34943638ccf0c62173c2f08d19018619f4687932303c209240698d0d008e03f407b8427027a14cc0dd81bf03fe08841088187195a344494f80b1005e07d4040933f8db21d6c344467d80a21bd41289343267e19f4033811f1a2e0a84673467d8cfa1e7c39886790f5e1e1c128805b0d8e333c319862f04fa17042db8d231a5209341e083ed0b32138c29b81d7032206640c1815904694cfe05c933ea68700bc0198cad1a1a4d0605f822104f94cfe2e08d22a67b0a6c93892b2a67749c468953358f4a1c32363cd1718f24cd436382c7267204843128d24a67318a44e98977266f0b7c97b53358d8e1bd43148d1718f207940f08d131a1e4a1c1508d1919ce046c996c9d305be25da363c6c718f14c7e0cc825703f91b1e37a8d170576) (q (ReplayFast.packedGroup 6 0x44c9d0c029073533a6036816b00a20264349878b0eb202ac052812d02564e0c69f86fb087e33a40f08ceca71b1a443cf8719014a0dec1de805127194c8e05080a90bc6175c08b93230309476602886910f3e1c641b08cc9864a0b249d0412d999204b48ec80b701724fac93893e2a7df0264955810ca6c718a413085ad0a9e4d8c9f6c1e31aa14766664862923b213829f5c629233a36c29f4c2a705fd4f9e314919d24e236c29f0c07907394c8692680aca3b3332431783d307c2170c31480ab025a33241ee93e119920f841e9862f0b8618a4055812d19920f4c8ec8db105f60c2c6ce51d9877201b40968cc907c236dc990824700a204c404c868d0f5e1cbc1bd862923b14c8666483e107a618bc2e1812d19920f6405580a527ce0e949f4922326414fa6096927119794f9e3148d711b5e07e413b82faa7bf0f4c1ee8dc4825b332409680b1017202dc9f182c927bd4f9602d825101594f8e314919d1b094f7e314919d27bb331c9118d728aaf097c2ab53c18c524f029e6c1e326c54a1e0b5806d250d4f2e1ee83e11b9d374e1be837b1ba613e46e853c184be4d12096c2c902594ed61e983e11bb904b666493b502590e6603c83d907314ed63149274825b33249b993c1276a09340b58cc900da014431480990d1a1ebc397812d0e9e4f34658c74f0c524aec1e98d7306f64762096d3b5049a05ac66493c9025a32c466493cb27b718a491d8d50a79718a491d93ca996309340b593bf00da18a46588d451a724f6605584e09a7301dc0fe81931a5532c602880990d221e7c38c86290a7e4edc27083d30723078c6c2412d80ee01b402880991992093c37d922303f207f40ff8187025a4b3c6e0868f0f62198c34687af0d0601b40288d37198200cc1c8412d80da014404c868f0f62198c34687af0d0632c401981e11aaa32cc192812c99631a3c3d886630d1a1ebc341806d00a234e46588325005e04b60968080a7930934036816b00a20264348879f0e3218a46b88d4327924f3691d8d6ea79318a429f93b7233a35ca9daccc926e64ed29e0d2cf25954ed66bb8077263e358c6a081e31b1535066bb8077263e358c0f08d40a7534e8c6e083bb0b6a37129d1c3c3077a16d46e8539d847e09246a253878c52096c2a785aca6e718a49b3c3e109c14a1e068828f25f933269d1928719920b246da936726e533269438cc91aea01e498f8d5f259201e41278d3e99934a1c66480b71b1202e42e08ddaa447093c9114cc9a7464a1c6ea8cc91b6a4e1c9b9cd5f26e632ea9c3d28726cf4b243148253276a0bea664d28719921d3c9ab4cc9a50e4d5c9438d5f2746377c1e3806d02d60144126809919924b260f18d88999301dc34787b10cc61a343d78683250e01b4028824f244607e40fe8cc903fe061c017839181020e44096c12d001d4a1e9d192c927520b2494380b101724f049b35287a5924e8c9ce93a9059236dc123807924a205b4036805101321a3434887af0f3e1cbc38c928719764e1c9e293df1b614a1e9d1925100da05b4964939d27520b246db824700a20264348879f0e321a343d7872f04a24f5494391cd27b64f1603c805127894e1603c9384a50f36c49438d9ca78b0dec1f684c327194e169c293b8a7534e749e6939d27b24ea405b80b101724d9c93893c8a7534b249d193d91b6e091c9ce91cd00f249440b6806d00a20264348879f0d8a4f149e993a927ba4f7e1e78398a7534944036816d1b6e091c02880990d221e7c38c868d0f5e1cbc9ef853f27514f7e6a58d5d9aba35229e9cd512797078c6bf53c5a7464944036816d25924f646db824700a20264348879f0d8a1c649ce91cd27aa4f7c9e9806d02da091c028809927964f129e9d1cd0c524f4c9f0cdab05f60c2c6ca53dfa7ba37129e5d3cb27b54f163148d4b278a0bea9e5c6950eb61e3412393caa7ab01e49ea53dd848e01443148d591b62063429f82ff051a07329edd2711b554f6616492c8a7af0f3c97553d5879e031c9d7d3af07394f4e028837b00f2132c9c6c361270b0c6c1cd52c9a7464e14964874f278235aa964d38525924e3412c824f27a3352c9e7c1e31af54e36964938d27394f161858d48a71b01e49e24db79b4e36da964d385273a47349d1925102da01b40288d771a8635ac12593d1271a4b249e753d1a73a4f3603c93cca79f1a9431482ff051a46a467792991ad14e169ce8079270a4f360558398a7934ecc95f8d84a70b4e749d1938d270a4f0e3a7925100da05b4028934f01321a543ad878d1aee191c2cd853700b601e49e181d6a71b01e405780b7016202e49c681fd003a02b41e78d852446331a9c2d3a3273a01e49e493c50c8e4e8c928806d02da0b6c9b0805101321a543ad878d270a350c9e5c53f0b354f2603c8d77278b07f49e1c02b07354e7624a939d278612549e293a324a201b40b6939d0472014424a824f1b0602dc051931f1bae09646d786470156029c9e3853706de4b6a9e3c0990d2a1d6c3c6859aa76302dc9d853c5859235c29e1cdaf04ba094c9dfcd5503c6360a9cec49527464e746b893bf059236bc9e0d27119754efe3148d55059236bc9de82faa73b01dc9ce53bd83c636641858d82a73b4c7c9ce53bba5fe1b5a9dbc3bb00a20c949db53b980a24ede1bd8362a76b0c2c6d14d3fa63e34fa9d9c0b7016232da9d8d2711b05) (ReplayFast.packedGroup 6 0x1b4658935707a60f649da83a11ba134f61f083d51bb50ba608c86c504a21d3c096806d00a20ba49a680990d1e1ec43938d3d1a8335ac6d88db727aa0e846d74d3d80da01442b4c09905921a4c3c5875902321b14128874f025a18a46a08d730c8e4fe49ea8c4309a210f421b8d710acb15a42b284af23290ba61ea8db1059235ca08cc62902320ba4938832789c23322174d27102321b1417483271b2a36d49678daa99f323b46d7432780da014408c86c504a20ba49c480990d1e1ec4393874f025a18a42db8cf91ad636dc6d591cd064e36ba174c11905d234f26d4c6c51b2b1d3c31484e126ad34f6362874f25764d5c6da42e982321b14128874f00b604b4036805105d24d3404c868f0f621c9c67c8d6b1b6e0e846d780791b5133e608c86c504a21d3c02d812d025618a406180ad11fa191c98a42e982321b14128805b05d2030c056807300f24d6465e42e98d8a094408c86290b5a14dc02d812d00da014406180ad00f223f466082e90131046693881188c8b0f7c6ca43a1864a4dda194c36100160c940878d0282330464194816b19920f746d5432982321b143a785b7269a04b403680510c52026434787b10e4e33e46b58dab1b6e47341ee8daf1b6a0c9e2b6940118860c9c194864507420e8c8ca4cf98d8a1d3c2db934d00da014404c86930f161d6434787b10d6e0464050812d27e633e41648d7507ba35ba67cc74f00b601b431486471886134416484e30cca4dbc677811302fe032497041198d8a34f40b58169023233e269ec6c50e9e16dc9a6812d00da014404c8d3d0d1e1ec43938dcb1b6a36dc1ec8daf064a50026e5c6c50e9e16dc9a6806d00a2026469e82c919631d3c6ba868d0f5e1cbc6584d3d86f616dc362812d00da014404c86910f3e1c6469e8db71b96046608c8d8e9b9718a467c843f18120d942c78c0c9a7b0f941ab84c107c60b2436282512785046602d82a11b66009c08c4cc982d605b46da4cc18d221e7c38c93b7277233246d746c5a4e21b12476c07726ba23c2362ccc10d8a17046d846c5825a18a436283b909c223b269bc3b925d64b2a476c3b90b6e49446ef83cb078e4db46e546c58d8a330495d812d0bbe175c31480a501560f4c1ee83e107b24ed49ef8d591ba2156429f8c3b187e15b416f93c916ce09dc0fc46c5998204b431486c50b6e23b46af8d591ac6191c06388f911fa02b4164928c91db330436285b711da4fcc164805d1a6e376c6ba80c7271934de02e812d0c52191c47e80c3015a093c9af48ed825a177c2eb86290ab2372c9f9853f11da30fc1648647280635d2362ccc10b6e4d843628d3707a235641648d730df6078469e46c582d601b402880990d261e2c3ac812d0bbe175c31483570ab21b146af8d6319d3191c9fc8c3f06b62eb2362c16b00da014404c86910f3e1b1405580a5025a18a49f9853f187e0b2417386471aea4b040e64cc199d233041dc92ba998333046a58ce90c521384096806d07ba0f841ec8dab1b6e36bc29f8325276e500438b939b8f621c9a660ccc1077a0f041dd85b7249d33066748629198213829c6c077049e02b2699c05106f64e32660c16b19d204b4036805107ba0f841ec936101321a3c3d88727198235446aa8d63064a4fd2660c3e107ba0f6466082c900da05ac02880990d221e7c38c8d41279214fc37d93b7273533a6096806d00a233a469993fd275636d46d5816d00ba47346d785b726c236dc04c868f0f621c9ca00831b06d14ff61df83bb25154eae6998ce9025a16dc9b093ab1b954fee06180aca7574734036816b00a202649d582c90d261e2c3ac816b025a4fec6a053ab8592473409686291a824ff49d54dcb8c52372c6e7864711f20b246b79403849e01dc0fc93ff84f202b2699cce9025a01b40288629077234cc6da8dab02da47341ef8daf26c236dc04c868f0f621b543939401001a0c9c19493ff1ad615b462181f50c8a16141d09194a8034ddc6b593ff874a488c65e53f18a664c8e025834e9a670ee4674812d00da01440b593f126c2026434786930f621e2c35b87591a6e47349918d3327e60b249fdd3ab0c8e0fa426853ab9baa35d491193aaa64705ac1dc806d0c52357c6aa8d630c8e310c26884e326de4c8c6764d33a39a1a3c3d88727025a18a469993f327f64ff63238baca7f70ee405580a5025a01b469f8dd526ee35d29fcc64709a934ce34787b10d6e05ac050812d00da002c09981e1059204f469993f7862e05f269bcd51059235bc37d81e11a6d4fc61ed83df198337041d28cc124460b246b74ce9825a01b402885df0bae18a41ab83bd06f633a42db93610ab24fc46da8d4b1b6e05b429f8099187e1a3434887af0f3e1cbc38c83ed098e4e329f8cce90b6e4d841bd83bd025a01b4095805102d6026434886930f3e1e2c38c8759271a030c9f88079073a007c01480ad049e044c9c153f18d221e7c38c868f0f621c9c2eb83570bbe15641de812d00da4fc49dc93f325b614fc9fad377074a350c9118cb2a7e70b246a053f18c520c941ae8dd51bae191c61f538d86ae0d841b2831b064a4f8496d8dd699d30dec1de8357025a01b402885df0bae18a46748db51a9605b42db8db726c2156429f8099187e1a3434887af0f3e1cbc38c83ed098e0d92674c3bd06ae0f94036805102d616dc9b083e301324e3467480a9014a)))) (q (q (ReplayFast.packedGroup 6 0x46405b80b90f820ca2174c119017202c405b81f39b0a36c416493dc82330464174839503e6369c65d856503c64c021cac39505920ba40f99319239a34da0f9c5b503e515a609e817c83e70ba40f985691b8a47346e883c525a915a617481f307860f246e883991bb50e56174839524a215a40e183cb078e372c94541c38c52070a2b4c2e903e637741e38d37239a37422b2d2b11b150e5617483950aca19941e293731ae915961e493a3073235d21cac3b9274a4e1c9d443299b0a359412d93a685d3046419483950aca32ec1744565872a0ca40f9862904c20bfc2b2823b1aba16d4146806d1ab20a9c9e08d070ad234f4068816926d5159619481f30b6a35cc03b931f0c890e5619481f3023204b4036805119920e543a7936501321a3c3d886b70daa1c9c660856519d20b246d88db71b5647346d788ed0ada4ddc005800d026607d409e81ff040632f4060808a99d3159466081f3199201b4028832902320e543a7936501321a3c3d88727025a33a46d88db707424f5c6d74ce9859215960f983950e9e35a42b28da91ade310e02d93968acb15941ca874f03e635cc6b58cc1199201b4028832902324d9404c86930f161d6402d812d025618a4621919d022e4e0a621c74f0c520a84270938e8acb0e543a781f31ae635ac6608d77199201b4028832902324d9404c86930f161d64096862907a60f3c9ab8d7127f2191c21e8437188615942684cc183e60e54314825f19d20b246608db099d3097c3a786291ae633061ea93448d2b4c0c6b143958652330467481f3199201b40288d3f26c2026434a875b0f1a35746b18d5127b6356402e83d1072a357a674c32919f20ca4660812d03e634fc2eb85df06ae1564664806d00a24d8404c86930f161d6419486291aba358c6a18d39257633a46af4d39815634e26aec1e3065133260b593eb199134fe2da832903e619160f18d58865307cc08c812d1b0a0ca43228d8b101235fc94883d11a5e35942b68ba900ca26ca697c259274d202665d8d451b1618cc2ef85d70c5e0d5c29f85591876078440481ed0ada07c46c18aab257e08ca404cd6504b234ba194c1f30232361403680511af605ac3228d8b049a026434a875b0f1a0ca46bf83d100ba35ec6c5824d257636241cac6470b3614dc1b74329823219140f9812d072a361419483d325750e563a783948c8b04640f985b51b090e561ca8d6483e707cc1de83c107764ff49b9924e83e70f9408c862f03e6170a174c1e31ab907ce0f9862905d2098417f880927820a6c322480982321b1440493628d8b35fc1ef855726c50ba60f982e90e9e4f041ef938a85d307cc3628cc1059204640f986c510120ba49c393d290130f7c9f646c5823235fc1ef9387101107ce1f281190c5e07cc2e1432986ae175c2ef85590c5235ec6a28d8b1b120c9e323853f187d07ce0f9837b025a18a42c6832705b609842d6855f175a460c5d5432783e64f0431483270d8a0ca267cc2c91983078c6a5439582321f02194c11906520e549ce823d1a950e5619481f300da0144314809905d24e9412d935319810ca608c8d7b1aca4e949b991d91b1107ce1f281190c5e170c69f80ab0c520f840f98cc927d24a8a0f9c3db07c234fc3a780ab06f6046409680510c5233e417d82ff06020a3414d82a71af20ca411d8d9503e63022194c37b023201b402880990d221e7c38c86a5065236546d1839526f936566c4843f19e535e61ab8d751ae233bc19291a9087e1aac38f836099f30f6c1f0837b023201b40288d7926a2026434687af0e5e0fb49cc86910f3e1c641bd812d00a218a41648daf064a33e41b04d7987b60f8469f874f06f60464096806d00a218a46b58d751aca08fc6ca4d3f87ca046431785c302320f8469f816d1af134fe1f081191a7e35e69648d5e9a7f046494681ed1a7e4a3c1218d449a7f4a3431480ab1a7e0bec18083db06f60464036805101321a443cf87191af20e549de8d54872b01b402880990d221e7c38c868f0f621c9c0968325276e0e5429b929983e246c26bcc0ab00a2360c19283611af210fc94c8cf2a51b02ac69f80a5023201b42ca81fd03264b04946823d1a554a36055811925194b0605580a50c520bec180859503f207fc1ed805101321a443cf8719258246c429b81e3276e3552960c0ab251b35140f08d2e9a7f0f8405580a5251a36d469f9356a51b0f6c08c93d123b30dec08c812d00da0144314939d1b2b026434691d90f5e1cbc1f68cf9898e2eb2362c11905924f422cacd6505d3078c6a14119825a18a413186c500b61d3c128811907720ba46ca9395251a36dc1e38cf9018e02b447e859511e14a3692893571b974b3c69b4d9585d20ee41288357078633e49ea85b9259533e69758dd085d30ee41de83c10776493c2ab937082330464174816b24e24f9c66442e9a4e20ba408c86c504a21d3c02d8263025a36a49ca8cf91b2a0b246e54cf99b6236dc06393d519f202b26e5c6291aee35ac6b98647018e23f40564da999620b246d883d11b5535062b48ddd07a2373a658cd7307a235ba2b4c3d507be3712174d27102321b14128874f025a01b402882e90b6e4d3404c868f0f621c9c6a08da900da0144362874f0b6e4d342b442e982321b143a7806d00a20ba469e934d013232c46d883d31b6932c634787b10e4e0464362874f025a) (q (ReplayFast.packedGroup 6 0xe440f993be89cb078c6aa4391872235620f9c32507720f8c9ce806307c204b41ea86b700a202ac05280890276009c0fe925701920354665806f01321a443cf87190bc6175c15c813706f633240f983610a6e4cf494c8d948113018c1f0812d07aa1adc1ef83b9014202ac05280511a2634846918d1d047e01c408c837b01320e7c1d285370d1a346c65687af008a022439781ff07da46c4271830103090f8e031813700a216dc1f18d19265236dc03a813b260e00a406a8cdd0236139403782470ada36bc8e6839d1b560ee41e783d90d6e36c46da837b02e2476a272c3e30c8a093c6b543e38b6e0f8c272874f04a21b54975843c89cb0f8c03184e50aca01e48e6839d1a3a00a409d456589ca16dc9b083e30bc6175c314856524ae1b5415c84e1049e495c03181370c5204b42b586a70cca4a2c6aa8d030c8e0a3c0f8827114d91a9e03a813b01aa032492b8063026e014403883c70ada350c66a8cef02360a3c08586a70f161a4c04c80b1250232d22b5c063025a01d409d80d50192495c0288d771bbe338c03792510d4e1e2c3498923013115960318d1d087a0174a0144e587c618a427085d70b6e177c1ab855926c20f8c03180510c5204b4272838f00f20e74014831b065a48f468d8d291a4e4b5c1bb83cb0c8e0d8c49287190f3e1a4404c80b10d6e4afc65644e58bae16dc2ef83570ab24d841f18063026e178c31492cb0aca1f0492b86d50572093c272806f196215b496d8dd51a06191c2b54cb180ea04ec064925700c604b468593911ac60a3c97e8923816223b23e0c5d70bbe0d5c2ac80630c52348c6948d0f1a4e10f406386470a7e01dc1278923015915962db83572596018c096936107c604dc02885e30bae02e42b2807524ae04ec36a82b90192035412784e50f8201bc04c86910f3e1c643528d3319c610fc950456581720d5c96580631a52343c690853f023110f6031937a87c716dc0318137015610f4404812d0aca1d3c9a783e31a8232c42b68d091b820f446e843e3815602a42db874f197a495c052813b004e032440483b906ae36cc14683e327aa1adc6ed8d071ae610fc67cc06f25f90f8e2e083e2997b018c09b8d231a524f5494e456580c610f4404812d015602942db813726c215946a08cbd24ae04ec01380c901aa07f4658856d19f234268e693d51b8933e667486b707a2370265ecd2307a23472404c0ab014a018c09b83d3276a0f646918dd1027615b401381fd1ae515962eb85b70bbe0d5c2ac843d0156018c314856527aa37746918d591bb614fc92b86471a0e15ae21f8c228acb018c09685b726c202ac05281370bc6175c2b2925702760ae401380c901aa07f467480b109ca23b42b69281198513962eb85df06ae15646ba856b09c9159603181371a52343c404929c887b0ee405580a9014a16dc0318051017210f42b2812d19f21d3c9a78cbd24ae04ec01380c901aa075c684838f239a199467f8cdf00de046c04c8db30d220a349574d0987ca15541f14cf980c610f42b2812d0b6e4d8467c456581560294031813727964b3c1ec85650ada370267cc0b9077202ac0528051197a495c09d8027019203540fe8ce9071e47343328d5119fe337c037828f02364aa2674c3b900c604dc0288ccb00de0264348879f0d4a338c2b68d551a0633046704ce380a2342c6728cc11ac5332e1dc80ab014a01441ca8d4319de01c4147809925564c3a65ec063026e347469491cd253a348491183a5195910f605580a9014a16dc0318137087a495c09d802701aa07f49a7859703ae14dc65e83d9198e33261bd80b9077202ac052805102320e546818ce100de00c408d91da997b16dc65e843c8b2f02ac052813b004e07f406a80c924ae018c09b85e30bae0ae465e83d90b2e331e0b78d0b1a061a562b68cee8b2f4d3c05c83b900c604dc02885970ad601bc04c86910f3e1a9434a80510a7e342c6728cc1851e4c322cbc3570bae177c2ac80b9077202ac05280510c5204646eb8d55072a340c670818d00de165a65ec357014a04ec01483e507360f8a476d28119951f06031812d06ae175c2ef8559269e01443148ddf1aea357c6848ce300de14fc0c68597851e046c2cb8b2c8ad735dc29f8d4289cb18a46bb8d4319de191c1478b2c887b02e41dc8063026e0144694824d0f821d3c94f8d11253a15ac2b383d9025a349c04c86470d1a1a4434987af0f3e1e2c39787190eb24f1426893f909ca10f421b91948f83018c69481371a1e23b494e83d90f8123b603188098df6078468647c180c634a4687853f06ae175c2ef8559049a02e41f283b900a218a409683e31a4e191c49280990d221e7c38c93848e4f10fc9bf46d580ea04ec00d93fa8d6f018c05880b9198e4a0469141f380c60f8409683db077202940f98d211baa355492b813b1a060324147936a8cdf1c5433c464580c634646b582e980ea0ba22b2c0631a3a0ba46b7439580c634846b882e9a56e04ea0f9c063072604da096c16f02e6342492b8d2682330144038866f276d018e0968119015e02dc05c81f305d24ecc6c28073257e4ec41948da7101235fc1e88d2f1aca15b4031432984c20f54936932085d349c40f9406380c62ea20f9c119016e02e417481f327c635ec6c58d890c8e0464096862900c62eb20f9c119016e02c405c85c103e50ba617483d50b72) (ReplayFast.packedGroup 6 0xc7c1b4825b00ee07f40c9839180c64c24640436980c6321a194c69301310c9e1dd92f8863f018c1648c8283e7018c63c413b80c618a46408c77194e468c652828f027504de09b81c380c6323209bc13700ee093c0fe801d2446070c0f9806302a7054c64c41f3818e0f4405641c3826e01dc12781fd003a488c2db80631932054c0e181ef818e0f4c05641c38bae177c2ac80630c5232046538c9523460c9c652415380c632741d28c6e8277191c58c4137822616dc09b93790b9d04de03182c91919044e0318c82811302b4010811280c702249388063027604dc0444063811204ec3a7836907224a0493d806301224cc43344063827602241c88cbb06d201d412e805b24de18a417d82ff02ea02b41f082a700c633cc0b88d88827702240a980790386495c09d8029073a02ac96e40938f161a7a031c08900c6024c1c88137a73e32ea049c06300f2070c09d8029073a02ac0f940638112018c18f92711245018e04481530c52097417f82a705f61d3c1ca83e300ea49bc930813d072232ec940817524f60ca421e806304ca0242031c0930112018c09b8cd71aca32dc3628d850062046c0f7837b0d8d10f6679823b19dd0f8e04480631a2208ec99d43958112054c314825d05f6016c028836900ea49bc09d9261019205d405683b907c60264037807107290f8e044862904ba0bfc14d828d00a21a443cf86a507c61b4408543e3811218a412e82ff0536018c67b4391a4e202221b4c08902a618a412e82ff0536018c68b431f816e0224031933a82a7018c09b81530112070c0f9825904c21b546d385950ada13920f9d25725ba02220e1c1f302a7022403185e30bae18a412982fb05fe0c2c99382b48113018c0448d1900ea04ec0148153073636ba0a9c06301124ca468c80750276035466e811b0192006c01383e3124604dc03881531a961d3c6b586450ada36dc12f831f038605c46da83e12781070e02881c301310c7e1dc83c30aae36aa0e1c0510d221e7c35293750215054e1f193cf01130f8c03186290112054c02d874f0c8a4e7c0e191cd00f2018c317831f1a3a04ec01484ce863f01e41b4831f274204ea18fc06300a218a46898ce7253e34a405b83cb01321a443cf8719063e4f8418d832d1a360ddc1b0843f09c2349a1b4c31f27c200a4089431f8c5e0c7a0e1d2750259054e1f18089239a0e3c0a993ed2521054e1f1808902a601e42f185d70c5207cc92b813b057200a41ce8597079e0f646838d591bba376c1478647087e2c320a9c06307b64f84014923d2565022603181370112054c3a7843d24ae331c04481530e9e10f403a813b01aa0324014802707c6248c92b934f0aca014431481c31b82340c6708d71023601bc1b48099077249442708dd486d3016c02886910f3e1a941b4810a838702240a9874f087a01d409d80d5019200a401383e31246495c9a7856500a218a403881c301320ee41e283c724b1070e03181370e9e016c02886910f3e1a940e1856d1ade4c3c1b4c28d03aa02ac1b441c380b6373c2aa836c82a715941f180630c5207cc92b815302de04b491d8cfe82a70f8c2b2815309ca4a420a9c08926c20f8c0f9807524ae248c09d8027019203541c8856b02a60f141e383bb038637720a9d31703fe01c403a813b01aa0324937813d1246495c02880990d1a1a443d7879f0d061a9434a81e302a6020465982191a551a560288cf319ae33046a2456b8d4e4aec2b5456581120f8c03181370d6e1d3c21e92571246331c21e80750276035492b934f06ae4b2c02886290d2a15946b88d0319c201bc018811b01321a343d7867900ce0dec6e9880909b9159631484e1269e014403880990d1a1ebc33c8063026e495c03a813b01aa0f4c4048565074a15b44764695887a01d409d80d50192495c1ab92cb00c604dc02887c100e20264348879f0d4a1a54393856d27224dfc672472780a233543938d748d2b1a5468547c180a235c46818ce11baa01bc08d843f27dd1b566c18d650ada362a35bc08907c6018c0f986b7025a29b42cb88088d6f0f8c044936103e601d409d80d50192009c92b89230c520e44270808926c20f8c0f9807524ae248c09d8027019203541c883572596014436a80990d221e7c35287c101120f8c9b081f324ae01d409d80c912460d5c96581e30d6d1b562eb83570bbe15640388dd71a06375496d843f11ad1ade6c1932d19e6365403892fc872302ac0fe8ce8811302249e083e301120e440f980750276006c01486b71aa2153c1b846b787c602241c881f300ea04ec00d802903c60f8c6bf93cd06e10e4604493c101121adc53683e312460e4412d86d5277d29b6031862909c204b2491d28127651b5619283c300e24e7403a813b01aa032492b805101321a3c34887b10f3e198c35285950daa1f066768cd325f64dfa36ac075027603540648051031a003c01881e319ad0e4603a813b003618a42d680ad0a6e02bc2da84e1273a018c09693bf078604641c846b781124f041f181f380c64aca044c3e300c6014405280a901560ee41ea83e107be1adc096808924ae04ec01380c901aa07f432281f31afe370467f8cdf00e2046c04c86910f3e1a940f1810b26ea35420f9c3e301560294044813b004e02a40f986658aa2075a322d35126ca35922b2c6b700a233546778d7300624e020f9c3e307aa))) (q (ReplayFast.packedGroup 6 0x158c2a785c2807700ec3349082845308ac114864082cb03040b2928499cb15840dd4ce3865646fa63cc02b069d00ee63c81e3007638d2670c5ed0c8131e663c9010999310fc0874c6f87720f04056826121f10c9e20680f08463332417b409381e2003e049800e807731e42ca8c6f03c6077c0c68055047601bc11886c5192e391c1938def008e0c34670925b0e4e02cc15e82c703ea388c09e828d0c4a1b5c96886d902d2034475792ad25ca1a244cc810f039a02041dc84350a6e00ec751836b1d3108c611d8ce103ea1b643448231016637ba670c2031bdd31be637832699bf05640be4c6f83c6077c6374cdd803a06e2637c30d017a05f43628c9718de391a66bc28d05ed335632b82fe99a7010c9424ccf87be0daa665c66b0dc933261308658998f0c741b14cc1861a0af265ec15925091a566cc8d970c8108c66f786950462381a65bc7110c5908c601b8080845b08c431e822c9967010c05e82291963057c0424cad8cae098417e4ca7817a4b8a652cff51ffa467c7fc47458e8a1e62650d1f5093132760218c9981824a12393c79f0e4e03dc29580d90bd60a7c31182c2992b0cac1a74c9181824b8a646c32b06a100e601c818b190f020499f81f498f308ec2ca8c791e0e080c0598e5b190e424a645c0f108a20432643c30d1e0e00bc028806f190e496c7e682bd058e05a41468625215a047c47686a323764b6433f83290102019c09e83e702fa03148554c87861a3c1c0178f6f027e020434392ad057a320e146829d1f9a046c4764c81818a05fa63ec62d0e220c1263ccc73207a35546a98043017a31bc0434c7782be05843204c7383ca396a197c331065e17aa637c15f02c219045abc04316ad310e021808696af08ac971429185222c6637886e494db19040ff89238a6206ea47bc0470e4e472c15c47c38f721d9427447bf818a0fca3dec4a90f771e6c3dbd1eb05091ed63728284856f01040ac8086855f0abc2ee82b68ad740442b5909c82330f0c08c43a180e20e823d8c249250d1ebe02b93108f4f0f1495e46c780d61b1a3cfc04723911e5e5ab916a8f230ef49dc478f80c6468a3c6c0470371019e028806683eb01bc0fa413380da04ca1b1c05706c50206035808086c3015c1b0436780ae0d9a1b2c05706c9073602a81cc821f014c087410d80a60432085c05302151e2e3d387968ef31e9c3bc47438f4e1d0a367c7a70d9d1abe3d386ae8edb1e9c3b647878f6e1ed2333c79f0ccd1a763cf869c8ecf1ebc9b446618f5e1982389c7af0f0d1c4638987108e071c4c38146ef8e261bba370c7130dc11b0638986c08d671c4c35947658ece1d923aac7670ea91d163b387448e7b1d9c39e472d8ece1cb2392c7670e491afe3b386be8f071e443c1477b8f221dea395c7910e551c8e3c887228edf1e443b7466b8f8619aa3bec7c30ef91dd63e187748e0f1c1c3c7475d8e0e1d723a5c7070e951cce38387328eb71d6c3c647598f161d623a4c78b0e91198e3d886628c5b1efc31647b98f7a18b23dac7b50c591e763dd862c8f371ee431645cb8f3a172a3ccc79b0b951e4e3cc85ca8cd71e4c2e5400f8cd6003a333c667001d198e331800e8cc3198400748ed81a2014c941480987a2310a37bc6290ded1f0603b91e08e4f011c8e7408d80e602320eac05b03a90e6e03c839a83bb016c0ee41d980b607620ebc05b03ad076e02d81da83fb01dc0fe41f780ee07da0fcc07703f107ee03b81fa8cbf18a432f465b8c52196a32cc6290cb11976314865c885317c4214408580e60212045c073011514d62f78534885f17c4217442b8be210aa213c5f1084d10b62f8842c8c4f17b4313413580ea04d209cc07502710db602e836c86df01741b7412d82d604b238cc06325711c1602d91728dbf018c65246d580c63282368c06319391b160318c988d73018c64a46b780c6324235ac06319011a9e0318c7c8d4b018c63b469f80c631ba34ace07027e37ba349c6eb0d231e4436f468f85a608ba200c16b00aa0a3c200468d89fa3e82043c073017a021a342c32b0a660d3a341c5050301199627d817e8b2b1654332437180ba0dc2334c1e31cd5199684e90e303c63a3a2cac595202238d40f1901a8b2b15ac2ca82c921711916312848a8b9f13ec26f4597a382137a2cac1e3059239aa2b5c2c92105159631f8318864f43640f18e8082a749c404c41178f5e1ad204cc153022e018c64c8c8d00e249bc0a5813d2502495c0318629190e31dc9858c6f18e608fc029816f006e159404086850f621a3c1938099193a0f148ce8ca48acb018c0ff8203262e320a0a9c11700c64a042e081528aaf01d40f744e580c6322a267c063072632621cac1af2321045e0f981c30592045a18fc19104be0bb602d8664822f045c3a78112827702842704117822e07ca09bc0772325045e0e18395026e18bc31492a700c6326408b8395026e018c21e8369063e32941e3939d02d61254323806d00c604ec05e817d030a04f40ac84e318e61344066875d02661c1c35c413b8c5223dc1f1930b013e02640c2869309c61e2c3ac84d0822f018c64c8137072a018c18f8c81087a0da41808055022e333c9844117878e0da49ce816b00da0f8c0538063194a4c2c32380990d261e2c38282ed051a045c09d443d80c6329a1f1c0770c6618bc93c81f8873b0f4c2e14395826e) (q (ReplayFast.packedGroup 6 0x34640be813d02b205740ad8def0072391c111c6410446248a68cc30f1a051a1601d816503923a0471a83171d5a030c121818d00aa01bc70381851a06094c9828e2302d2047475784fb1d620efc697456b9e6200e482f4337866e0cd42f541659cb635546a981c9007615ac05c80b121563c1c3428f6f24a605640208227044a05948d28d5f03011a160618121212642b418b92f08ad7424c72d803b039240442b58f6f0d0a3c1c18b80c31aaa354c68c8253030a05f425d813d02b619046b1903d044609f26b1c039048e16cc8574685862e030c66f456ba022046c8498fcd05924c1484e41c9807607242b58e6b01721a12695c041197915ae0e48d2b016202e401d856b0b823cd22b5c1c91a5602e42b5803b03c217046b14d5f862a190236bc6d718ed350e1e883708daf089c971440182ce0b5c13e43598f161d4424c41c98ad600ec1ac86d70802072485f4ca58b4a19621f3c253018635920e4c2530616078482193410b823c44865802f03923ddc0238d5f075a432429981bb037e07fc01586c7070a0d4421190cc8393350c0f090430616094c9a08f110b82432c80c813f075a432429980cd194a01b402a816911da07241f381ff0375357e185813d1aa3030c0be4d439a723f5a200c359217e0d6480c90c702d615ac12486d700da015401d81e12086342c7888d511a86100493f8fd69a8700bc8dd867f0652350c0334d51818635421f3c02f0d8e02041f38cd09aa3410c6858d409a870f9c3424d41862e350c0be4ca5805e1a8c8dd92d924ce19fc04080f100ce07fc19f81bb0a66432236bc3591cd51a4e349820c8d0b170486543598ad600ec0c682431a560d6412986d7194a0784804902106163bcc01780c304fa17040ff868503ea4eec0334ca58dae094c0f0900920420c2c9a046d784a6018c121818d1aa205b40b481e11a821b5c6cb9055224a3c9c061830f04fa07fc10f8223190e190409e84f703051b5e1858d5102d207846a08253018609f40ff9305031a090c0fa86d725ca4bfc6524d419abe35026b1cd0b20e9357e185825326824c147df4d518486063402a8d511abe030c129806f1ac64cac36c81f503fe3596187827c9ac717042db91210782449a6afc0c30616094c037827d03fe07d496889991aba321c09e830b02f935762e085b71e6a0f0479c4d59a3660a226a8c30f1a7b094c0f08d3c9a83342c82a4d3d817e090c0c6806f00aa4d0413e81ff0b8216dc0fa90751a7a41e2536c4fd03090d666958359007615ac5368d408d0b40c41bd8381205e1a148164d4b804e03da6a0d021062e030c0f090091de6090c0c693f7027a321c0ff8d409a670c443204a6d817e0784536900886b300ec0618d2b0ad600ec0f08359012e05ac0b6905f2206450418b8a6d030a3cc427184fd09f600bc89e913f11ef0e1403386810e660fb21accd2b0ad60784121818d00aa00ec69982c920be440c7988dad00c60c5c1ac8f91058e0af430688f702ba056c6a2c5bd0c810d66017806f019a04fc64381ff04fa16dc2e080ab228644f41e0932b258e1d6c97f86670b32019c18d83590a6e0dc489b4ca59fca3b9401782c7057a019c312828d1ffe07341c2837d070614dc6524d43830a12ec0b3821f1a8306ec2b082c69a670b24536905e9a5715ac01d8d2b1c6a030c6994d3f9c4634e47404d339a66388c9828e809a7b4b441e089989a5f34bc4cc4d3984a60c2c14e82f69a6f05b48924d33861e094c121818d05ee0a3447686a31a5f09f496881ff03e934ae6818e349a4f0c5c8104d1384aa09f2683c2c92205340e1648e8e99070164056468580961a122b5c03b2106340c01d90831a263c1c2b58c83061e030c72d8d0704a602c401c8d27207a05740ad8d2a8b7f16fc3204d2b9aaa354c13e82230c81320e8088e5b1ede341c058830f0186094c017827d03fe020434392ad05ee320c8494d2781860c3c0c18d0704a602c40178039207a349c33d92d926720202693c0c31aaa354c033827d0446087c8d28641215614041c290ac9a0f04f40618d069a47091c9634d1b81560fca68cc2c92139344e01d80bf1aaa420c8088d531a26057c0b082c9213a094c1878d1784fa089c3204d138076424c05f93f69a1b01049424d0b817e29b60218a6c9a1314148d54d07861e05f2681c2470b6e42ba645c2d70b1208d20f7c25303dd29b611092e28b2b0c741b0403b8b2a00ec86c472787ba0dc234ec3dd06dd19a6195866187ba46fa2cac5950cd200ec33090888073081c01c4661a172406c78e8e750cc23dfc0c682431b02360c0f0904b008e1c9c09e815b02ba29b464346618cc2046c34e46618486063402a830d0cc21a769828fde8cc304fc066806d02d219849a490f48cc300bc058869d258e198487980c5030a13f42da90f7079a43e2330c3850cc11a7697f869d255a322c0334c87805e02c46434cff850a33de90582ca8cd31654362803b211219a473a4cf387a246fa330c0670cf21d9c33083b9077a0f0418d90ed21f2153c1b84669a03642e498282b71fbe3dfc08d80310cd133be93581cc8cd301b40b48669061a36046748ced82be05846374ce9817a05f2673c3d107e531be2dd86408cd302f4121805500e643cc05c81e1209619a403386790ece31bc1de805d21d919a687980bd07020dec1c290e921da43d45ab85330c4a) (ReplayFast.packedGroup 6 0x12c0164da38c2617aa6c1c23b031608040fa433387ae0cca6bdc227017e4b8a6bcd1eb0e1924960ae8640923f45fc32449158a161482482c3f7089e1042477c50b25a522fe3b287c8900b12e432046bd8972109a07dc101002a03ea081c10311de1af4492806d00e211344028915120920166c1891f11de11342408805117e129c0768d5c922b12942628d6311af48c43b084ea86670ccc1b841039af2040a452c76d0f0121fe2c386408e8717b41aac2d70b1219021a5c34b00320d52081c8a5020622fc036807110661a5447743b38e7a1ee2081cd83123e1af4492806d00e201ac4778103094612e448283e91ac61d4c39583b30b022452081c8ef0d7a249421483f51af6235c3a887550bfe132c36787430f92368c223864d020617a42ed8d83123e0b6c402810910fe0ae40e2806503d206bc48ac5611229368e22f88049b3313146cac4a509d5349e2bd8d269b171cdc3b5851f0b92103a6bdc6bd124a01b403883f51af623ba6c4c4cb09410b3e16f82ce9b07360c6b887a29b0b069414245738afe1ecc3be85729b071af499989249b030b841494d7f8f3a1e0c2ba4d7b8942132c46b4d7981ce35de3ac8d758dfa47ac1434d738f4a186a6b8c67d0eb135be39b84c70ec213a26b1c4c50939357603680710d2a0fe43a88739082134f62fa861c9a5f096417d4d1f8a2a144c0164d078962341a680c27127fd1af635e88338eae1f46381875980da01bc16846bd9a5e24146b787d100d21af441987590e52197a34ac4a70d291d6635e88331a5e24146b787d100d21ca46b886588e53169c2d2885a8d7b1d6445f807100d612d435e83e5114a0cfc1d887290e72475c46b491b8b4e02b235ecd2f120a35746b78759117e12d4036806b0a0e11340a2891b0d7a19743d286110c1221fc8bc891e92370b6c3ac88bf096a01b4035806f028a1aec97a82ce91234cd418247598eb220cc25b8d6311dd1d6669789051ade1d6432c85a50b4e1f44034885b82ee02b23acc609123e184443f88d70be234bc4828d6f1aba18a442d88331122190468f891b0eb2197c69e8d01114a1ca422e87a522f134f62e183091aa1347e304891f0c2221fc46b87810f4a229422e91789a0301c403583e5096e0eca448c06d00d634043c284b70d82051242dc5f100d601bc6b988910c8215e42c385891a02245468f885a91230b5469e82dd112135ce37e87a522fa20126b8c609123e184443f806d05b64cba680c5791a0135be0368071098223bc46b8d6b87f612826b4c0ef028d35962298d129ac701b4038849f07f6235a6aec06d00e2128c25c8d5c9a5f34bc48dc57d123535764778695117d355616d83049a834bd435d4d2f9a5e18a4036806b00de350425184b1095a20cc45f85f10c820b5c42d82d10dfe1a440d5820e9a8301b40378d3f8f664bd41684d3d80da01bc1674d3784ee170a697c579095e3404695c77d0f65349e038806f19bd347e3c286e11a2f06b41074d13962a1872683c06d00d60512681c3d307e202b23acc07100de16343ac4d0180e201bc2c389151236337e28685748eb315cc48d469587f2127a342c073017a02b22cec015037115ae02292848a7b011c0df45398a7a05a429c453d8a7a3ec40b8902a8a7b05bc0b581731f6914e60b6816b1fe1134e029843f0f4e46f408744d18bde06fa200c03506ee0d8c3378066853f0724878838321cd07261bb837d21d5059679c853f1e6500ee0b7828f021500e601d81c9007242fc735831702ca49fc1638fd70c4a047c86641659cd63ddc09090cd062e4d22030c04525c500e60e4803900c20592111c30f030905967408e3502ca4c14681416582ca170401d416582ca00e401d8e811d5a02d418b80af1a0605f40c2825324e212ec17d84fb05ee0a7c32c8def02be325c2d9864082cb00e40e4803b02ca3a0405783171d5a02d466f8dee82cb381c711811d1d5d00e6342806302ca090c0e4803b080213447a98d271a3e030c0be813d02b205740ad82231de600e480444d18186046c09090211f6640cc18b818509c6141427d9031206a1344982902889a30efc121818d00aa01bc0b9932b06521b643ad875903ea07fc2688d13206d13460b986470b3a14fc29c853d09a2134c1fd87450891100601d81c902ca1a1420080c30ad6094c187817d02ba056c17d8d010d2a49fc7f2451b8a3617aa34ac0c3061e0614129811f0d2a448c27d82f70c2216cc32c4d018802030c187817d02b605740ac813d04a6018c121818d00aa01bc92d8d0102d234bc1878253018605f42008159027a090c0c68d168ad7341c0618063048605f409e815902ba056c1648dad044615aa68bc27d03fe321c6ae4d019dca340401c82231f7d341e18b8d068daf030c695440181861b5c69f8253061e05f40c282fb0976100468b825300e6320c26b8d371a79345e68b8fe49a7f1b5c6834d1782363e2236bc0c3062e1b5c129817d030a12ec20080c3062e1b5c0c2825302fa12ec03193052682057c69f8d011a2d34fe08d81e11ec51b5e06182430dae0b247c88f31027e35042b546d78dae010c16481e120bd1b5e0618063059236b436b93f6844b08943204923897a1902342c1650486072401d80c30d0a248c0618e351c0e340c18781850a0a3abc08e8d3e9a33184432c46858076030c0b282430d0a248e3628e35192e))))) (q (q (q (ReplayFast.packedGroup 6 0x238a407c12320660b5440784c1107e182432c88550c4d21b64368ee7073e3b8a436c3a507523fda407d03305aa048c10480a5101e182431384d90cb2215624285ed100e12f48f3480f824640dc05280a305fe137c03b8075204e442417382c9101e04247ed483f907e239c26388fc907f130c26589129037028c01181d48fbf0cfc1d94209841221d443c883f1106129443884c30fbe116c40acdb509d513b624286268413048c43a8179102a04bc40d883e80fb048c42a807d09da082443688149acb17e46b2486d90ea20ae097881b80e601d403f8eee841340dc091885500fa13b440d82090b0a12dc31686ef10da0a1a104c0a300e601dc0118075095604bc80b8eef1f5e08243168703059a0a3c0ea900c903720ac40d85fb0952333280ac583121318b437788c08fd3163432f47998f321cf420744ed82f201e403b88e712120f160f88393217d01f642a880700fa0f143f484ec918306cc14247e98fd220ac3eb84a523321e8c3c3881b8afe20d23f4c07300ea0b5425e816701ce1fa42529209097a0b542bc922e8fd340543fa44ed878a13b425684a5116d13b627187e908ca13b23f4c7e90afe2302276d1790f4616143c343c589c6205416a881a80fb2154258807d11061ecc8fa8875025e0ffc438407da06e048c03e885485cb136432f407d8bf612c403c807300d201dc03a85850f721e1c3b287a32332187422c88d9096207c47eb90171faa3c2c85f82e505c601f47bb83bb078a13b27a0c58d05b6196a42ad037107e3d0441f8123206e215425e84b92065215642880750fb62154408812f1f5e04244265033813605fa42ac07300ea0b540bc816710aa039c80ad2252331403e91082869e831f6c010801300ee01d442380fd01da0a1c37286f11e8221327d6c2870dde1eb430e4fab8afa21827b1c073002601dc01181bf04693d762908f518ede1baa776c2d300e601dc13b90329dd303a4143481b910621e43ef881b050e1bbc31684a510e90f1e1e393c691731d6c995486d81d21fd2417c5851a25048e09182c2900f028c03c862905fe02623fdc07300ee01d4097807f1dd23bb41008eea8fd31fa443688b9162a4662091d0370146008c0ea880705aa0c340bc882f00f20b54186809902f20c5c2f6807300ea048c25e864102ce039c2bc82870dde47ac3fd84a90c5922ce1c9856e8ff715e447384af0f35048e0398021002601dc011807501fa059c31d84a3046606e409188b70fea214407681ab1e7a3d541478f5c82473d4437688b30d621cf43fd88b910aa03b41fc81ab0246104408f8f3c9ea30a1c1428f5101da06ac3ed4f518356211a459c6ef11663d8c0768f51108d3d8e37787db1ea316143164e2f87261262459c6ed0e7a01e403988b30fd21f6c1fc81ab082a3d8c1d48ec091671bb439e86e50de201dc03a8f41116638ae23383f9082120be3ef887910360a1c37686ef0e7a20bc4368467095a10441fc8874905f01e404c85ed097a190443a85792139206e039807501ce03b40b384bd10d9201e051802303aa40dc8578f511036201c07487de900f026c07487f5025e1fbc403882f090205fa403c013004601d47d68e11039607844038fab0aba06fa417c0a5004a01d44178e2b202610cc21a830d202a403c27083710a9e47fa715c28f03c24bda417c0751c560a3c1868e2e903720543eb882f104e04248fd881a9ea3008400980f7206e01dc03a8f51102a1f5c14386e50de23d04413482f90560294240881b104e136441780650212130c7144f519ea20a1c37686bf218e12ac43a50c7828604bc43a50afa18e42bc3ef881510da0a1c376873d096a42ac43850c7a18e03a407787e8a18f1f5c07688209e83181c0848f41052542be051802303aa3d4414386ed0d621f5c010801301ee0c3409180651035048e0918e01051e37e27a8c021002603dc81b80a300460754857807700ea0a1c37290c71e82042414788c9025e3d427a0cf4105923cea863c6f125ea0b3409788c92173181c90250af80ea1fd4143812f0dca3cec7a892f5051e0b32855c3f708aa1042223c4b50c0e042422a80eb088e47bc20850438726410a84ec4a50c59420e28681f1072615d283cc41120eb0a1c803c6ef0e7d3ba6039807700ea3ba48028203200d417e0098023037140de01081148a8f151c2f5503589a208d2819c589046540c63ce876f0a3d40be47e82e710e940b60098023037d34ae6958570a05719d430d501b8cfa1bca808c2930ceb19d43d648838afe220a7ffc4c509350ece1d9840e9ff312ac3164ff184ae06640eb4fe584a23ec27efc57f0b1e49027ebc57f03e21ecc97a82ca9f6b067c0d085ea9f6701bc11d932a9f6306440eb4f9199220b5c9424f8981860c5c13e4f7f8a7e0d927bbc0d11b5d3d4e05f821525c53cd62fe864a9e3b444c1c091289d633e2c1c08f849d1f0f7c1b74e5b84a60c3c17b4e3581a205a40298999258e4bf433192e506ba0732711c3051c0f1c2c6efd2210509377695a87a09bb7463c30d4dd78a1a14926eac345067e22826e9c3a5073e3b326e8cb1522f1373e76a811f1d79372e98e849a9b8b0af43134dc1818a02f47694db7808e03f26dac7650f710c9e01f83269b6701dc12c80ac8d370e0c20680670d3603c26d8c58925c50386070923c9b5f014c9f74dad809636a629981be9b4f) (q (ReplayFast.packedGroup 6 0xddc88850f3a1da43ca93ac1630109498e29990e2a4c3007c008834f10ff17bc43f525b8bea1922927c803249e4966237845711b5494602d805d1cb2092c1248eab0cae3a32927c05d236647bc753522785be489a926c41909054766054801f27c13dde0b48f76a3670de405491ef09b247628d4c05b1cbe016471386110ca2183c32a91b323523a4a920c1af05094896912861ea45f007c00892238a5e0d3a8f7c8030915476e3e78daea33f46c473f480390064662374c6e9050d200e4018625117a0174008801d0abe158487c87fd037e06bc8294ff387023fca89ec05d227a0dec1c08f94a27b017470283731c05432e2bc8640917b476c02c88030c4a016c8cf82af249a0b6c865844d117a17b405484df227a227c44b88af0bfe4c6c3e48765245a206416a84bd0c8215e444d91e1894a19da89ed13d06f63a1a8cfc8030c4a22f48ed919f23c20dec1c0805d00b23f8c886811b08463e1a8f0c8030c4a02a402c8869112e042426c8feaa33f200c312805b1ca6467c43491e1112d467e401862500ba467c8f0855f10fa0d6c73f51e18212200c31280591c35476e2428802a3630dec1c0910ca3530a3c43e519186f644728c7c1bf10f7162c320480390061f842b0919910f61fdc02d8011003a463c0df91a903c2078c18b904ca1d703b420b487b90061fdc04e8eb92322061490b805b1cbe01647138011003a43ac0df8e4b03be39e41858e93051e06bc43d48038fee22f402d8011003a47648c891b12332200c72f8561037e392c0ef8e79061616dc8ff4803a42e017402d837b215201942af8802a3b3017475c837b22c13ede21a8fb688030c74200508780ba016c72c903ba076079484351cf80ba016c1bc83851cb1472e6658284a1d7157487551c983be078473c51bd9ea20a128d9c05d1d7614fc75351b18152137a45ec8bd233146560f181211eb143de70c811d1bf922f68ca90f700b6004400e88bd0fee397c2b081bf235340fc18b81e52115437e02d805921be38540908f3ea1bf016c08f811d1bf122f686f87f78fee22f44658471112d22f622d845f113d1fde3fb87e108ae1faa435c8bd039621aa86fd0f7002200748d48eb30b8239e40ef90df1c9546a68ca90f72192078c18b90faa347170487e480390061f72714c05d00b23ae471484351d513a5615d886f061a3a528cfc86f0396157c46a5199813a06128cad0f723223a1c87b919100b20174896911d1fd60df421a8896a32723540e5886ea32302a48c8518f815201648c79193023e46447f55193815244b48c8c6270c12137a8c7c0a90c4e182426f8e86a2e70734935810ea2d7006c00880fca287046c7f35141813a061416a817e9d2b0164714828f1d2944fe7438feb02363e3a48fc0ed11611d7e48f875ea27b017488e51378606442e38887caa1ef189487b48038396200a884c641097a0d32478c21104f9207640e88f0a207136432e50f7815202742b083f3013a43dc0c250f990061f841ad87eaa1ef3a0c02d9095002200740f181e121b6415c13b81bca1e7016c729908503ca40e2876c1e303c2411a875c8690396228a874c1e321ad438e008801d037d1d1630187452431437e2b081bea197016c02c82f1055d432605490c7813a0fca861c0ed120940d631c9034a17f0c741ba8360a17b03f407b90af897a109a84ec019003e009401591770855420e1ef8370a0f315547d8503781420612819c32d27c140be308865aa04f06740ea501780a605c49954fdb867617aa7d7c24303993d2e06f81149e7b015c29f80710ada063479e86db83ea1b6c38385989e7b09a445cc8b90b313cee1a480470a693cb6448861e9ddf0f6c19d93e09dcf1e743c1856e8ea71e0c3a94ee38efa1b92489c913127203b450f491381d203bc4ca48f18fa603bc3f2481d81d203b440e48e39ec23d9c21a8f3c8113016404448cf80b6075c01180ac91931e8c3b5851e9107126c3a6c74d028921e62d791fe90eb167c3078658905716044154871885210bc201834e90c30d0c428841310bb17242928f51050d214639f884d8dde0a22423c50d0a3d20fe2e39078906b1844178865c90570d0428f48278ade498c32443b78f3a1cac1db4811808a02323edce53211e0ddc84847d7a102424c2b6909a878b3bb403e4209873e423a03ec123206e08241e2817900fa1f5c42687db0c4e209c43047db902201e4010801300ea120407c88470fb60fdc0758109088e3cec7a5849510a1209e05280a30c16182442e85ad05fe219c3fac58f05ce442a3ebc12302f240dc3fa8827106a07c403b87d702123f523fac1231056048c41f87f503e223c241fc2db205e182431384fb0cb91fd6051807705961bf439c90bd05fe182431388c9090222dc3fa84ed896a03ac855407d878a05e403e812310c620e403f84ed03e224a2276c07300ee3c2a1e2c07d024601e403b84ed10c623d41e289289037143c8ca480f85b61bde30786f6900f082c78544ed8246203c27680a500e601dc03a884d09b23cb481390c30592080c884830f21bd13b6407812309da201c464881b00f201d403b8039092a01cc777884d00fe209a403c8c9109a01dc03a81f1104e04bc80b44ed900e12f4091880f107e13b242ac57d2105201e16a880f107e13042f688070c82048c05185af0b7a196417f8318907f182446488cf098a) (ReplayFast.packedGroup 6 0x3e2a46ac26b11aa240c7c548d591aa09ac1bd89031bfd2356135805d12063e1a27ac4f51cfe0e0c88644f586fa0dd473e426b84d6007c00d801109ea12ec25c834d120e03fc46a4d4f8bf21872483c01b002203fc02e89071c0a0e0c7ca490786fa0dd470144f5a19213d246ac05d1c163e7c1bb8f9a89eb09ac48384f5119702740ae817e89eb006c00884bb097203e2135c1c900b6007427a826b120e23544658d4f1cf23acc72f83731d3a4a7c0ef8e4a9a9f130428387f69197017426080591d4a3a9c71084e70866141c46548d580ba23547b28d4f070a383e0f190ee9a9f01747b2801d22b643c41c0914d253e077c7b048d5803a0ddc1be837b22a24a7c7b8907a84d7235427a826b00c60ddc1be8d4f1c1e078c7c14e0f86fa0ddc95e80632345353e95e805b23463dca46ac26b00c6017402d88d51eda353c8d148d589ea09ac031805d11aa3df495b829e91ab078c135c1c900ba09ac73f8e8508620dd473e805b1ca6017473f801f002216d41a788d51d1109ae0e48e0f09ea09aa936c0a9014e007c9f0926d013109ae26092b50152016400f801b0b6a4a2c63793e1247a4a9404c826b06d1383e0e4805d00b238146fa8e0b087e0dd4701805b1bf20174702801f002216d41a78e0f11ab156c46a52af8626190227ac4f50b82241e02e8907255e3e7c1c28f9ca55f0df41bd8fa4920f01744838e0489eb4ad427a48d58a7e2352923c05d25663986730837d22ab0dec8944e61a23637261c2911889eb017427a8e95255e17046e44e0d9b8e0e0c6dc4dc999460dec1bb837d22a1328e6e18763870236e227ad2471a89072670681c90ec6328c6e4837b06ee0df49588e6122aa13d48a852b19c1a1d8c6518dc9256a4ac2960c01b00220b5c07b52b98b0606cc14585279ea2149a958c37706fa4af495c92b0a57b3a546de52b980c631ba958c37d06ee0dec031801f002237648a89223a44619026e4ce0d0ec6328c02e801d1b923d949588383070a452c94f81e120d94ac602e806322b60e0495c914c9b9307247068763194613f46e4514f84c6078c8434dc980c601748b08dc907060e148a7915d1cc2468e95a8c6ea2f7468c8b24ca38ec6383402e8ca322f64ac495e8ea71d4a0dfc95c8e96a57b328c8bd92bd1d660dcc95c8e9ca57b328c8bd837906ea4ae474d52bb9bba4cca95cce61256f498495ac01b0022056c07b52b380ba39fc74283791d054ac670681c90ec613f46515275813a004493a52af80ba327c6498375191d45ee05492ba9e7b029c00e81ff03ee3cf46f182011bc9454e97382869e7b080c1058e3a9d2b007c00885f10bde0d42651c05d1d723a1c75483751d3e328c730c01f002210941a64ca380ba3aa475c83791d6a38a402d8e610dbe328c04e87eb08ea236c74a817d02b631ba3b1c1c91c1a1d8c79e84f909fe3a1c36f8ca3269216ec8bd4f3d8ec638348a98f3d1d6a0dcc4818e9e9e7b13ec0e44ea1a75a044a733c3bd255e399c12185af23b216f47508e991e7a39c2957c0a7003a16240fb528b8036004494552a1814e027400d801104fa491c8bd928b8be203f2923c0a9003e4f840a951ef9d5a0ea46f851538ec601740e484fb1d511d8e0e4805d0ec60e041bb850509f645723b1ce0d0ec60722485c50522a5240e211916a91ff007c008834c8ec7006c008924700ba1d8c1bd84fb229d1d8e28284fb22a507268f781c889df078482b41c9a5163834277837b06fa4a840e444efa51613bc401890b015201649588eb91c4e1d8c95789031196137c22191a90c32017402d87a30ed623fc2cf8558a55f0d6c46547638152027474e83730ec507261bb837b00b6454485285c103c60722945d1ef00ba4a2c9588ea6a5174abc054809d00ba4ac48a6838125154abe277880312164abc70652a180b6007495052b189de200c958890aa55f4abc958c45d11954abe054809d07e6007c008834d08463d9402e801d1d4e4a7c8e7c1e11ec13d9602e805b2152473c8534f61a0de0e148364e0d80ba016c00f80111c1a3db47028f651f3a3d8489e4fa780b63db400f80111ec30d3c29981e11ec13d96706805d1c0a016c7b685c103c63df2706ce0d1f4e43241bb837b1ec93e9e706837d06f63e9c27e84fb1f494a7600d923c9f4f3ea42828fa69c1b383494e88030fee122c705418f831e19aa955c619254f19ac3d052a3886a1faa94ec4fb09fa241e70583791c1123fe19e85090a5223fc483857b0a3d496638d92c523764b1c001810c89df138c277517b8036004432082d501ed2476375888103d11d8e1f98eb28d5f14342bd852089df24741f4880324b213bc3b187a50d5e04a48bd880aa5331c943d5528d8b7a190418882c6a50f006c0088c6f01ee0b54163491da3de0fa4946837d250e2472947c1a505153dc602d81e121612476946837d06ee3dc41f4880300b6007494c891d251e4a74950d291253f14cc29e529da2a216d48ab529980b600742ad853d25234a440f081e5216217048455291a07e41ec0f185c120994a3e1be80a9013a016c29f83f321614a36401925907d2017402d915b215217040f190f0a5170fcc8ad50e3a4420a2a7b8c3e90152027402e8f7107e63e727b8c3e906ee43247b2cf9925163dc48718f649ee3016c0f08f70a517016c7b8853303c23d92943c61f095e4772941d11924f3))) (q (ReplayFast.packedGroup 6 0x208a3c6c03f0166450408d8c89088b1394320403f807e02cc02c8e1b019611149238e8300760ef41b98e7d0f1a05c421f87cf1cde1ec435192671912139404e801f00220d341a78409083e14bc2998d5f1c7e00f42b480f08f9f016470d805b1ca608f405d91da8f1b00fc01d84451d061e3492347b1807e00ec2228e83248e02cc02c8e1b019610e43c6ce8709f646ca222c03f007602a404e83f30a0a13f47428e8708621faa01fc03b06f6017402d803f250642540f0926320ad00fe01d837700b6111401f908e888b170493190f2887305c421f810c807f17040f190d4807702a404e805d007610e401f844523624e4c88c444580ba10e401d805b2122004400e81e11b52414a01fc03b0166016402e84391fc6046c730911b219213f401f911c8883027400f8011250a0d3409e878c8873110401d87cf24c610e2220c03b00ba21c43d88625091600ec02e88710f62328c35c809d0a0211143208313088205f2222c03b00ba02cc43887b10c4a235408d880b089a15e422281790fa61fac3f885f90956344a222c03b00ba02cc43887b10a02189446a811b1016032c226803101ce02740be813d0c3e1e843fe87410fca03c4216869907ea1fac35085f9088a05c4085828d26b51ff630f87a30af2161c6ea87fd0966362a46ac05d00b23fcc7fd48718b7621c2465c179103921c6864850300ba1ae446592af10e1232e2f88d091c1921c63e7805d00b621c414f88cb03c642a2465c05d00b60e0c0f190a090e314148cc47cf862e17049a4805d003e00447b287b1069e14cc8e747b18f620e141c1914a8f6345341c0915a844b16f4112478d881203c2220c2d505ae029c04e84408b670b7c95d444184fa021421cd14f00ba421c10dc1e1209102160088cdc807f10cc3f5403b80ba02cc73f803b00ba00fc75380591c42032c054809d043602141f98ea4810b466402e80591c420c34746816f00b6396418b8e73047a0a3c04280bb08724bf43d8806b1c6605346f6443980ba0eec8ec8ea284d7190c17e421b80ba00fc75380591c421894065808502f20b1a042c05b00ba396402c8e21013a19940be817f1d520c5c186850502e239cc7468ea5047a02ec14783bf0f9e4bf201fc05d00b2388408e87ea807702cc02e80591c4239fc135878d1d4a00fc753811d086611441bf8ea91d2e10e42208e8d00764a74719403b80ba016471080cb00b6396401d86a324ce16cc04e801110e237b4042821b059239a2438c037027e03c22d9c05d00b23884065813d02be03c401b8dec888316cc189805d00b2388406580a7009e1104719806d05ee0bec14692510cae3aac3fb83c102be4aa405a8dec8fef02740be4441803611022d9c05d00b2388400d81691c6611060a7813888730c8c02e8c930d72039c008864111fe14bc4384323803e004425c834c807f01743c68ea504d601647108e7f19261ae401f8109020e140427d8ea90c4a0c8c3208589077e016c02e8e59088210e411e824b1ce616cc75544399196016c02e8e59014e013c00e92c725ca10e43fb48cb814e017400e806f0fef07dc7344441813a017400880b525c637b221cc18d0486073429b85870ac500fe226805d0f1a3a9413580591c42140427d8ea902e2110421c83bf0fee017473f8c930d72202c01f86678c820c8e18982c6807f1f3402e803f245e3a5a01fc05d1d4a02cc02c8e210196016c72c804f007e18642de87a11ce6063c11e80bb258e199c191866a8fef12043f2805d003e00441a6833f1d2d1e36135805d00b2388427e85051d5210cc75346b38bca10b2135c05d04d639fa1b3c61925320e22135c05d0fee191475340b38152027405983f311961acc02e826b1cfe39f41b98e8284d709ac0598644839337c41b98dea8167232c359826b039201743c680b31d2e38142828ea5056e0eb46f640b39ca2235402c8c710166380c70f81710a0a439c7338e9a8167141418e837318e20f2472888d5009e31fc7048171087e439c15b8df10b7a39dc059871f06ce14fc2d78eb6816701ac11e80b30d2d394600d801109fe12e425d80f918fd382602c8e1f06e6389263fd13d1c1131c626080a900b2007c00d86a527c248f421f878f1189235600d80110be203f4638478d91961acc13581c900ba016c02c86b518fe39647298e151bf2395c21f83731cba13fc46a863d25821e3493a92a110923cf472848d580b631fc35a8c6e919709ac02e805b11aa3e9c1c088cb2122429c707c5050c89232e13588cb0a0a02a486388cb9c1e3e9c1c088d50d6609ac02e8f9d1946232a873d2b50c81232e03192b50c821404465478d8c4a006c008801d01fa0b1c3c684212385383e7d3838111aa01742de85bb1c1d3e9e46a80630d6609ac02e910d1f2a36e432292b50a02190402e805b214216f40f190e69beb1ea430f4903887e1faa46ac37b06ee018c359826b0392016446a928b12061894244842100ca1fac21f92871fed240e1bd86b304d602a404e805d27264a0a46acf611f311ace00f8011069e240c359855b00ca43e2359c26b11aa1894008801f069a108c48181c900b237d421f86b2844b029c04e8d33044a09f2359c44d0fd6236c09486b30f5a187a481c90300ba3e9c7024f9f829a4a12481c90304d53df60f891749ee3125446248d591aa09ac7b0c5052191241e6ff8f8706f6) (q (ReplayFast.packedGroup 6 0x388625690c29baf129c7154db1818236c26d4c3cb1efd362612993fa888f0fdc2234d6387f636226aec4a51ac50e861e183a08f5f091c3d747a780ae1e9a363c02f0d8d066e0cd8da891ab012c46a4d298af6375a690c2e12425241625689049a3b03047c84d11894e3572687c06d00e234848e68d1d00de34443a78d0f274a34a42ef85d71c4131c602e86b9015218a463884e10dbd1e362a5878c90af08747198e6125c51f0671a87c100d601c42c4858710ae06ec78048578b0e162442b47c18f8238d4035806f0b12161c0dd88571df51f062c487c11cc3005c00c81f71ca302ac9f047c18b121f0401593e11c6f02ac0fc47c18b121f042c38e3500d607dc0e0824f10ae378c77c81e31df938d671a80bd0b12161c97180430116215c0368071029a402271ace3701424f8401580190b1238cc0468587038238d271bc58901164b8c00b801900864f8405581f71c6b01b4037858710ae05348024857835e06ac42b4e33813e02840fb802b27c138c61f0825b015938967128e4703c6412a712c1df03c239d26bfc50f1afd388629f85590205387e8f682869c1b06440ea4e0981da42aa702c4810c4d37c6178902e9bdb06b42c189149bab09440ed4db5804e00540df4cb1817a32c26d4c29903b135160c881d89a1317a415a4cdd8182022a66bc18d1f5d31fe02380fe98eb24cc4988469127d247e25c84289217180c2fc85ff18d1240e1a28bfa91ff038c91e48d5842214cc0c981bc919701944ea48c9895648a245ec51900591f362fa87cc911b153c84147c183321f0210dd03b03c6086a438c2fb1a320bda424c3d909b91ff60d581af13c51f4e2c4827c8f63030c0be818504fa0d5625d83548f1b17642e885df0bca067412881d68ccf01b4068816924e5191622a845b08c22fb21d8d1c302f90c8e2c0851e839317dc28588c90c3500fe25783b080774a9c30d4001807e000401d81c906fa01641bd900100b63f442e081e31fc1072602c805b1c4e38541bc83751c4a387c2e08e1924c602ce0ef8e12807f016400086a5007e00ec00f8011039219141918c751ec202cc3c691aa8647016435280a9013a007c008837706460fcc3d880b28c8b07248a0432380b23a5467d41c98a0a00040e48059007602cc19192631c250c8e02c8001039200fc352803b01663a541918625251a386402d81df1c29072601d800101660dec02c92631f82016402d81e11f9d02ce02c8e0906ee0dec7fb40018076000433381c906ee0dec05984fb0c8a242a059c00100760724059811b0fa5191605981c90236240c01d41c98cce000401f803b0c8a141427d87fd06e63a7c21f88c506e602a404e801f00224f8474c83a5092a07247cf8e308ffb13ec054801f00363ad474d843f118a4f847568495075238dc0e4814d02711f4e3e9848a8fcb129c1fc840e8fa7240c40147cda30219223d8c34d0f1b0d3c20f852f0c81199e000803f11fe1e34240841f1d2a007c008926d069e14bc333478d883e49b48a09260888336d427843eb837214d2135c5f10bda120a031c59b061609aa027c4070bd50006027803b00020dec1be837707d64544191805b257a018c01f80a7088243ec2de86411f12087c948444180b6078c85843eb809e00ec00080b3023613f43f5843f00760dec1be805b2166078c8bd42259006202a027c0a9013a0fcc01d800106f60df4054804f087e13648b2404f8166000408d87ea800302cc000803b023a4a8a000c78d007e00ec05987d31d660dcc1de8e9d10920fac19187b1044a1f34065804f02164aa4351806b0002499c2208df2844b327c36a80b5017637cc1128e788f9b006c0b4923d1c711ec6146803f0166032c3c687d31d6600ec1de87cd014e016c72f828f1d260bf41f583731d3a0c8c28391a9195a039c02e90f90ab223fc2f2842887d700fc01d87d30166032c3c68eb3077a1f3405387fd1d26335c01f803b0fa63acc05980cb0f1a0ef43e683eb0ffa02740c187e50f62212464f805b1cbe1b5402792a902e205a49278e39111a05446a28e7903be388a424c05b1cbe08f41258e790b6e3aea3fec09d0f9a060c3f2805b1cbe013c124828f02de0fac95447e580d601b46f9814d1c711f3602d8e5f009e0c5c1868e791d2608f405d828f02de1f3495447d38f1a00ec054809d07e613f44818eb88f1b00ec05980e7013a1e3474e83731d661f4c0c2850309fa10bc75c843f123d1f4e07390c90a0610bc465478d993e1b5404e801f00221e340bf9141245e44223e7c5db0bd20ae23c6c03f193e1b5400f801106461e3418992228f1b0c8c01d80b3007e1e34759809d02fa1ec49178c9f0daa19023d8c3bd00b6397c053801d02be053c16b8df31c7207dc0358037016a39b4121818d059238d466b8e928f1b327c36a809d072e48bc75790c9064613f48d28eb9255e10fc0be814f1ee238e201fc0b3007e1e343d8811b023a3a123d8c78d0076016470d837d1fd11e36059803f007601643c68e1b06f63d848a1478d816600fc01d809d02361ec43c6843f1d0e13ec0c288bd09151ec601d8e7d06e63d84741478d807e02cc08d809d1ec23a0c9318e3f0f1a46640be83231912139405480a7003e004400e834f0a5e19040af82d71bd221240fb83a527c2081c735478d803e00443d8834d069e107c297878c8f6300fc059817901d2) (ReplayFast.packedGroup 6 0x260a9f9c58d09824b4a9f7c0ab04b60b929f6c70b099935ce97c862c891f123c6b9449ba3ea126a9f5c45108d626829f4c45708e2263a6b7c4631ade475a908c33f07d2118c90887e4a7cf329c83ac04502cd375e07690751bad4e0e1f49382a7c713042b7858d25a54f7e2fe8b9aa7bb009c0158406a5ab03b496a53db867e475a9eac1ab20094b2626092c8a7a74dfc73353d188da4c3a9e7c4c10cb9368e2598da2a79b0fe41c98463067e0fa420783af0e561cea9e5c4c110e94f262fd8ccca78b16142be8a68a78716142be8a94994f329c0b353c1802e00ac1a64da3895e12a45ed45118bde14446d1537f8afa4dfa7ffc3f91ffd2ade2be8585156d4efe2be8beaa777131453953ada7764eb2970c46525c14ef62fd85f715f14eee233846b17694ece5f7847313392d269d98b48a773099c18153b5985e0fe45f653b388de2cd29d8caf508d22b929d6c9bf1316118c4cd53ab976a316462a8c1318a20d6c2c79162a75300043f04e6ba75239ac9cb8645933619145eb53a9a7564b849d453ab979e2fb422e8b88a7532ed42288c12a74f495415743eb8056006428983eaa7474bac9d0c3d907b64b4a9cec48b084d4e661f084d8a72f11cc22c846f12fd4e5604d8184a7274e4c2308475172d4e4e4c1845d13414e461c989a6a71f059c05e8184a71b0b6c32e538b815613629c4c7b323ea461a9c3c6ef095e18b2565c57d0b0a2b2a9c2c45908de2e829c1c47108814e062be858515914dfe2c28aaca1e30fd4878537d898e2d529bdc58719c144de89b864aa62b0fd4213448fa6661b9c3d0917f091e4c52878d0f108594de62548b0ea6ef0694974537583560a129b9c4ad094a2f829b8c4c724594dbe196839a9f5f3ebc30f536d88b211bc5ce536b83662aaa8a0c4c522814da603f8146a4db03a49365365895212bc6175363817e170a9b0c4cb098a304a9afc06502514d760739208a6b712a461553598bee17e4611534da3d61db4144934d0a494d5e4e3814781d2387c0a35353865a4d46024834e9ae735cc952529d8b0e4a729a7c1ab15754c06287930095372a1422e8a9aa61315ec984534d867a039c2164a45896e12bc5225345895e12dc5215341895e12dc523533f895e313299ec04b008e10b299dc45917a90cee2c3833a9a6f161c975839b079e0f6c69b833aa63315ec98c53318b1234da90ed21d0c35376e2bd8ddb108d4cbe1fd8bd6a65b12bc37353298ede37b2993c5830f0d4c861fc931f87ee302a98ec1d50ab11c363b6870ca63314340d78520a62f17dc68953158b1e17f432443b387f20eca6c5c3451b15303e2658c0ea6233e449754c31894e12b4618530f81da20fa986c5810f0d4c262bf8a76a60f41d420b5305898e1922981c4b30f394c061ad845d0c3a1ea43bd8540a5f718143354f718a1e163c7b852f98e221332978d07512094b862298469172d4b5e96b87b8a5bb03b449852db83664b6666d9178a5af1cf470452d5a0ea3822969c6090cb14b3e2858f5d9eba0a12965d2cb0dd60a12965c50d0ede1482773c58d1dcd4a7619d929ca54712cc95152c98cb216342b752bd87ca16342e152b78086023295ac3f708213f6e19c8fdaa56706cc6ac52b18f3a1e0c952529da53a4f82953c57d0dcd4a8e2bd92a2867700ac00c833aa53b02ac050929ca54b143c2c7856ea5470d142869030a54316042c28abea53b09f47c85189a312083a1dac7b90e5a0ed219dc33b065a0faa94cc34d0a694a36077883e943b12cc25b84af14394a2e2bd86e6a50f21343b9528384c608ba7fbc345064520fe41f8fac94073fdc501527583be0c0a936c2e10dd1499e0779208a4c715f473052618bee186a928c6470605493e9f08f91879e3e42923c1af122948a60779152a4470f3c9f051fb8c2219728fcc0ef050d35fe2be8d7ea3e7160468951db8afa1e1a44fc001113d4766286857b239f46d429051b384c2170a8d5c50d0af63b9a6a0cd410eb146a60778d10a34704bc50751819f5e18728bdc5ff099619da8a7d143175e11d44dc514388de11cc4c25141898e301289ec6fd0bea19c2780c2dd1e01442600088ae91570004455488580022212453c001114d38ce2fc8e329ca3009c0148e5103f943e6014801901f943ce2c78c32a1e3039c14350ef81da0a1a66fc57b19bd439e1638d30a1ab34042e1403b8a1e17dc01d45778a1e17f42bb50c985be4ccc8f982caa18f47e434a50c38e7a1dc2843c60f0ab140ee2298469173940d62298c10a0134834325500599b6187a6b9c5f51ae61e02800c7a30c3d3fee7588dfe9fef072c14a4ff3821247ea7f1c4c5098e2f327e0c0ef01da2502734c4671cd13ebe87187a29f4f214420a4f1d9e3a3a123a8d1eb0ea13e7600c81be9f230f6c2e14f7f84ea08da77dc2d124160a122bbcefb0aed37766ee861c9ee30d6c2a045778a1e163c2bb4f658a1e180c3354f618f161e042ba4f3d8686475a780c89122f13bf60db85349df71e2c3c046e78f0e1b9a77cc70305a13ade231846517793ab62318465178d3a8e0778e9e9033000440c4e9f90a2105a74ac001112939e604f81fd004e04e273ac6090cb939ae2318465089e2e7a734c463089e25fa733c5f51a25398658a861e9c6b17e46894e3388b2344a441c4ab110538ae31a903489a705c4269411981720462111c0c30445)))) (q (q (ReplayFast.packedGroup 6 0x324497180bf29150fae2b3855b15760fac5a48da3281e4f342fa85b3105e19222d9c1ab277629d21f5ce6f0ab6159c1f58abb0b66161c73783eb0a6a05842ef85ef0d86170c0af8c6e8d870e6c0af93168b67098c05f85b704fa094c73580ab06e2137424185b327561b0c2628fe28b674ccc2d987ad17b61c4492891491676455a55dc5670ab64ecc5f28abb159639848c64e0785be0c1265dce0727710fae2b38e6f0b0e0faa362d03b0afe1b9a361c2df228d159e737855b0b0e17bc0ff82d7200a159c25d944d0bbe14d41cd821904424c5c36280990226170c1b4843d05f232ec11d8d430ada0a3435a86b9031a1ebc36181f48acf39ac2b3852b0ace145416b8587265e08bc3c69457890651d2997c08305ae08540fe825b28e1159e73585871cde14d4802855b06da159a98fd107225a191c8975011a65e4c7c5f1500585ae161c2f7947b1cd640126c0c28516323602802c5870a2639bc29a81a500f651aa2b3c1a51b4601ec2b34b3b867e2cea2b3c48320224f3480282850dca1bbc8bf862d28ae16349d582df19ee4c6c2b38c24a8d7368c80893cd28d30b7c7115457850a0b7c372917f28d54f36692940ea023515ca34900527993fbe2fa90111a793e4e7f78f92a927184ca2985ea95bb0b7c56e541b8afa2ffa59dc2df16754e5e0d5941aa70712bc9c150ed83563bea47cc8f91c7e43b481c518da9122e0c8c68c44a7274e5c9c94fdf8356079a5f7c4631d5a3f7c5e14be597ca2fbaa48c2b5291f037c2f5548d813e0beaa45d36f0b8552260f88c6aa9070b7c90e545384fe520aa06c05b014e514a98bd47d0c8148e60228c90904f2a3455c8463152d1f2691c8acc8c932aec32487c90b662b242c78ac48f93503453d46498f9a2b24562864915724e0428785fd0f92209a55dcabb159a2b1c56584af262d4dbe04f80a10b5939be9b78e6ea90f2a443225485957213145574e6f817a018247cc8f91cdd4dbe299936ea9070a04016548187a60fcaa3fc25f03ad51f691a8098a8ef51dc4be8473171151de236846513052cee9be8b3a8c9f15f43dd46498c92193c2fe82df16f51f263e4876522fe12bc27483a30f654f3663593cd17954dbe9b79476a8f7513416384e4a8ef51dc25e82d70b0e17bc1638444a8f312bca3c4add85ce2b72a3cc3e909e151de02282d70b0e17bc1a6802b02c251e4117947703fa513412c8098a8f3054c3205477810606127f1c4c718152f6e7f18bdaa8eb0b1ca39d09720b24eb60f08e848c8b4eb4322424ba252448c84b910722363a148979025049614fc0b58118a8e308bc2e18d1b03f951be1f985c2a79b15f41f483b6921f15f49e648f983ca077c72948df921e23e426188de92f350fc4bc546d87f6132c90c5461897a45dc01680f30851503e6d1940f16dd516666d8d3ca7675184a2c93b2a8d34014a34546b8c9e3cd461e84c518a151a65e5833f18012d265a48b4316a2118c5b74b49969211a42328b3aa8c32f2c600846318b151662348465176d503ea3094589fdf503c7f74bdb979e132c5ed540f82363a4a9f4d40f135a132c4d04e699cd24fa2a33c9b7098626aa737d08521da39baa32c283065d518e02480fc95a30b9c568546196d613145b7545f8c1a516aa2ec4bb19c1035e06b80d90bd5516e14082b099ef0a1416f8cf6a8b32dac5a892111685515e8028c58a89f13145f18bab07d2513a9acc2850dde1eb49ac5455839631428bdc4a922f5514e02c82fb055d4d6630d933326b151462fb8c22a89f0cfc2319150a89b12ec320544b810608ca13ac2d7010609d41195447a896511c23584511355512e5ec899d08be2e4aa24d44b289211ac228896ca8972d1c59a845f12d525e64bc8b50a87f50fc229943f08da25b2a1ed43d08a611b44cf544992d2115459b5447974211544c6543d932211845e6543ba87a50ec2358455173d25e65af845512f148e691c8a8ea88b2f2422e8c26a88711a423a898ea883510454084751295510622e8461128d2a46548846908a62a02548ca9108ba29fa81dd03b171e11745ea543f966a11745a3543d97ae266c22f8b90a877262c22889a88a4f149c142543989521e6aa1bc001108550d625489b4a86706cc56245b18a0e16c432c5431a08a41dc2b6907ea85f141c26b885aa85b410482e856d20a950ae286856ea85312a46895427a00e1f9224dc49b0f65509625484b317c5508e26b865e8e531ca432c532f87f24cbaa10c4bd08514d769ae8dd0a83f0b6c18c535d889a4d74214538988b22c02965c1b30af64b2a45ec4a92711145e28b88bca62b0cf498a4ddd8bea37726facdf50a41507626392baa837019471f54198b0615ec5644d65896635926fac76f1be94aae2fd92aaa82f0c1499a917c9943126c3724c3199421da25f7cc3117dd372e2ff83fb0996372c32653af80f24eba9a6c3f526995056303878a97cb12b42528be4a8271c943b8518d8356099c8c648d7894a116c46b9170a823046c7f0475f8ebe13aa906cd21241a0a12a07c4c5098e267a9bec4c526f950362c78a78a81714342b85409835e4b2aa03cd79050d501691086aca807072c2a15401a3fe0f8473a53ff87b213629fec7530add35562608d551ce90ebe1c983aea7f303b490453f78c123712950c57d25414fd60769306a7d34fa45c2845b12f94fae9f58b9708aa) (q (ReplayFast.packedGroup 6 0x129c1d9444588c211d444c43eba4fa19ea0b1c46d08d225fa0a8c3f9082900ee2ad803b05ae05442c385ef058e058c272944c82c7058c0a8803b05ae111448582c70f8606d40db84bd272a1b0ca0683ea8d870544361803b02c60b5c48587c3036a05442229395036e12f41f54b4987360262485c03b05ae11140b184bd068e161c2f78533046e19041cd81528d871b0c88444458ab60544163803b05ae161c2f7890b08892cce04f818492170544163803b05ae07fc0b18587027a12ec59981b5121608447f28c8704c612342db8b8316924ecc32285f52905321e81b92ea96670b5c2c38b329707430489190971e563a148978243031a15b464345b38b662e0a804d08d03c239ea611d2eb01312cce34988a78a2a42d2361c0010d862ccc453490b846607f404f80ab04b651ba3e1c587046a08dc29a82710a2a07f23bcc90b28a11a4e11a823704e207f2324c4c70f8515ce0f88d3e8077156c01d448f85be4024142403b82a200ec9c085730c9100ee0a88693091e46742f785870ef21134a3d944502b6247c1fa803b178a1174611519d891e511c349448f82a22dbc247420d83e20832247c48f1f2306ac6924ee389fa170a5b7d333159b1eb4558c7111c0d1f26703943e8ef31a4c3bc87c9233a4e146298f910bee4b9a3bcc15116de4e4c349c55b0ef22b2c0a88ab10c910e2603283888c932e0c566864904ce06ac349937495634f545638ab10bee50a23bcc151258615ce2b987788ae307c49ba8ee30ae115ce9978b7f16f62dac0f8858f072612a42b952c382a24b0c69e87ad0e22381c247ca7914e629ec2be848ea65f0b7c65d409186d2024434f530ba576187265dc1ab19754be61008302a58734f495dc7a324424dd28ced19d18b1452625787ba996f0d1c201842c96df1de45b7938126ca32dc8a4527586060a14928c20105952dbe53e8b6f233b06ac1428585270d462e323904ea2af07b416547c7a91a06123bcca7d158a2b2416f85fd0a1e163c32587c50f8e1f2c91087790e220a1493a8542a2930b7c9dc5147834a1eea85dc1ab0f7542d62c393cca08313742e14807a16a201c8204f1fa18243741018f2a888312bc2204b3b80f22cea781cf0321763c7c103904c9e27161c2e14f039e0608041058f129e073c0c1019044a1a30b7c1664ea186d2026475086a6a00b4be43d64f91a69e0a12790c09b014609f2600c24f03f1137605584dc97df07c416546fba1a63c84105904e8d87442444288ab0002460c17088688cef161473344dd814209f20a8c17905aa0c040b185870bde054425e86410cee07fc13b939d24f608cc0da80990e9e07f49d28e51071e47347c892c3047210f491e836903861c6426e83cb1a1e4c2c09686e28cef17bc2c382d5097a190434f86770d860da404880991f22044e19d93e081234974048820302251b0e938809927ae1b4429983ad0d6d19de353882701320c3c750836882a30b542c385ef02a2190424690048aef064c0fd41518aee0b540b1858702ea054413b81b5046607f4055825b219d05462bb84a302a214cc0d2858722ae123460086772702434440a844107ca513a33bcd3d0f561d9433b858d0d862fba0a8c57702a2128c18b830f0df6521c32292e1228d1bee37d848d204a43041649106a28f0694131903b278607c48c550f59e5644a41d69112a15b027c055946ea0ef07c477d459d804e16727ffcc0b0726309271bd0ad1d5e078c87a457785aa058c2c385ef273a15dc320848d0daa1a7c35394870416081c1b4811304e607e259dc32d005919de2e183e509e2451a2bbc1750946161c0b182d5273a455c2c3939d1802161c9ce85770ab62cec2db941f0ced2cee69b848d0ab619dc16d831904e607e471b8fff27022cec0d5907f0c8e20527ffcd3d0f561d949e984ea9c6f2adc73392508aef161c2ad83171a6e455c2bb4bef956e1b9a2bbc48d180215dc2c685b522921b0c59d81ab20ee3c0c1d2907a8d871f34262937f0dcd15de2e183e5233a0fcc71b857722921b0c7ff93810881209e1cd8513065a14d233bd2bb27664ed499788270cee2fbc5f152bb980215de95d8ab71cce31542bb8ab8a5774aec9dd8b3aa76b2adc373882718aa15de9da8c51185e07c42bb532f88ca4f0c3734c0195963984600932f18b14aee95d93d3898a4f4a9e6c01700564a628a4d147229243429ddc6771fae31029d5c0cb02194e7613b8236a65f31ac5e5890f188915de1c98576a62f0c342724677a7022cec26286770bfa3f5c632525198aa4524a18518d84b207f28abd3b3290e1b143224fffa28e4ccc3d192310bea344c9e1937f05923ffa59dcaaf152e521459d514983562ae28a3cab71ccd3a8692e8ea083eb15b40fa50059cd61b520b1c16302c24012868cbed176a30bc19f94270509433e1f99330a00b0b542c385ef0c82139469b830d01313f8e9f0809886730ce49f04567a4aa0ad20b1c5ef0b0e159c0b14e6f897a4e721f5d1772739058e2f78e6f07d6161c0b1848b097a109c5f2c5e10c81058e1f584bd1cde058c245842e97b74d8460584c7185d2cee9088a8c9667163c4514abb9d0a43740f190968acf057ca3d43eb87d639bc2c385ef0ace14d42ef815f289929d612e81d6905f170c13085ac8d87434432390ce8c93522456645b385ba2cca1f5c3eb0acf010c2b3855b0b0e) (ReplayFast.packedGroup 6 0x15f4a52c4b70f0d50262bd9408a94718aca1854a18c52190277ec58b06923bf2a4fc235017e4a126cac95b01de24ba67ec5ed0be2122267dc37b1b8d33c66788cfd19f602e42004d058b023652678cd050b8233c2a4ec1890509526e0d78bf4a93317ec974547b835e06ac5594c89835617bc2f88c88a8cf1c543a34c89835e2a4a322c5ef0be206bc5f3416382c619142368473024217b42f88c89058e519c0bc8bce8c8b04842f685f128f65264322547b81da51eaa4cc5ed02f2525e1638c8882c717b44d485f102c6263a337c66f0fb952562c789d0a9172c5493054858b065112932d2650a3d519e2f89467290a11b40748a18a913142c8185487817200d2a42c5ed0be22f5c0778a32a90717ec4484eb7975e3adc5c54c8d8bde17c4646547b8bda17c44cd80e9144951d60768a24a8e317b407689cca8cf17c449a80ef131d4fa69f49467138151be0f882d0a8d706bc69254038c0a500aa32c92b1fbd150e30281cb26ea150c3ba86e4a5070b748ba830303da4a0aa28c083046d248e2f882d71245513e15a949124a951160d98d94a0db39241be906c98f3005c63c52f7825e4bdaa18c1af1b2935be1f08d6e8ceb0b9c2fd92030cea4ccaa15c6330c5e08bc7505429832214f292dc4c524b5507e31d863f046533be25e8cee9863129c1fc850d068a0c8c1c98c30a81f01242134e2f87f638baa06c4bd08592df64e6845517f52b665be82e715b1502e12d81fca80f0f441b753db818a141a9e9c1af03562992454c56d11514f3e0198066a617078c7e8410d83b6075c151819c81a30344086519981ae03da0cac1950a79442e0688132a21311742fc930a8333066417650fd869e00a407b50cba4de07ca23cc43508f142fe0178066a167344c815c5fb0bf22b82807c07f12a9401e00a90068a5b01bc0368eea838314b40e0500780520d3a7f5c02b005251927f4c19904ae07523c6c78d1fca14d27aec32d235d0156029805505291a3e2c4868e9e9f097c0ed4e2981da403a6cad2e90b8a3d726c0c0ef096a20fa6bac4732301070602581c099df45dc2134cc9896e1b9a46fc4b71cc1227e3008d809137160462f4873829a04e400d8684902706740ec436b8aaa0daa1f5c13307d6019a405c3c9217d200e1de8435217d1f761e1832506c11a6e018869a8a770c24320444982e2332221bc7370e4108964098225086e226c29d8803234e1304224453b913e1f7443988df021214ec405487388b221ca46fc89b0fba0a3402c82c31fd1226e2458803113e130c000889a8fe3401c482453b8fba227c6a787ab0eca14ec6ca87f091b716248e248c585b64f3a3eec7dd01521362458c4af10b306bc2c087ba8fbb00041129199106a21a23e6c4ad25a9112604e8185061a197221dc617091509266ba82cc844b089424588df100508963ee80a909be227c02e805b00b2442411285f5089234f43d0917f0f9a131c98d8e2922c242cc8018f4f10b2092421d93d3019605bc08d810b031e33ba3e6c225221211243ee80a909be237c3e648af81da3eb23e6c00100ba016c02c91612166400c75c8fa90f9a37749e983cb06ca032c0b7811b0e3646ec08644498892089644f9109115e204c263845b044922be88487dd0152137c409889f00ba016426388031c52400c7a7811b10151f76884889f11be200c45788db0bea039c3ee8fac915f237c45780a909be38a4401889f013a016c458880b08b642cc0c2831703c643f2458c05d00b23fac8968435223922be2ff889f08b2039c7d6487da216381a439c45b101521be16e82cc886f10dc8cc485980b60164859828f2005208e1f293308fd712bc3c34437915e227c2248437095e17cc90f44498fd6227a21bc89f115e10dc22488de9027000444b444988921fae22c87dd88e61faa224c6110be62164411886f0fba1124409486f82124ea2411c7eb0892208a42cc61110b221bc261887290b317cc30e87a305aa488429d87eb118a12942f985cd18e20a1c07688b11a2612f4865453b898604243f8444988e644ba21bc8df115e17cc3078611086e21bc8c9902b052910de308860f113e22bc2f98459086e21f46a787a30f424884378829500b20a149ba81e103be216413b8e18886f227c45784590be610dc30e87a10de21d0422493db052a14ec95553db8be61164308861d0f421d04224835b10d110de44f84c3086e017402c805b1f9618440e58872a7a714fc3e648df913e237c26384c5118922be44f80011156200c3048897098e22ba9e6c4bd23c54eee23786f924554ee62568465243d105e25a8416a76b017402d9387a12210fc84c50f1a44219ac3c384a321e14e16729853f1cfd0e5628585f70b020e52359c6b30a694dfe2bd942aa69f15eca0552a98c5221fa423c57b108d0f1e03883c6a4b3014c954492585aa24928cac05324b13dde0f09194806b0e0401a8066917f01b47bb44e989d222fc3264671a87217e433840f98092474c07c52e78c1219641308e74a58712246cf45ab8c1e16ac32d529789664f6a909c049069948060629296a367387c464519d82f6321a448c8910c3544be0748fac9237169448d50b584a646ca7bfc4d719493cae90088c89adf09549fd4c8785e602b25c1d4071c0d242e7c68e8502363fa2137c237046a09bc0fe47c3898a484a361c0831efd19ee2568d6e8767))) (q (ReplayFast.packedGroup 6 0x369e2aa81d69b4b17047634da1897210b21b2c43f06c9366e1648ec49b2f17047694d93851a07526c8c0c31d8d360e1288fe503b6354c76040bb8186320a004c53700123b4c12b8ec504a23b1c12f8ed900a608e47d9875b0b3602ac32186471dae13f426f400984ae3b1403782511d8e097c76c8053047202ac05d83c10d2e1c1c2cd86430c8e138476b400582de014c1478003258e4bf497280090399000e001800522e535e606e948e995b0c2c6564d6786f60df476984f91da909160378245258d35866e083bd07760f047678ed11db2153c1994d5383c23b241508ec29a9b0cbc6d3423d8b6e3b6211dd2571d7d066611c823b047a09047628ec303323b6268ac1e51bc11e461858ec88f13045475e472f862e3b22389c37b1bc1001e1da8ec3032202ec389872f0f124b143ad83cb00ae0dec1f680070a6e3fc47d88ec504ba3ecc765816f1d7a0764264c2a11d91001e1bd83cb0f224edc1b280071da2132418d8ed68db7091c36d46d9849e09f410886d91d863b040f08de099f70f6419c484985363b2236ccff10abe0b1c76443b583c6378218dc3bd076a1e24962831b06c50ed612080bb077a166c321831b06c64b1439883ed09c6212218dc31b235d001e18e8ecd000e0c6c12080bb077a015c34b932b0e661c1c36c83ed076a166429b853f1d864fc47608d831fe23b121dac4af064a0c742be83b48f5f0f2c29f83630e3a1b242a6c7af051a4bb22a3c54d0a8d33d66bc9374873b02b448d839d194933c66788e9d06f64542678c37306ee3aca66cd47725c211d42378992997b16144a74cb988da11cc5f34caf85be2dd256ccad905ba2cb256ecb2905ba2dda4bdc2df05ce2b5a4b3c2df15b1255e49682dd12f524b64ab89668b672b742d947638a161512363cd3b1a6a0eb465746879bf6047470b46458c8a081c1008ee08c8b3b6c1018fba8c733f044ce435386a603a407689da86a72524077892c8443374c7cc410b82163e8c1d48ed282170eb404ac39f1da100d613b94970bda09dc163810b042a01cc11080950bda17c4138827706a633646b3925519ea00d432284871b3d00d631c85c109c6046c0198d9b017200d46cf88f727f60ef402e8d928c73138c08d803307720fbc6cd80b911ee00d46cf456999f6376201ac05109f636841df85690cf200d22b4cda102e2032c03786a10ece4eac21c82450486091c9da8d931b1a36941ef8d8886a705643b140358bde17c401a834b1b21042e13b8cb906a6042c13c827703fe15a4363410b821602e41a985890c72088401985ed0be209e413b81ff058e32e42b480810d0e4b140f08d470b6e52e42aa8da50a6e364c1e08dbf06ca1184961410b8bda09dc163810a86a708842f785ed0be217042b1835303c2355c2aa86d79b861a2e1bb94b686a717b42f88277070a0b1c9614221844209dc65c835304421a2c1088e2b04ee1b5c1d685ed1a290d4e110868b042238ac2f785f106a6088413b8cbd197317b41638cb8997b088434582111c5617b413b8cbd19e20ea468ac2c71b2133c62f682c71b2d32f62f69223058e366a3b1c04101fd1b5e2f785f106a7012c1a9469b809203fa345c2770d15088613b82210d1717b487340958bda09dc16380952936005413c868b016232f465c468b803600846808095293617bc6da8d31006609e413b81ff005200541dc85ef0be203ec36b8185027a32e427183ef0102366c345873307da0e04a5d410b8b82366a04ac01b004209e413880ad02161d8ca4d82770bda0b1c2f78db51a621a6c2e08d9b017203240148015004e17c413883510129042e06d801b004209dc2f682c71a2a1a6c6cf86370b9a18e413c8271021606123b1d49b04ee17b41638cd90d36367c00d80210c6e173431c827904e2046c67a80db1906345481b810b82fa13ec3948167042a359c17d82c91b1902561dc85ef0bda098c2db856319e2025433c93cf03c200d41bd8d4d0aaa36e204ac5ed0bde158c1dc86a10e2607846b0809507ae15546a9839f1a99025629b85d10b9a4c74146810b012a05c40b7859b1bba36fc1bd87629b7f17bc2f681af1779358629b8dbf1ac210042aa8dcc99e314dc678855503c233aa66cc5ed058e336234dd49b04f209dc2e080c90052005434d48f7817223da34dc5ef0bda17c4163817d1b36336409e80b902421a6ca5dc3531b2119163228162a93709dca4b46458bde17b4a4d864508a606bc625549b8bde17b42f8844f08b2526aa5ccff11fca08d2a5bc34b1b75525e2f694969c5700ac00c8e2aa96b32342448dbc997f0d2c65f4c8d808a3232a59c5ef0be20d2a8cacdaf232a002e0058360a963140c3df54af927603b4510495785be255a5a9caff05ba2d4a5b0cb0d05ba2d829efc5ff27bd22f62be88bca39714342fd91caa05304bc81453fd87ee114c2084eeb83e201cc03b807500fe04bc7754821896e12cc410502181d248226f3c4bb2941239e25484af11cd322e0398077191522de25984a9116d15ce2bf85729bcb0e4c2be93fd0931378e10382031eb123f609790208f6f12c463e46dd8afe08343db86dc90cf24ac142483d9bca20f46f182011bcd20f610182071c791fee47e88670ff620f2731c02500260d3a71dc1af1c8137966f28e3b0416398a48ec91d051152b60158029050552ae2c48ce0a95312f416a92a8a94f) (q (ReplayFast.packedGroup 6 0x23e055800d00123b0c0018ed703de3b3c06d8ebd0192023c6ee8dcd1da63b1c0638255049e043c76c8ec50d5214fc6fd405f801a002476180db1d7a0bb4064826104b63b2c762816f051e33e2006c0031dae07bc76780db1d7a10d476a800d1bba062476980ab09f21362006c1ef1d9e036c75e84351daa002476180031dae006c010800d02de3b2c27d8de100be078c76393fb061e40da02fc4fb271500360048ec300be3b2c00680e384a634e2006c44301b63af40048ec3001a3b24146805f1d96000c76b805305da1a5c38381cb076a3b1c656830b06ca3b62006c05f1d9607bc76780db1d7a10d476a80031dae00342648ed880bf07bc76780db1d7a0024761805305da032414780e301ca266492c812b06ba002476180db1d7a014c06481c70cc6017c6f0412b81b63af417680c924b2014c96392e5258a002476181ef02563b3a006c0e300123b0c0018ed700c63afc0f78ecf01b63af402982ed003614fc22192c7258a4b941da81cd1d8e00342ab83630e263b4a221c0031dae00a403891af1da1038e0718ec706c300240c7c3b51d85038e0048ec303de3b3c06d8ebd00a60bb412a824f1db23b1429f806f24be335a004c0e3031e09447638dcd01b63af412e8ecb02de00220c7c0e301b63af405580031dae07bc767818f086a3b5427d84d8831f038c1288ec71b9a036c75e825d1d9605bc12b8ec500de0bb406480271b05038e0318ebf01c600a400a801b0042009c6558ca903aa075c2a594928313006c01080af1bba02b41e98ed28007009c0018ec3031209746c980031d86062412e80db1d7a05c40f78ecf087e0bb4064818f25fa01bc7d9418f804e0d820c4c0031d86009c7658189031e3734763825106c3134c29b81d6831f3b2c0f78ecf0192036c75e818908924ab40018ec302e210fc02982ed25fa0914762825701c906260018ec31b363b1c6e6828d01b63af40b8802703b200240ea400381b63af4001828f06c23b2a001c3b51d8e07bc76781891db214fc0c780db1d7a05c421f82ed0192134c00192fc86c30ed476381ef1d9e062476c853f031e13041468ec906160bf496982c4831f07bc76780db1d7a032412782531d8a3b2c1478fa3089106261da8ec701b63af40b881ef1d9e10fc17680c904aa385c07292fd051a0622072c02700de36fa031c0e500c63b6400d802104aa385c9fd80631db2036c75e816900da07bc767805305da0ee41ed83e107aa1a5c7688ed71da61c7c0c740e580c63b6406d8ebd02d201b40f78ecf00a60bb47638dcd08861a5c38f80e507b60f841ea8ed11dae3b4c0c7c325087e1c4c1b040e59d8e373406d8ebd02d20bb4036805308861a5c3ae88491d86063c1478ecb051a03940318ed919aa3b5c17f81ef1d9e036c75e843f02d200a432184d5092a1b2e9f08ed08887036c75e88491d86063c1478ecb051a03940318ed903de3b3c1e48cd51dad063e07281ef1d9e006c010818f1d8e110c7658dcd00c63b6406d8ebd02d201b40f78ecf05da032497e843f086a3b5c76a84c987c2195c2e7444381ca1e420c7c3b9077a38aa072c06309923b62031c8491d8634e477081ef1d9e2124761853f01b63af407280631b9a134c7638189851e3b2c8b98ec880c721247618d3901b63af44248ec303123b241478ecb03de3b3c1e5816905da01b4029932b0eb6039429f8062831307bc76783cb01b63af40b482ed00da014c34b871f26561b244248ec30a7e032492c812b839a00341b180651bc103960f78ecf07962124761853f01b604ac75e816900da014c17680c9051a0a0407283f509a64cac34b925925fa1b2438f8443076a07340068189031e0d8c365806503d5134e0f78ecf01b63af4064801b004202bc6ee80ad1da60f4c1e78ed709a63b42424c02722a2097442481d4a447195c09d51519d960b247d9c74f1d8907be06d8ebd1f6607bc7618ec9051e3b2c6f0828d22a20ed4763917386160bda8a8c25321cf078c76341ef8aaa439a063c0db1d7a006c01081ef018e3b2c9f2828f1d85439e014836c9f6700a41b68fb307ba3b5c06d8ebd077205c41e88ed31bba032417683d71da201c497e84331daa014c99586c90a6e378476485550c4a3b0c245848919ae078428084051d8a078c760842d11aa3b1a7d9c029237d3e8e9358cd69b3709440138d929b074bf414681d889930984765825b1b35036e06d8ebf0992360c7638ee184a63b2c1278d9a9b070ed47618ec905424bb269cc3b51d8d13266c18ecb09923b0c1da8ec91a723b1a76dc3d91da138ae6e080ac9c2f006c01080af1bba02b41ea8ed29b7f07f47624d8381b63afc3c8c02703fa366a264c4c9004e0752176c7910472009c0ea879105da3b641268dbe85db1e4411c802705d91e4676182431d8a08e401381fc853b05cc976829d1d951536015836c8a2315b4762436585fa190c2cd423b9d9605bc75e816b04750ca619481731d961e441298cab19521ec2194c37b1bba0f2c02b824700de0ca434b91bb0e3e14441b2853f1d8637541468d831d7a10fc005844886cb01bc12383cb0a22015c6ee932b0d921a5c38f837b06ca3af46c1854d1d85144602b8ddd0d2e1c7c1bd8cab0a6e0d9475e925525da0a0406f8d530a2236d476041f5848e07d26fdc6c919ad377605c8de09bb33ed40fe4dcd816e37826dfc8491d95) (ReplayFast.packedGroup 6 0x265a176c0bd01150ac625a8ea28547183c32e42318462197214ec25d05ed0a6616e82e71689059e023804302cd095e2c0857d18c109160208c98824b03a40929405050d090e19b836c847b0b7c569423b898a1d7a108c5850b022aa20fac585155d07be5ed8c58833b06bc0ce828a839f30e48798c34839b0b74a4141c78bf217dc60381c70ab630120e3c5f9286215ec604419d9ea2148a0ccc029003203da0c7c0ed01d2286a0c6c4c311ad062631e8318830f242c0c38f450242386a0c3c11f023a37fa0b7c5db0bd20aca098c277063104ae75c8ebb0c8e3a4a08cccf107023a9a031c05b00c5043e25a80ef260d043603f84b7231103962c5853481c70b9c08484611fdd025e229808e812b122c214408f87ee0d14259840e80bf38a43d1917c801b179c2ec82b0800f09840564005925a0b9c4ab40038006001c06181991d8d000e0038d61001a3b0c0018ec905363302001c0071b22000c6f081e503c6001476081911d850016003809f1bc2078c0ea8ec280073b2c0068ec3000601c4768806f1d8a001c0508cab19523fc4764854b0c260a6419c85ea8007001475e816f000e02bc04f8de100a24b1c962809500be000c7638ecd03ca3b0483c8fb11d9e14dc04740959b82001a001c007013a026c0018cab1952017c7638ec905320a8c0318d151d81018e0c88d4c80bf030c003400d800e378406190e68013153c74740078012063c0048de100c608e412f825704ba3b647628ecb001a3b4c1e080951d9e0dec0f28ec1000e017c29b859b0b32191c2b68ed706363b4202fcde100123734031823904be3b6412b8ec5001a3b4c04a8ecf03ca3b0413183c100de3b2402f86251e26158a04ac00d1da6018c055836b0aaa3b341998094801b00344048ece801b378404b806304be3b6400481e51d823b24707800c812f018c12f8ed904ae3b14037825d1d9608e400481cf01c63b441cb8ecd063a025a071ced91d8a01bc19280978a6e0f2c6e68de100a2000c0f28ec11b5a3b341bb8363258a4954963816f1d79018e02d80091b9a37840288cab1952018c76992931da201c404b8ecf07860c940f285b51d823b2476c8fb10dea383415082990546090429b854b1d963af42f5816f258e4b141b187a706fa0ddc76b8ed51d9a359c312924c812f018c769805b07a202b401285551a85018e0048de100c63b3c1de80970a6e154476c824103ca3b0476480070dea3834150859b1d963af4323816f1dae046476880db87b24eba04bc0091bc23ec40f28ec080133b1c00480971d860944031c55500c5025e6d28ed31d8e002402e810d012e0f041dd8ed91da2095403c80ac812f3b1c11e8ec701b6038c76282431b4a3b4c6ee8de100a2025c03792c725ca335c146810d0012017400180e51da201e4056825302563b2a072cec701b6038c76282431b4a3b4c6ee8de100a2039404bc10d01c63b140c68ec91d8e002402e80db012e08ec129830b015a16dc13e80791db207fc768856d0db504360718ec5048637847648da51da63774763800901b601441dc83dd07ae0f7c76b8ed11db2039414e81711d7903962b6806f1171038e6f08ec903c23b04763831701c900262e080e31bc23b4c0868ed100123b1403b93e51d86374c46a81e11d81002676780db1bc23b4c0868ed1276e1c74364818700123b0c66b810f051a4bb475e40099d9e036c6f08ed3021a3b449db87172736038c00493e51db201d412383a11d7e04c408c4187821a3b447678de11da60dec07181871d8600249f288a91db1061e06d8de1276e1c5c968818d048604642db8ed9047607d4129933882570a3c3c4410f877a37846ee80511d920c2c765823b051e09149728cd6821b038c03c93e51d863b3c6f081e11d82043413b808523d104366f085b71db23b4c0f08ec10b7a32ac65480e51d8a0ca476b810d0c82087c92191ae821b37840f08ec101ca3b141948ed7077a0dec6ee80db1eba3b3418e84010f5e373c279818481cb093c47840e39d9e036c6f083b901c618ec31f810d021e16dc2e08ed91da6039476194b90ab604ac76883d91dae0ca436c8ec4825737841bd8ddd276e4b1439883ed073e138c766834b097a060a072c1ff077237840f08ec104223b14194818d01c9043e13b810d8e5e1372071cecf195632a408684dd0b7a038a086c5bd03fe036c1dc8de1195632a42db85c11db23b4c3208213043e3b14760818b0652039636d8ed70ada3b6a071cd331d91036e6cb85b71db2036c761853f1d9e14dc1998ed1073e491476640db9b2e14dc7f88ec50b6e3b641238251119e036c7678de1077237741948ed707b23b441928de11fca3b04019825103ae061c6ea8051195632a46a98ebd1d92199c08688ff1d7d036e1288062818f06740eb408f877a0dcc66340638a9a369a006c3cb048237340068ec500de063c02fced506fa1bd46a28ecb05423af46e7843502de4652006cff1031d002612f8551119d001692a8003805207bc767800307720f0c3654003800a3b640048ec300063b5c00d80211ade34e2002c05f00063b5c00d80631d7e0d8476385571da6003406d8ebd00123b0c0c482ed03de3b3c29f80051d9600849fd830f0e2637841ec84dd1b520784768871d1d821d6c10885110b31017e00680091d8607bc76780db1d7a0bb4047805f1db214fc00280e31d95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c090840100b200744428f430a7a46241634085810a06f2442d3a900b6221408f904d03c2422a442c05b00b23eec13ec1e11f8906f6442943704ce0274053827d2752000402c8011003a06f445081ad1c7a3eec08f904c810b02740be9437014e09f49d48059002200740429195196207dc41e8f03023e0d728cac4bb080231c49bd82c6a31331c404e818521ce05f28bcc58b124545ce16e92f922e9454602d81e503be397a8a6c2d7045d452e2be8ccca27b116437c50f38a160672873c2d70b165172866c5812911431621f8e7e9e8b3d147c3843f1f1d41d607684b3107d3ff637286f10fbd10067fe88ab000222149d490c510d210048bc87ad0e224b6418381a504c641d2862c05900b60abc16d8001282e225a85fc42328c53ff602d800100ba004400e855f0ac2228c0df88a120ea06bc2db8ffc9feb3fd482950b58c16189a83cc481044941d602d88f89ffb414c81c8ff58a7e41727f7c4b90a0d3f96073842e9fa7079472f4fc1809241d27dcc4c31e8d3ece5dd8fd7150d175612c85d49f47042444f4e9f8c563a7a7cfc4bd085d03ae25a80eb27f92c6658c8294948f211c452c8a526fd28ae0f88c488dc328dc51584cb148d01d603a80ac880f12e4203420d8dc2083277fc2011dfd3d9632c82fe9e8f0fec24d4ef380d601c4779486d897210ba1b0c86d06c23b941d68ffc9e6b196c2704f1380de01c4866471d8cba1c74283469b98fe1a6c29a4f0f835e21341eb4043808606fa770c46124493b6e1f885c29db321c432f4ed78b0234fa76ac3db27c138c603b8e309da710cc06843238a160c8a607cc0f18993b4626284c317413b3e66d86189d9b495415c4ecb896e12cc5034de39bc6000a764c65b1ade1972763d393176a116c4c54ec583660e82761c06f00d63c3a495c92b03d53b069c989a9173e11c46094ebfa8322b042bf8c5e886f06bc967438788a2475c21b838694af0b5c51f84a91466294c2be8a570f653af62c081af0a4d295e1fd91f519f213042658a5710ea3d945274ea5814205f2415c50b10553a8e26091969d370bd42d54e998652156274bc45707f6130c3a24e798dde4902734d2211bf538be0748287280a38ae238935e9c3f160449c4e178cba1d94260922c9c1f27ec07489689c0315f45114dfb8ec21c2c18288c509d53786700811f1e8d3776039822c9ba742d417d4dcf8c7e0f4491b4dcd860a4cd49994dc183ae3fc4128822c8c733f0431c80e9144d36fe01080f69b5700a400c80fe8deb04bc07786f4994304bc650828691af05bc12e88d69b53063c07789909b4f12ac6cd4da5895604bc0748d9b9c3e050a6cbd3db02f9364e14386ed0d624d7a6c8cd9101d251d26c8c99b01de24fa6c5c2dd18f9360e0748b829aeb1ecc97a90d09ad345fc79a4d678bce0ad26b0c343021d354e89e90d0959b2b3469e46f59c3e1bd269cc2d3058d2b760fe822c92f739e411645e392f62b722eac5dd0baa178c2f48dd89a2f0b9c98d4d1597b631123adc5810eb51c76062871c9a1317fc982420d8afe083267cc4a91c5d1b0e16a86c2915312d46b4478989721e2214ec5d111510866153829c8383086490a4091a4f602420cbc197038133c605890be8d1f09dc347480b8862202a3bcc6170ef12b4e2c48ad28a5b01ac2964cd7818215aa66acdab239a0262663c281292109be169826e998316243494cad8b0e4a622d8c63b0b6132ae2c18d1699530bcc9f74c99895a48423bcc5f50ef12b4e169939c93331b24a1d490f894e243a4c9c32b066a10b24abcb95175a131c5d1492d837606fc0c9941e921702f42b542ad817a3e7a068c16901a10a960148115054a0ab419b48f1808a0cb41a748d78bb634220b9c1730c8e4f1a08cc11919e20df41bc83751d35046608c88d707060dfc75248d7a2960e1474b41198232453246ad19f223122e625c84810a0d22a62ec85e70bbe090a28bc0f501e6145a43dc25d03b5110e22182369093504c8b744e9898e13a2402c58912451f7e16e90b88f5f181490147a78b3e37c237cc6f91a9d1e462c4827708864e72386cded0e1a13323c4c48108511d7e24080dfa4aa034c06f891e8ebb3d2c0888428893712ac097849a8eb712cc6c5410789661f7a082c107020a49ca398c5ef10f51cbe16d91fa8e3b0f5400347178b12470a389c50b0b0246d441545998eb61662383c5f11009046608c915a82630b4c098441781de105a37ac0ef096a050a36dd0c51e5e080c87046d98af6160c53d45198a3207f2365cbd908da26aa364c6c908ba510a364c6c908c211b45c246c992fa114c4bf46a99cd24fac5c4899308be2f3a34bc42323a1191628287be86bb0d743228ede8ccf030c0c24663a95a0cda2d4c1cb02120a52092c1090249166e073859b0ac2157c5438a89035e4a1c48a42b585660ad412e80c68b3716042b08a868aaf0fec1d183ab093247dc8ea436b86d619722a6c6cd03d1152e0d787ba8a2306cc6ef44d58bea35d2269c0ed1525023e227808e89930b7c98d444997962edc22c8ba0888706ec0df858925991006230889687af142c30185ca879715447a743b58c1e135c2d48658874317dc974436b863235bc32d4365a64a1f121b1ce9b074a3a621b0c86d1fe90d7603d86451f72082c7e9433980f6080c4034329866e46fa18ec09f02f90c6ea5780ef01d2) (ReplayFast.packedGroup 6 0x1e0c2498cde918303f42f8862906aa2304315944491832a0454585f922fa14343d0866b07f62a0a456ca5b1ed206cc66d46719d8e18ac338475b915a060407e8629100a1d6c4608a6f1eb2160c5468473150929be68f858314de3c045464d1f967a3c045de48c18eb6016c31480fd100a38d46e88bbc8eb718a407e88050eb60d661ac8a870afe2eea3adc05b01fa230431488050f0e1e8c7ee86110eb62d0c6fd8bb48eb745f43ad48c1967a2b9c5d786111bf522b6456828d118228545078a092056347a460c0fd0be23f1446085811fc123062f8862906aa3f942308b43151a3ff44604fe5a02a2a027f0c62906aa38d61468e3521662e7a456c8ad142a283c50485f91a3f11848f948ad9f8a16044568aed15c211847ee48ad9f8a03f42f8862906aa184468f865b0b4e22b268fc2f5115b3f842268d1f088a22b268fc6e91086347a7f0c75b1c6b242471a8a8c9f8b03f42f8862906aa3b1c54385851f893f768598aec9f8b2ef471a8b98824b116c0924fc1825e2eaa7b7c68504593da6576895922fa2b8238ec71d0cb13d665de9143175d3d4609783fb11793d1609791869e872b842618ae29e4f2ef45078b99130a17e48974a0d896e2832773d38b05ed28362578a0c9c372614a0489889bdf386c6f783a5073e3c8a6f7d10f075a3c9a008c01123de0e7c1d68dee9c373ca489083a92221146e7ee8fbd03ca386a141cfeb0506146a74ac4bd085210bc2028403247a3a52764c65d2732196a763cbbd130a11845cc4ec189522e9a338cbbd173219c45d24e99975626042308b949bf71e1c6fd43d787ae4994377833d1fca0a1a74acfc1069d2a6e54d84591501392692b938e9c6352b41944e098bca17a474c4deb83662a326d9c17b1235362607792dc84e709ec139891b284602b26bcc6f70ac535be50a8453141135360bd80ac9a3f12ec3c94d038bf23332680c0bf011533be7a88322800300047184075800201d238ec0010e3933ae0008ec88a2f000428b436b80020daa66ec0012525321e0008d4c800f0004003439d80020e72638c0011a3d30c60008cee970f00046434b3b80024672523c0012401246e000891a915700046b748a380022cea450c00128c11ca60008728912f0004a294895800236ca435c0011b1121a60008d008d0b0004342485b8002216a421c0011a05207600091e8815b0004056402d800200b240dc00122ed206625993d08fc3214470447b589861be23c9c001285d1e2e8f592408eb72424540473999ba4d8c04546e9800218443944097812e2cda34dc0e90dd103ae23680ea8ce706bc28584d1a5f61ed224cd2411ea237b2200d3cb09350d8e0fe940b04b2196a1acc5830af62a2a106c20d0d5d0ac62878358841b08343b941b980023dfc68190d481fb06e407e8b8717162e3c1588ea3072612a41b192d286b318143c583590f024f8a07ec1b9080203f49518ba881fb0d142c084b301fa52242af8bc088032e941fc840110ea13048cb8bba88032e941fc84b317722eec28784011d464b4a200c3930afa3b9a158c3fb170906e60dc8ba5170e2eac2c084b30f361ce404b8b94837312a40dc858105622e3c5c883930f721d54a458b8d10ea130424c85c719990ac6158887509820d142c08c31178e40ec1d943638b1a46aa158c3f9068a160425482b10a1a30c4423822509821dbc2c686590be61e4a158d489178108961c98a46837312a45c58bbd07f22eec2be9197098221d45dc85f7103503f61a2839318624fcc52340eb8eb64002054c0ef0d36000a04ec3491e7610b2042cb91068a2ef202ec1b3141d016e7638ec080b319cc278401f829605f200ec30f0f61006e6bc925480230d8c6f54001a752089404280110036100463880eb0bda021411280010972017400e83130c8248bc21740018022021400d80fd003a0894000805902f22074675401d80ba18940754001844a007400880eb037e157400088a3002231c400e808501d601740df81b921ce02742689285097245ac40e80030152007c9f080010576210c0d2805b10d2206444a81cb05620ea47b7405d80ba0214075801b0022089483c86270bb605e407b891e80bb000402e87e0908708940758c710036004400e81b9037e134487384b901ee4ea4075855d010a113490b90df10d611548c94059810a016418b818681d722ac9d48001010a31c4075889722fa1e8c910822509720a149ba81af108622846a7c2d30e6103ae74a846d0002021444b8d4f0f461cdc075881902f20892459c57d116534ce2de8d329bfb397472481df1ced1346008801d09a206e2675c05b19d63d0c6fc81df1bf93d0e0f081e51ed1134604282d318e2004400e84d1231d33ae02d8f551bee078c7ac4c739ed237f40f08f58910b389481e8c7321111fde25c94a08a7b0d54971405d9d2a000444b8085013a017402c801b002203f4112818701da05e43328f44880305e407b41bd88aa4752042c40126920212059d4111f05029e0598e14810b089463880a7010a06f401a87b0837b06f4a4b808518e20d543fb41bd810a4ea42008c71003600740de8ceb02363d0c4428f8326aa14f487382c69e870214638805b003645440f1903f1ab63dcc2c492c1289a4d52675c05b00b24c2c7f041bd810a4ea4638809d00b6016408f81bd03c6437c675858902fa4b04a2641bda752)) (q (ReplayFast.packedGroup 6 0x15ec2008baa835b05e404b8b4300ba2f2c57681ad142a49b44c541ad812e01745e58bbd15da0b9c17c8581168606b44c582c11b1e20146f58fa3173d06b604b8b9109664fe44c540e3a49205fa04bc1ad012e11243a8880f01c61d4c74c8581053106b604b880f28d6283a071cd3d0f4619f407182e7059a04bc3ad81ac81c724c40718a08904748848fc480f8ea2025c4074449812e1124407844900ba021c6e68b3d13f6160414c8b38901f01745df8a170bf6160425b8ccc889301745778ae713d22b3c703870b0b02529204bc09700ba203c42a8823089245b444f845917324db42bd82e708e617d42008980913f51ac5d74823913e22b4411475b85ce34f43d1867d28b24b6c16581a50eb62a0a411cae715ca34f43d0917f0f4617d457188c1098a496c99391df0b1a208c52d489f897a01745df8aef176e2f242fd857b0a1a18743d1879507ea4d742528bac90ab203c42a889f115e51ac75b48af901e215444f88ada8d634f43d0917f175e345c5cc489f80ba2efc9d98879835e4b6242ac80f00ba2bbc2fa8ae515be4ee42638ae0901f05e404b475b83da1a3a3a8c05d15de51ac57345cb92ae13142658b96812f172c02e8087012e1d4417c875b12d2038c59b475b8ea62b341608d8f100a1d6c4a3897f0366227c219920c8eb7038c54081b31c451d4e4c280e317311d4602e8b45131a3c042308ba0812f172c3a887530eb62cd4a1f85fb0c3a1e8c39b80968eb7266456647538bf62e2c23689848ea301745df8b930b0235945d0446d88da22ba2e5c05d010e2bbc57385cb05f2021c3a885f10582363c1aa88ac8ea3160456f8d6515c1172e572941d15c1100626291e087af36645d74299825e12ac3d992f525bd06b68d18ba481fb35bc5034087810e0a64567408785ba0b7c577405d81fa01740d683d7010e0bc441a940109b1021e2e5808701fa01740d683d7141a100468f8e1b0eb633d4097936887af12e424082b1a34e0c4c8d3862919c20c3443c408781fa06b431482d30b96162438382b115a61a3c65481fd002e021a158c0fd00ba06b42e585890c520b4c383855f0802160415893a3034a35146da811507ae1d4414286ed0d7e386c09280e911922e523a8cae31b4a25622e5c62901fa201402e81ad037605e43a885cb274618a440292ed14261d4c9ba86eb0dca1dbc3788ded2812203a3a9cae315c22bac7a188550ea633e2509ca5b128e2a0c5408a8b035e04241c98fbe8b9706b431480fd100a12f40bc8751150a2e8c5cb8ae5176651ec30385ca8ea32a1c5d28baf17762e649ba84c30ea233e23add409142510065738985141e2ebc0928b9887af0f5c505420d8e1a2f020d6c75b035a50245a041ad8eb601742af840119ea06b4133870d041a2f0267ad40915151d6e2008b3d150e099c67a830685632ec45d18ae5172e2ecc254839307f60ac2200c05d0eb6100268fd40917511d6e2af85750b5f50245e045758b0210da200c62901fa2014182ca0f174a04bc4c280e91b4d017602e8305142a16bc5468bbd1bd62f1c0f885751f820b42182c05d0b5e2a345de830501fa2f1c6f5875b08022bb23adc1f10aea0b2c16d86f7178612f43028bab0b9707c4286858310aa0e4c3c0934d1ec115d628685830dfa1bfc3b686910f06149465583a90ae916be02e85af176a2ef407e8629100a2eac50a85811f722e7a2d7c05d177a0c1407e85f1097235e446d8b9f15da2a343ad8a151f822eac30383fb0b962f1a1ebca1113d2284c5048931072604240e58fcc80bb347c2c085af07ae017468f83051a7e38d45d184b11bf538d607e85f111b62b8c25193c89a7f0f5c02e8d1f01fa18a469f8ba3095e37ee80a8a829a7f201450543d787ae16be6bc8304880337c407e86290b5e366a1ebc4a91a3e01741eb84010bf6016c689440194b623043d98aeb0efa21521ebc30501fa17c4314880511b6128c1eb812f04ee0b4c2c48d3e87af4f244f4405d9a3e0c1402e80fd07ae06cc14283a10dca4bd45d386f705b62fbc5d443d78be212e446d8a8280bb0c146bc8d1f0eb603f42f883050972236c81583d71bf60174097840107f62e740d99076880304bc20085cb1d8a2f0202eca0900ba284c1fd91ca9bf740ac4f48ae103660fec20088ef15d10f5e81589d91502296c1fd84011512142c1eb92fb089a486a2e5c50d03e2172a6bcc2f11af1203e4c48b9d1782203c85c4d1f9a3e15f45dd4d9b8be24f3268fc3051a3e2ebc6cd8a87177607c42578fb305b61bdc5dc8d7f07262e926cdc0fd0be218a42c482d304ee201446d8ba5141e128c0978d3f9a7e07b43478c430465347e3ad8a0f173217e44c28ec7225d1d6e0bc8305860a1d6c4c54cdf87ba0ca21ebc5f90a160f5a3dac4590f691d6e18289850ce31604a1844939cd20a1a182c305096e0c1424980e91f82366a249c493060a19c43ad8b368ce31604338475b81d23b823a6c74d093d19c63c38c7d0f460b6c8be92610dee2e6a2e5cef90b95124e182813d1d8e3c9a182c75b09262834249875b01fa19c418284af176929be0f8934e91832b942528ae2860b18a4402805b1182144438587a322fa48ac5cd86f705b60c1459b48c1950a1294541467189261d6c2578bae89271d6c2498a152946283a249c67101fa17c4314835511822a346f58bc717560a140f886eb1df6) (q (ReplayFast.packedGroup 6 0x27940778a948a830cf4284853480e701dc03982348a3f143c2c79402899b15f4464443b8b123d8a205c4af19990c9e645886928a202b2190c5dd2816175432d42c58c7e18f435942c1896e4f220e6c77b0a89017e286851f262a19aa007c00f039a017c7b08988839b017c23a8461173a003e00781cd00be257422e8958839b017c007846108ea2b82067c5fb007b4aec30d400f801e017c01e85fb0c361e9491f857f019e1174a1c899e819f50e44c0403d839a017c23a8461166d003e007805f007a033a0d4c61718e9033e2fd861b0f46529c02ac93508ba24c201ec05f08ea118400785fb0c361e8c9108ee91411003e02f82c1058a10ec2fd861b0f5a1c443d086f10f4619f491082d7027a0a141438055034a003c01e858b250500f64ca840b0afa4f22007c03d0c361e8c3bf850d1a4e376c0d48795019e0c840078326887717ec30d87a3244211349c985f1050e039c48f85e106a90b1602f82c10bf6186c3d687110f421bc43d19221050a0a1c08e829503be0c1a160c61700be0b144bc8617058210ec2f88de506aa0be40028d8e887725c422c896c858b017c30b89790c2e3f3402f8475012d017e02f843b15b60b142668a68858b017c21d896515b6187c3d687110f561ac43d19221058a15044fb42c580be10ec4b282c510322bea162c6171f9a17c402f843b0c2e0b1459294a30b52379437c443b80be10ec7808976887710ec02f85fb0c321e8437887a324423e8c143443b9e0210ea2d4c58905ae0d546f38b8105f2363a21dc5fb0c321e8c910805f08764dd453d443b80be17ec30c87a32442185c43c8b731f9a43bc5a74367a442490202fc05f06ce10ec9ea89428877017c1b3861f0f4610eca53892e8877017c1b38617087625846d38fcd15ea498a2a0c30701d216a414543678a82017c2be8366899b401430f436793de0d9c30f87ad0e22133483a8a5c86cf1fac30f87a324420a1430f87a10f4606ac2ad8a6714b617dc287806521e2297c19e835b06cd27be9ea8a588fd71fac30f87a30f5a1dac38893d30d5e133453247eb88762b5a2a0c05f0a821fac730861f0f4a27ba3f5c61f0f46529c65c45a983ca04a22a0c57d0c2e017c2a08da71f9a2bd4730454180be150421d881915ed150630b82c500be162430f87a305ae3efc2be94310fd62c6a21dc50d0af606bc6fa405f8876017c78085fb0c321e843d4877b0f4648842ad86f1050e150470785a91de625d42e481cb06b615122d4cee90212280a21dc43b00be185c6d3855b1e0216a24a2cdd51e9e170a2d4c5fb0c321e8437887a324424dd453889450b5229e26d3c4bb1b4d10ee7dc843a98e303d40798c708877017c30b855b0b0e0b1421d9059275a425c7eecdd503b63d3c8564fcd85ae3f1625e8d3c9f730694a4c4da785ae34f2149c1e321a5017e78085fb0c321e8c910805f05263ee44b942938bf63f1202fc5fb0c321e8c3b5922100be4c646d3405f8bf618643d086f11f8a2d644b9805f021237942f182929f8b18647e0c7a30ed64c627dfc4e50e0d017e02f8b589f733ba45004be1a8722f827d9c34308253bce779897480bf017c5a549ef896e50e44f74ef38a1e4bea2a0c96d1dd227f21afc50f0b220d7c2a04de58c5220125dfc335084d025e30b809694db03145364b3180ba2efa082c06d1de5014e02981048aaf12a42ab423b894a08ea19cc26306712c7e2548de48df32c2458f86f916613e8e0748a310fbe2812770c4751dc13da619f92970fca3012704c5db1c113d8623a845d134d3d662c487069e8b12bc9ad4f439b463982793c5eb065e10749094ef991ce3982770c45d12d928f625b84a914793b3625b8a4c9d8b04540888405123d328625b8ca09d6f4ec4232845915e1283e25b8a0e944312cc5104e9b896e12cc5114a0f8966283a74cc3d307aa3d92734c5f90bf62c12509d141142538d62fd85f71645386e232933a967315f46244ad985a6162459c868e92cf259c56c4dfb896612a45ee4ded896637b26b2c5f71ac937b625b8a1e944312dc5104deb963a119457c4cb98afa27da542ccb9150937361fc8f449b97161c2f791e29b4f4dd453b4af5895e12cc57a4d7985860c621e6c4b71af105ce1e681728db31b649848b729af312bc4f84d6f896612dc4f54d658bf217ec5834d3f967208ba69ed2a90075347e05e82329a2f16142be8a8a99eb03041194ca1895228e2607c1ab25b12f0616b87309777420c3938658976718447664baf85ea169c81742b58bb2179c2ef85e50bde49fc15a4b93813e15aa563c5f7158d02460488098971715f45f04b45813e4a1259cccd304652b3e2618c52959b15f41c992b08df3131c37c4a85937211944ca480f901e2f9a541c16f018d284e6078c2a941f12a450d479185a61e42048c153012122f609788bc94170bd405649fb8afa16045dd48c9a94e50e450d48c1a81e10a2457d2a10f0d22b62fa84a5098a477a44fc47517411b2e365845308c2267242ac3d10651203e23689b88f87132c91347b5876a3a6c42d475b906a0f846f84753894a1ed23a8c4ab1941180625a84a7147110461fb80ef10a21042224c8970bd5100625b84a914150d962548ba485330b9c3e1812f06c906b604b8aed035a285402e8bcb17560b9c255812f1b962e7a0d6c097177a2bb402e8bcb05ce18040d68bb5178e) (ReplayFast.packedGroup 6 0x17ec9e18ab70b0a186c2328aad0f460fe439b92ab0a82103a07ec03d0c2e027416a800e813b161c2f78de7007500f604e803d0d91027600780fd0ab600f4453827703b2185c04e40fd8ab600f407e93bd0c321e8c9108b93096e18649e18b1481fb0b04229846901fa2b82160c03d0ab6229c0ec800f0c2e0b0401e80fd1ade156c1e6883f01de0cfc4f443cd879a1e8c30c85f7021e27d21e6d2210e6e105c9ba89d681fb17ec07e861b0f4648848a980ef0ab600f445381d9001e185c9ba823d058309dc04e423d8afa279207ec03d01fa28746e8803d19b103f6259855b007a229c0ec800f01fa399c11e85fb0c321e8c91091f90e6e161c2f78c0f0caa09dc8e28501176d08f62fd86190f4648848fc8737142e0cfc11e40fd8c2e11a407e85fb245100f601e800f04b3185c34782771fd2027616188f8807b02742ad82c107c6096401e85f70bf60f344a043e385824f541f184af058239821f1c55b013a27841f184b71a250f8e2fb85fb16390b0604e82c10b0a2a6c04e846f156d0b0668b861f05821eac3b294788583027455b425984b211bc50693c914b509664f082c114c5027625c800f0c2a0b4c2c587310bc2177c413809d01ca0264780924b04b215ac0a983e28c2b185400785870bde12e430b82c3164b13946af46158ab6185425c86170586139443f82c51d76359407385e5084e11347d646158c2e0b0c00784e50b0e17bc03e83490a52329c67990890b6a0e5c30a8b251802422ca208f61035650b2845d0591d0a079486e46159d8a18548cc8186a113185c16185870b860f2c47c4cf3a1160fbc2da83f1170e33ca653c00f0c2e0b0c27285870bde329c84488f8a11736cc2e15089902618540ed8f4f05e6170c27c865e92834f2458e846f15d108f64a090eb144d021e11e808706b6259a843d101220a0dec73d507b8c7e08da5c9d37513b509be1378b9303f941e6045936f0e712b2e5658e60a0eb15f44a94a519fe223e21c4ca35128229441ad8388a09f116c9b85009a012413a814c3932051151e3148546a0cf16d408c5063a0c617aa66fc59f10ea18a466f9086a0c7068c40d503f993a507a4abc95700b939ce1c989b4994f179429a8419091127761ea83d30cbd276610d8e5903be39ca32ac9db13ba4a5c4ec41b98b12195432b81b882cf059c653503d83e23f5c7a08d2a864f16241934deb9bd6398244dc57d11353ed63148fb506c516ae17985aa9bd737ac6665035a06a28641fd8a1aa06b0fe41fb8a28a0570d148665005a00a2c2c3018b2aa00b18143038c20996f12e465b5001a06a2faa7fecc2518aa113c5fe4c019fd2300447c4fe5929e118454e4fe1a47a4f9a7e9c17d0186242c1164905981624146174fd1a64210527e6c4b7149d3bae5eb8bfb06b62e42657c13b1fdd02165a9808496c332bc63148f596c2317a159c61124aa0aca41cc9291072218c77588f49f9712048d34e9b826e497432d44cd9d3612cc3d187a509993d5e6f18f569f7f0cbc0274f978bee270a389c4b70e253b1e2c08f969193185c4648ec6827704ec0be4fab8bf217dc60b4deb8bee17ec6f54fa98b0218b27d1d36f1db53e5e2c28ac2992b12e435e88c119290d865e3839317550046110801102360d820eec0ab03b90d761ae811b10793d8e2d685c29d1725f41a289849b9f373c1b74bdb9d163d8c5ed4f7188be446a745d1331d160df489a4f6387060dd47464b6183e22b0211ecb6105ce08f2780d49f045d2d4e1a0833f17e92b465a982df15a13bce2c28faa9da33f2c1be8e149a2b4514749837b2275257e22b895e97b73a4c1bb913a834f069c61c41ef97b607bc68a84c318513aee2c385349d5f0cfc5f34cb98a66158a57dccb915f5397621180f88443042c1108f969bef37dc0ef8df89c1f046c7d44df5897a0d2a652d2eb07323292679c68d0cbd322e679855898eb161c28a853494b329646454a5d98ea394a4eac9a9136a132c4ea405b80b64e4c52e4ddb8972470a6e4ce9d1be60eb47594be189b62f823f7d097023e3f1a27ac4f50fdd369e72c83751cad32e665c8e5d0706428a65cc38506fe395a645d11b22aa3a1263ad09106f642525f0c5cb22592ede5db91c91c96078c8264bb7a1163f4c81f4b819c9641ec1bd906e96b74a440f0838120cd02ce5ad81e301652d6e7b9811b1fa12c964c3898b12b219d44c64afb9cbe42941c090b095b70bcc1ce4ad795ae39741bc8e5895af0df41c290a6952b2a5472f4aa19cbe42a41bd90b0853f0a7c0f18a95a14a0ddc8544a71813e05fa4abd1bf0231172e2e589571da22eda452c8a50d5d15b67368ebb0ada3aba534c44d07060df414f81e520c5299e36886b706e61ae24f7cc1b186e132c63148d591aa27bc93c8e8294bb29742388457135129764df845f1825296652c8e8306f239fa52cc37d1b91280e21f911e93ef1a7474792d28fdf1fbc889412780ca049a4f7d1b106e639f24efc0ab05fd25968c8912a8fdf3a141bb911a8fc7415c74181e121291b3636681ea870f0cfc1c34445888a1fbc22e87e29033100440c896492e3101491e4965895212dc5208a291ee228ea4a1c4af095212dc51b492f983a11844e448c988ea11744d14879896e12a44ef48198952071a3f5c5f70bf22d6a3bfc5f926011be625793788d6712cc5f045dd952a2a8494b8a8a8b53)))) (q (q (ReplayFast.packedGroup 6 0xb4419281a305a216240bc827726661e848bf8039150a0e2418885f5135e11b45ee43898bea203a168c389034600e434781ed0ce24ccc3d58765268a1b9c1688a431c3e28e42398d9885a34ccc3d1867d24420a1c16880e90da50e2633881a300720dac489934a864b09dc347832510090dae169858904ee1a3c38383258e9e0e441b44311a4b64af445641a38072068c1888ec728610c46a3581a38072068c7638ac303560c4499f87ba862305e401c81a31d9a293476390211391068e01c8f9103464a840bc932d1565068e95081a2858b185c2b142b5a8f60a1210cc5bd1b35068e66489e283173ba44f140e585aa35e2049c3411d5d015648981b306a501362c08cbc8073156c019c3110c5200e42f7858700660b5c40288a718ee3302019c58700aa00e430b82b51f8a00cc29a82c501ca039c4738ef3241100ce2c3803d06220ad44138055175e07e49c98617009a0b1c1a48347062249142048055007200f43088629027a17bc1b5889709163c4c82c8e852246430488d88a10a520144019818b064a009c0d185eb1e4e0acc10c89711f1a061c81280cd01250dae7798ef8856b015430b8e6b0c3e0e2430b8e6b0afa3d0a02ac039062200f430b804d00aa027415a8baf097618a45e082c706d6008c79081d711f10dae1a383490c222ebc31485ef0756225c20c836a80ab00f41888611007201342f78617175e3dfc24483ab0026009404d8cad011201521d5c4bb0e52210c3c943898f461cdc2ee85850f4a1e8c359878686230f8c01cc04d030200f402680390622161c2f786170fee0ad416c82c7071201dc7e94389868e0d243088f7f09722ebc2c380ad10d2225c1c483f11db6101420c850724460aca1c4c6110c5217bc44b836b8a5217aa188c3110746013499987a122fe1eb4388831107120dac37343898afa0e2422e8b410f862ea21c4ce0709990c463bc86190f561d941e6838926820c44666857d075613c462b43118ef218643d5876506224d043d487232296319c5e4916f18ad0e261e680390b0e013401e8617071214d415a85df0e0d0e26222833d0ef218643d4872311be0e2450b44458ef215f452a912f13a50ad616382b4879b1de430c87a90ef611141e686e6888b013430c87ad0e221e843a0857d1c0e13345bc8b4128da2da21e6c81914790156163805487470e8c230845d13190e8e44f89aa86233054a3c8ba08073283c01c83110afa40ea01cc31108a6187c3d186550f521c8c01e8445079a229c5d781d703fa162c413926f0afa0e8c1d38038874715f45fc8039074645a45c744538966142418884530a821b9437791f50f5a186c2fb81c7183e373451745418afa47e451845099cc211142c5861f0f461e8439b85410bf20fdc8ea833d0a6a142433546559432529c5ea45418afa4a3451843cd8ef201341e6861b0f5a1c443e486ca899b15f45ae43cd888a1de42c5804d141e0f342a08b8b099a04bc7004541941e18643d187370a820cf429a85090c321e8494690350cd5133668984cd1aa6506a30ac3f70cd515063f291d5251a28a2266c57d140a4a345a744458c2e26645078e610c564f0c2be8585261e254a1e6c61f099a3982188cccd0bf217dc517926717a509be05582fa84b7086c4ec8e4481cb1794638940c80ab17942ef8d66809b01549c9804c80ab00f402680551be211146d940558c2e00ec0728277009a01549c9423d9a6e054a02ac23d01ca12e4680804d0bde161c02a944100fe1a7c6af40e58c2e00ec11e825b0ab6039212dc04d2726156c026803d047a1134a20805500fe161425b84b90b0e096c18982b5067a09bc1f283b684df141c9b385c2847b185c4cc804d807a08f4137804c847b0f8c0268277009a00f4137804d0b0e17bc188823d09462c92188c5870bde0c2c1888d3701321904251823d847a17d4565423d9a26161411e426f8b6e37c2026c55b0099096e2f78641104e3a82026c617009a0b04026803d04de162c169822f046e03946f8875b04b61a12072c0e50b160f32072c58b05a608dc2f78ddb0bbe242c072426f807a09bc41a875b09b220d43ad817b09f62ebc4678bb684df1de430c92bb04dd0ad675d82b5058909be13785f5158d0f3653891c10f7e3d8a137c879199a08f611e912f20e907ee4138098809b01340fd803d0c2e123445383cd007507ee02681fb0b160b4c137822e88df516c9d3426f914e29c40fe41fb8b0e185c026803d091a229c0fd826f079b2ebc2a0426fa0f23c0c1a99224809b185c237858704de17bc29a85df0a2a0134169822f2386502c28185c2809b09bc29a851503f603ec0268015011a0f322a0c1d7176d0136137803d0a6a179c28a804d175e0bc40eb8bb2809b03ec29a85130a2a41e4026802d10423bcc73387fa84df185c137846f85aa0272137c587278211bc169826f045d11be40880f9278207ec1e6c61709120f3220bc31310fd0f3678183531f06382c0f28f6686d712dc02ac05508ea118450440fd85e218441b5403d8c2e00f407e800f05830b547e240fd81fa00f40078617114e0b041e6868e85830b042ad80fd15ea4f146f542c1807a003c160858b0bde0f8c8e2816115a50b0601e800f05820b5420b4465995207e220bc6171f890f8e30b803a879b00ec65481fc858303f46d182c10afa33646e842c181fa161c6d193c91b46) (q (ReplayFast.packedGroup 6 0x38f4824837d20991e467ae83970a0d1a4e2be92a48b631914a5892af09e9133626685610076156c1c785b100722f2c5e18a15096e2f1c2be92b08c9b21f432646138e16381a2d8c1a5099a156c1d08561099a00ec50a84b7034a1eec2be8bc6874334941d08bc48b472d0c5d58bcb142a04bc99b41b7858e23520dac3cf0c8900b60db81b50059168615e860d058d145e4f8807f14c513361cc939f0cbd0d3e169883083a72f0c5e5858f178d07460d781ab14ed062e872909f03c63a4a0b7c1ab1525020e58a8613010503d602580450d2503ce25e94211f3e10147f04089864a0d3a041c083067a528c2c084cc8107022416b8589010612f42f88be50859022628e818a8107056c04485f1162a185c28e8083058e139407a8423097a31bc1a7832b14b227eca18408381ea145c2d185a10105022658a84bd0a3a185c3c884270bc2022402688050375022625e84270806178407980f50be20b1c39b81d103a622848dc809b272a0224a26816f0b6229b44ab4791889a039c912451781ea013481681bb064a06fc28b933103a2322a041c04d205a06ec3c8808301592c56003800e95eb3a0474384951c59284e61e81cb162d069e0d38a1318392b362548acc95b333bc9204acb9c6246fa563c1f112a9283663c8dac8793158402e400b8d421c5421f83c9001610e20b3c22902cd069e50981a684fb09f45068ac703be276421a8e14958f391421a8e12941b086c0f281e31f6d047e0908f77023e3cfa19bc337177509f650684351f7609f470c4ab7822a3d2c00a80290d952ab674683791d212a6e7bc8e6d02363f62194c32902312a165348a0d06ea39c2541d0370f7d2996752836e94ab3e4c521cde10242047470e4a3d863a47c451e8bb714fe2a0422a8946947b0c748f88bb71ae65122518cfe91baa08b2515cfdb27c1287604f8d1a94330464311824284a7094c8ff4a0f86f239da506c9d92091279e43d8f4f23fd27960e581091e7d278e306862693c33c946f483771e45275e3d3836c92e338b4811837b203d25967928de906f63ca24a0c69d1d1e1962499c9651d0d239e14091e491bf1844178846e8e6f176c39b48d7a1220f2484c48ad9a5e4d1c119489fa80e0dbc747904090f329d4a3f91fe8b0b13142c245158b1614540da85349093179477e881a907f066484e48319a3e34fa0b7c8d702dd1c9639287b88893184431485ef0a521122413c4c3163d208626e84e0847b161c2f7823d1abd20663068e049023143c69540fd85aa03f2407c1d727ba031a224c34908320d1c2244801a3da05223fdca5301de2ff2099c4b1094a04ca3fbca9701de279a3f2c5832565023e7fb90c3011d1f8616980fc8f9318342f68a83055d1f0e0018de304163dd23d3c19913250ace013827f05651e667ed839a8f271d6c26c88348efb517c9d347798902485a3a6c4af18a11cde2f285e9289d1ca6259902a8da70d04424882a8d970d3c21546c988a21aca361c68504651ace1fb86030f3119ee1f4867a88e70d14239416f85f605ba03bc0771bb9195670d90008bbb0f741ef865e8347068c6e3432580563e72003c4f10c2e1474003804d0b8e40b413b80e505e60c942c48277073a09d40c98362800f13c430b851d009a171c816827701ca05d40bc89df000e433a2e3c1bb0099171616181308b0b131c51445418bf64ddc27444f189d2069468244e98ce200e465084e90a82340c2a086e70ce200e460e8c190f6633343be85c509e1150601c86710afa306452485f922a603a44e24509868a1052278c5c70c22071c1c992c9232d13a6026800e899b33342e2903088e70d045c6446d896612dc499445d932a0cfc4c2445386823a2a222c8951edd104632f81891dc5102e21488c121fa109a190c0ed0fc1067e0cf832086bf180c1af401da4e200721f1c6291b350f3616b8e94875712ac3a64173849a05ca1c8c27715b10e261788bb286d712d4208401d84a60072168c5ff09d1096609e8da883930d040e441a386ee36f2026c1a3009a0b54168875b175e0c9c01c81a305a21d6c6f887a704b204dc975818b00724a841b584af1cc233342398f9685a300e40d1804d0c2e0b442c482771dda1b0c07282f3073a0c96307856285a3068c168804d078a05d448d42d18072062c01c81a304b20c9492e92a11cd20b4443a839908160daea3d8ab3185631245159042864b4a8437b865b0be650c4168d2a1064a12bc8a7947b1d9d09660bc804d809a068c56982590eb62ebc342425984b201320c5d2a12861013633881a300720b4402687a7268a4a84666862d0bee1bbc9ba8abc809b0b4401c9345009a17ec53293d30b0a1eea026c039009a4d14666404d8c361e8c910937503160132192ce3519990b4601c81a305a22ebc3ad8d4d100223ac6d2883086230fec58f42d1834601f416883b516761bda168c039034638d416893750dca4bd4188910900b90c465168c19180a04bca3742d193c63f94897894e834700e416881a3064a313499f8310864b095ca18431184ae0c420d1c67105a2068c0bc803904ae2934766836b24ce2fda188ce3318390b4616881a30072185c2c482770d1e05e43618311100a175c2ef874f2622026416d91830b1a170c67391850ac50c4618882d102f24ccc3d183250bea160420543258ed60c94259930c864b4c645f543118346) (ReplayFast.packedGroup 6 0x124c4e64201958a21345bd8b4f18c906f64268b7b099208041428cf70dde47ac1db81bd18a108063218205040250cc01d8c5a840321345bd82df04020b2c38183b7099f058c6284201834a132413181ed04022b1450b8204899321345bd82df06061c4450188510c590ede4268b7b0f96132461041bd837a50e461e4205909a2dec16f8860837b08145628163837a058c4268b7b12420b7c63485a70b4a30f46328c2110b60fec45e8a4e837b058c16d884d16f60b7416f8b2b205e31a20b1c589076e27645fd81630a12170c26788a3149e12ec5e0856282c721341db923513b225f425d83551782316c01a8bfb139a51c414386e50dda4bd439e82cb03da285c0d28903096616040de816292fb27644be8bfa93b30edc42685f1140e48d44ec4a078b1217c41db85090b86133c4ecc35513b1133e93d92bf18ca133c61e43b7876e27624beca4f114703bc25a840923f21bb439e8c2116fa4ad21dbc4bb05ae0edc2c4884d0b6e228c8f3931128f9228e1638d8c876f162428485c307ca2f0c4518c5b0b020d04293897d034a0b5c11b807b076e280e2548c3c9147228c01d89d9909a2dec430c861149d228e31488a30ac525f64268b7b1f9a31f2451c5890a12170c2f78355149e319461e93d724de40a2284c589109a2dec13180350a1231a416f82eb0e1619f461e897d07de374c4ec83551146293a4ecc2c71b1d25f64908868914704bc86848618d36273242ecc230c811426138884d12421424434480181d22732284c4d71db1103e25880e910023ba20b1c4b30dd61bb43b7873d0a4a17242848163081d21364e6884d18a230f4610845b10a2205626184a5102921462be8c64909b05e4418cfcd149e273407482870dda1afc0a1812f1879064e5d7875b06c63a6c0c9868515a51fde8988a031fd91bd60768e9f10c10d6668a88a31559052685890fb03c63aca085c5070976042c2748c4302920d6437a883100061fdc7cd83ad1f4920c628384bb1fde03ea3fbc10b0c2e3fbc4cc46f58a0e12ec08584e91fde10520a4c5070976042c2748fef02910d667f7850709761332085c50709763fbc1ac8149021613366c48a0701d225f2085c35902163fbc283863b097618fc2664149882a0522266c5610b6e0d2c6da8325037620c463f81c11daa088220ac53306950526004906682173fbc085851d010a0d640d285070976128c6c8858110a2052442e850882934a1c6948bfc82173fbc1ac81a50a0e12ec25184151b221bd419e8359034a141c25d84a31fde042c5128b9105161bb435f814900f6419c44691cd1b560882085cfef0a0e1bd41ac81a50976128c3fb8a1501f60a2c37686bf029201ec1d6810b1f164c4c26647f7867e1bd61ac85070976128c7f787f717c628fc07786f50e7e3f423fbcfef06b2141c25d8d910976128c37a873f02a246cc51246f5834a213220ac085149630dc5fa83f901de3e9a1acc5070976128c7f786f506b202143fb8a4b186e2fd41fc80ef1e5610523fbcfef0dea0d64042834b0a0e12ec7f780fb1b2206bc7af43598fee15bc2db850700121fdc2af8fef0976128c31f863b06b201749b7817d242e3d3c13ec27d176d0d6692a802728fe4bb490b831d1d4a1a1411b835914791fde0048fef0696046237ac5611fde229c2ad947f0a0e12ec31f863b0b6e1bd4570890b01f2333c11b8957176e27640d58ad706f21fdc0ef8f8095c33fbc283863b09761bd429a8513111a046237aca1517221bd45d54aa19b220882540c45f24310f4e1e980ac942f16248a6482787f6209a3e1c35d0f863d5a477c0171a9522960378d2291470e141be91388ceb2b5c55045af81f64c7c31c8f8c892f4174870820b1e5d10f60ba80ac872306bc0a9c1ab1581025e0158629012e10f404c815305f2492c8c6942b064a490c31986310ac234f41c8443d803200a401591cd11464f5c53341f3a622026204bc0970c5200a40158675035a157c0ec86b50b5e2b9c5758aef15d215ec2c785fd087a16dc1b4923d03be07cc47788a5092e2b8a2d7c02b03b21ad40e585af177119d631986310ac22eac69e8a15025e432a04bc6330c62185c04b8d3d0cea432a4f8c1a5007119d630b80970c6618c469e862913e204bc4f48a170cea156c50849f1812e18a45718bad0cea156c5d3497f8ab64dba44cd251243921f60e58b1926e912b69ba826728c9124e25680ed08ce124a07ec2bb01f920d643e84c88adf25fc44c856f166e2c545cc8b1f15c215845cf89f1173617dc5ce850f106a13046f8858d0c5215c454082d30e6236cc2518b972726487a2b8c57f0ae12c7e5928b9f0ade2cdc7dc804c9413069402647af85ce1eba4bfcba1164a2e7c58a8b9913e234940d280328adf2e045408b1f17422c545cc86290ade2e148bc8a0912fe03a48d98b948adf2e7458a8b9913e22e6c2b78a09096a15845cf8b8b8bee452a2b7cb8b17022a0458f8ba113e22e6c5ce850f0c522c545cc8bc109462e541fc91970afa0e4c26087b30ade4bec2c68d1915c12e2e5ce87830afa4c0a5c0cb9d169f099c5364b3b834a377a592cb150ac22e6258fc9f127be0b7c58f887d0c952c7e4f88b9b0b1e2e7258ac1af13e22e6c549c50b050a1bac3b785810a4127c62ad855f13e129b60d586dc93e32e7c5cc805d28d62e824abcb8120da0e141bc8e449143))) (q (ReplayFast.packedGroup 6 0x9048408f532109048604680c9003e02dc8478e53290e19e43508439213213ec9ff40c980823dac06480cb115503fe21c843f0d561c7c2ca40b7816e3c14005c00b036a023205bc04510c24a14030832d1a920d348bc88f0811b0e6484c81211e0a425c1c78d471a92394c07f8159016e425484291cd1a1642441be808d02c2057c2df408d886201047b5801f19ae13a4847840d011a202a0acce53017203fa090c38f02424264346800a8243394c05880ffa12e424c0208f6b1ca600c400f80ff0406425207fc861079e0fcc72980ff212e01047b58031003e423c1c180670cf21c5440580b481ff03fc2e088f881ff0104430804b0a660fbc06c834b1cc631e440d8645085103661f984b9069502d68e690908017425400f8e53075a423c07f8cf10cf21a041d2873321264734848800b1eba4262005c0b5077a0fb400f800b01b23f1a07fd0951002297206cc4e310c24bb406ac18511be0562069c86119ce52049c340418082034c84780d901aa42441e891bf01aa42440698121008200bc19a86bd1b550366105909481ab034c8478121212e010401784e3003e0dd406a84090972109c06c927f1f8e10d423c87470d42034426440d581fe42541ab802f24fe3f1c06a84fd11ad03560208121212e034c8478375005e138c00f84350b2a1c6c8dd874901a211fc80684e901aa31fa07fc1c101a7088c8488121212e394c1be812103f24254729804119ae3c1411190910092425c00f8cf10cf219fc3508749049a102407f80d301aa3f1c806843501a109360909097005e138c00f847910a107e61119091024207e484b422384464d0c84a422393b221840208d0c8243088c84a8121211e108c090908f008221842b59213117a3c12111c505005d01066a48d47005e088c7828861008214f2111c223211e04f4017814b02f24034428801f02d2093427e85052132425c76986a324fa442c24a83972125093672980b100a201ac84a82ab04da0ef41dd824d21210aae84a8e53003e19e41d28cf12126473452e426d82d2007c350876711da08e4171828d05ee4232113d09b04824212111c223212e00bc1d685052129088e4288223086a09b2111c02f044e1c6c111826da1220ea4126d1cd2125089e00f91bb01a2052c80642239006202c84a84fd2131085e367879a841721841d68d0d1e0900be105802f0d52425a105c02f090907de2b185c1114500be00f802f212a07dc84b82171306082c8488223065600bc84a81f7212e139c3309098844700bc84a820b0a12424210bc3851ca5082e0fb9097005e42540fcc37903f215ba101c3bf09ce23da0fcc43510a107de0179095084607068478121875a0482017c861005e423c67383f329020f5484c81c10fb6172c969848a83834264848909706ea10c42b74167a722267a0acc01f09b64fa484c4121856e3c12046d46708f900be4308ce72122108c84b84250092007c6a38d49143a520466e9099212610c46378d1d1e0a394c1be802e81030df421a802f8cde33c200fce531242218400f90950a0a05fc09e808d1e0a394c01780b1003e42542da85c121364214120812101021a24336826d06024bca090c1ff0406082c84085772071040607d80f701b2109a046c08d02be058400f90951a8e3524637408d803e42544308e5302fe141484b87ef024204047b5401f9ca602340ac801f10c205fc28090971a1a20c2046c159003e394c0b39253011a3dac00a811b1155059e6a48d4710c2007c0ac82290762089c47c415d9a8e35240ae853b1abe4234164908111f214cc0e0415d808a21840ae4159803e057c0b088611a8e35243208159211e01140aecb571af623e20acc4cf1a92007c0b08d4702be19040ac814d201a215c0b3908111f20b2400e908c820301046964037887e15ba00fc037003e1fbc729401f909a00dc7e388611a8e3524729811b1ed60074846810102fa007c0ad815d201a07dc32041018e9a423c01b8fc71ca6046c7b58423009207e40bc810083f3213401b8fc71a8e2184729811b1ed600748468d4902fe052c492900d03ef0b24840824f042e07e201bc84d0e9a423c78280b510c2351c6a4927f25da495492b8f6b004e00848068037078204fc4ec909100ae394c09090970446122c27d9099074a05b484989cd06a20aac846824d049e07da1a8d45b0cb249a2111d2550052005497686210efa331c11185290ebe0d424eccf051003473440049cd84aa0f6c641497d8e6e154a426c8f90e9a423c4269093065a4fc2490d0970fde048493f8f6a915749547e341298d5a04a21e0c3c1077e426c455909892070e7c84a424d859242020fbc06b03ee502c0ff909b0102093466840dd81ba495245ec3a5065a424a451c53311f1218604f80a10d0a3c1445188612125228e0629095013e0284342884c90c3031484a80a1075a40cc8474851a4fe3f1a426c3a51e0920c60908f6a90030e94849474d875a3c12284d1cd211e133e1cf9092899304e480644938f462cec01c43b783e233fa102ca090509000644a80011e6908060078b7f05ba2cba0b1c201099e20c4271884d16f608040b18b2b05ba1d3442881bc82c708040b18a4f040a12c4267420598ca15f40b18a4f100248220dec62d0e061eec0d2919b0596098c0f68a1682c706f46348611040206f4634884d16f6058c6f28c5117f6) (q (ReplayFast.packedGroup 6 0x5e466981131a9e161c11e9243249e21fc189853307de37ba089cd37012100f62b0855b02c6007c11e8587001a14cc921803d0a0a170c2c6888d014623545338416807b003400f92430ac2156c0b1823d0b0e14cc01e85070b861c9c2c6906701472f1c546809d8a1e15c201ec01f02f217bc2c3800d0ac24e04921817b19a614cc2ad81a507de028c6a180910b6210043dd401f8bde161c00f809d001a00f40518091234a16d42e084fd0a0a14cc2b082d90076056c7cf82c71db2197c4cc825d1575028e1f78112807b007c04e93d7007902762b0800d193a32cc04e403d8bde003400f85b509fa1414299855b0ac206940488355280e00f432c865f0c220b6c15f800f09ea05b201ec01f0ab6501c00685050a66158416384f50ab6158400681a502d5007e2ad8561003e05642b0800d007a17bc00f86290452028c163800d01f314cc6f740a38b0e4c4201ec00d0b0e007c2e185330ac217bc01e85a52942044c6598051858e37ba01ec01f0ab615840ac401f801a14cc2b085b71a16007c43f821f07ce00f432f803b1aa100f601e800d0a6616dc685801f10fe087c1f380510cb616846f74051801a14cc685801f10fe087c410403d801a14cc685801f10fe087c26e8112803f1adc36883ad0d3d00362b0800c803b17f489b400d803e217c00685c1003d0036006801f018600f400e817c808325944b8813f120d007600f85ef003a00342ad809d00760b5c0ad814f0cbe196c81784dd09f61a742ed8dd525d650844cc824a807b16dc00f400d801a14a400f80c3061e0c54051827702f2161c2f784e50c821c1c28080510ad603e46c880a91f1a3e2c1c28dfe801b007c18783150146161c13b81790ab614d43c685df0a2616dc006870707361ce401e80fb1541007e020815d0072007a0aec587061a0c4c05185c3024207ec43f40a38bde161c1f7850310b9007e02081790ab6058c2c385ef02e6007c2e1850309ca14ec93788f91fe2028c0e98e6511960194a4a4137a316416a051d0e120ba0794744408b8b1e125a00fc01f04be23e200fc0410ab605cc0518a47024216b41f0817907be05ec2728d4f011604dc47c81d7002e009c07b925502ba007c4c5835d1519028e05180a50b5905ce0bd81731b66169c2d283c5119e237a0b9c6290b0e17bc2e184110a0614ea020c5870082170c27e817300760b1c32f8ed904ba23e20b9c58700823b6c0be4171845a1d3c47c40418072156c0ac85a50b4e18a402084bb10b62f044318929169e224a020c58702fa0fc405e82c7008214d47778dee8083156c667817d07e20b1c0208bc714a627440748a591cba007a020c55b02b2333c0be83f1058e048404d81630b4e16342878041098213ec52c856f06222eaa020c2c71b2e18a42f784890832112402088f882b3161c01d8fa302f902a65468a1500fe2e442c38159015105b650a92f7175505ae1d085a282bb08b44998965120e05741ae80650a364314551415f8a0613dc08585c282bb403c49f4159802a00a42ce8cac8243140427b810a81ff0a4c73d40dd835e06ac56140db94a6502452540d5872234c2033c1af00cd034e15480c681973cb430f82db1c2e1eaa064c1cb001502e632a8ffc816f3a240f190e0816b4e147444081810202d45f34081971202042af8be906822b6205ac56101032fb46d193bf010102360469332816309dc2c482d30eb618445d781930d8502363d192210409020666685f9179d01e63ef901b1ef9019e0d5894e80a312ec274404183b6183c813401f9eb63dec0f28dfe8017019c84a804100a246fc00c801f211e002c84988611a8e35241d4808d1e09019e0059093003e0822028c01f211e0104005909307a2240a00fc041065646fc44692451a8e3524064801f01ba25f4976401f80820f7484c8e532686425405c909b077214dc028800b212601c400f8fc702e201e40339085048205cc1e39259211a190c14689de80f3394c05c909b0016424c03890810fae091c2cc901680cf426c02083dd2132394c05c853700a2002c849807110c2019c0b9908c80cf02ac18783e70fa6084c10a887511590106430807902fe020403c80671a8e352497687370082247c84b8f6b003e21840be92ed24ae485c8068d91035204bca1e408180f2019c0059093003e218492b866502fe403484c8505092a29744c0407980ce002c84980411ed6007c09e8e53006201e4064925725da403404084fb0a0a426484a8a5d02da125405c83ea8103218406a4079a12e019c0208d471a924bb439b89e328422662033c0411ed63f1c065800b212642441e1801f10c2019c84a8079211e1f6c07f8081213101e67e38067212a424405a80791e09020627e948080f3394c0059093003e01e4040909680f302c40208f6b0196002c84983c300e2007c43085052902034c84c817100f236ba05acfc700ce42546a38d4919da335a033c00b21260e941cf8f05211e011448582ad02c2403403380b91ca5019e1f280411ed6002c84990910786015c038801f1ca62974018806702ba09b433c408d9b62339c9428d1d289901e62e085b5044d002e04681b5212a02d400f80b7211e394ca4392ff017201440058f05011a21840908fc724aa495c9768015201a01b403c816d02d6426484683d901b60bd42e74079877a01e443092c7047202b41ed909b114a) (ReplayFast.packedGroup 6 0xcf41978297074a01047968a01140a08944ff402da37e00b206fc5f1080a0034140854711cd00b601682c700ba4c8c46a406380ea18f4319892305a60c740c0863f0be2047c436891f0bb617a4201840501be141c0be8caf24aa026c031802d02da06e43e7416d923e101492a82d30c7a18cc491800f057a0ebc0c3816793a250244e340df85a6060431f80de823f01d431e863312460b4c0c0800d0f3d01d631e863312460b4c0c083a300ea047c27481670902295c1d48d5103021204752831d045a07f401591bf036d059e03a83a30c7a18cc49182d3063a18fc0be81010186005c56e411f80ea0e8c31e863312460b4c18e81810c7e1414080801702d901d631e863312460b4c0c0863f00ea141406fc4fd1b2d01d6169863d0c66248c1d18ea5063a01d40c092eb09d2138c2f8840919c60e9469c848101be32bc0be860901860124116874f023e2edc053827d0cea059c71243a9860a36945d543a58c7a18cc49182d3075e295c1d483a4875f12047e58cae8753296424084230082295a1d2c36111fa2eaa1d1c63d0c66248c1698ce88547003c0d690870b660a8c2b1407580ea21cc061897a874306ac54e439b8b022ce202fd393001a0e8c1cd83a100be4a9c49743a3a72600341cd83a100be15f48a384e9199a17e47348fab11a61ed21d0d40907373d8418284610add017e254839b038e0e841d1861b0f461dac22684a300be1e821d1cc0908c226ca1d0c4a928790e6e9c9800d11910d762618a40823f2edc12d827d08ee1d1c38a87dd1109029e1b2811f06ba0474053436598e637dc0f281e31ea90d7608f90f684ab153c33092d284a70954129435789de3a0a1a8c1df1c850d161a286b2867727dc46a43358ac22c6c0d78326865b0d0c37a43278b02149c1a08ae4863f16240dd431588ae1922148c291050d0406080842e86230aec2724151862205444a9850d0af214740d785210ee21cf418a894b060a4a5c4a48481192a157c19a836c862b0c4418281af0a3a06ec4a5855f062a25420a8c305062205442af8951035e252c28e81bb0abe17b418a9407113e00242e186a71abd0c561ad83150c4a414a18ac60306b6255c8378e450b820e0c12d8323038a1da43ba876282a312ec25c834106a625244a681510e761dbc415855f12a1057e280815e862317b428e83110972120418a8355079a17842139351064a06bc353431589721474240855f0bda0c1420589d70bb617842f486270e2e0af40d783150b820c7c436879f020249fc15b8017045a37048c682b8863f147463c8a0d19ae08b418e81fc862b17b44ab8a0d14310c462f6831106aa1474182834106961ada188c305035e14741a5834101f6157c1888f851ebe18941928f9b1c060e141be8f991a863e52188c55f060a0d0456c831a860b0c144c4422fa3361eec3168263034a1c0c8ab822e860b0c14a048226860b15844c5830506220174113928b13190c464c5855b1716261a182c30509460c44006803b1a7a368c6f282d5128e2d3c4b443119316528c11343059262262c182898d00ba156c4c385f705d6186a182c93126660baea5387a2809301240cc80f726a214a406b42e3890212e42f086bd0f121e4415b8090855b160c3dd425f8ba6097a155cd4514610aa619f867a849712a41254151894e0542149cd652009017e2bd805e851b07145ad426d8c1e337a12fc5e11c11093616b8326849715f41d7424981563a62123c0ef07f204bc3a888c50491050e07484b1028509062da8fa10cb1025e04b8b48847b15841134239801a27ea114c22712b22bbc0068ae50ac200ec57689e901d227c426a422784520c141138ae704722cf490b823d089a0a143768765166205e41eb8ba484730c141b28b3105be32ec54389fb0379089e59882e7044e2cf412386e5050a069412086f30cfa0b2c0f6868f0471090659882410451091e59882e70de215bc85c8984844f089c5988d210ade132c5d2422796620c143e287cb244219f4388828522ea0bac0d29173044d09063d7855f177108f60d282bb0abe06ac543827714a21a3a114cb31177a34940d284e916622ef469281a50452013459e423983562a1a114cb31177a17d430d87ad0e221e8c33e8d25034a0b7c86482eb1132089e0f68263142e2a1a111d4551641085628788b284273514382868e84170aec3f0420994de3d045f7420592560a12101c1ab12564dd20fdc1a509d107e60d782670a221b320e9c3411d7907060d78c36836b1e4c1e241a99fd64d420c2d4a90309064e8d3830d1ce903ce16a80f2830b064c22685f1030a18a48d3852f255d064e006805a830b11342178427020217942c38f3a82f712cc79e90c3105505ce558862c82db170456e416b8ac200ea0aec5b70cbd05662ad831f114e51fa089c4b3215643ac19f856e815339cc4e8403d86b60a7c753401f867646ba006c03d0ac20b1c01e800d0a66007c28184bb18863a949758dee807b007c28185870a0213dc08585c3001a12ec62184b90a6614ac2b09331061e0c5c07d865f0b5e00f40548d911ff500f625c84a307461b14548401f801a156c00f817902f6334c11e811310fe0c4c0b98587003e08f4006817b02f2334c0898d4f2486493c2f7857710fe0c4c299855b007a05641b881791bde14142d88d1708021b9c54783a31e3d056600f800d02f6))))) (q (q (q (ReplayFast.packedGroup 6 0x72c6fc829f94e2076a146c56f00ca06a40719217051a03ec705846b15e218140e582911bf2279c1739446851b06a490b828d053e297c0d5828b001a1bac9948b04853f12e490b8b0905460a2c375876f0d5e0a7a151c4b9242e06bc14fcb0505c6353a146d217000612e40d4830d051a025c10f428d8ade01940e5891d001a0672071c0e30abe06a62b7856103a6305a053c0a7176d06760d783a082f7368c8e740f3911a350c99840e38a6e0674071819d0032485c29b802b03b200942b7836f1d1e4914a038179014230c49988afb0ac21aa497181bb051a3722071c003242e038c2b782d50bda0a7c6e5874302f60d2c079862303510a7e90b802b03b212f425d86a904520a062b0834a845304642b085c1064a2eda0cec561000614dc2b780e306da067425e84bb0d52485c2f68df50232188c2e08a1d101e06dc14f81cb1d3a0d04582419d85aa17b46e5874302f60d2c9a880f282f731bc08c40e38006485c186809681170c34001402fa80e2bea001c0e30c4e176c85a91a7242e15840bd80030d5210ac21390af0f3e066431f84db06da05b447c802f0b8229642e54003800606bc2b080e30116189c2eb85db02f21af404780fb03763d6a0bdc003035e1584071808b0c4e175c2ed90b5234e05ec0bc86bd011e03ec0dd8f6682f72f8427a94071e39000e2b0822701c6000c04586270bae176c85a817b02f21af404780fb0452501c7fd417b8ac2089c00190b5234e485c0bd8b051652258458d835b098e117c88d869d225905ee07180030c4e176c85a9217039605ec00586a902da18fc21340e38ac2067411390b5248a485c8d380030c4e175c114808f0262087c6fa80e2845306ec11489a3272e2a72114c1bb06b63dc40339052844b1f9452d421f85a652aa0cec0030a160cf4045819c83bb456c8b3853f216106de54a8da707060df4850413786da0dbc01581dc80071584001808b216a087c0d782890dd61dbc3578c4f043e06bc04582890dd61dbc35790b5234e06dc112845b139e087c0d7808b21c61f1414486eb0ede1abc11280030c4e4c6c68482db026206ec8d68136844b42d460f41b7a0b236d40458f8d008e06dc31385db2179087e0018627216a469c6238c1718ba131c10f91ad2259087e60b81b9988e115c11341b78006022c85a833d036e15840dc81bb043e2af454f8a89035e115c82c421f836e15840dd90b50116000c19e81b903564ae4113905908ae305a0dccc4725722ad20dbc561069606dc00190b5234e162409882770f7e20ba017c02f20b6078474341b78006189c2eb88052381000e31385db000612e40bc85610815000e31385d70006023e2f687170b1209dc0af400382f203ec04590b5242e4bb41768187000624ec03f8950811706dc04590b5063605e404791a70ac21aa41a581b901da2fc423991128373265c4e789bb0552261a0dbc08b0c4e039c2ed90b5242e10ac2b09007022a061c4c381d31385023e045862701ce176c85a808f17a6508451780e91349023e85a808b01da2692045c08f216a469c90b808b037206dc5ec81cb001605b416a821e836f023c31380e70bb642d490b81b68373023c31380e70bb642d490b81b70116023c85a91a7242e06e40e5800b0e0a35140ec8dd502da005c1698cb11532201c0f88bfe837306e409e808f216a485c064821f879621ec6a281d91baa05b400b82d319621fd42d482e70df506e6045862701ce176c85a92170372087c11283cb0e0a21ec0ec8dd502da005c2b282d3196210a44ed8a230b1e1b6a112c0c9011d087e04790b5242e0b540b680c88373022c047862701ce176c8d381b902f25084040899d08b605ea0dcc08b011e189c07385db216a469c90b8a27036f10a40e5863f001605b643d8dd50631022e8d38409011603b40dc816d036d06e68d389aa836f03b404591a7036e113c4e041b7811e05ee85a92170396002c6a28dd5211505b60bc8638811705b40bc8409011e189c2eb90b5242e17b407780ed0396002c1e5887b1a8a07646ea80170312159418c91c3196224f4045835282db03b4077816d08121aa4047817b036e158451641b7a34e05ac4d1417ba16a485c0e581af0016351482c416d811e03b420490b5242e0c14354835b0396002c88d83cb10f61a7498f408f8ac2039c31385db216a485c04787890856401c19a8115030e258c4ae89610da60c12047c561242e023c57b8adf216a2be457886d3010205e40b689ea811f158490b80ed06962574077856102f642d48d39217011e2ba459189f5035e05e41548326811f03bc0db89e9045205e4285808f15c906de07781b713e605e41548b1a836f11441a1911282f7189c07385db216a469c90b8b0d165a15845778b29036e05ec57f41b7835e1e24369832682db485c07480ef12b5047e90b855f04ee084c5db40f99a8a0db413b829f01bf389c75c843f1d4d026e60e82df16b101d63d391be80c721ac675402d805a0b4c31e863312460604031848100ea14146598ea525d6026c69c80f905a606047528d39237e158c27d8505043e18f416985c30aa236d49d382a2813718f403a82d30c66248c0c08199196e0c92016c2d30c7a18cc491818100c6120403a84fb0a0a1134659831d1d4a18fc2f882db05f621c432983b105ee49bc2c6809b25d6037c0168199080632dc4c98da100ba) (q (ReplayFast.packedGroup 6 0xc0448db5037640b46db8277014e022c059868d148e062c8ff812b1c4e397c07c828f15dd029e0dd8011242e006400a86a9060a1a3407c4089a42e005400c802f25da501c50e81db0b8209f2001c0030032004435490f9064a08a40538304805f485c976801900221aa436a92170bda00bc6a28db503760c9408e8db701e6052408c8305063e02cc1158df3075a3a72017c0030c46005400c80110d521b5490b85ed023e00bc08c866306d900be3548da3060a089c0d78fc31c96042408d82248023006400a921700224bb40178089215e3e7c1fa85e101ce15842af880505920a8c0dc82888113004490b801525da02242ae852f248a0c8c6cd4089a42e022463c82948113157c0178011242e005497692450646086413e402f802212f401780890a66109a044c02f002217842988d9a805f00440dd8a0d215e17844024011805e0044025c04b0a660222008c561242e006401780bf107e1e7c55b91c118861efc9f08010817f000c01780190bda0c142b0879f085e10ac31886230bd247043df8328805f00bc00c9217017e0614060811127d210bc215863b0bca14d40ea81af12c226e449c89af053227220eace4d20fa41a41c18304818306140018019242e04442158f4b014e29c4060411191de066490b811100320aa20c2c003062e06120c9c6e1098e0d720c2c1850abe485c00c829e830b006400a921725da4704671827c817f064c017c5ed000602fc31d86310032471c01740bf800617b405f85e11a66006405f938b09b6100c90b81851c1a075410d88ef085d061605f8403080a1784110821f0309088600a8661242e4bb413e421b802a485c976866104fa279c2ae85ab18f207520c2c1bb26aa14cc21740bf8852109c00c85ed235a136c31480488033000c00c84b9002a485c76285ed017e141c18e831318dd02fe00180190972005490b8ec5061a0c5c189809719c202fc2ae869d030a038c13e418593ce4f640ed40bf803212e490b8003062e05e400a8ec50bda102c2018661017e0ac40dd84e104fa02ac060c55f03b502fe18680970e2d00660bc921725da157c07d8015242e02fc8e6869d06de04dc922836d280e141c050801909464a140608185060a2bec0e58d950441061607d8010818303ec18d80c0817f03ec00a80bf06362884060c0c1026a4b545c6413580ca117c70540c194420c6c1828997067e114498340bf8006005490b80bf07ca0c8c060830508da06141ad93c1026a07640e58e59082a0c5c10d40c1802a000c05f83230bda0c4c8d280e3000603ec05f83170182005490b80a71fd20aac3e1835311c60034148418580060f9400a92170bda0c14236835b0c4604d40e581b710f6279c4098bdb07ea0b9c339800d1391030600183e501f6005490b8c9d0182335c942801703b2029c182846d06b606dc0e58135870e256a05fc00301f6005490b8135017e046426683171886061417640bfa78215ac0ec80bf082a09f209ac00301f6005490b813527820764171830506b6105418b825a85c7000c20a80a6826b000c07d8015242e0b8c09a8119014e0c5c7658fe905561f0c1934135800603ec00a92171a8a046409a89e5062e2b7c22a831e864f4b5453f42e382320c1209ac1350636072c0848fc91dba0eb47e74291a7a60b8c1938109052210c47a44327835e1ff403393d3088e05ba191c6d50d4a10d435c431f860a13340598e0a863b1b7c36a84330d490b8e0d581af09a6019a164c06703564f4c7f9859a855300540019217062e29c48e081d5237e09f214ac55f03b10a26144845f12bd0a26182845b15c906e630382890dd61b943b786f10cd60a540dc86af189e116c4e542958c0e072c787850f052a04244e242a38006485c1868317029641845db900b1fd20b24822422b845631da148c1bb1e9a3d9c08493d2851b1bac3b7882a802b157c00a40a7862e029a0c2c36503b2076c1558017168904fe4968236826b365407480ed13d5047613b81ba81c714c418f402f8626468200ad2170ade06a408e895d0c0a072c00a8291026a038c922802e81c7485c08e895d035218140e58015052204d42b780e3036d04d64ae89e7027d038e08e80e3242e257400a82870dd61dec3b781a90c0a072c148833d0646268c09a89e71356147c4d341358006485c4ae856f0d6a04d40c28df906fa3db20c2c0fb084a061409fc2e7135504d62f682a91ee500560d49217023a25740e580e3126a15bc07380ef131e0a3417181350546335c18e8f09027e0054809431d8e0a35146ea82ab1e06252a146c36d248a427209ac00301c615bc08e893501de263c0d4921712ba072c30b828d05c604d418692ed0d1a14e418e8ed127561aac3a5847b09c605fa18ec00306260c3490b85ed03b2076c01580ab14e23f8c25c8c6e85c7485c4ae856f0cea279c43d89ab05ce0d62151c1b710da28740ed4135926a039c077898f002b04e409a801500521584365428d813e076c0628674823b15bc0d480e3242e019414682a30396039c0019217061a0b8c38281d9004e04e408a8a55023a2a6c1648e38823b039c08e868705923842171ce5f023a4bb470a42a381d227b2146c56f0352038c0019217051a0a8c0cc836d11de076417181cb160611c471586ad062e48849478bb685c715bc2f681b70d6a0aa631180488547019470584711606) (ReplayFast.packedGroup 6 0x5b40988609019e038400581cb000e298c58d81ab01e600e468592431f8a0db457285170a662782079c6110be63adc76740e18c121844307816301c22c743a98b1281c3183c304816301c22ad48848bb081c31d4c22c8c0f1555033e0b680e101e6058c54f80cf160d03ce00580c903962c0c25293bb0add03260648b0a81c3301c0648b008183003444d40a9801a059a037c0c113a202a44e3850d0af601bc4da84a928721ee43b6875501c23fdc4cd40e1936a37944d489d519f103064e889b5127e3d444d440a9936a00344df84a513a215f41c987b90eaa45c44d4406f815250d44e88ac700de35fc4e380718ab6058a037c95525962742036cbab178e209c5da403f80e200fc6b887a30c3617e4036806f01822342038c03f1ae21e8c03840c1835e3bea038c55b24c2040a035c00d097d01a607d85f1233100fe060807100d200fc414882d104a20cc8b8403f80d200fc07088e4807f00fc034806d00d603cc447888709860fec44140f381f201a4079806d00e201ac082811111990416255806d00e2341c35d86bf23ea1c3c6aa849c80d303040828069022620a4253881e822712ac25a88b480d301a407980f90c12041425184810e3a130407980c100da01c43ac8d770e02039c3aa878907ea12840898828820b03cc07c8609018201a40368071020a12e4240871d09821f443ab849d105235dc089c0e90fe504166a080c100da01ac0828829115222d2082c0c100da01ac0a2881f0faa03b46888455104903e607c80c1107623ec036807100d60412088c3fb075503e6088811300da239403880f91ac6233207cc0f30222044c07c88e509561d543dc85610b022402089c00d007e01b40378113111223a4167878b0df9044e07c811d02262344255806d0b0235d208ec06d00e20fec03583aa822700fc44340f9818220a407c806d00e2358c4124111818201b403880e1107620a46ae80f98eae1c0c07c410587560fec47040f9818200fc036806f059e205a079c0c1106e044448680e19a82341a060c0c10eb21c043aa88f3018201b403888dd07f612a424f40c1807e03cc06080f901c201b40378105059e19f4309410580da01bc876886481830384060884081f3038430480f92742041408992e71d361a14296411381f24e8426c41058c12038474d80f9020a4ffc9d086090c5217b4035806f1cea4b9c17b8f0b052e28aa082c6290bda05540ab87c10c8103e6070860900da01c403780f91d36406207cc0e1029a1824038806b00de3a6c78840e180e201ac03780f9023e0384788810502264b9c1744113823a03e4070806b00e201bc78881131e62523444a411380e2038403580f902263ce408f81431e6d044e07c806b00e2038408292331e62495c772811f1e6e044c21f80091e65047607c80e1020a01c4035806f1e2202ac17440e181c202ac9d083db05f604740b240e1823e03e42f6806b00de051c65a852d02ca061430480e114550616035806f24663c34037806b0a5a495c76f8f15239a3b0c21f811282cb03e4296806b00de32d408f85ed25a6059417c80e10c1a1e620b2c06b01f201bc78b811f25a63c540a18f0c828f047c9d292d31a5e047608e811f25a603e4036806b1dea3bdc77881438c8e044c48884c311f5047e07c93ff235a17b4038806b1986041491e80e111fe009c2f584d900d601c40378f1101560f841ee8519020605940eb8f068227221c16f88e081f303e40898d0f00da01c4037811f0286248c10e93a32031050e6d1806d00de3b5a08fc1131a1e01b4038856111d21d643e0870112461d5434a88ba81f3044c687880500da01c407c88fb118620cc34a40f98226343c4028da3023e03e40a187b30b021584474414380da01c44198d5c823f01b4038806f111e239404090c7059d044e0ab811281e712ec07981138e8601c4035806f1a1e044c65a811d1985044e9408d0e81e7047c07984bb02260304034806d00e2212c3ac8d770e02039c3aa891f109e176c6b58d6309821c74432411f8902044c079c0f300d601bc3ec87590dfe1a44655800d0ffd044e036806f21da211201fc03f02f2044a08ece512479044e08e81430006113408987d523521fca089c06d00d603b468881131052047c39f4143807e047400184810fce207c0748d76823b00fc088c111023a249a08fc6c11151047669387d10f0904460068916807f044401f880d022200fc4798071031a237201fc06d007e04743f6883307fd04763e0807100da20cc8b88d5d000601ac24288e107c6103c412403f918e1fcc03687cd116a22743ac86fd0dfe1c048f5872b0d7e0a1c0a180e7105212f4038806b07d200fc3e0833d1b3617842164111921a2394466806900da01c403781110eb23bec38081ab0eaa214c6b1820b122104463fc88e5023a0b5408884ab1059047647288cd0ff221dc084811d119a23943148d0f1222136c92b929a823b04743e08ce0823b23341fd806d00e2128c419849e822301b40358147105903e697a875881e743bc9058758818301b403790ec817f004c6df40b384ee162456d40a792ae19d40ef81e1176e283c12d40a3a59a08da045c2bf1bdd022699e81be80872eac1828da5142900be0eb8fb118e9006614d8a58802b028c0b140118322010a001c55f0ac200441a580110032005490b802f25da1aa450e940703b6))) (q (ReplayFast.packedGroup 6 0x5c94280a28087018428a8043001a28740fe4061807a05ac2998cd715a5010e01e82770b1605ac1a7403d8ab600f413b800d0b1618a46cd856100c2056403585c30586122c7478a59008501ae01e800d0bde236c2c586291b3615840c8820f035249dc5698cd7030900f60358159001a083c776806104ee162c01e85c30ac216940728b87030e09d201ec00d041e3bb401e89dd087900f6006820f030e156c0308213280e09dc006868f0ac214cc69b8e6b0906058c71b8361007a3ffa035c5ef00d6236a0d4c277207e1a3a0c3d18d24ee229a0acc0390ab601840d2861705264ba207bcde5003100ce0d4803280ff219c0f440338066305c0d7807d02c500ce019816280c302c400a403380a61e8c9108d850065013e03f8061169a013c5a880f71696047e249805281ef06bc0308a93169901fe03f8b51001a2d2c0308395169901fe4b58b3500ca00345a58061169a2d1ca24835b035e0324922836d064a01fa064c14d1cfd01fe1a08e4280c3156c5a5855f0ce22d42027c0810ac22d2c59a86d3168d00be287811e8043315436e8ab8802b158403f8611003218a42f78015004214ac2ce9243009d00860068baf003239ac2ad80150042184431485ef019201841788df1005e14a400d81590571018600a800d175e0064735855b0042161c030808a805f00bc5db40c98b0e022c050881d00c10086011802120be075c1c48f21176d005600686110bce161c07b808b014200542db80c8802b1844006855b1282061c29985ef0bd2069400c8e6b0c522ebc0638abb052e40bc03e8014830f161c00680191cd617a42f386290bde156c3088baf018e03dc045806104f62eda07bc0190026009482f8cac81172ebc30880ad073a1d6c26e407f801a006424340158b1a419c00a407d99b6014a030c09f003200342b0855b114e075c7359456803303dc2b0807f003e161c006855b113e006412085c30b1a01f432181110952022a00cc01f253a161c2ad889f0ac203dc03f800d069232e401c8163030e08546488061036a170c9b291c71e9e163404580190cb908562ad8587113e32e494e800d00724e040b1833d036a07147f88215042e4e045518ab9095e1c948b742179e0620f43cb837d04ce3c6c85b8207209108565a18a8d176a099c7ef84af042d06d601c81b516862a3413381ab06c2412a0dac1b515462d7c0d58267114106d61ad825a830f158408ac00d091503de03f801f001a16dc26e80c989b21962045c56f1a2e340c036816280ff007c94e85870c1e227c3088609057e003c2ed800d0116183c30481630c2216343288f4f00da0324005835b00fe4472045c587113e0afc0078163001a02542998d450b3a39bc064800b256e01fc0458fa1022a1fdc29f911c812b058c04a9055222e449c740853f03ca002c6ea90d8812b058c7ff836106b6414c73f81e103ca002c6ea90d680db15bc5e3850f00d9007e00f83490b0e0f8c00686290bde156c2b08529197200e404a85db0bd2083c232883920c61e4c0ed40958ac2007c294855b197200e403780f7068e0d2400686290bde025420f81870c2217ac0da8896830f0b0c9768186812b00342b0809501ef007c2ad85611972161c1f1800d0c5217bc211820f11de01240eb861100b60b0ca39401f803e16d4006858701ee0f8c2b082ed061a016c24590f481ef0034764801f0b1a156c2ec85f30c123aec74781a525d20054006807d8916419a00fc00d0b0e086c75d8df100fa158400f82190bb60f8c2ce80f7042908661078218843737c403e800d041e161c2ec82198cb619648e3830f0739007e10c85d90cb2007c32d8df100fa0034107858707c6471c1ce83d306161ce46f742199be215842c3800d041e3cec10d830f0b863e8410c8f64843700342c38f3b0ac2196c10cc5db042b122c215420f81560bcc2d382e483bf17e4225405380be187a01fc03f00a5075601f86e2837300342b1418b89ae0002098c55b02c630940c581311835062e00686111816091c2b7818b17ad064605885c4831b06ac83b418b8c5216244918a3318260fa461284a50afa1edc3ce920f05b61e0c26087e90429061628a918c82cf189446a41578abe190c08881af237a055a0b2cdd927ba07f20aec5b525a5055e2c083411a52245461d4155800637120a6c6251d4d03e615d82f101f1051e23593f4828b1204001414380ca0e341b387208283000c9fb411181e6044408e805c826315ec21b411f8afe40f2077c163147e302c5f190110c0603bc3358735120904762b08baa8227013405881ba8223017401c800d034a2e8c25787bb0afa2ea2082c141041d03e630482b310f211ba079cbad01f231140798671187103ce07c8c45007203e462280f3034a26dc2ad8c3f0bee4604074816b148103e62af80f88207072c1b381af0a9903e62b08c39035e158461c8c3f051a0a12079c9b708be3032070c8070672081c82340cf835e317a003c61106320f141398007063213040ae407f82c6284c11184c30191001e30786110c1205b40058007044604c406780e1039629ac0d580f300fe06ec82d84d90ca217747fa40f395fa03cc076806e81e71fc4145407f8c12001c308860f02da04c453580cf0016284c1fd94a913f201fc0978882800f183c308816d0262182406780e10016072c00386f92279001e18c860f0c22) (q (ReplayFast.packedGroup 6 0x5e40d641e98c4a13920d6c215035a00dc00183050ade120410b84e303ee133414386e50dda1bc439e81e9041a0aec107821309da2842106c215035a15bc182848115be13b44f441e98bfe0b9c9024037841e07dc59f8215042e07dc01b81e905be083454482d7043208e4117421983ee3b02106d32f042d07a60fb8a11096e085c10681e9044d085e0d681f7041e0f245e24215835a158411381ad0abe07dc4588bb0841f157c0d641f7835a158411381f710b108362b081ac83ef06b411e862b086d00de31e863b0c5e06b40fb820f006e06b42af9409168208345454213835a2ec440c8b8c82db18948284037835a157c0d68003006e18ec317821f0ac206ec312863d02da16f447c4037806e083e31e81ad0c5e18eca554037835a0aec306862f0bda157c2b085bd0b7606ec1138189035e0bbc82b88f9018e29d41538c791f7a41441cf9055239a33ec829803720b507de9bd8226835b06b40fb811f035907de338822683bb4fe403741ad83ba06b40218a8c83bb2eac11381dd176a129442c41e995623ea20eec22717560304254854a835b07fc5d581e915da06b40068bb5094a07742ad801902c62f1c030802e83bb00345da81dd175507a60ff8bab03d2003400a8bb50076129450a812f0ae62f1a0f4cbab044e160c0d987bc83bb2f2c01d829914290176065862917ea17b40da805d03ce0d540b781bb132a019471f80cb17ea18940ee41e7943e2f7448991b283bb01840658bf500ba2f742af8bf117a225041ad93a317e60e4c8ac845f132907362428002836b2654040805d270615f45f941858ac22f42065c1850196014c3d18da32619032e065800f801e064602180148197014c3d180a1030a368c0c880cb00be3602065c007030a0184040804f00be032a0c8d1db1491028600780a100860642050c19105ae10ec00381850b122ebc03080db049a02840c3839d05b6098c6d180530f461eb438886710f0e0c0c0d4c57d16e5064e2c482d728960e720c8c1851b46014c3d18015115d0616091800f00a61e8c0c28baf00c23dfc00682d70876216a0c2c185116e3bcc3c34185975e01847bf885b024713a406dc1a500f901860c986090c22003c0c28061164e06bc0c8406180c218a42e683550c121844007860f02c60614089901102464bec37291f901b5064e3048611001e183c0b18185022640441c884d103231824308800f284a048c585832100dd061600680608247018400686090c22183c091816320222bf43398bf482b31e94a1c406180c2048e308800f800e003a089c50b0a1e317a072cc250ff64bc2030c12300c2182430781630c222bf40e585f300862ff454b850f26ea1bac77581cc80c3048c304860f02c6044c30885f3008601840e580e50ade2a8c61281ab10fa29b40c6809d00fe0994134859100ca22fa072c3f7039603945468ac906b6143c3ca87770a8903961fb81cb03564dd4256836b0dd61b9444086f10cd6079c901850f04c60b6c52980e516fd01865858b2f0086143c53580610dca4dd2091c60902462fd43048c1b189630dc2618c3719320172091c6090c1e15d40b141138c1239aa070c56101c2157c001869d0d1a01740b38609000617b43148c790696401c20c80f9050503862af80e10ac239d418692d30b6a0cec02e40e19cea000c18492d30bda18a42b0834b083e479a059c5511be1028e40380e11dfe3c62003c1590b8e001c05981130146048c0c282f3049205d472d8b87205a11120c2c9dd220504c68ee861e8247017c2f98a091d9d001e05981851d920614051811302ea0b540038319024604c2003c317000d061e32e83e10cb5061608980a302ea06141e28b86830b028c0ba80a50263246c99840b382f2028e16281130dee0f142cf85ab0c1e13a42e3927705a6162413b933119ea02ca036c043003101ae0c986e10b0a28d2030c6030c29010e03081a500fa010c2b08061034a01ac07b800d1b4601b40518bc717fa31041428ead067e509a051c00d1b46193a036c64f18a901ae030800d007a156c2b0806b001a1584522803d00c206943dd80a300da15f462a40a38afa2dfa036c56100c2069414286ed0eca010c308800d148a156c0b18e2305b6196c8fd80a30b1a1304275845700d901ae5228163034a351415f800b0396193c5974043801a00f42b0816b00c206942ad8043071e01ac0b18a45050a1bac37792210f0618b438581310afa31aa098c6931c0e2dfa021c16b00c200342b08533034a156c4a184db008604c488a9125074e1eea098d35903dd047600485c280d706949ac40618ac2156c01e800d0072058c030806b05ae3f1401d8da3114e39ac24186290c222ebc4a0824103ae2edc2db902f03ba196416d813109822d0c2b78b91023a155c0de41318bde046452c852923a60a5c7df40a3807a28cc0988b5e812b115c168406b801a00f40c040618ac200f415f858b001a156c7ee8061007215842ad800d0016088c0058163039607dc57683e906ad01862ad85610072058c01e851503b20afc005806b00c20ccc7fa81e1016901862ad851503b2158401e82bf00c201ae2db88f880c315842ad8039007a3aec28a81d9057e17642f385df0bde01842d982f92011018619b809480871584163803d8b160b4c13b803d02d6010c2e180610b1609dc02185c3007a25fa030cd3f2816) (ReplayFast.packedGroup 6 0x2846f280f7000e2d945548c3300a61bdc3d187ad05b6488433e871124e901f603e808d009200e4079802f01423794041936b29310236024803901e600bc0508de5022203dc03e8211039101f6024803901e600bc05080070bf603dc5b282dd112100e603e802f00a61e8c9108007050a069401c8b6f16c901f6046802f00a61e8c3b58847067a15ec28687a10bea43c45b7807c811b00bc5b7800716d101f6003802f12de03ac0274007805e001c04680f280e316048db406b868200da017c1ad008601c4024803b009201ac5b582c1155e00349b28061005d01ae03e80f3002a01aa03ec0490c8600ea035caaf162e0b7465d40498246012403e80a9040e0124091807d015201ac4b7855f02a21c344d84075868600da024c037009201d407480bf1816117c6c940c380ca07e205fc07501d2071c23a81fb230101d603a8049147e071c23a861d0f4648842ad9241147101d602481b900f9012607780491452117c035855f14ca28ec1ad911b00ca0532024c56100d601240c780ef00fa12e475280e91b2e13840ab8135180901260d181a70c1a063c077807d097202fc477927f009203cc0ab8baf1efe00342af80ad180a01d43cf81d7018609f2024cd830091069e077806b057a019474241a388be063c03e80ef097203a4032855f0066275c0d18101008e158460281af21e60dd472241a381d20cf4879811c8093063c03581a30092117c5aa404991de01ac445807d097203bc0328e850b42012435e8101008e392c0d781ab16ca21245394049806a1b5402441a381d203bc035813516a9063e07d80e901de15840328e0b0abe11ac5ee871317bd049e0d181058ac22d92077c06b00fa120407d818f0c4a3a943418dff1d62338c483407d81de28dc0fb807c81df01f42b080ef03c226b2077c10501e6360c077410580fa15843218157022228e46158e2f135d03be035807d0ac22d944588b6280fb01ac03e8b6b00d627fc0778b6880fb01f451b8c2f185a03be175805280fb04140d2807d01dd0416274810501df291407787bb186e15ec620410589d203bc0e0405985ba0162077c55b02c604140798c410a1e01b40774105906a302a035c06b020a13a40d280071a4a03ca087c1fb1a4901ae0358127039901ae093810f0576000c01b85610abe02cc03589ad133e26c436989ae80d701ac26d803701d207c40d38065035e37fc3cf8e3e83e300dc7c784210846275c88a8e8706ee4472035c4db006e01ac49b80651d0d02ce15d88df016603e2093c10f006e000c240844d0576158409389af1322358449b412781f601940c78dfe820b041401e81ac820b041461b800d148a049a082c10502c61264557412583664b3a082caaf147e04940068c370b0606cc14286eb0dca1a4497a8c4103e251bc08287ba824b29142ad9015186d00be0178c40821f049408784f10a822c42087c125021e06b661b813183a600da092c125021e0034522803d024f2abc0fa90ba824b001c07984e9034a00f4a4c800d12862c3c53093890ced043e0018125090200dc226812714522f342b0810f06863012093c003024a11340938131126e15841b589af03660542098c127000600dc2268130834706bc19641318ac204c2093c003024a120401b844d14362bcc4c88259024d04c607683f721de4b5437686010e7a3eca092c037000611340d681a3026203cc0ab8125040f15844d7412581e6055c09281e38ac22c42092c0f302ae04942b08a38835b00dc6018a291c5e267a0d1c1a3035a078c07481f78ac222c451c41e38ac2078645889ae835b00dc2638003089a0a1c3768765240d068e01b8003089a04c651b8b0f135a03a4093cee902121bb43588126823b158460240d586fe00da01ac207023a327c06a85f10bda00d464980372966323c1b981ad1935047606a8131034600d43348dbc806b035401a863504d613e408e41a38262035401a85ed0be207840d181ad1b0d068e09881a303c300d431a811c834717c42f785ed006e2d4c06580d50262078c27c84da826300dc06a84c10bde17b42f8834b034607841c0837716a6370c27c8da30262024a0f0c0370bde17c41a581a301aa17b40fb81ad89f2120a06ac5ef0be206b401b8cfd01aa0d2c0d1c1a307060df46dc40d581aa33f40d681e1040e078e40481e31ab5035667e8037006a17bc2f88d87069603520d6c5ed0be206b4103c5ed0be226620f0c1e1006a18d42e185ed0be200240d680370bda17c4244856883ef36e46dd837b191d078631b844d0a0e17b42f88e6a81ab00d464283831af9014619291be806b014406a85ef0bda17c401a81bb18f60e4454881ad8912327a028c5c103c247342f785ed0be200d40dd81ad06961b1c1c8804d00a1078601b85ef0be217040f0834b194507862e080370bde17c41bd868a81ab17bc0ff81bb03fe03542e081e10bde17b42db85630ba217346368c7b072207dc2ac82510b8e1c220fbcc9b239a323464b839f191d078601b85ef0be206b46628381197d06b62f785ed0ac606b469d81f70aaa07846ab41f7806e17bc2f886d6835b00dc2f685f106f60e041c281ad0912371a0d6c5ed0be252d206accfd03fe06b41278f8901aa00dc6988d9f08d232220d6c5ef0be20d2c0d685ef0bda17c404292bb00a506b669a82071ad903562f785ed0376035201bc215006e)))) (q (q (ReplayFast.packedGroup 6 0xee409681d48047008c039802d00a1008e44d806f1896001c0118c1a805b00b41808c6316c2306c4f785ff0c9900b60398007027a190c025803500ee00b201ac0070096306c1fd8ac100de00d45ba891918be01e45938ea30dd1012e625804b00de001c6258dd71bca2fd201ac07b1d7e23d401a809f149500d603d8034813f2b040a9810c80f7317c0588b270206306c01b809f00f61a3c0f6874f06c604740cf8027005606841fa8407024e312c0b184570a1e50543a286fd09824e34165409f80c2183c25c8163000e312c2878e9680f701ec2d5856280f7246493b809f149609dc1698589046601ec08184a3000e04bc9ab409f84ee064a03bca4b1bca306c1fd89ef232e317a039c9c7149636940034063993200da016c02d00a305e45ba402d98c62fd400384a706020144016819518c5014631480fd15823f5c62f404b9d7e12bc0a987ba806b2b0448c88f51836271c0ba891b1be22c9c9768607021200d4307887d02c500d674d865b061a3f52016cebf09662dd416e8b270c220b6c32d858d0dee317c47a881102c5008e22d8814802744548878495203900060d1814100460004922832b04a900062b0801323fe39d427b8023005a05dc8ff8003000218a416c814c805b398c48d4013805a4b4c8d3829b05ea008c0098001006e158401a83e7014d00d67318842805b195c2da8160804700dc00991a70006182415e8baf0abe3dfc4fb802520ce17041f891ff015a008c94a818e80273394000c01325a61a3400040138b6a00060098001005a0c94330888d25a500b62ae89f680270004009804b0049004e00984f902b9004e00989f70aba000400989f7076a0142009c481006e15841a581668003000413c80010c12004c2e085610abe3dfc4348e631282009608c8036802700043048481002612ec27984ff0cba3dfc31d863f00e6094c3048629141604d401280350469009601b856b02cd004e0098609030e00b418482d71d49004e01b848100c6004c01291bf069a059c27c85b925a5018e3048062805b18a42c4803e800301dc0b2802d0c1208b4000818b0e3a120497381ac80030fc42c4809f02ca0004016822d005e069c01b8dcf0231027e240809f02ca08b430481ad8c5200d20d3c037076a182431481190a9e15242aa91ff04be175401c416582ca068e01b84810c1215841a5855f128214140b341958c5203f20b2c62901fa05920c7c1b7176e096c5428a6906ea0d420b2c00319d100b631d907a800308b40b084d709ee1824000809f0c5207f401a8c79005a1cc20b0c10b25a503de07b855f006605842ba8b5882c3158407bcb5f12da03dc0b28b5881ef063c0b08617007703dc01d418f8ab61fac30b804f12f203b44f8918082cb2d747e0805282c327f401b8ee101d207ec7d74035806a05920abc0350cc5034e01a80d2829b00d48f34143806a215209ac0351595031e01a80c6824f00d4136411d806a3ed2088c0350485041601a8552820700d446d401b806a006a07ec03506a903ce01a82a481df00d464340eb806a065206bc035102502fe01a8cc6815f00d406b40a9806a1ec204bc0352385025601a8d5e811b00d46374049806a469201fc0350c8100e601a85ea805f00d4a504007800e158401f802f16ca00bc01f896f006e019401c8ad5000e040c2af8b66807f02a401f8035000e055c02480390006023424284bd25da00dc2b088db03c604740328aa9037604240d58e12807f023401b8095007e074c6154095815e02fc003800301e600dc1f484af012a0b6c04684850072012404b8d9b0af20c5205fc11d000d02be01b83e90152001c001844d0682050a054c08d000e000c2268037135a00fc4d78157035e4fa46ef8761240d02360bc80488107235401b4039800e158400380390006113401b8131011a0a14376873d01063da45ee4083806a012401c800711d603f407980830a6e0c4415d82d5097a1de48f38c2b09b645040e79130811b001c01c8049062206940d58aa915a6058410f4083800e00fc01b855f03a630ca01cc02f006e001c4b7808d16c611c401c8127009d00e601b802f12de02345b18471010600e402484bd005e00dc4b7806516ce001c5aa835b0c4a3a9c050c36d248a2efa046c02f006e25bc032803916ce001c046848116aa117c1ad8ea70d3a501c45c408d800e00bc01b896f009e11ac0934083805e00dc4b7806500722d9c003808316c620640278b5501da0d6c6ff90f906da39fa041c02f006e25bc0328007010603cc0ab81048107138c321937d09b63a1a01cc55f000d00be01781af28d200e203ec471006d00e600380f302ae00be0038561180a00d401c8007009200bc5548c350afa26bc03e848106aa00dc22f86d480fb2f746fd92d6807300bc0038049007200fc5548037023a01f40798de50abe01746d18c3307d20d6c1c3407d805e00e40038835023900fe2b0800680732a9c0218c2a805f001c2b08b4f1869001e024802f007203cc08880a101ee379403e80070bee020c4758b111552014c5d787a30f521e843d292210ef61d041088c350f36143c7a2805f0dd2135c4d78c05098202b41ad877f15020d7c1fe80af0a8a077c2c9949d050a06c401f4083800e00e4088802f0bee186c3d1876b1055001e024803901e600bc0508de5000e020ca428aaa800f012401c80f3005e) (q (ReplayFast.packedGroup 6 0x1c1fc8106802b00240078561000e10246d1803701260ecc3dd84512511003e00c8043002a032c00c8043002a00b40818009001e142c0728915239e1dcc25786ef0569010e01e800900863794007804b11620202025c043001e00b43948102803f012c00f802d020600f402f80431bca003c394804e80bf0064025801f005a040c03180150932003a00fc03d006a00643088baf002a1d6c00f843c809700f42b0804b05ae10ec02f820b0031017e01e804b1bca18a401b805f0682013c3a184a300c2475c07b40619cf21cfa02fc03d0096379402780070ac200245b68dd712e5012e2b080190166012c03082db03a201b40e8805e80db29dc1db8b7280c30064059804b0ac240bc2c6806114ee02745b940618032158405981d10096017e36c92ce8097158401681d116e229e42c1806b0a4d00f600c803d005a00540254057801213648e380a50115012e2b1800901f20602020c003030100f600c80b100120602010c6d914f604945bc401f803e003c010805e803300f400c860900123b247738230807b038400c402f82ce0092010c1b3050a1bac372878325ea082200cc02d001200bc2c38fdd005e010c01b8009005a0064025833f0082368c081801f0a1e00f402b806d0042181436481470a860634134826510fa164445f403d801200b401780430032012c01b803d003d012e030810300ee072c4a080db090639ac8544041805e010c01b80090032007c0d5806d00e600f64878006805f003c0d7800f0b0200b49678102805b001c43a855b006e1304004855f001e007c01788470ed21dc48fa872d005a0fa4125402f80d6003a004c0070002003400780090b1a167c081801f07264dfc3c0876d105600da004c001003e0024000802f194a3dfc0038001001a003c01b8341072606ec07290651a52338c3b8906b0e5a092c1bd8e468013000401e80090cb500f6000802f8c1e06e2004c00904e200d493880a88013002401a82c68013010c01a8009001e00bc0c180a7017a007c8ec81a502e100be0178035001237943e3402f801200d43e3800f0b1200d4017803d00120bd42e1801f0096169402081a5049a0602020c50d02f500f617c82f70b4e170a01dc589088500be00480351505002601a84e501fa00241f8817c8013162401a84e501fa00346e985c304c2169432b812124de1a14085802f017200dc00488d50d2e010201ac03b006a09dc01e8589010a0d2c0af86b7012d00ee01a803700de1234735803b018203ec0328e0a80770b4c2c480351cd6123436a803f00de00dc01e8df5010a019474e4035806a00ec05884db019e00dc037848b00b6019475c403b85a609dc2c48f59262e07ca01ac2d3006a3d6498b85c4806b09dc01e85890b8a00d42e182610ac6167c17f40358b8a00d44ef924907e500d601e8fa110ea158a016ccf9013d008e00f9409001d007e01a800f003e00b403d803b0b0201e416f917b000d003e00780228043003c010406f801e01ba081c00f02c50396007839081b7003c7754085801e0212067c00f03dd032e0078ebe8183003c6c840b9801e295a056c00f26c1029e0078a44813f003c609407b801e2dfa03cc00f184901de0078afc80e7003c54b406d801e2ae2031c00f14f9017e007886280af003c5904053801e30a2028c00f18b100ee0078c6a805b003c01d803d00a2294c0bc802d100a31545fe937311360772028c057000d00ee003800f159200d401181b3050a1bbc75f803b1ff2294a01dc179001e2b2401a802303663afc8a48c54806b00d400f816a806b003c0378a5301d20a1c3768765003e31ac0068c55209e309200fc00f00a600ec5bf8035007a007a01ac00f006a017c0288c5480bf00340294057801e36940374053801e033c011803514a6012c14286eb0dca1dbc97a924702c61bdc16d82cd025e001a025c00f113500ee007803b0096003462a404b801e00d4025805181ca2ff2025c06d0077003c01d8c55001e001c61283fb0182003c01a8a53000e12ac09787b309364bd4260886f059a1cbc597403b8076003c01a8a5309622cbc44d8d8a8077003c01a8a5300760b6c44d87b68077003c612803514a647ec260889b1e8e001a01ac00f00a6315401d8b7f009601440c8803500460b6c80a86f71592058c6f2811317fa309405c834480a3003c01d8b7f0402015c021805080af003c025803b16fe008c80a8ac9113606f2028ccbb1591012e0078053009500ee007803b00ae01445fe403b801e00ec5fe8057801e014c62a84af00de4b54612403b801e4e04564805318aa12bc01d89090045014e006800f032a2b2401181b3050a1bbc00384a91f51012e2578c54806b003c01a804b1bca30940038bfd0986018a025c00f002a3afa01ac00f037a1eec56480150366008a007c11f001e00d4025805f0ce230742fc86190f462934a538c608097043c01ac04b02f219c4007803504ae2dbc0d4404d98c22b0c5a78b768097012c06d800f009a014c25787a30ce2015c8ed8b7280af014c3d1878716de095a025c0db001e19c462693330f461e8433e917f009a015c0258b6c80af003c3388c4d0bea0e6c666400f801e032c0918de500a61e9400392a1287101460168804809743449138491000d00d6003815900a500b62728301061a070c04c8317071e1c6402b81ff06d208fc97792eb0732) (ReplayFast.packedGroup 6 0x1de0348dd48007000c03b402180060082026c0030099021e00180868223000c541410f800609ba086c0031665026e001809a801b0544006410b80061f1a084c8190019041e3e4800c820b000c333410380060bea080c743001903ee45c800c81f31d7c00640f78006178a07ac00312cd0016001800481e3000c56840efa34e0032075c003206d03a6001944881cb000c97940a9800602a2071c62300190386310800c81b7183400640d78c160032069c00316e503460018b78809f000c02740cf80060bf2066c00302f9032e00181808193000c4b940c3800625da060c00312e902fe312800c817b189c00640bb800629da05cc00316ed02be240800c8143000c07b405980060be2018c00d0006009c0eb82fb28bd005600a912900b200c488c40599d0601a400a912900ba4914888403180c23a0a00ac00d0ac2016488880310142005202cc00d050200c603480bd010600340018069017a44642408409015e3e2c22680a1083e18847418031030204f405f802f137625d405c9023019a03c434c86a1022e02ec7f3816911da04cc02c40bb800606049ca8b33206e367405d40bf800606049ca813d166640dc7c58031081202846ce89a10172408c06680f10d321a840688fe7017702ec724801b21b60b5c0cb81e520ad02e66ce814f007e15e422040af801a367405080af222202e42b080148173003405c86211b3a106c05e855d0aaa03ac3f140bd801a1204050869d13ee4fa489540b99b3a020c057d0bf0d2e00343108529015d02ce025807d0101028602b8e82812b0a2c375888100ae07aa011c805004501ae0068561189a01ac0068561189a2b642af8c528127012c749405580820282016c9cf006a00ca014c0030275005e00182bc8003003404a80810ac20004049802d03ce00a400b86388053000c0278029001a06bc02a8150812f0034037862520b5025600184e30301024e2368047005a03a46f681af00ab00d402b91fd051500b625b802d00a901ee036825a80ab0614006402d931e06bc07485811ab100a699393ec802f000c02780139c0e0d9c3854003801a000c312800d0026000c00b802d0909005e009802901f601a402a8dff1f16005c92294071f0a017c7c54055801a000c28280c5005205fa01dc371010500a60068013000605e424240179bfe018c7c34013801a000c31280170052004c485401780aa003401482d30ac2162413b801700750156034800d000601542728561037618842e0800d000600a420c8013028a29c406388f880ab015400680290006157c2b081bb09ca107c20c862101ae23e42de809480ab0034014855f248a01542b081bb00ce01ea02ac00d0abe00a400180b30c1a13942118419002605142b08a71018e01542f390070acd015600685970376183427280bf24aa01540034029801a001c2af80030c4a004c0a2800f09b6025c04191cd06da00a409c8092812f00340a280131901015604b913f01ba1314a3d4013801a000c31284e51b3616ec0068003097a18942af80b901061a741b680071326020c8e6814b0026015205cc00d097a0b5400180b903d2338205cc00d0c5e000c20c86250abe16f40718189003223e2058c36d010502b60768e290251029e2ae800c814b39ec883806100ba440492290fe813f0a04006406fa0e241f40308e4c80d3157c0064065884e10ac857806500d2011c122863f0c76170409f4069801a10ac85780690c1600940cc836c80d3109c318802500d2041408840698856109c03290af0c62179c03440658082230202dd15d22ca018475a4041801a12f425c8040808f15840064023804618cc0238045801a12e40a280010902157c2b0840b18f2401c2ed85e9103603bc0aa804524aa37043e7948d02f9011e00684b9090210bc08086bd004a23bc93f82b7008e176c2af81550b823704116918d0f9d008e0068561001a120425c8f590bc2102a006c00d00450146742911300ca446a006c55b000e027c0078563001a136c028806f00b6015c75c409f822a158a02ac14b00aa001a04bce3f1f7a046c7ad409380aa004e009805f15e9023e01984cb159d01ce0398e7d00c64432039c07300be39fa045c03d1cfd0216388830680f335a4372407798c22afc9978b7280ab01dc8904015802a1172016c085005a05e403c800d0182000c02a81bb122603041a5806b02d902160bc8079018207a4001407ba0a638fc031905680f30514006802280ef44ac24a902280a70e5c3c74051815a01442618052806f0e2c01b407386e600da036c379006d01961bb803680c70dec01b406186fa00da02fc381006d01761c1803680af019401b404b88d600da021c375006d00f61c28036806b117c01b402f86b600da016c08f0069005e00b80f48033006443d401f80ba2fda00cc25d01a5005628e8452801f006400a800f0ac24a8200cc00f007a37942b0834b005a002400c89f7090a009200cc01f0602002454140158032003c01b8561003e00f401680090c5200540178081100a51ec15a86eb0ede010c55989b904ce01941014043922a2ad406189ba805f00540078561007a0024314802f0e863794251854b036900be0078561008600dc016802f248a452403381ab033a11c40328abd06b60322017c00f006e00b44fb802f001e16ec2da805725a5010e2a584a5000d005601b801508c6))) (q (ReplayFast.packedGroup 6 0x13c023800f019202e407685fd0006013c00380d307f20a1c2878cca8003000c2ba800f008e004c0008da3000a007c626846700123072002c0030bfa0084002808100fa08ec0034005804238a400840018006004c023800f000200142ba80151226293401082df00f20a1a00ac003000e03f401386d50096007c5668bf28027011c00785751392271456680068003000c009800f008e04f4000857500162722009c003027a00044118021002317f43e282df0c95002e0258057015900160018575000a003c0238ac31392007c05c80dd01da099c04a4005808e002c2ba800505be00842fe801d0c96099c3e28e29129d002e02385750176008404e80d2800b00140018575008e05ba002c003009e00842fe848e8007003c00280270082000c21384292686005a001c005018a03342f0801101b600142f48143001603f42f0801101b600142f48143001603e4003868d00d2009c02080470b6a02340dd815b002a00cc0ce80190006004a00cce4f20e6018483f4015808e005403380dd006a132c8018e0f01bd005602381bb00de132c009c1310099002e00380050d1a008c065802501ee011c40281bb28f6025a002c007000a004c0088019097a01a4013800b00aa10a400d840524aa138408783e107b2044c3e78ff1002a00a416f80c100ae00d42b6402985be034200ac02f0042458c8af803d1d5500160098029002201a4011806b015e3fbc005805501f2138448f810f07c20f643e781c51fe2005463389d300ae001200ac0af002a00b44e780570ad90056301802f0a1e15143bb923119f1004e00c84bd00d202840198025015e3fbc0058055002a138448f833d021e17840898013184e2b645a7809b17822a92012c023004a01aa014c023098203ec03580f7004b028460884a90afa05ca011c4e300d203ac08584df06de009c00380230226016c012801b011e0cf456c80470135008e2718110801701a402a801700150086001801080270b7c0504005805e00d475340038006163c00280130042011c0dd80571c76008a010c0470026163c002853700460b7c010402380ae06ec0138abf0356306401a8e4a8027163c00280c3265e254a002c58f03fe001402389c5001a22c44de4005808e008c001858f004e015c0098e93000a290ca148e41035e00ac069402380ae008c0e2804700ae163c16f807f035e034a011c0270b1e008c29f802f1cbe1ad403e80430052395c02088d91822040402240238006009c29b858d004604ac34e8ea68047009c2c7853700fa00d4014805511b2304435c80228053012c16f804e8027015c0138031002633540148e93016603f40008a22806314dc02a8e8d002714fc72a40038c86163c29b80470062000c00980208063011c2c780270bfa16342c480310186034c02b850b035e01fc14282050a7e1bac37282630ede1c8c33585c30a460fd41f2833d00ca03a401b4031808e0b6c0158575138900ae023869b28d206bc5248b8301ce03b41e68bf28053015c049400585420012013c0bf0009005e0238016803703ec07b805a8033032c01480fa802f1074020840b02b6052c00380170d1a014c08885bb0091005e20e80410816056c9a8833126a60adc63c80690032024400b85bd007d006600280e3033629d404c8038802f31e494f807a802b141c91d800a8023005c002400b800a02fc0124005801e002c0238005021200541a58010802b01a4272836f06da0a7400a80f300310046008800b0a0a020a00ac06909ca00541b74019800a036c0878018801701a4005401980360aba00ac0050156043c083400b80160394008400b800a004424280db09ca04340058027005609fc1b6856701061064063400b83ae002c002803124a9002e081800580d20012004ce21064202b439f81e50109001600280470012002c0dd83250b124c8c00a80190106420c2e14019801e001450e8d430b6a033c02e4015808e4c8c2e080b0801700140238009020a23e2004c1db03b202ac50e802b18f200ea002c0110a0a005400580690012016492280051cfe021c73d40058012016402b8063000a4402005c011002a01cc004805909ca02bc0708157026a0db405580a70aaa02a400580ff01e2001402b8e7c8023004402f85c100d2501c0518019008e06ec028834b18f204540ec827c8033004402f85c1017a176c03494070146011c0dd80512472006202fc0690115017600580ff013e03d2008c0690022017c00a940700a2011c2e085890b6a02f40368edb0bb60fbc06c834b18f2022447c401180ba028c03b8fe9008e01a42c48011026e251450b8cd700a1017605180a50555014602e8050814b035c05e40a381b602f204fc00b016e02d429f90e880db01b40238069017a017c2ed80db002a16eca03805d1fba027c63c8041118206fc47c40198142139407788f91fe2006415580a3014a297c1708aa480db01a403685c10117017c00a406d817a036c55d8d452115017e02f806d248a022c88d405f80be035401e8e7c80bf444c02f8e8480db01b40318e84822b01043ae405d822a39fc02e910c822b010c0308e7c8207040c1574113822a044c01e806d1d190456748913900c24512089ce9300c644ea02dc05b02263aa40368eb8822700f4031916081ef130c265806a80f703dc03d8bb681ef052412d80611bf903c6078807501ed) (q (ReplayFast.packedGroup 1 0x12cc1564009800e01d402580ed050e4c1c37586ed0c561dbc39e84130b9206bc29240078002002c4e140038006368a002c00317e1000600185750002) (ReplayFast.packedGroup 0 0x11c0348001000604c40024003800e01d400481af0016003400180708017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39422 : (runProg 6 (evenMask 217) (s39422,get4 s39422 0) p39422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h100 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s39422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u76 76),Z7283,(R u1 Z4 1)⟩,⟨Z1077,Z4985,Z1077,Z1077⟩,⟨(R u57 Z2102 57),Z5788,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3031 57),(R Z6739 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z268,(R Z4354 u117 117),(R Z7568 u28 28),Z268⟩,⟨(R u121 Z1277 121),(R (R Z5249 u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,(R Z5980 u68 68),Z2280,Z2280⟩,⟨Z3359,(R (R Z6842 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4651,(R Z7734 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1606,(R (R Z5473 u107 107) u109 109),Z1606,Z1606⟩,⟨(R u80 Z2493 80),Z6210,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3595,Z6953,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R (R Z4841 u76 76) u100 100) u109 109),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1831,(R Z5649 u117 117),Z1831,Z1831⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6510,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3805,Z7123,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4084,(R Z7356 u28 28),(R u65 Z28 65)⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨Z2175,(R Z5809 u107 107),Z2175,Z2175⟩,⟨(R u116 Z3105 116),(R Z6757 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4490 u100 100),Z7605,(R u71 Z322 71)⟩,⟨Z1375,(R (R Z5281 u107 107) u117 117),Z1375,Z1375⟩,⟨(R Z2321 u61 61),(R Z6016 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3422,(R Z6862 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z561,Z4704,(R Z7754 u28 28),Z561⟩,⟨(R u1 Z1668 1),Z5492,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6272,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3653,(R Z6992 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4869 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1926 38),(R (R Z5679 u100 100) u107 107),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u120 Z2857 120),(R Z6558 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3858,Z7155,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R Z7502 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5035 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2208,(R (R Z5833 u109 109) u117 117),Z2208,Z2208⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6797 u68 68),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4576 u117 117),(R Z7648 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5301,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3458,Z6887,Z3458,Z3458⟩⟩,⟨⟨Z661,(R Z4750 u76 76),Z7784,Z661⟩,⟨(R u38 Z1724 38),(R (R Z5594 u100 100) u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2634 u52 52),Z6400,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z7041,Z3716,Z3716⟩⟩,⟨⟨(R Z915 u90 90),(R Z4888 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6632,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3880,Z7210,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4240 u117 117),Z7535,(R u20 Z158 20)⟩,⟨(R u71 Z1175 71),(R Z5214 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R Z5859 u117 117),Z2252,Z2252⟩,⟨Z3317,(R Z6815 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R Z4619 u107 107),(R Z7696 u28 28),(R u65 Z430 65)⟩,⟨Z1560,(R (R Z5445 u100 100) u107 107),Z1560,Z1560⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),Z6148,(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,⟨Z3534,Z6906,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z693 80),(R Z4807 u76 76),Z7827,(R u80 Z693 80)⟩,⟨Z1787,(R Z5624 u107 107),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6446,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3759,Z7088,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z973 20),Z4930,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2023 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6713 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7244,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4035 u76 76) u117 117),Z7314,(R u1 Z15 1)⟩,⟨Z1086,(R (R Z4993 u100 100) u107 107),Z1086,Z1086⟩,⟨Z2136,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2136,Z2136⟩,⟨(R u121 Z3045 121),(R Z6743 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4439 u109 109),Z7582,(R Z296 u102 102)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5253 u100 100),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5990 u28 28) u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3378,(R (R Z6847 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z503,(R Z4660 u117 117),(R Z7738 u28 28),Z503⟩,⟨(R u80 Z1635 80),(R (R Z5477 u107 107) u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2507,Z6224,Z2507,Z2507⟩,⟨Z3614,Z6967,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1842 u52 52),(R Z5665 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6524,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3821,(R Z7131 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4091 u109 109),Z7364,(R u65 Z32 65)⟩,⟨Z1119,(R (R Z5021 u107 107) u109 109),Z1119,Z1119⟩,⟨Z2185,(R Z5816 u107 107),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6761 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4500 u100 100) u117 117),Z7614,(R u71 Z329 71)⟩,⟨Z1385,(R Z5286 u109 109),Z1385,Z1385⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6030,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3428,(R Z6866 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4716 u117 117),(R Z7759 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1678 1),Z5498,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2589 116),Z6292,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3674,(R Z6996 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4874 u76 76) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1931 38),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2868,Z6572,Z2868,Z2868⟩,⟨Z3862,Z7167,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4218 u107 107),Z7515,(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5043 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,(R Z5839 u117 117),Z2213,Z2213⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6801 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4592 u107 107) u109 109),Z7661,Z387⟩,⟨(R u29 Z1461 29),(R Z5308 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2408,Z6092,Z2408,Z2408⟩,⟨Z3505,(R Z6891 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4774 u76 76),Z7793,(R (R Z678 u16 16) u30 30)⟩,⟨Z1758,Z5610,Z1758,Z1758⟩,⟨(R u116 Z2642 116),(R Z6412 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3729,Z7046,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z922 20),(R Z4893 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1995 7),(R (R Z5704 u100 100) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6642,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,Z7219,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z194,(R Z4322 u100 100),Z7543,Z194⟩,⟨(R u20 Z1194 20),(R Z5218 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2256,Z5868,Z2256,Z2256⟩,⟨Z3322,(R Z6822 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z452 26),(R Z4627 u109 109),Z7706,(R u26 Z452 26)⟩,⟨(R u29 Z1568 29),(R Z5449 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2475 u64 64),Z6180,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3566,Z6918,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4826 u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5628 u109 109) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2731,(R Z6456 u28 28),Z2731,Z2731⟩,⟨Z3775,Z7096,Z3775,Z3775⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4954 u100 100),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u38 Z2041 38),Z5769,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2963 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4012 u76 76),(R Z7253 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,Z7326,(R u65 Z19 65)⟩,⟨Z1103,(R Z4997 u100 100),Z1103,Z1103⟩,⟨(R Z2159 u58 58),(R (R Z5798 u107 107) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3057 121),(R Z6748 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4451,(R Z7590 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5268 u107 107),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2299,(R Z6000 u68 68),Z2299,Z2299⟩,⟨Z3385,(R Z6851 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4671,(R Z7743 u28 28),(R (R Z540 u76 76) u79 79)⟩,⟨Z1643,(R Z5482 u109 109),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z6976,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4860 u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1876 38),(R Z5670 u100 100),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2837,(R Z6538 u28 28),Z2837,Z2837⟩,⟨Z3830,Z7139,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,Z7383,(R u1 Z37 1)⟩,⟨Z1125,(R (R Z5025 u107 107) u117 117),Z1125,Z1125⟩,⟨Z2194,(R Z5822 u109 109),Z2194,Z2194⟩,⟨(R u126 Z3198 126),(R Z6771 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4554 u107 107),Z7623,(R u7 Z335 7)⟩,⟨Z1389,(R Z5291 u109 109),Z1389,Z1389⟩,⟨(R u62 Z2364 62),Z6048,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3437,(R Z6871 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4739 u76 76) u100 100),(R Z7767 u28 28),(R u29 Z615 29)⟩,⟨(R u65 Z1695 65),(R Z5505 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2599 116),(R Z6362 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3691,Z7003,Z3691,Z3691⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z4878 u76 76) u109 109),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1946 38),(R Z5688 u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 Z2907 120),Z6584,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3868,Z7179,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4224 u109 109),(R Z7523 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5050,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨Z3254,(R Z6807 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z398 1),(R Z4599 u107 107),Z7684,(R u1 Z398 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5433,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2425,Z6116,Z2425,Z2425⟩,⟨Z3512,Z6895,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z682 80),(R Z4779 u76 76),Z7808,(R u80 Z682 80)⟩,⟨(R Z1762 u100 100),Z5615,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2646 116),Z6424,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,Z7055,Z3737,Z3737⟩⟩,⟨⟨Z958,(R (R Z4899 u76 76) u117 117),Z958,Z958⟩,⟨(R u71 Z2010 71),(R Z5755 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3955,Z7223,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4336 u107 107),Z7549,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5238 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2260,(R Z5958 u68 68),Z2260,Z2260⟩,⟨Z3333,(R Z6831 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z462,(R (R Z4636 u109 109) u117 117),Z7714,Z462⟩,⟨Z1586,(R Z5464 u107 107),Z1586,Z1586⟩,⟨(R (R Z2480 u16 16) u64 64),Z6190,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3572,Z6923,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R Z4831 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z5638,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2741 u61 61),Z6472,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3782,Z7102,Z3782,Z3782⟩⟩,⟨⟨(R u29 Z1032 29),Z4959,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u120 Z2076 120),Z5774,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6726 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4018 u76 76) u109 109),Z7262,(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u100 100),Z7337,(R u65 Z23 65)⟩,⟨Z1108,(R Z5012 u107 107),Z1108,Z1108⟩,⟨Z2164,(R (R Z5803 u107 107) u117 117),Z2164,Z2164⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6753 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4480 u100 100) u107 107),(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨Z1369,Z5276,Z1369,Z1369⟩,⟨(R Z2316 u61 61),(R Z6008 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3412,(R Z6857 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4688,(R Z7749 u28 28),(R (R Z545 u79 79) u107 107)⟩,⟨(R Z1654 u128 128),(R Z5487 u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z6982 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4864 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5674 u100 100) u107 107),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R Z2848 u56 56),(R Z6548 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3839,Z7147,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨Z1129,(R Z5030 u109 109),Z1129,Z1129⟩,⟨Z2202,(R Z5827 u109 109),Z2202,Z2202⟩,⟨(R u126 Z3206 126),(R Z6775 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4564,Z7637,(R u7 Z341 7)⟩,⟨Z1393,Z5296,Z1393,Z1393⟩,⟨(R u126 Z2386 126),(R Z6062 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,(R Z6878 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4745 u76 76),Z7777,(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5590 u100 100) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,Z6380,Z2626,Z2626⟩,⟨Z3710,Z7026,Z3710,Z3710⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4883 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R Z5693 u100 100),Z1977,Z1977⟩,⟨(R u120 Z2914 120),Z6602,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3876,Z7203,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4234,(R Z7527 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,Z5852,Z2248,Z2248⟩,⟨(R Z3258 u128 128),(R Z6811 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4608 u107 107) u117 117),(R Z7691 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5438,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),(R Z6130 u28 28),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4801 u76 76) u100 100),Z7819,(R u80 Z689 80)⟩,⟨Z1768,(R Z5619 u107 107),Z1768,Z1768⟩,⟨Z2665,Z6432,Z2665,Z2665⟩,⟨Z3754,Z7084,Z3754,Z3754⟩⟩,⟨⟨(R Z967 u84 84),(R Z4925 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5760 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6674,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3983 u76 76),Z7234,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4344,Z7556,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),Z5242,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2264,(R Z5968 u68 68),Z2264,Z2264⟩,⟨Z3351,(R Z6835 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z488 u76 76),(R Z4646 u109 109),Z7722,(R Z488 u76 76)⟩,⟨(R (R Z1602 u79 79) u93 93),Z5468,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2485,Z6200,Z2485,Z2485⟩,⟨Z3589,Z6946,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z800 80),(R Z4836 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1823,(R Z5643 u117 117),Z1823,Z1823⟩,⟨Z2772,(R Z6496 u28 28),Z2772,Z2772⟩,⟨Z3787,Z7114,Z3787,Z3787⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z4964,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5779 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z6735 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4023 u76 76),Z7272,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u76 76),Z7287,(R u1 Z12 1)⟩,⟨Z1079,Z4986,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R (R Z5789 u107 107) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),(R Z6740 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R Z4356 u117 117),Z7572,Z287⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5250 u100 100) u109 109),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5984 u68 68),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3372,(R (R Z6843 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z493,Z4654,(R Z7735 u28 28),Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5474 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2495 80),Z6212,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3596,Z6955,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4842 u76 76) u100 100),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1833,Z5652,Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z6512,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,Z7124,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4086 u107 107),(R Z7357 u28 28),(R u65 Z29 65)⟩,⟨Z1115,(R Z5017 u117 117),Z1115,Z1115⟩,⟨Z2177,(R Z5810 u107 107),Z2177,Z2177⟩,⟨(R u116 Z3106 116),(R Z6758 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4494 u100 100),Z7607,(R u71 Z325 71)⟩,⟨Z1376,(R Z5283 u107 107),Z1376,Z1376⟩,⟨Z2348,(R Z6018 u68 68),Z2348,Z2348⟩,⟨Z3424,(R Z6863 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4706,(R Z7755 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u1 Z1669 1),Z5494,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6276,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,(R Z6993 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z859,(R (R Z4870 u76 76) u107 107),Z859,Z859⟩,⟨(R u38 Z1927 38),(R (R Z5680 u100 100) u109 109),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2858 120),(R Z6560 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3859,Z7158,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4206 u100 100),Z7506,(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z5036,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,(R (R Z5834 u109 109) u117 117),Z2209,Z2209⟩,⟨Z3211,(R Z6798 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4587,(R Z7649 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5302,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4769 u76 76),Z7786,(R (R Z675 u16 16) u30 30)⟩,⟨Z1726,(R Z5596 u100 100),Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z6404,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3719,Z7042,Z3719,Z3719⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4889 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5700 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6634,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3881,Z7211,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4248,Z7539,(R u20 Z160 20)⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨Z2253,Z5862,Z2253,Z2253⟩,⟨Z3319,(R Z6818 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4620 u107 107),Z7699,(R u65 Z431 65)⟩,⟨(R u29 Z1564 29),(R (R Z5446 u100 100) u109 109),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2454,Z6160,Z2454,Z2454⟩,⟨Z3550,Z6909,Z3550,Z3550⟩⟩,⟨⟨Z695,(R Z4808 u76 76),Z7829,Z695⟩,⟨Z1788,(R Z5625 u109 109),Z1788,Z1788⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6448,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3760,Z7089,Z3760,Z3760⟩⟩,⟨⟨(R u20 Z976 20),Z4931,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2024,(R Z5766 u109 109),Z2024,Z2024⟩,⟨(R u121 Z2960 121),(R Z6717 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7250 u28 28),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u76 76),Z7316,(R u1 Z16 1)⟩,⟨Z1088,(R (R Z4994 u100 100) u109 109),Z1088,Z1088⟩,⟨Z2149,(R (R Z5794 u107 107) u109 109),Z2149,Z2149⟩,⟨(R u121 Z3046 121),(R Z6744 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4440 u109 109),Z7584,(R Z297 u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5254 u100 100) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5992 u28 28) u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3380,(R Z6848 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z514,Z4666,(R Z7740 u28 28),Z514⟩,⟨Z1637,(R Z5479 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z6972 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4847 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1843 u52 52),(R Z5666 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2816 126),Z6532,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3823,(R Z7132 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u109 109),Z7367,(R u65 Z33 65)⟩,⟨Z1121,(R Z5022 u107 107),Z1121,Z1121⟩,⟨Z2186,(R Z5817 u109 109),Z2186,Z2186⟩,⟨(R u62 Z3191 62),(R Z6766 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4506 u100 100),Z7618,(R u71 Z332 71)⟩,⟨Z1386,(R Z5287 u109 109),Z1386,Z1386⟩,⟨(R u62 Z2358 62),Z6032,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,(R Z6868 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4718 u117 117),(R Z7760 u28 28),Z599⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z6352,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3675,(R Z6997 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z4875 u76 76) u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1936 38),(R (R Z5685 u100 100) u109 109),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2869,Z6576,Z2869,Z2869⟩,⟨Z3863,Z7174,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4219 u107 107),Z7516,(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5045,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,Z5841,Z2214,Z2214⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6802 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4594 u107 107),Z7673,(R u1 Z389 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5309 u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2413,Z6100,Z2413,Z2413⟩,⟨Z3508,Z6892,Z3508,Z3508⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4775 u76 76) u107 107),Z7798,(R u80 Z679 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5611,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2643 116),Z6416,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3732,Z7047,Z3732,Z3732⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4894 u76 76) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),(R Z5707 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6644,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨Z3886,Z7220,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,Z7546,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1199 20),Z5220,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2257,(R Z5871 u117 117),Z2257,Z2257⟩,⟨Z3323,(R Z6823 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z453,(R Z4628 u109 109),Z7708,Z453⟩,⟨(R u29 Z1569 29),(R (R Z5450 u100 100) u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6182,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R Z4828 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u100 100),(R Z5630 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2732,Z6460,Z2732,Z2732⟩,⟨Z3776,(R Z7097 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4956,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u38 Z2043 38),(R Z5770 u117 117),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u121 Z2964 121),(R Z6723 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7254 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4062,Z7328,(R u65 Z20 65)⟩,⟨Z1104,(R (R Z4998 u100 100) u117 117),Z1104,Z1104⟩,⟨(R Z2160 u58 58),(R Z5800 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3059 121),(R Z6750 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4464,(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5271,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2304,(R Z6002 u68 68),Z2304,Z2304⟩,⟨Z3386,(R Z6852 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4672,(R Z7744 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u80 Z1644 80),(R Z5483 u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2541 121),Z6252,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z6978,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R Z4861 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1879 38),(R Z5671 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2838,(R Z6542 u28 28),Z2838,Z2838⟩,⟨Z3833,Z7141,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4103,Z7384,(R u1 Z38 1)⟩,⟨Z1126,(R Z5027 u107 107),Z1126,Z1126⟩,⟨Z2196,(R Z5823 u109 109),Z2196,Z2196⟩,⟨(R u126 Z3199 126),(R Z6772 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4556 u107 107),Z7627,(R u7 Z337 7)⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6052,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3439,(R Z6874 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z621,(R Z4741 u76 76),Z7769,Z621⟩,⟨(R u65 Z1698 65),Z5508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),(R Z6364 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,Z7016,Z3696,Z3696⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1948 38),(R (R Z5689 u100 100) u117 117),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 Z2908 120),Z6588,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3873,Z7182,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,(R Z7524 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5052 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,Z5846,Z2245,Z2245⟩,⟨Z3255,(R (R Z6808 u28 28) u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z415 65),(R Z4600 u107 107),(R Z7688 u28 28),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R Z5434 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,Z6120,Z2426,Z2426⟩,⟨Z3515,Z6896,Z3515,Z3515⟩⟩,⟨⟨Z683,(R (R Z4780 u76 76) u117 117),Z7809,Z683⟩,⟨(R Z1763 u102 102),Z5616,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2647 116),Z6426,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3738,Z7062,Z3738,Z3738⟩⟩,⟨⟨Z961,(R (R Z4900 u76 76) u117 117),Z961,Z961⟩,⟨(R u71 Z2012 71),(R Z5756 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3974 u76 76),Z7227,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4338 u109 109),Z7551,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5239 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2261,(R Z5960 u68 68),Z2261,Z2261⟩,⟨Z3337,(R Z6832 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z473,(R Z4643 u109 109),Z7718,Z473⟩,⟨Z1588,(R Z5465 u109 109),Z1588,Z1588⟩,⟨Z2481,Z6192,Z2481,Z2481⟩,⟨Z3574,Z6926,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R Z4832 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R Z5639 u117 117),Z1819,Z1819⟩,⟨(R Z2743 u61 61),Z6476,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3783,Z7103,Z3783,Z3783⟩⟩,⟨⟨(R u29 Z1038 29),Z4960,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5775 u117 117),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3018,(R Z6727 u68 68),Z3018,Z3018⟩,⟨(R (R Z4019 u76 76) u109 109),Z7265,(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u100 100),Z7347,(R u65 Z25 65)⟩,⟨Z1110,(R Z5013 u109 109),Z1110,Z1110⟩,⟨Z2166,(R Z5805 u107 107),Z2166,Z2166⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6754 u28 28) u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4482 u100 100) u109 109),(R Z7596 u28 28),(R u71 Z318 71)⟩,⟨Z1372,(R Z5278 u107 107),Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R Z6010 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3413,(R Z6858 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z548,(R Z4695 u117 117),(R Z7750 u28 28),Z548⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R Z2556 u117 117),Z6264,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z6985,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R Z4866 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5675 u100 100) u107 107),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R Z2850 u56 56),(R Z6550 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3840,Z7148,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4119,Z7494,(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5031 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R (R Z5828 u109 109) u117 117),Z2204,Z2204⟩,⟨(R u126 Z3207 126),(R Z6794 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4567,Z7639,(R u7 Z344 7)⟩,⟨Z1427,Z5297,Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z6064 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R Z6880 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4746 u76 76),Z7778,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1704 65),(R Z5591 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6382,Z2629,Z2629⟩,⟨Z3712,Z7037,Z3712,Z3712⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4884 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6610,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3877,Z7204,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4235,(R Z7528 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5210 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,Z5855,Z2249,Z2249⟩,⟨(R Z3259 u128 128),(R Z6812 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4614 u107 107),(R Z7692 u28 28),(R u65 Z424 65)⟩,⟨Z1553,(R Z5439 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),(R Z6132 u28 28),(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3525,Z6903,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z690 80),(R Z4803 u76 76),Z7823,(R u80 Z690 80)⟩,⟨Z1773,(R Z5620 u107 107),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6434,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3756,(R Z7085 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z968 u84 84),Z4927,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5761 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6680,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3984 u76 76),Z7235,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z247,Z4346,Z7557,Z247⟩,⟨(R u120 Z1228 120),(R Z5243 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2265,(R Z5974 u68 68),Z2265,Z2265⟩,⟨Z3352,(R (R Z6839 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4647 u109 109),Z7723,(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5469 u117 117),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u80 Z2487 80),Z6202,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3591,Z6947,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z804 80),(R Z4837 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6500,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,(R Z7118 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z4979 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z6736 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4024 u76 76),Z7273,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4031 u76 76),Z7308,(R u1 Z13 1)⟩,⟨Z1080,(R Z4987 u117 117),Z1080,Z1080⟩,⟨(R u121 Z2119 121),(R (R Z5790 u107 107) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z6741 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R Z4422 u100 100),(R Z7578 u28 28),Z294⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5251 u100 100),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5986 u68 68),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3373,(R (R Z6844 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z497,Z4655,(R Z7736 u28 28),Z497⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5475 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z6214,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3610,(R Z6961 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z4843 u76 76) u100 100),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1836,(R (R Z5663 u100 100) u107 107),Z1836,Z1836⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6516,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3809,(R Z7129 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4087 u107 107),(R Z7358 u28 28),(R u65 Z30 65)⟩,⟨Z1116,Z5019,Z1116,Z1116⟩,⟨Z2180,(R (R Z5812 u107 107) u117 117),Z2180,Z2180⟩,⟨(R u116 Z3117 116),(R Z6759 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4495 u100 100),Z7608,(R u71 Z326 71)⟩,⟨Z1381,(R Z5284 u107 107),Z1381,Z1381⟩,⟨(R u62 Z2351 62),(R Z6020 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z6864 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4707,(R Z7756 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u58 58),Z6280,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3658,(R Z6994 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z864,(R (R Z4871 u76 76) u107 107),Z864,Z864⟩,⟨(R u38 Z1928 38),(R (R Z5681 u100 100) u109 109),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2859 120),(R Z6566 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3860,Z7163,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,Z7508,(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z5040,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,(R Z5837 u109 109),Z2210,Z2210⟩,⟨Z3228,(R Z6799 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4590 u107 107) u109 109),(R Z7651 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5305,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z6082,Z2404,Z2404⟩,⟨Z3501,Z6889,Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4771 u76 76),Z7787,(R (R Z676 u16 16) u30 30)⟩,⟨(R u38 Z1729 38),(R Z5597 u100 100),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2637 u52 52),Z6408,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,(R Z7043 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z917,(R (R Z4890 u76 76) u117 117),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5701 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6636,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3882,Z7216,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4251,Z7540,(R u20 Z161 20)⟩,⟨(R u20 Z1183 20),Z5216,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2254,(R Z5864 u117 117),Z2254,Z2254⟩,⟨Z3320,(R (R Z6819 u28 28) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z436,(R Z4623 u109 109),Z7701,Z436⟩,⟨(R u29 Z1565 29),(R Z5447 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2456,Z6168,Z2456,Z2456⟩,⟨Z3563,Z6911,Z3563,Z3563⟩⟩,⟨⟨Z696,(R (R Z4809 u76 76) u117 117),Z7843,Z696⟩,⟨Z1790,(R Z5626 u109 109),Z1790,Z1790⟩,⟨Z2722,Z6452,Z2722,Z2722⟩,⟨Z3762,Z7090,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z982 20),(R Z4933 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2030,(R Z5767 u109 109),Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z6719 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4010 u76 76),(R Z7251 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4043 u76 76),(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R Z4995 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2151,(R (R Z5795 u107 107) u109 109),Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z6745 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4442,(R Z7588 u28 28),(R Z298 u102 102)⟩,⟨Z1341,(R Z5256 u100 100),Z1341,Z1341⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5996 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3382,(R Z6849 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z515,Z4667,(R Z7741 u28 28),Z515⟩,⟨(R u80 Z1638 80),(R Z5480 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2512 57),Z6240,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z6973,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4848 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u52 52),(R Z5667 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2825,(R Z6534 u28 28),Z2825,Z2825⟩,⟨Z3824,(R Z7133 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4095,Z7371,(R u65 Z34 65)⟩,⟨Z1123,(R Z5023 u107 107),Z1123,Z1123⟩,⟨Z2187,(R (R Z5819 u109 109) u117 117),Z2187,Z2187⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z6769 u28 28) u68 68),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4508 u100 100),Z7619,(R (R u71 Z333 71) u79 79)⟩,⟨Z1387,(R (R Z5288 u109 109) u117 117),Z1387,Z1387⟩,⟨(R u62 Z2360 62),Z6040,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,(R Z6869 u68 68),Z3433,Z3433⟩⟩,⟨⟨Z606,(R Z4734 u76 76),(R Z7763 u28 28),Z606⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6356,Z2596,Z2596⟩,⟨Z3677,(R Z6998 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4876 u76 76) u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u38 Z1937 38),(R (R Z5686 u100 100) u109 109),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2877 u117 117),Z6578,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3864,Z7175,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4220 u107 107),Z7518,(R Z87 u68 68)⟩,⟨(R u7 Z1149 7),Z5046,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z5842,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6803 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4595 u107 107),Z7674,(R u1 Z392 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5312,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2415,Z6104,Z2415,Z2415⟩,⟨Z3509,Z6893,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4776 u76 76) u109 109),Z7799,(R u80 Z680 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5612,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2644 116),Z6418,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3733,Z7049,Z3733,Z3733⟩⟩,⟨⟨Z943,(R Z4896 u76 76),Z943,Z943⟩,⟨(R u7 Z1997 7),(R (R Z5753 u107 107) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6650,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3895 u76 76),Z7221,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4332,Z7547,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),Z5221,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2258,(R Z5954 u68 68),Z2258,Z2258⟩,⟨Z3326,(R Z6825 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u26 Z456 26),(R Z4630 u109 109),Z7712,(R u26 Z456 26)⟩,⟨Z1578,(R Z5452 u100 100),Z1578,Z1578⟩,⟨(R (R Z2478 u16 16) u64 64),Z6184,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3569,Z6921,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4829 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5632,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2735,Z6462,Z2735,Z2735⟩,⟨Z3778,Z7100,Z3778,Z3778⟩⟩,⟨⟨Z1023,(R Z4957 u107 107),Z1023,Z1023⟩,⟨(R Z2055 u56 56),Z5772,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6724 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7256 u28 28),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,Z7329,(R u65 Z21 65)⟩,⟨Z1105,(R Z5000 u100 100),Z1105,Z1105⟩,⟨(R Z2161 u58 58),(R Z5801 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3069 u107 107),(R Z6751 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4474 u100 100),(R Z7592 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5273 u117 117),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2310,(R Z6004 u68 68),Z2310,Z2310⟩,⟨Z3388,(R Z6853 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4675,(R Z7745 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R u80 Z1646 80),(R (R Z5484 u109 109) u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2542 121),(R Z6254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z6979,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R Z4862 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R (R (R Z5672 u100 100) u107 107) u109 109),Z1897,Z1897⟩,⟨Z2839,(R Z6544 u28 28),Z2839,Z2839⟩,⟨Z3835,Z7145,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u117 117),Z7385,(R u1 Z39 1)⟩,⟨Z1127,(R Z5028 u107 107),Z1127,Z1127⟩,⟨Z2198,(R (R Z5824 u109 109) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3204 126),(R Z6773 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4559 u109 109),(R Z7633 u28 28),(R u7 Z338 7)⟩,⟨Z1391,Z5293,Z1391,Z1391⟩,⟨(R u62 Z2367 62),Z6056,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R Z6875 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4742 u76 76) u107 107),Z7772,(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5588 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3707,Z7022,Z3707,Z3707⟩⟩,⟨⟨Z897,(R (R Z4881 u76 76) u109 109),Z897,Z897⟩,⟨(R u38 Z1949 38),(R Z5691 u100 100),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6592,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3874,Z7185,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4228,(R Z7525 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5053 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,(R Z5848 u117 117),Z2246,Z2246⟩,⟨Z3256,(R Z6809 u68 68),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),(R Z4602 u107 107),(R Z7689 u28 28),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z5435 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,Z6124,Z2427,Z2427⟩,⟨Z3519,Z6897,Z3519,Z3519⟩⟩,⟨⟨Z686,(R Z4782 u76 76),Z7812,Z686⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5617 u107 107) u109 109),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u116 Z2649 116),Z6428,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3739,Z7082,Z3739,Z3739⟩⟩,⟨⟨(R Z964 u84 84),(R Z4903 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5757 u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3975 u76 76),(R Z7228 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4340 u109 109),Z7552,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5240,Z1222,Z1222⟩,⟨Z2262,(R Z5962 u68 68),Z2262,Z2262⟩,⟨Z3339,(R Z6833 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z484,(R Z4644 u109 109),Z7719,Z484⟩,⟨Z1597,Z5466,Z1597,Z1597⟩,⟨Z2482,(R Z6194 u28 28),Z2482,Z2482⟩,⟨Z3575,Z6929,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z798 80),(R Z4833 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1820,Z5641,Z1820,Z1820⟩,⟨(R Z2744 u61 61),Z6484,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3784,Z7107,Z3784,Z3784⟩⟩,⟨⟨Z1046,Z4961,Z1046,Z1046⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6731 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4020 u76 76) u109 109),Z7266,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R Z7354 u28 28),(R u65 Z26 65)⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨Z2171,(R Z5806 u107 107),Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6755 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4483 u100 100) u109 109),Z7599,(R u71 Z319 71)⟩,⟨Z1373,(R Z5279 u107 107),Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R Z6012 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3415,(R Z6859 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z550,Z4702,(R Z7751 u28 28),Z550⟩,⟨(R u1 Z1663 1),Z5489,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6268,Z2560,Z2560⟩,⟨Z3649,Z6986,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),(R Z4867 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2851,(R Z6552 u28 28),Z2851,Z2851⟩,⟨Z3841,Z7153,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,Z7495,(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,(R Z5830 u109 109),Z2206,Z2206⟩,⟨(R u126 Z3208 126),(R Z6795 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4570,(R Z7643 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5298,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6068,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z6884,Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R Z4747 u76 76) u117 117),Z7782,Z652⟩,⟨Z1712,(R Z5592 u100 100),Z1712,Z1712⟩,⟨Z2631,Z6384,Z2631,Z2631⟩,⟨Z3713,Z7039,Z3713,Z3713⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4885 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5696 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6614,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3878,(R Z7205 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R Z7530 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,Z5856,Z2250,Z2250⟩,⟨(R Z3260 u128 128),(R Z6813 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4615 u107 107),(R Z7693 u28 28),(R u65 Z427 65)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6136,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3530,Z6904,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4804 u76 76) u107 107),Z7824,(R u80 Z691 80)⟩,⟨Z1779,(R (R Z5621 u107 107) u117 117),Z1779,Z1779⟩,⟨(R u116 Z2694 116),Z6436,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3757,Z7086,Z3757,Z3757⟩⟩,⟨⟨Z969,(R Z4928 u107 107),Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z5762 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6688,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3990 u76 76),(R Z7238 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨Z261,Z4350,Z7561,Z261⟩,⟨(R Z1229 u84 84),Z5245,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2266,(R Z5976 u68 68),Z2266,Z2266⟩,⟨Z3353,(R (R Z6840 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4648 u109 109),Z7727,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1604 u79 79),Z5471,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u80 Z2489 80),Z6206,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3593,Z6948,Z3593,Z3593⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z4839 u76 76) u100 100),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1827,Z5646,Z1827,Z1827⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6502,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3801,Z7121,Z3801,Z3801⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z4982 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2097 57),(R Z5784 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),(R Z6737 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4026 u76 76),Z7278,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u76 76),Z7309,(R u1 Z14 1)⟩,⟨Z1082,(R Z4992 u100 100),Z1082,Z1082⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5791 u107 107) u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3034 57),(R Z6742 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4435 u107 107),Z7581,(R Z295 u102 102)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5252 u100 100),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5988 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,(R (R Z6845 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z500,(R Z4658 u117 117),(R Z7737 u28 28),Z500⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),Z6216,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3613,Z6965,Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z4844 u76 76) u100 100),Z811,Z811⟩,⟨(R Z1839 u52 52),(R (R Z5664 u100 100) u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6518,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3818,(R Z7130 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4088 u107 107),(R Z7359 u28 28),(R u65 Z31 65)⟩,⟨Z1118,Z5020,Z1118,Z1118⟩,⟨Z2183,(R (R Z5813 u107 107) u117 117),Z2183,Z2183⟩,⟨(R Z3120 u128 128),(R Z6760 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4498 u100 100) u117 117),Z7613,(R u71 Z328 71)⟩,⟨Z1384,(R Z5285 u109 109),Z1384,Z1384⟩,⟨(R u62 Z2354 62),(R Z6028 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R Z6865 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z570 u28 28),(R Z4715 u117 117),(R Z7758 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1677 1),Z5497,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6284,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3663,(R Z6995 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u38 Z1930 38),(R (R Z5682 u100 100) u109 109),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2860 120),(R Z6568 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3861,Z7164,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R Z7512 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5041,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z5838,Z2212,Z2212⟩,⟨Z3231,(R Z6800 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4591 u107 107) u109 109),Z7654,(R u71 Z370 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5306,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2407,Z6084,Z2407,Z2407⟩,⟨Z3503,Z6890,Z3503,Z3503⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4772 u76 76) u100 100),Z7791,(R Z677 u30 30)⟩,⟨Z1746,(R Z5608 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2640 116),(R Z6410 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3725,Z7044,Z3725,Z3725⟩⟩,⟨⟨(R u20 Z921 20),(R Z4892 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1993 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6638,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3883,(R Z7217 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z163,Z4252,Z7542,Z163⟩,⟨(R u20 Z1193 20),Z5217,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2255,(R Z5865 u117 117),Z2255,Z2255⟩,⟨Z3321,(R Z6821 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z440,(R Z4624 u109 109),Z7705,Z440⟩,⟨(R u29 Z1566 29),(R Z5448 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2459,Z6172,Z2459,Z2459⟩,⟨Z3564,Z6912,Z3564,Z3564⟩⟩,⟨⟨Z703,(R Z4812 u76 76),Z7845,Z703⟩,⟨Z1791,(R Z5627 u109 109),Z1791,Z1791⟩,⟨Z2723,(R Z6454 u28 28),Z2723,Z2723⟩,⟨Z3763,Z7091,Z3763,Z3763⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4935,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u38 Z2031 38),Z5768,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2962 121),(R Z6720 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4011 u76 76),(R Z7252 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u76 76),Z7325,(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z4996 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2157 u58 58),(R Z5796 u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3055 121),(R Z6747 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4443,(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨Z1358,(R Z5257 u100 100),Z1358,Z1358⟩,⟨Z2297,(R Z5998 u68 68),Z2297,Z2297⟩,⟨Z3384,(R Z6850 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z519,Z4670,(R Z7742 u28 28),Z519⟩,⟨(R u80 Z1640 80),(R Z5481 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z6975,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4859 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R (R Z5668 u100 100) u117 117),Z1871,Z1871⟩,⟨Z2836,(R Z6536 u28 28),Z2836,Z2836⟩,⟨Z3825,(R Z7134 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,Z7377,(R u1 Z36 1)⟩,⟨Z1124,(R Z5024 u107 107),Z1124,Z1124⟩,⟨Z2188,(R Z5821 u109 109),Z2188,Z2188⟩,⟨(R u126 Z3197 126),(R Z6770 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z334,(R Z4510 u100 100),Z7622,Z334⟩,⟨Z1388,(R Z5290 u109 109),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6046,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3434,(R Z6870 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u29 Z609 29),(R Z4736 u76 76),(R Z7765 u28 28),(R u29 Z609 29)⟩,⟨(R u65 Z1694 65),(R Z5504 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2598 116),Z6360,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,(R Z7000 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z4877 u76 76) u109 109),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u38 Z1945 38),(R Z5687 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6580,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3866,(R Z7178 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4223 u109 109),(R Z7522 u28 28),Z88⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,(R Z5843 u117 117),Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6805 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4596 u107 107),Z7682,(R u1 Z396 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5431 u100 100),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2417,Z6108,Z2417,Z2417⟩,⟨Z3510,Z6894,Z3510,Z3510⟩⟩,⟨⟨(R u80 Z681 80),(R Z4778 u76 76),Z7800,(R u80 Z681 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5613 u117 117),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2645 116),Z6422,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3735,Z7050,Z3735,Z3735⟩⟩,⟨⟨Z956,(R Z4897 u76 76),Z956,Z956⟩,⟨(R u71 Z2007 71),(R Z5754 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),Z6652,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3939 u107 107),Z7222,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4334 u107 107),Z7548,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z5235 u100 100),Z1210,Z1210⟩,⟨Z2259,(R Z5956 u68 68),Z2259,Z2259⟩,⟨Z3328,(R (R Z6829 u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z459 26),(R Z4631 u109 109),Z7713,(R u26 Z459 26)⟩,⟨Z1584,(R Z5453 u100 100),Z1584,Z1584⟩,⟨(R (R Z2479 u16 16) u64 64),Z6188,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3570,(R Z6922 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4830 u76 76) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5636,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2740 u61 61),Z6468,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3780,Z7101,Z3780,Z3780⟩⟩,⟨⟨Z1027,(R Z4958 u109 109),Z1027,Z1027⟩,⟨(R u120 Z2064 120),Z5773,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6725 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7261,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨Z1106,(R Z5001 u100 100),Z1106,Z1106⟩,⟨(R Z2162 u58 58),(R Z5802 u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3071,(R Z6752 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4478 u100 100) u107 107),(R Z7593 u28 28),(R u7 Z315 7)⟩,⟨Z1368,Z5275,Z1368,Z1368⟩,⟨Z2313,(R Z6006 u68 68),Z2313,Z2313⟩,⟨Z3390,(R Z6856 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4687,(R Z7748 u28 28),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u80 Z1649 80),(R Z5486 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z6981,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R Z4863 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5673 u100 100) u107 107),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2842,(R Z6546 u28 28),Z2842,Z2842⟩,⟨Z3837,Z7146,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,Z7387,(R u1 Z40 1)⟩,⟨Z1128,(R Z5029 u109 109),Z1128,Z1128⟩,⟨Z2200,(R Z5826 u109 109),Z2200,Z2200⟩,⟨(R u126 Z3205 126),(R Z6774 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4560 u109 109),Z7636,(R u7 Z340 7)⟩,⟨Z1392,(R Z5294 u117 117),Z1392,Z1392⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6060,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3443,(R Z6877 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4743 u76 76) u109 109),Z7776,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1701 65),(R (R Z5589 u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6376,Z2613,Z2613⟩,⟨Z3708,Z7024,Z3708,Z3708⟩⟩,⟨⟨Z909,(R (R Z4882 u76 76) u109 109),Z909,Z909⟩,⟨(R u38 Z1950 38),(R Z5692 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6600,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3875,Z7202,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R Z7526 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z5056,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,(R Z5849 u117 117),Z2247,Z2247⟩,⟨Z3257,(R Z6810 u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R Z4603 u107 107),(R Z7690 u28 28),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩,⟨⟨Z687,(R Z4800 u76 76),Z7814,Z687⟩,⟨Z1765,(R Z5618 u107 107),Z1765,Z1765⟩,⟨Z2658,Z6430,Z2658,Z2658⟩,⟨Z3741,Z7083,Z3741,Z3741⟩⟩,⟨⟨(R Z966 u84 84),Z4922,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5759 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3976 u76 76),Z7232,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4343,Z7553,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),Z5241,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2263,(R Z5964 u68 68),Z2263,Z2263⟩,⟨Z3341,(R Z6834 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4645 u109 109),Z7720,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5467,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u80 Z2484 80),(R Z6196 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3579,Z6931,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4834 u76 76) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1822,Z5642,Z1822,Z1822⟩,⟨(R Z2745 u61 61),Z6492,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3786,Z7112,Z3786,Z3786⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4962 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z5778,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z6734 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4022 u76 76),Z7267,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R Z7355 u28 28),(R u65 Z27 65)⟩,⟨Z1113,Z5015,Z1113,Z1113⟩,⟨Z2173,(R (R Z5807 u107 107) u117 117),Z2173,Z2173⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6756 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4486 u100 100),Z7601,(R u71 Z321 71)⟩,⟨Z1374,(R Z5280 u107 107),Z1374,Z1374⟩,⟨(R Z2320 u61 61),(R Z6014 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3417,(R Z6860 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z555,Z4703,(R Z7753 u28 28),Z555⟩,⟨(R u1 Z1666 1),(R Z5490 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6270,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3651,Z6988,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1925 38),(R (R Z5678 u100 100) u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2856 120),(R Z6554 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3854,Z7154,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4196,Z7497,(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5034 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R Z5831 u109 109),Z2207,Z2207⟩,⟨(R u126 Z3209 126),(R (R Z6796 u28 28) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4571,(R Z7646 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5299 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6070,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3456,Z6885,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4749 u76 76),Z7783,Z657⟩,⟨(R u38 Z1723 38),(R Z5593 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2632,Z6392,Z2632,Z2632⟩,⟨Z3715,Z7040,Z3715,Z3715⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4887 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5697 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2920 120),Z6626,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3879,Z7209,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4239 u117 117),Z7533,(R u20 Z155 20)⟩,⟨(R u71 Z1174 71),(R Z5213 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2251,(R Z5858 u117 117),Z2251,Z2251⟩,⟨(R Z3261 u128 128),(R Z6814 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4618 u107 107),(R Z7694 u28 28),(R u65 Z428 65)⟩,⟨(R u29 Z1557 29),(R Z5444 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6144,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3531,Z6905,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z692 80),(R Z4806 u76 76),Z7826,(R u80 Z692 80)⟩,⟨Z1782,(R Z5623 u107 107),Z1782,Z1782⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6440,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3758,Z7087,Z3758,Z3758⟩⟩,⟨⟨(R u20 Z971 20),(R Z4929 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),(R Z5763 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3992 u76 76),Z7242,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4351,Z7563,(R u38 Z267 38)⟩,⟨(R u121 Z1276 121),(R Z5248 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2267,(R Z5978 u68 68),Z2267,Z2267⟩,⟨Z3355,(R (R Z6841 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z491 u90 90),Z4650,(R Z7733 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5472,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2491,Z6208,Z2491,Z2491⟩,⟨Z3594,(R Z6949 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1829,(R Z5648 u117 117),Z1829,Z1829⟩,⟨(R u62 Z2781 62),Z6508,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,Z7122,Z3803,Z3803⟩⟩,⟨⟨Z1076,(R Z4983 u109 109),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R Z5785 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3030 57),(R (R Z6738 u28 28) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4027 u76 76),Z7279,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39422 ok39422)
