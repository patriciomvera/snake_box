import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27887 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109957203165195) (lf 155653) (lf 155653)) (node (lf 102266058326154) (lf 1008911876090232872) (lf 102266058326154) (lf 102266058326154)) (node (lf 1008921229187940496) (lf 8486421118188385828936) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 972867685371379720) (lf 3195149) (lf 3195149))) (node (node (lf 6346382602072256233604) (lf 105557411659800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 9150449846254446313516) (lf 12550824099) (lf 12550824099)) (node (lf 14966964382) (lf 1117015860944044122) (lf 14966964382) (lf 14966964382)) (node (lf 3309887) (lf 6124994653782087483412) (lf 3309887) (lf 3309887))) (node (node (lf 48929945346069) (lf 15301640216) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327646) (lf 13422362676) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61030211084331) (lf 1130507970007253012) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 101165405077530) (lf 3482023) (lf 3482023))) (node (node (lf 123158188507280) (lf 1008892084881113116) (lf 123158188507280) (lf 123158188507280)) (node (lf 50033081294923) (lf 1008906379203444790) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147495) (lf 138004279984176) (lf 8121147495) (lf 8121147495)) (node (lf 125351036780555) (lf 1071957878195994672) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1335443) (lf 7114276875) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 704552) (lf 130303739125925) (lf 130303739125925)) (node (lf 65427317907479) (lf 123158724870216) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326231) (lf 12348588040) (lf 3326231) (lf 3326231))) (node (node (lf 1140957193) (lf 1035927976698888216) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 1035922479141011500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 15033253984) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 936849887495585812) (lf 3195211) (lf 3195211))) (node (node (lf 102814874558611) (lf 10469310492) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575609) (lf 7114276916) (lf 12953575609) (lf 12953575609)) (node (lf 7315693645) (lf 1130493676758532122) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 7453250307880231714852) (lf 3375485) (lf 3375485))) (node (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688581) (lf 8265042167208377647162) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905775325369) (lf 138004280098878) (lf 136905775325369) (lf 136905775325369)) (node (lf 94565113888779) (lf 118759604551748) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 11074117765) (lf 774704900767711256) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 868392) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 8412724216084984234060) (lf 15101272265) (lf 15101272265)) (node (lf 3211559) (lf 999917870841004040) (lf 3211559) (lf 3211559))) (node (node (lf 1812127763) (lf 1008916274136809496) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 126455380754476) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382180388) (lf 137999044263944) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 8191093041535610290198) (lf 3440987) (lf 3440987))) (node (node (lf 86322065875085) (lf 1116978477548339228) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 837769592020877366) (lf 6644392003) (lf 6644392003)) (node (lf 7449976881) (lf 138001058660388) (lf 7449976881) (lf 7449976881)) (node (lf 5771558923) (lf 1044957170347261988) (lf 5771558923) (lf 5771558923))) (node (node (lf 1026915284114751620) (lf 100059182432296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 12482986042) (lf 6376005711) (lf 6376005711)) (node (lf 1007709) (lf 738667307118723080) (lf 1007709) (lf 1007709)) (node (lf 9328869428) (lf 999913472794427460) (lf 9328869428) (lf 9328869428)))) (node (node (node (lf 352267) (lf 123151745089560) (lf 352267) (lf 352267)) (node (lf 105564995944592) (lf 7527091331768779194412) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 737366) (lf 6241869901) (lf 6241869901)) (node (lf 3375413) (lf 828753600296828940) (lf 3375413) (lf 3375413))) (node (node (lf 10182836931262867980292) (lf 7114244120) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 1116994970222805044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 1130493675819008012) (lf 16040927463) (lf 16040927463)) (node (lf 3539301) (lf 936831191234412566) (lf 3539301) (lf 3539301))) (node (node (lf 10671579287) (lf 864776896133988380) (lf 10671579287) (lf 10671579287)) (node (lf 15436677314) (lf 918834385582129206) (lf 15436677314) (lf 15436677314)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987)) (node (lf 85771235803164) (lf 972868784883269670) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 26940786663461) (lf 100061598367784) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223439) (lf 1008911876090445888) (lf 6510223439) (lf 6510223439)) (node (lf 3195139) (lf 101165136265224) (lf 3195139) (lf 3195139)) (lf 12214255627)))) (node (node (node (node (lf 548871) (lf 1008918476045942860) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 12885426216) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 109957203279944) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 101166210138120) (lf 3326221) (lf 3326221))) (node (node (lf 7527046286980775231620) (lf 6040223768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 900814489514475564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12986944728738600517712) (lf 15435874394) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 7453160227091591118868) (lf 3473729) (lf 3473729))) (node (node (lf 10330573011789929414664) (lf 16643981336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015844192414) (lf 1035940071326974004) (lf 105015844192414) (lf 105015844192414)) (node (lf 109412288176133265261609034) (lf 1130488178931875862) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424627) (lf 8191210137324945391642) (lf 3424627) (lf 3424627))) (node (node (lf 2885984291) (lf 1008892084881145884) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 9150611981338590085174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 114361558327376) (lf 7986798647) (lf 7986798647)) (node (lf 94561490010123) (lf 8191264192615101841456) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1089541) (lf 123152416636939) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 7114276904) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 13422641224) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 122058139484168) (lf 3195163) (lf 3195163))) (node (node (lf 5435957257) (lf 102260621656088) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 1008900880974168108) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806307) (lf 15301689444) (lf 6778806307) (lf 6778806307)) (node (lf 3457357) (lf 8781623037976501747732) (lf 3457357) (lf 3457357))) (node (node (lf 837756402579759242) (lf 7527046286976412385308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115557171377) (lf 123152416636980) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676909) (lf 138001058578458) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 7010555471708161441828) (lf 3473789) (lf 3473789))) (node (node (lf 29140078370853) (lf 94561490010152) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140365) (lf 8265060181606887161914) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835801273) (lf 1130522267282505802) (lf 136904835801273) (lf 136904835801273)) (node (lf 11543863340) (lf 972888582535184458) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 188423) (lf 864776894657298456) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 864785690750517292) (lf 7449468971) (lf 7449468971)) (node (lf 136354476007624) (lf 123158993305676) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457321) (lf 6051207673089068548108) (lf 3457321) (lf 3457321))) (node (node (lf 14161191059) (lf 13422362648) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 864791188308672564) (lf 34638576050203) (lf 34638576050203)) (node (lf 127558718603428) (lf 138000520839176) (lf 127558718603428) (lf 127558718603428)) (node (lf 3277151) (lf 8191120063133374562326) (lf 3277151) (lf 3277151))) (node (node (lf 846763051944411276) (lf 819740899860201500) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1859779) (lf 102266795671606) (lf 1859779) (lf 1859779)) (node (lf 202317522370608) (lf 972867687720615972) (lf 202317522370608) (lf 202317522370608)) (node (lf 9328869400) (lf 828759099599880230) (lf 9328869400) (lf 9328869400))) (node (node (lf 56628540153895) (lf 112155286732840) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 136351925076026) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 909804095508938760) (lf 2056429) (lf 2056429)) (node (lf 9329000500) (lf 130857453862980) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 1400971) (lf 327704) (lf 1400971) (lf 1400971)) (node (lf 12886352016) (lf 819749697295401004) (lf 12886352016) (lf 12886352016)) (node (lf 6241755165) (lf 1117015860944044118) (lf 6241755165) (lf 6241755165)) (node (lf 3506485) (lf 1044928581433901068) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 125351037190168) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 105558888153140) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 138001058463756) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 7969930271034297679894) (lf 3457383) (lf 3457383))) (node (node (lf 14966579351) (lf 900805693421453340) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 100061598629942) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 1130517867088445482) (lf 2023635) (lf 2023635)) (node (lf 85769020735499) (lf 8191291208715307974694) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 1333091880732508196) (lf 100062672109608) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6510223433) (lf 8412724209487914467392) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 127553415331848) (lf 3293443) (lf 3293443)) (lf 918836587893719098)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6040502283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 1008918473160097832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564352149) (lf 13422477384) (lf 14564352149) (lf 14564352149)) (node (lf 3260687) (lf 127554489204744) (lf 3260687) (lf 3260687))) (node (node (lf 1187979) (lf 136347495333912) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 918828888023990316) (lf 1499191) (lf 1499191)) (node (lf 15101321433) (lf 8486529217773582450784) (lf 15101321433) (lf 15101321433)) (node (lf 3359043) (lf 6125057704176870785044) (lf 3359043) (lf 3359043))) (node (node (lf 50029725442067) (lf 837755296490520604) (lf 50029725442067) (lf 50029725442067)) (node (lf 21475369022) (lf 6040502324) (lf 21475369022) (lf 21475369022)) (node (lf 1941613) (lf 1130500273559961622) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 8781650062872800903194) (lf 3408249) (lf 3408249))) (node (node (lf 11208532131) (lf 1116978477548650524) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 12214681654) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781943) (lf 138003608961118) (lf 16577781943) (lf 16577781943)) (node (lf 837764092583575563) (lf 1044953872617635888) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 4630585349) (lf 125351439925259) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 1117015860944044072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 1026932871938097228) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 114354578554888) (lf 3375389) (lf 3375389))) (node (node (lf 14026940557) (lf 102261695397912) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 8412724198492798189612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 137999850315814) (lf 15369789635) (lf 15369789635)) (node (lf 3277139) (lf 7453178242589612261398) (lf 3277139) (lf 3277139))) (node (node (lf 15944730714125) (lf 774704904928591900) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 125351439925300) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449960551) (lf 1130522264061280282) (lf 7449960551) (lf 7449960551)) (node (lf 85771235328024) (lf 909828290805055524) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 55528894275589) (lf 900814488306286632) (lf 55528894275589) (lf 55528894275589)) (node (lf 130306155323533) (lf 112162668904506) (lf 130306155323533) (lf 130306155323533)) (node (lf 1121531562716496056) (lf 972891876573773904) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 105557411659787) (lf 127557308973136) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 40134926016521) (lf 1035913683047514136) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 94564040212524) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 126457528238156) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 7453160222693544607756) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 1026932871938015256) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1008906378532012084) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808365607) (lf 138002265882632) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 936849887629803542) (lf 3440993) (lf 3440993))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 8486367065097252634678) (lf 55530505150531) (lf 55530505150531)) (node (lf 1007735) (lf 1130496976098770982) (lf 1007735) (lf 1007735)) (node (lf 85771235426332) (lf 101166210383910) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 88859811084653856798556166) (lf 125351036878888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 918839883140268096) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 738671705165299720) (lf 1941693) (lf 1941693)) (node (lf 837769595577647158) (lf 1071984268219891786) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 80999653353768227677749252) (lf 918828887084204056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 8412553061706957799468) (lf 3557187619) (lf 3557187619)) (node (lf 52232909938767) (lf 1117018059967332438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 8191147079233580695564) (lf 3391803) (lf 3391803))) (node (node (lf 84022336846697872777953286) (lf 737304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 105560230330420) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904835915977) (lf 1130525561656688652) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 828752501724708890) (lf 3457387) (lf 3457387))) (node (node (lf 15101075615) (lf 109961632350236) (lf 15101075615) (lf 15101075615)) (node (lf 1477229061658452036) (lf 100062672371766) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371)) (node (lf 9328558120) (lf 1044931881982099498) (lf 9328558120) (lf 9328558120))) (node (node (lf 58827831877675) (lf 102260621656104) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556937) (lf 125357211287616) (lf 123709085556937) (lf 123709085556937)) (node (lf 3514795) (lf 127553683800072) (lf 3514795) (lf 3514795)) (lf 102263910252602)))) (node (node (node (node (lf 1597573) (lf 1138774) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 6040502312) (lf 97318390292645) (lf 97318390292645)) (node (lf 1720468) (lf 8412724213885960978504) (lf 1720468) (lf 1720468)) (node (lf 3162391) (lf 96761587040264) (lf 3162391) (lf 3162391))) (node (node (lf 1695883) (lf 100061329932312) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 9150503889449974857772) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272273) (lf 1035951066711900256) (lf 15101272273) (lf 15101272273)) (node (lf 3342661) (lf 6494001592850987663380) (lf 3342661) (lf 3342661))) (node (node (lf 85232590957989897477251082) (lf 85767947091996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421881) (lf 7114244148) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742765) (lf 1130517865746268182) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 7969741127546529169444) (lf 3506553) (lf 3506553))) (node (node (lf 11476983971) (lf 1008892085552283676) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 864793389076840506) (lf 1679437) (lf 1679437)) (node (lf 206716307161204) (lf 1130514569895690302) (lf 206716307161204) (lf 206716307161204)) (node (lf 94564040146955) (lf 999903583229689918) (lf 94564040146955) (lf 94564040146955)))) (node (node (node (lf 2483200005) (lf 868363) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1117018059967332392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287234073) (lf 1008918473160212556) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 127556905418760) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 1026926274868150296) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 8486529189186280128556) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 138003608412254) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 6272631657866327261206) (lf 3490135) (lf 3490135))) (node (node (lf 1279072873654419468) (lf 85767678754844) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1597507) (lf 868404) (lf 1597507) (lf 1597507)) (node (lf 1958118) (lf 1130494776941264932) (lf 1958118) (lf 1958118)) (node (lf 100064886702104) (lf 1071957877390688292) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 125905692565637) (lf 1008900880973791272) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131049612) (lf 1116994970223034426) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007707) (lf 999917872384557144) (lf 1007707) (lf 1007707)) (node (lf 5771788295) (lf 127558248497246) (lf 5771788295) (lf 5771788295)))) (node (node (node (lf 79791760605864921497911300) (lf 3489988632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362477613) (lf 1116987273641361452) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357961242) (lf 123151745499222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457325) (lf 7453178237092054122508) (lf 3457325) (lf 3457325))) (node (node (lf 29139004465171) (lf 6040502296) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029098) (lf 1116992771199516724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1612353544697692198) (lf 16846225416) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3375461) (lf 1071957876451164182) (lf 3375461) (lf 3375461))) (node (node (lf 1302683) (lf 837755298638151708) (lf 1302683) (lf 1302683)) (node (lf 15503794371) (lf 900819987072614454) (lf 15503794371) (lf 15503794371)) (node (lf 1007699) (lf 1130514568285077542) (lf 1007699) (lf 1007699)) (node (lf 837755296490422283) (lf 999900283486847014) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 12215181474) (lf 837769590141796392) (lf 12215181474) (lf 12215181474)) (node (lf 1827023) (lf 1008911876090413120) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 693636807732150280) (lf 17248821441) (lf 17248821441)) (node (lf 100064886997046) (lf 1071984268622544976) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 95118293049477) (lf 94565113888792) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405331) (lf 7527136367765052981292) (lf 3691405331) (lf 3691405331)) (node (lf 123160269275294) (lf 15435874390) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522875) (lf 7674755338759085572108) (lf 3522875) (lf 3522875))) (node (node (lf 12215050386) (lf 1117015860944044056) (lf 12215050386) (lf 12215050386)) (node (lf 11732412989545260630046) (lf 109957203165236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108541542600) (lf 1130493676355878932) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375473) (lf 8191102050933888303130) (lf 3375473) (lf 3375473))) (node (node (lf 15101075601) (lf 8486421093999130017820) (lf 15101075601) (lf 15101075601)) (node (lf 15638143177) (lf 100062672404534) (lf 15638143177) (lf 15638143177)) (node (lf 1126035161941164210) (lf 1130514568956166192) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 112155286634507) (lf 936849889374634032) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 102815948431523) (lf 900825483422728232) (lf 102815948431523) (lf 102815948431523)) (node (lf 8265082710607389065360) (lf 918844280918343752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 855774093314916360) (lf 3227913) (lf 3227913)) (lf 12482723851))))) (node (node (node (node (node (lf 286725) (lf 109960491778120) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1026926274868150312) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 918844282260521032) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 999889283538255880) (lf 3244301) (lf 3244301))) (node (node (lf 7526974222789667537028) (lf 109955995041816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 105564659515436) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 15033172058) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 6272568606372032331796) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 126450951569432) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935583414) (lf 112155958018100) (lf 105565935583414) (lf 105565935583414)) (node (lf 61030076801099) (lf 1130514567077117972) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539313) (lf 936849887898239002) (lf 3539313) (lf 3539313))) (node (node (lf 123158188490896) (lf 1026906483659030556) (lf 123158188490896) (lf 123158188490896)) (node (lf 50032947060803) (lf 9150593966940080570422) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147479) (lf 1130534360165761072) (lf 8121147479) (lf 8121147479)) (node (lf 7113867275) (lf 936845484885573680) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 1597587) (lf 9329000538) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 123151745499176) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856315822162) (lf 125357748158536) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3408153) (lf 111063023042568) (lf 3408153) (lf 3408153))) (node (node (lf 3288473613) (lf 100062672109592) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 94565114232876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 136354475212896) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 972878684514615316) (lf 3244363) (lf 3244363))) (node (node (lf 102815008776339) (lf 774704901304713244) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744825) (lf 136347495645236) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693613) (lf 1130494776270176282) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 7969759141945038684196) (lf 3391869) (lf 3391869))) (node (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 8486403096093294919738) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956185305) (lf 1130534361105285182) (lf 141303956185305) (lf 141303956185305)) (node (lf 94567328989228) (lf 122058139484228) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 11074183301) (lf 85765396856856) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 16643981352) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 8486511192379956658252) (lf 16711950553) (lf 16711950553)) (node (lf 3227943) (lf 127557845057544) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 1026930672914726936) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 1116987273641803820) (lf 16644571321) (lf 16644571321)) (node (lf 130307766132901) (lf 137999715434504) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473755) (lf 828753600967917590) (lf 3473755) (lf 3473755))) (node (node (lf 10537312397) (lf 10469408796) (lf 10537312397) (lf 10537312397)) (node (lf 11880144581317376901187) (lf 837769592289312822) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 7449747505) (lf 1130507971080994852) (lf 7449747505) (lf 7449747505)) (node (lf 9328836632) (lf 8781650068370359042084) (lf 9328836632) (lf 9328836632))) (node (node (lf 125355869642884) (lf 102258474123304) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 123157785346106) (lf 7449747535) (lf 7449747535)) (node (lf 893021) (lf 765688905285599240) (lf 893021) (lf 893021)) (node (lf 123154631229492) (lf 127557308121156) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 614411) (lf 125351036780568) (lf 614411) (lf 614411)) (node (lf 12886352044) (lf 819749695953223724) (lf 12886352044) (lf 12886352044)) (node (lf 6241869853) (lf 1026943867054456918) (lf 6241869853) (lf 6241869853)) (node (lf 3391797) (lf 8191102043237306908684) (lf 3391797) (lf 3391797))) (node (node (lf 10537312403) (lf 136347495612440) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 12482723892) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777063) (lf 1130494775330652172) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 972859988790247446) (lf 3359079) (lf 3359079))) (node (node (lf 12819095707) (lf 864776896402423836) (lf 12819095707) (lf 12819095707)) (node (lf 15436726472) (lf 8265060179407863906358) (lf 15436726472) (lf 15436726472)) (node (lf 111830139851395718072385586) (lf 138001058709546) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85767946993675) (lf 999890383050145830) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 22542605918217) (lf 1008906378532012072) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 1026926274868363328) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 936831191234035720) (lf 3227907) (lf 3227907)) (lf 864793387331960843)))) (node (node (node (node (lf 286739) (lf 112157300195339) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 13422362664) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470404365078690807826) (lf 1008916274136924232) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3162383) (lf 91264028819464) (lf 3162383) (lf 3162383))) (node (node (lf 253969) (lf 123151745187864) (lf 253969) (lf 253969)) (node (lf 1387172460461703188) (lf 8265042159511796252716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401457348696) (lf 136347495776346) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506497) (lf 7969669061156398088212) (lf 3506497) (lf 3506497))) (node (node (lf 1261056275853262856) (lf 774704900767809564) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 112157300195380) (lf 1581121) (lf 1581121)) (node (lf 109412288176133265261609002) (lf 1130493676490096662) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539315) (lf 127553684144154) (lf 3539315) (lf 3539315))) (node (node (lf 3422855203) (lf 1026906483659063324) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 125356540198966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 138002669437008) (lf 7986667575) (lf 7986667575)) (node (lf 94567328546860) (lf 7969930285327948841008) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 872488965) (lf 123154631311456) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 737320) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348809) (lf 136352864600136) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 15570763784) (lf 3244315) (lf 3244315))) (node (node (lf 5436219409) (lf 1008908577555300376) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 94565114265644) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 136354743648356) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 6051225692985136201750) (lf 3211601) (lf 3211601))) (node (node (lf 837755303000948874) (lf 774704903854850076) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953559225) (lf 1117015860944044084) (lf 12953559225) (lf 12953559225)) (node (lf 15906480301) (lf 1130507970409906202) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 7969786163542802956324) (lf 3506557) (lf 3506557))) (node (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114947084) (lf 8412634134196832010298) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153058410315186392) (lf 1130525565817438282) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 100064886702132) (lf 127556906319946) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 319495) (lf 900805692213133336) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 900814488306352172) (lf 4228243495) (lf 4228243495)) (node (lf 52233044189259) (lf 1026932872340865100) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162411) (lf 6272568601973985820684) (lf 3162411) (lf 3162411))) (node (node (lf 10403111059) (lf 112155958018072) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 900819985864507444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 129757741858980) (lf 16845832200) (lf 129757741858980) (lf 129757741858980)) (node (lf 3318163) (lf 828759098526138390) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 819740900128636956) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 7379562420672666271798) (lf 14161633475) (lf 14161633475)) (node (lf 1657385143260282928) (lf 1130525563267301412) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 126453166161944) (lf 7969786164642314584102) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 56628540137507) (lf 5771788328) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 900825484362317888) (lf 14027448523) (lf 14027448523)) (node (lf 2056381) (lf 936825693675814920) (lf 2056381) (lf 2056381)) (node (lf 136348770959412) (lf 8191291228506517274698) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1663115) (lf 94561490010136) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 15033172054) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 828759097855049740) (lf 3522869) (lf 3522869))) (node (node (lf 47832447000599) (lf 126450683035672) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 1008911876090232884) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266394278) (lf 1130507969470382092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 8781623039076013375510) (lf 3359083) (lf 3359083))) (node (node (lf 14966841503) (lf 8265042150715703230492) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 1008906378532274230) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603)) (node (lf 10469212171) (lf 8191327237512327004198) (lf 10469212171) (lf 10469212171))) (node (node (lf 1333088032240467976) (lf 1116992771199516712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 101553310987325458780586000) (lf 1008911876761583680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 747682203089190920) (lf 3318163) (lf 3318163)) (lf 102260353220619)))) (node (node (node (node (lf 1138821) (lf 9328869462) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 112157300195368) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1769682) (lf 1035937872303833160) (lf 1769682) (lf 1769682)) (node (lf 3293455) (lf 792726996127137800) (lf 3293455) (lf 3293455))) (node (node (lf 1302673) (lf 426008) (lf 1302673) (lf 1302673)) (node (lf 34638307680295) (lf 8265060173910305767468) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321425) (lf 1026943867457142880) (lf 15101321425) (lf 15101321425)) (node (lf 3195205) (lf 6493992585651732906004) (lf 3195205) (lf 3195205))) (node (node (lf 50031738724379) (lf 864776894657396764) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 123151745466420) (lf 175926223028272) (lf 175926223028272)) (node (lf 893035) (lf 138001058545686) (lf 893035) (lf 893035)) (node (lf 3424633) (lf 6272640672762163413028) (lf 3424633) (lf 3424633))) (node (node (lf 11476967587) (lf 10469720092) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 136351656640566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136356019617974) (lf 16846225592) (lf 136356019617974) (lf 136356019617974)) (node (lf 837764098019508268) (lf 1071984266475061296) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 15033172008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106505241) (lf 1035940071327055948) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391773) (lf 122052099473416) (lf 3391773) (lf 3391773))) (node (node (lf 1450129) (lf 12482723864) (lf 1450129) (lf 1450129)) (node (lf 9076626847213796245654) (lf 1008900881645305900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 138000118751274) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 7969687076654419230742) (lf 3359063) (lf 3359063))) (node (node (lf 51129237020685) (lf 9150359765465805717532) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559289) (lf 1117018059967332404) (lf 17248559289) (lf 17248559289)) (node (lf 61030076833839) (lf 1130525562596212762) (lf 61030076833839) (lf 61030076833839)) (node (lf 9328459800) (lf 936849888569327652) (lf 9328459800) (lf 9328459800))) (node (node (lf 88253503491431971867082756) (lf 918828887084204072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129756332400842) (lf 102260621885498) (lf 129756332400842) (lf 129756332400842)) (node (lf 1153058409375531192) (lf 972891876976427088) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 109955995041803) (lf 999917876880851032) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 40134926082057) (lf 85769020735512) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719401) (lf 1008900880973856812) (lf 3288719401) (lf 3288719401)) (node (lf 52232909840411) (lf 1117004865827848268) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 7674521151578461880332) (lf 3375405) (lf 3375405))) (node (node (lf 7748434236364146507923) (lf 1035940071326973976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1026920777309929524) (lf 105015911276699) (lf 105015911276699)) (node (lf 65428391780391) (lf 138002668584968) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490145) (lf 972878684648833046) (lf 3490145) (lf 3490145))) (node (node (lf 4228112407) (lf 7379535384781250838556) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 105565330604086) (lf 55530505183301) (lf 55530505183301)) (node (lf 974947) (lf 1130500274633703462) (lf 974947) (lf 974947)) (node (lf 85771235524636) (lf 909828290939273254) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 88859811120685952419553286) (lf 126450682724392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695947) (lf 8265060184905422045248) (lf 1695947) (lf 1695947)) (node (lf 140754267504828) (lf 747678904554258440) (lf 140754267504828) (lf 140754267504828)) (node (lf 864791188308672523) (lf 8191327260602071187536) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 81000833945388945089052676) (lf 94563771711512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 837764095804915756) (lf 3557187603) (lf 3557187603)) (node (lf 12913153249393756454942) (lf 15301640278) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 1044931879968833548) (lf 3440955) (lf 3440955))) (node (node (lf 84023517438318590189256710) (lf 1026943867054456856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148527) (lf 12885426228) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835899593) (lf 1130534357749841932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506539) (lf 7969732114849716273178) (lf 3506539) (lf 3506539))) (node (node (lf 12953297041) (lf 918820091662532636) (lf 12953297041) (lf 12953297041)) (node (lf 1477229061658451976) (lf 1116992771199778870) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1859795) (lf 138001058758704) (lf 1859795) (lf 1859795)) (node (lf 102258474024971) (lf 127555698245674) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 90067113590792198824411146) (lf 102261695397928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724066449) (lf 126456722931776) (lf 114912724066449) (lf 114912724066449)) (node (lf 3383707) (lf 765702099425329160) (lf 3383707) (lf 3383707)) (lf 1008908580441292858)))) (node (node (node (node (lf 1204363) (lf 123154631229530) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 123151745466408) (lf 97318390292621) (lf 97318390292621)) (node (lf 1769620) (lf 8486511190180933402696) (lf 1769620) (lf 1769620)) (node (lf 3227927) (lf 936845484885409800) (lf 3227927) (lf 3227927))) (node (node (lf 1695903) (lf 100061598367768) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 112161729380396) (lf 65425170161703) (lf 65425170161703)) (node (lf 17248821465) (lf 9150621011627589025888) (lf 17248821465) (lf 17248821465)) (node (lf 3457353) (lf 828753600833699860) (lf 3457353) (lf 3457353))) (node (node (lf 85232590957989897410068490) (lf 1008892084880736284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 136347495612468) (lf 106115691421873) (lf 106115691421873)) (node (lf 893029) (lf 1130522263792844822) (lf 893029) (lf 893029)) (node (lf 3539321) (lf 1044926384021225508) (lf 3539321) (lf 3539321))) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 864793390150582330) (lf 44535388921925) (lf 44535388921925)) (node (lf 1693419988264583256) (lf 1130517868430622782) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 94567328858156) (lf 127556101013566) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 4630683653) (lf 1138794) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 15301640232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769369) (lf 1035940071327088716) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178789) (lf 972891874627551240) (lf 3178789) (lf 3178789))) (node (node (lf 1812111379) (lf 12885426200) (lf 1812111379) (lf 1812111379)) (node (lf 12886417590) (lf 1026915280154820652) (lf 12886417590) (lf 12886417590)) (node (lf 55531981545509) (lf 137998104625160) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342681) (lf 6493992586751244533782) (lf 3342681) (lf 3342681))) (node (node (lf 10537361557) (lf 85767947190300) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 16643981364) (lf 5033730115) (lf 5033730115)) (node (lf 1958094) (lf 1130496975964553252) (lf 1958094) (lf 1958094)) (node (lf 102258473893899) (lf 7969849213937586257956) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 94569074278532) (lf 1026915279751708712) (lf 94569074278532) (lf 94569074278532)) (node (lf 129756332400780) (lf 12482953274) (lf 129756332400780) (lf 129756332400780)) (node (lf 1007675) (lf 1130525566756962392) (lf 1007675) (lf 1007675)) (node (lf 5771788299) (lf 1071978769453793374) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 1138699) (lf 102258474024984) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 11543150636) (lf 4362477609) (lf 4362477609)) (node (lf 104576584825608357357895706) (lf 125351037190230) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522861) (lf 7674584201973245181964) (lf 3522861) (lf 3522861))) (node (node (lf 29139004497941) (lf 123151745466392) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 12214255668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777123) (lf 138004682096648) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391845) (lf 7969849206241004863510) (lf 3391845) (lf 3391845))) (node (node (lf 1302679) (lf 8264979100320919928860) (lf 1302679) (lf 1302679)) (node (lf 15503843529) (lf 8265042165009354391606) (lf 15503843529) (lf 15503843529)) (node (lf 1007667) (lf 1130517866820010022) (lf 1007667) (lf 1007667)) (node (lf 837755301926486044) (lf 127555698212902) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 15436406946) (lf 864791188308672552) (lf 15436406946) (lf 15436406946)) (node (lf 1958095) (lf 1026926274868330560) (lf 1958095) (lf 1958095)) (node (lf 141303889002688) (lf 738672804676943880) (lf 141303889002688) (lf 141303889002688)) (node (lf 1008906381418037302) (lf 1044957173836922968) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 112710479093893) (lf 1116987273641295896) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 864785692227010604) (lf 12550856883) (lf 12550856883)) (node (lf 15034212510) (lf 868438) (lf 15034212510) (lf 15034212510)) (node (lf 3211583) (lf 1044946173620207628) (lf 3211583) (lf 3211583))) (node (node (lf 12215107735) (lf 15033171992) (lf 12215107735) (lf 12215107735)) (node (lf 106115691405495) (lf 1008916274136809524) (lf 106115691405495) (lf 106115691405495)) (node (lf 136355080093896) (lf 1130494775867523092) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408241) (lf 828755800259641370) (lf 3408241) (lf 3408241))) (node (node (lf 105563720745104) (lf 918820093004709916) (lf 105563720745104) (lf 105563720745104)) (node (lf 128107668971721) (lf 12214550582) (lf 128107668971721) (lf 128107668971721)) (node (lf 991349) (lf 936845487771353136) (lf 991349) (lf 991349)) (node (lf 6040125451) (lf 972878686393663536) (lf 6040125451) (lf 6040125451))) (node (node (lf 94569476931722) (lf 918839882200645672) (lf 94569476931722) (lf 94569476931722)) (node (lf 941365585509941392) (lf 918844281186779208) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 90164517175304) (lf 3293449) (lf 3293449)) (lf 12483387450))))) (node (node (node (node (node (lf 548869) (lf 112156226453515) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 105560230330408) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 9150503904843137646664) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 127554354970632) (lf 3260685) (lf 3260685))) (node (node (lf 7527046280383705464964) (lf 112155286732824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 7527172396562072010796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332690051153) (lf 125351439925338) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408193) (lf 6493929535256949604372) (lf 3408193) (lf 3408193))) (node (node (lf 48929945329673) (lf 15435874328) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935583390) (lf 112156226453556) (lf 105565935583390) (lf 105565935583390)) (node (lf 61030076801067) (lf 1130517865612050452) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359091) (lf 972878684917268506) (lf 3359091) (lf 3359091))) (node (node (lf 1335331) (lf 1116978477548617756) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 123157516910646) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 138001461477438) (lf 8121147447) (lf 8121147447)) (node (lf 136348770959400) (lf 972874282441408560) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1597603) (lf 737291) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 125351037190184) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1035937872572366920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 114361557975048) (lf 3424537) (lf 3424537))) (node (node (lf 5435957261) (lf 12214255640) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 1116987273641639980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181475939) (lf 126459138850916) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 999900282278887444) (lf 3293515) (lf 3293515))) (node (node (lf 6862900449933387776138) (lf 6715389547731715719196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575601) (lf 737332) (lf 12953575601) (lf 12953575601)) (node (lf 7315497005) (lf 1130496975293464602) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 1044928583044513828) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 10469851164) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 109963645616186) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303956185273) (lf 138004682096708) (lf 141303956185273) (lf 141303956185273)) (node (lf 1116987274916986924) (lf 15570763844) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 90169886736517) (lf 819740897712504856) (lf 90169886736517) (lf 90169886736517)) (node (lf 3154468903) (lf 819749693805723692) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 1008918473831350348) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 127558247759880) (lf 3309863) (lf 3309863))) (node (node (lf 10403094675) (lf 109958276907032) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 11543593004) (lf 1531963) (lf 1531963)) (node (lf 129757943210210) (lf 137999849668616) (lf 129757943210210) (lf 129757943210210)) (node (lf 3490139) (lf 6494019608349008805910) (lf 3490139) (lf 3490139))) (node (node (lf 12684861581) (lf 7084369465202851627036) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 8412553067204515938358) (lf 1663171) (lf 1663171)) (node (lf 7315529777) (lf 1130514568150859812) (lf 7315529777) (lf 7315529777)) (node (lf 6039994375) (lf 1071984265669754916) (lf 6039994375) (lf 6039994375))) (node (node (lf 1368103) (lf 105557411659816) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 125356808634426) (lf 6375989323) (lf 6375989323)) (node (lf 1711434936395595868) (lf 792710503452475400) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 125353654517812) (lf 127557845057604) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 1155211) (lf 7113867288) (lf 1155211) (lf 1155211)) (node (lf 11879678096) (lf 8264961094718503436332) (lf 11879678096) (lf 11879678096)) (node (lf 6510321741) (lf 1035951066443415638) (lf 6510321741) (lf 6510321741)) (node (lf 3424565) (lf 7453250294686092181516) (lf 3424565) (lf 3424565))) (node (node (lf 10537312389) (lf 704536) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 900825483422728244) (lf 12685107373) (lf 12685107373)) (node (lf 16577798375) (lf 1130496974353940492) (lf 16577798375) (lf 16577798375)) (node (lf 3408231) (lf 7674755344256643710998) (lf 3408231) (lf 3408231))) (node (node (lf 14966579355) (lf 7527172387765978988572) (lf 14966579355) (lf 14966579355)) (node (lf 15436726466) (lf 918834386655871030) (lf 15436726466) (lf 15436726466)) (node (lf 2056439) (lf 1130507971483648042) (lf 2056439) (lf 2056439)) (node (lf 85771235835932) (lf 8191264187117543702566) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 26940786663433) (lf 1026920777309929512) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448841) (lf 105560230543424) (lf 5436448841) (lf 5436448841)) (node (lf 3252619) (lf 972859988789870600) (lf 3252619) (lf 3252619)) (lf 900822184887795723)))) (node (node (node (node (lf 548883) (lf 13690830859) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 112155958018088) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 109958277021768) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 936839987327189000) (lf 3211535) (lf 3211535))) (node (node (lf 385055) (lf 125351036878872) (lf 385055) (lf 385055)) (node (lf 11363716796102272647188) (lf 900814490588217388) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401457348688) (lf 868442) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522881) (lf 8781325800401094754324) (lf 3522881) (lf 3522881))) (node (node (lf 1261056275853246472) (lf 85765396955164) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 1117004865827602484) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261412394) (lf 1130494776001740822) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3252619) (lf 8781559990880253329434) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 1035913683048022044) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 9150620988537844842550) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712130791) (lf 118759604838488) (lf 16712130791) (lf 16712130791)) (node (lf 819749693805658123) (lf 8191291214212866113584) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 1026943867054456872) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769431) (lf 112156226535500) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 130854232637448) (lf 3277083) (lf 3277083))) (node (node (lf 1187981) (lf 1026922976333217816) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 1116987273641672748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 136354877866086) (lf 7181459523) (lf 7181459523)) (node (lf 3244369) (lf 6125012669280108625942) (lf 3244369) (lf 3244369))) (node (node (lf 837756402512576650) (lf 8264916049926136627228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559217) (lf 15033172020) (lf 12953559217) (lf 12953559217)) (node (lf 130307430383788) (lf 1130514567479771162) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539325) (lf 8191147092427720228900) (lf 3539325) (lf 3539325))) (node (node (lf 55528894308389) (lf 837764092583575592) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 918836585679126586) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315186360) (lf 138004280197194) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 102258474123275) (lf 972891881070067792) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 40134925950981) (lf 918820090991050776) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449468967) (lf 918828887084269612) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189211) (lf 9150611993433217990732) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195179) (lf 6493929530858903093260) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 112156226453528) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 918834384642424884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 129757943210148) (lf 138001460477960) (lf 129757943210148) (lf 129757943210148)) (node (lf 3375457) (lf 7969786155846221561878) (lf 3375457) (lf 3375457))) (node (node (lf 2080595991) (lf 8264961085922410414108) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 202317522141232) (lf 127554355683364) (lf 202317522141232) (lf 202317522141232)) (node (lf 196619) (lf 1044931881713664038) (lf 196619) (lf 196619))) (node (node (lf 56628540203047) (lf 6040223784) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712335) (lf 900825485704495168) (lf 1712335) (lf 1712335)) (node (lf 2105581) (lf 999876089398525960) (lf 2105581) (lf 2105581)) (node (lf 425995) (lf 1044949476315889738) (lf 425995) (lf 425995)))) (node (node (node (lf 1155085) (lf 864785690750451736) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 1035953265466703958) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 7453277316283856453644) (lf 3359031) (lf 3359031))) (node (node (lf 47832446984211) (lf 7114276888) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 1026926274868150324) (lf 12684992669) (lf 12684992669)) (node (lf 136904835916005) (lf 1130514566540247052) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 6272631660065350516762) (lf 3391851) (lf 3391851))) (node (node (lf 12953313437) (lf 8486403079600620503068) (lf 12953313437) (lf 12953313437)) (node (lf 48933166948361) (lf 1026920777310191670) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419)) (node (lf 10470121500) (lf 7674638261661448142890) (lf 10470121500) (lf 10470121500))) (node (node (lf 1333091880732491784) (lf 12214255656) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912858317001) (lf 123158187999296) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326211) (lf 101165404733448) (lf 3326211) (lf 3326211)) (lf 102263910219834)))) (node (node (node (node (lf 1204357) (lf 704519) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 1117004865827602472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14497235092) (lf 109958277054536) (lf 14497235092) (lf 14497235092)) (node (lf 3178773) (lf 972870983906312200) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 900819985864507416) (lf 1695889) (lf 1695889)) (node (lf 34638307680279) (lf 8412634126500250615852) (lf 34638307680279) (lf 34638307680279)) (node (lf 17248821471) (lf 9150612004428334268512) (lf 17248821471) (lf 17248821471)) (node (lf 3227973) (lf 828752501322055700) (lf 3227973) (lf 3227973))) (node (node (lf 85231410240267290920763402) (lf 918820090991149084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 125351037157428) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315742821) (lf 1130507970141470742) (lf 7315742821) (lf 7315742821)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 8412724189696705167388) (lf 12013838499) (lf 12013838499)) (node (lf 113263389532298) (lf 7379562422871689527354) (lf 113263389532298) (lf 113263389532298)) (node (lf 2039929) (lf 138004682702958) (lf 2039929) (lf 2039929)) (node (lf 864785690750451723) (lf 936853188446388286) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1035953265466703912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 112157300277324) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440925) (lf 15569813512) (lf 3440925) (lf 3440925))) (node (node (lf 1712273) (lf 918839882200645656) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651826838) (lf 9150593961442522431532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 138001460928574) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 8191048005539336503318) (lf 3408215) (lf 3408215))) (node (node (lf 1279072873654468628) (lf 819740897712701468) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17248559281) (lf 15301640244) (lf 17248559281) (lf 17248559281)) (node (lf 13503516619794991923246) (lf 138004279803930) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 94560952975371) (lf 972878685588357156) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 88255274378863047984037892) (lf 94563771711528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362968260748) (lf 1008908577555529786) (lf 114362968260748) (lf 114362968260748)) (node (lf 2056315) (lf 1130525566220091472) (lf 2056315) (lf 2056315)) (node (lf 109960491499572) (lf 127557845844056) (lf 109960491499572) (lf 109960491499572)))) (node (node (node (lf 79790579942186610048679940) (lf 10469212184) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 1026915279751774252) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 13691076684) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391789) (lf 7969669056758351577100) (lf 3391789) (lf 3391789))) (node (node (lf 1220629) (lf 112157300195352) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1035927976698888244) (lf 105015911211163) (lf 105015911211163)) (node (lf 1612353545167495266) (lf 138003205521416) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 7527109337371195686940) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 7527172402059630149686) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 974899) (lf 138001058676774) (lf 974899) (lf 974899)) (node (lf 819740897712504843) (lf 936849888703545382) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 88859811120685952352403462) (lf 136347495333928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 792714901499052040) (lf 17249018081) (lf 17249018081)) (node (lf 100064886964278) (lf 1044953874765119568) (lf 100064886964278) (lf 100064886964278)))) (node (node (node (lf 81000834017446539126980612) (lf 94564040146968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 9150422824656682041388) (lf 3959873587) (lf 3959873587)) (node (lf 12913148743045081579550) (lf 126450951569494) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473723) (lf 936849886958714892) (lf 3473723) (lf 3473723))) (node (node (lf 100066162565266) (lf 1035951066443415576) (lf 100066162565266) (lf 100066162565266)) (node (lf 11732417495893935505438) (lf 918844280247222324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117020816129425608) (lf 1130485979774369812) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 828753601236353050) (lf 3285391) (lf 3285391))) (node (node (lf 15100780689) (lf 918820091930968092) (lf 15100780689) (lf 15100780689)) (node (lf 14564335817) (lf 12214517814) (lf 14564335817) (lf 14564335817)) (node (lf 1859763) (lf 1130507971886301232) (lf 1859763) (lf 1859763)) (node (lf 102263909990440) (lf 101166881472560) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 90068884478223274941366282) (lf 1116994970222805032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 12885770304) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 792723697592205320) (lf 3178761) (lf 3178761)) (lf 102263910383674)))) (node (node (node (node (lf 1335435) (lf 125351037190155) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 125351037157416) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 1008916274808094792) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 972874282441244680) (lf 3277079) (lf 3277079))) (node (node (lf 113260302041226) (lf 1008906378532012056) (lf 113260302041226) (lf 113260302041226)) (node (lf 65425170161687) (lf 1008900880974135340) (lf 65425170161687) (lf 65425170161687)) (node (lf 17248821457) (lf 126458870415456) (lf 17248821457) (lf 17248821457)) (node (lf 3490121) (lf 7969759133148945661972) (lf 3490121) (lf 3490121))) (node (node (lf 87421711769747) (lf 1026906483658653724) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575613) (lf 704564) (lf 12953575613) (lf 12953575613)) (node (lf 893005) (lf 1130525562327777302) (lf 893005) (lf 893005)) (node (lf 3187075) (lf 828755800930730020) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 7527172404258653405242) (lf 51132727140427) (lf 51132727140427)) (node (lf 206716307144792) (lf 1130522266477199422) (lf 206716307144792) (lf 206716307144792)) (node (lf 1008900883859898412) (lf 111063023042628) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 126450951569448) (lf 3288719403) (lf 3288719403)) (node (lf 66526426767385) (lf 112157300310092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227941) (lf 999913472794427400) (lf 3227941) (lf 3227941))) (node (node (lf 3422724115) (lf 918844280247222296) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 9150611975841031946284) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426180) (lf 137998641561608) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359067) (lf 828752501456273430) (lf 3359067) (lf 3359067))) (node (node (lf 10537361549) (lf 1008892084880834588) (lf 10537361549) (lf 10537361549)) (node (lf 5570601027) (lf 7084387493895012302902) (lf 5570601027) (lf 5570601027)) (node (lf 16040902862) (lf 792723702625468452) (lf 16040902862) (lf 16040902862)) (node (lf 102263909990424) (lf 7969930278730879074340) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 125355869642914) (lf 1116987273641295912) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 1026922976333479994) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 1130534363252768862) (lf 2056379) (lf 2056379)) (node (lf 9328836660) (lf 130857454469230) (lf 9328836660) (lf 9328836660)))) (node (node (node (lf 106507) (lf 105557411561496) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 7084369473998944649260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584816600607743361050) (lf 7114276950) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178801) (lf 7969732107153134878732) (lf 3178801) (lf 3178801))) (node (node (lf 29138736029701) (lf 125351037157400) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227824150619963546) (lf 102260353220660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257891) (lf 1130485979237498892) (lf 15638257891) (lf 15638257891)) (node (lf 3424613) (lf 8191210135125922136086) (lf 3424613) (lf 3424613))) (node (node (lf 1564831) (lf 102265050841116) (lf 1564831) (lf 1564831)) (node (lf 13826064578) (lf 109963377180726) (lf 13826064578) (lf 13826064578)) (node (lf 811091) (lf 1130525563401519142) (lf 811091) (lf 811091)) (node (lf 900805696709787676) (lf 1071957877524906022) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 126456052375714) (lf 900819985864507432) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040845519) (lf 1035933474257289280) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 747680004065902600) (lf 3162371) (lf 3162371)) (node (lf 100062672109579) (lf 8781650096957661364312) (lf 100062672109579) (lf 100062672109579)))) (node (node (node (lf 112711552835717) (lf 11543085080) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 123160269275294) (lf 16643981398) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 8781559983183671934988) (lf 3244351) (lf 3244351))) (node (node (lf 100066162565266) (lf 1035953265466703896) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691372703) (lf 1026930672914726964) (lf 106115691372703) (lf 106115691372703)) (node (lf 136355080077512) (lf 1130496974890811412) (lf 136355080077512) (lf 136355080077512)) (node (lf 3441009) (lf 7453250302382673575962) (lf 3441009) (lf 3441009))) (node (node (lf 123155906789520) (lf 112160655638556) (lf 123155906789520) (lf 123155906789520)) (node (lf 127557846040777) (lf 8412724203990356328502) (lf 127557846040777) (lf 127557846040777)) (node (lf 958565) (lf 1130517867491098672) (lf 958565) (lf 958565)) (node (lf 9328869416) (lf 999900284157935664) (lf 9328869416) (lf 9328869416))) (node (node (lf 102266125508746) (lf 105558888153128) (lf 102266125508746) (lf 102266125508746)) (node (lf 1008921229322190992) (lf 8265060189303468556360) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 909817289648668680) (lf 3326217) (lf 3326217)) (lf 918839882200645643))))) (node (node (node (node (node (lf 286727) (lf 112159514902604) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 1116998268757737512) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 112163608428616) (lf 5839151171) (lf 5839151171)) (node (lf 3293453) (lf 1071946878649925640) (lf 3293453) (lf 3293453))) (node (node (lf 7527046286980976582794) (lf 5771788312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 900814489246040108) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690018385) (lf 15301640282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 828744804740546580) (lf 3440961) (lf 3440961))) (node (node (lf 1261056275853262868) (lf 868376) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105565935550622) (lf 1008918473160097844) (lf 105565935550622) (lf 105565935550622)) (node (lf 61030076604459) (lf 1130534358286712852) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 999900282681540634) (lf 3391859) (lf 3391859))) (node (node (lf 2617548835) (lf 10469687324) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1026920777712959542) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798679) (lf 138002266783818) (lf 7986798679) (lf 7986798679)) (node (lf 327691) (lf 999895880608284720) (lf 327691) (lf 327691)))) (node (node (node (lf 873787397950750852) (lf 1138778) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130304007577765) (lf 126450683035688) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419557713788950) (lf 126457259802696) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3490073) (lf 118759604551688) (lf 3490073) (lf 3490073))) (node (node (lf 3288473609) (lf 918836583665713176) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 11543429164) (lf 105015777091763) (lf 105015777091763)) (node (lf 6778806339) (lf 1117018059967381604) (lf 6778806339) (lf 6778806339)) (node (lf 3391821) (lf 7969903248337021779988) (lf 3391821) (lf 3391821))) (node (node (lf 711654513434574986) (lf 7379472334386467536924) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17248559295) (lf 1026943867054456884) (lf 17248559295) (lf 17248559295)) (node (lf 15906676941) (lf 1130500273828397082) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 828759099465662500) (lf 3441021) (lf 3441021))) (node (node (lf 55528894275619) (lf 136349911810076) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 918836584605384762) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303956054201) (lf 1130517869235929162) (lf 141303956054201) (lf 141303956054201)) (node (lf 11543085067) (lf 936859785516154954) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 73735) (lf 837755296490422296) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 837764092583641132) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 9150593979034708475980) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408169) (lf 130857453862920) (lf 3408169) (lf 3408169))) (node (node (lf 12013707411) (lf 1117002666804314136) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115739) (lf 136350985551916) (lf 34638576115739) (lf 34638576115739)) (node (lf 1062977070778040484) (lf 138000118136840) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3539291) (lf 7969759134248457289750) (lf 3539291) (lf 3539291))) (node (node (lf 103914386137229) (lf 7527091322972686172188) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 837769593363054646) (lf 1728707) (lf 1728707)) (node (lf 202317522370640) (lf 1130517866685792292) (lf 202317522370640) (lf 202317522370640)) (node (lf 6039994379) (lf 828755801064947750) (lf 6039994379) (lf 6039994379))) (node (node (lf 30239724216359) (lf 109955995041832) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 12483117114) (lf 7449731147) (lf 7449731147)) (node (lf 2105595) (lf 76970377445384) (lf 2105595) (lf 2105595)) (node (lf 126453166161972) (lf 127558247759940) (lf 126453166161972) (lf 126453166161972)))) (node (node (node (lf 1269899) (lf 136347495235608) (lf 1269899) (lf 1269899)) (node (lf 105564995944592) (lf 8412535047308448284716) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321693) (lf 123152416637014) (lf 6510321693) (lf 6510321693)) (node (lf 3473717) (lf 7969759128750899150860) (lf 3473717) (lf 3473717))) (node (node (lf 85771907383428) (lf 123151745499160) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 918839882200645684) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 1130500272888872972) (lf 15638257831) (lf 15638257831)) (node (lf 3424615) (lf 7969903249436533407766) (lf 3424615) (lf 3424615))) (node (node (lf 12819095703) (lf 900805693153017884) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651)) (node (lf 1008892087766876188) (lf 7969930279830390702118) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 26940786647049) (lf 1035927976698888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223437) (lf 12885639232) (lf 6510223437) (lf 6510223437)) (node (lf 3260675) (lf 999881586956746760) (lf 3260675) (lf 3260675)) (lf 900822189384204346)))) (node (node (node (node (lf 548899) (lf 6040502279) (lf 548899) (lf 548899)) (node (lf 11068262641749675245580) (lf 112156226453544) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728659) (lf 1117002666804428872) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 972868784883023880) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723245044590002182) (lf 7113965592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 109962706092076) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401323098192) (lf 16643981402) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3547567) (lf 6125012668180596998164) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 819740897712603164) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 13690830900) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288167125515646877738) (lf 1130496975025029142) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375481) (lf 1044949473094664218) (lf 3375481) (lf 3375481))) (node (node (lf 6644097059) (lf 85769021243420) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 126456051843126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 138003206307928) (lf 16712130743) (lf 16712130743)) (node (lf 819749699509993516) (lf 8191327243009885143088) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 2483101701) (lf 15033524320) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 123152416636968) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348761) (lf 1008918473160179788) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293467) (lf 111055641018376) (lf 3293467) (lf 3293467))) (node (node (lf 11879456909) (lf 1035930175722176536) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 11543461932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 16643981418) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 7010456384819777716246) (lf 3342673) (lf 3342673))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 1035953265466703924) (lf 12953526449) (lf 12953526449)) (node (lf 1957999) (lf 1130517866014703642) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 1044931881579446308) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 864785690750451752) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871693) (lf 9150503897146556252218) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153058410315055288) (lf 1130534361910591562) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 102263909990452) (lf 999913478834339920) (lf 102263909990452) (lf 102263909990452)))) (node (node (node (lf 22541666230281) (lf 85767678558232) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449600047) (lf 94563771777068) (lf 7449600047) (lf 7449600047)) (node (lf 51133398212635) (lf 125358016593996) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244331) (lf 675616914483101708) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 1008918473160097816) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 100061329932340) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 16844881928) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 909828289865531414) (lf 3408225) (lf 3408225))) (node (node (lf 4228112411) (lf 9150404801462079504412) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 8412580088802280210486) (lf 55530236715075) (lf 55530236715075)) (node (lf 202317387923504) (lf 1130534359360454692) (lf 202317387923504) (lf 202317387923504)) (node (lf 1138712) (lf 855785095410728998) (lf 1138712) (lf 1138712))) (node (node (lf 88858040197222780681601030) (lf 123151745187880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 109964048269376) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 675621309442588680) (lf 2105533) (lf 2105533)) (node (lf 837769590141796363) (lf 8781650089261079969866) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 42334217805837) (lf 900814488306286616) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 7527109346167288709164) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001999) (lf 125351439925334) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359035) (lf 7969786150348663422988) (lf 3359035) (lf 3359035))) (node (node (lf 47832447049751) (lf 136347495645208) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1035933474257109044) (lf 1564735) (lf 1564735)) (node (lf 128108608659657) (lf 1130517865075179532) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 6493992588950267789338) (lf 3441003) (lf 3441003))) (node (node (lf 15100797085) (lf 900805694495195164) (lf 15100797085) (lf 15100797085)) (node (lf 48933703852041) (lf 1035927976699150390) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056403) (lf 138004279935018) (lf 2056403) (lf 2056403)) (node (lf 94560953106443) (lf 7969786166841337839658) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 1400875) (lf 102260353220648) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1026926275271098432) (lf 123709085573325) (lf 123709085573325)) (node (lf 3482023) (lf 855768595756695560) (lf 3482023) (lf 3482023)) (lf 102260621656075)))) (node (node (node (node (lf 1335429) (lf 704523) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 13690830888) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14497235092) (lf 13422510152) (lf 14497235092) (lf 14497235092)) (node (lf 3277077) (lf 101166881308680) (lf 3277077) (lf 3277077))) (node (node (lf 1302667) (lf 918834384642424856) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 918828889097732140) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345441489) (lf 125359358771296) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293509) (lf 7969732111551181389844) (lf 3293509) (lf 3293509))) (node (node (lf 85232590831888008332066826) (lf 85767678656540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 21475369008) (lf 126450683002932) (lf 21475369008) (lf 21475369008)) (node (lf 7315742797) (lf 1130514567211335702) (lf 7315742797) (lf 7315742797)) (node (lf 3473785) (lf 7010510435711887654948) (lf 3473785) (lf 3473785))) (node (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 7527136375461634375738) (lf 113263322349706) (lf 113263322349706)) (node (lf 1693419988264583256) (lf 138001460527166) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 918828887084204043) (lf 972881985465417790) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 4630618117) (lf 868359) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 125351439925288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769417) (lf 13690912844) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 936859778536783880) (lf 3490077) (lf 3490077))) (node (node (lf 14027202705) (lf 105558888153112) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 138002266234954) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 1044919786011836438) (lf 3424599) (lf 3424599))) (node (node (lf 1279072873654468620) (lf 918820090991247388) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9445602264933595545776) (lf 15435874356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040902862) (lf 1130534358689366042) (lf 16040902862) (lf 16040902862)) (node (lf 9328558104) (lf 999900283352629284) (lf 9328558104) (lf 9328558104))) (node (node (lf 125905692565667) (lf 94564040146984) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697804) (lf 1026922976333447226) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007723) (lf 1130534362313244752) (lf 1007723) (lf 1007723)) (node (lf 112159514787892) (lf 1071975470918910040) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 79791760533807327459983364) (lf 94560953106456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703017) (lf 94565113954348) (lf 3288703017) (lf 3288703017)) (node (lf 104576584825608357357961290) (lf 136353133035596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3440941) (lf 6051225687487578062860) (lf 3440941) (lf 3440941))) (node (node (lf 29138736029715) (lf 13690830872) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816351084699) (lf 100062672109620) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400242012121219110) (lf 138003608223752) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539297) (lf 127555698081814) (lf 3539297) (lf 3539297))) (node (node (lf 6375858207) (lf 837755298369716252) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 900819986804178998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007715) (lf 1130507971215212582) (lf 1007715) (lf 1007715)) (node (lf 819740903416971292) (lf 972878685722574886) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 127005875298467) (lf 426024) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 112163071557696) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 101165002031112) (lf 17249018049) (lf 17249018049)) (node (lf 100061598367755) (lf 1044957173300052048) (lf 100061598367755) (lf 100061598367755)))) (node (node (node (lf 112710479126669) (lf 1026915279751708696) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 7379562415175108132908) (lf 3691405347) (lf 3691405347)) (node (lf 15034212558) (lf 1117019159478976598) (lf 15034212558) (lf 15034212558)) (node (lf 3506491) (lf 127555697999884) (lf 3506491) (lf 3506491))) (node (node (lf 10604437650) (lf 123152416636952) (lf 10604437650) (lf 10604437650)) (node (lf 11732417495893667069982) (lf 109956934729780) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136355080093924) (lf 1130488178797658132) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342703) (lf 7969741122048971030554) (lf 3342703) (lf 3342703))) (node (node (lf 15101075613) (lf 8265060165114212745244) (lf 15101075613) (lf 15101075613)) (node (lf 15638077641) (lf 1008906378532306998) (lf 15638077641) (lf 15638077641)) (node (lf 1728691) (lf 138000521003056) (lf 1728691) (lf 1728691)) (node (lf 105557411561483) (lf 909828291610361904) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 90068884532267569981440010) (lf 12482723880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322191048) (lf 136352327729216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 101166075904008) (lf 3211529) (lf 3211529)) (lf 1116994971498381370)))) (node (node (node (node (lf 1597579) (lf 125353654517850) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 136347495612456) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470487) (lf 9150593976835685220424) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293463) (lf 127555160375304) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 1026920777309929496) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 1026915279752052780) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564909264) (lf 1117015860944126048) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162443) (lf 828759098391920660) (lf 3162443) (lf 3162443))) (node (node (lf 102815008792731) (lf 85769020833820) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 123151745499188) (lf 106115691389105) (lf 106115691389105)) (node (lf 892973) (lf 1130534358420930582) (lf 892973) (lf 892973)) (node (lf 3219847) (lf 7010528450110397169700) (lf 3219847) (lf 3219847))) (node (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 900822186095870010) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905775456441) (lf 1130525565012131902) (lf 136905775456441) (lf 136905775456441)) (node (lf 1026915279751708683) (lf 114361557975108) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 15435874344) (lf 3288719399) (lf 3288719399)) (node (lf 12691792317210438467608) (lf 13690945612) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162407) (lf 127557308121096) (lf 3162407) (lf 3162407))) (node (node (lf 5570207763) (lf 109957203165208) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 125355869110316) (lf 16644513974) (lf 16644513974)) (node (lf 13134604257418382426148) (lf 137998775795720) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391835) (lf 7969732112650693017622) (lf 3391835) (lf 3391835))) (node (node (lf 12684861595) (lf 1026906483658752028) (lf 12684861595) (lf 12684861595)) (node (lf 5570650179) (lf 7527109351664846848054) (lf 5570650179) (lf 5570650179)) (node (lf 16040902862) (lf 1130500274499485732) (lf 16040902862) (lf 16040902862)) (node (lf 105557411430411) (lf 8191327236412815376420) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 125355399856260) (lf 11543085096) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 102261695660090) (lf 5436465227) (lf 5436465227)) (node (lf 1007725) (lf 138004683096174) (lf 1007725) (lf 1007725)) (node (lf 6040223755) (lf 127556905418820) (lf 6040223755) (lf 6040223755)))) (node (node (node (lf 221195) (lf 5771690008) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 7379517379178834346028) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 136347495645270) (lf 6510321755) (lf 6510321755)) (node (lf 3211569) (lf 1044925282898968588) (lf 3211569) (lf 3211569))) (node (node (lf 10182728842672787832836) (lf 126450683002904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224218816401005428890) (lf 102261695397940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608643239) (lf 1130488178260787212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457381) (lf 909809593067536406) (lf 3457381) (lf 3457381))) (node (node (lf 1826975) (lf 7527136358968959959068) (lf 1826975) (lf 1826975)) (node (lf 126457663258818) (lf 918834385313693750) (lf 126457663258818) (lf 126457663258818)) (node (lf 811059) (lf 1130534359494672422) (lf 811059) (lf 811059)) (node (lf 85767678558219) (lf 936839987327434790) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 15436529831) (lf 918834384642424872) (lf 15436529831) (lf 15436529831)) (node (lf 1712209) (lf 12885606464) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 792716001010696200) (lf 3187075) (lf 3187075)) (lf 100064887128118))) (node (node (node (lf 112711552966797) (lf 102258474123288) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 864785693569187884) (lf 12282388627) (lf 12282388627)) (node (lf 123160269275294) (lf 1026943867054456922) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 5682272796012252938260) (lf 3277119) (lf 3277119))) (node (node (lf 13745439023113) (lf 125351439925272) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309471) (lf 1117002666804314164) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030211084363) (lf 1130500273425743892) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457393) (lf 828759098794573850) (lf 3457393) (lf 3457393))) (node (node (lf 123158188507292) (lf 85767947468828) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663051) (lf 8486511180285328752694) (lf 1663051) (lf 1663051)) (node (lf 958517) (lf 1130525564072607792) (lf 958517) (lf 958517)) (node (lf 123154631229480) (lf 127555698294832) (lf 123154631229480) (lf 123154631229480))) (node (node (lf 837764100167843978) (lf 105559156588584) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322158224) (lf 8412634141893413404744) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 936838887815544840) (lf 3178765) (lf 3178765)) (lf 12885426187))))))
set_option maxRecDepth 524288 in
private def p27887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36148848d28a23715b42e4856f16720a2414581a5035a035465484c70b52105288cc25b061d1c4e38a8712a22f34ac6b98d149a27344c88acd731a51444e2bf826f051544461008d64a17f0c2c85f9014973716f485f8b9aa183012c2de9087039e4304692510f863e34a285fcb9105e22fd229bd0bf099e14da886c26f0511442e03385bd03f944260b18308a20f05648564d7382c235ca881c0670b7a440a882c0670b7a00ac0168ceb1a02440e0628141025541f6056907ca2030f4429d50fda1fa26fa87fcd250a0e34b287ec25121fe1e8c84c90fca1ff426487d89bf21fb35540f28cca88f711ec66050fb89d214e287cc3dd0a7543de1e290e4a1eb079c69c4d3b8afe34ea879c09b0a7543861de853a9a7709bc8704ce19a76338467250f1a06a359a2f2c0690b7a07f41008203030a1792877c70d0c8543b66878cfd198e43ae07f80f0a1d3029c0518cbaa1cf07840f28cc29a77082c1038d3a8bf31c342fc50d38096079486950e5a06a3562871c0ab011d4386144819d0599437e397866ea1bb02d424c8180a1b7026c18450d98afe0a2482a8598a1af107462e50d5825e045a670c20519c1434e0168054a1a316f42b8856502ba42641598308a19f1c7c30050cd8522421a7ffc5630b8a3ffc38250cba0ce36d2849c56321261b62864c5311919431e05890c58082020285dd0bb0c85430e305871d0bfd42361e5908ca183061410050bf831a0742846c065211942de0a1817aa10700841004d93a06a35e26b9c0672105001e03082070146001a3d1cd93214e424484c87a31ac533a630d80f08f4735cc6ca8d932132429c0ae87a319d1362e02a800101e11e8e10387a3216e02742a183cd1b1542de05a85431b151e8e03587a30a0e361a85ac07104ba180432fc71f0cbd35ce84c8d729b2742d40c890b71b2542f630d90bb8e1a183a6c9d0b50322076c2738d928c97150c66945df8bbe34cc0aa8d088bbf05340a88d1c800f090c12e90810cba001c02485df1a1e192c81a81f50a0e345a85cc05f00c2349285ac065216636542de815d060a0c2418582a9055602b404e90ad216a42e46b18d131ae634a4124814d00be0ef40249081014e332a85ccd732172350283ec065028641f285cc2051ac542de15481d88c5b1bd431650b58b7a0c241548d411ae6079c66550b38b7a066410050b1835a318a857c5bd063e0aa4181503185220c2c81845e5847e012c2de808f2102183c18585e50606190c14881cea0ff41fc8408db720f6070a856c13d213940c612e9031039d42ae84f90a6a1531c7c31450a78b9617242de82370476428e03490a2a14b08ec851c1930401428638f860ca13f05742de83250609365684c8d94a13b16f484dc067025142662de815d06420c1284bc16320d5425607880550c33186438e85f4a1271cbc38250918b7a423e03481fca11b0eb41ca501d80d640722f5c5eb0c891bb639286eca117191404785eb0c25420e2de90828387403c6de41bd837a005c0e1508986420c0a843c18d039d42162408dbca107032c096508184ba023c32e871d0c1541fe055825d0cba177c305808f077e41e283ec03f010141ee1e29079a06a36ba83bc19103b141d60c881da8dff15242f7c5ef0dfd41ce00c802503751c8639085c4a0e315bc209506f90e610c4437506d87be0eca835c5bd20d3019c096506787b21202829c3d9093d17ce166866f0be61c3c2cc419da0a619ba0cdc19b033a15e2832c44520c713c42d5506188ce122a82fc5810b2d41760898134a09b413433750558e22198e3928662891b171424690550e45416e2c785d7057216ba2f8c6d30be21a2c1885059832e009a336c72f0cd9415e22f825b2019415639286cea0a71cbc3305021851619962e290210cc91c2607582a28d7b1c242b146318d7a1cbc31846278be2189a828c05308663792827c72f0d794136397870e8d671cbc359504b8b7a0b6c16e828103f5412631a90478e2a1992212c58b085e03ac21250458a4e0eca821c4430baa16aa820c5970912100638987150da10fde1fb8095080140fe0ca8193205d40f6817903b80d2064c0fd5039818e039a81bc345072140d603583d3068a0e5a2d9c5d50b6540ce0738021037d40c631f871d0cb90b7e2de82e505bd40be2de82dea05b024c04a8478a0570ba42e95029812a026c0be50278dea187226ec4dd09ca15e2812c099004d408e2e286dd20431c543934197832a065c2bc501f87a60d7280ec3d5072d406e2d5858d06c940661ee809ca02f057c23c41838b1a16c20bfc183012605fa80ac5bd178d404e0599011865e09a21c8c06b07a60e4224ec49d0ba511ee668845319ad11de23d809b08ed403e0af849308fb0f3c23e500d8b8a0c3c39187250d09166e2c2843b0b35402e295856f20130bb42e950078ade401617585d2a00711842dc83850a2e115c800c5c50d7a3ffe39787209ffb16e428b83850a193fee2bd8599097e3fe638886db8e4a1b6a7fbc5b908c214941088ff58b8a196438087289fe715bc7f8c52b0ba53fbe2dc8461070a11727f6c57b0b0610d42cd40d181a2049a7f5c57b0b0a166a7f4c40d081e009a7f3c51f04b2153a165c5bb04ea0bc41654fe588be16e4236840508ad3f8e7f18b57086e2daa7f1c42d08622d6a7f0c2590a3e08422cbc57b0b2d3f7e1f283e9188d) (q (ReplayFast.packedGroup 6 0xbde2fa830c84c30a6c1498ffe81d3141c5df400782b6057c00381590296025c02385bd1a12343468e805f01d245841308d0f040200940c98d0b03c643cc68f824d05ee0a7c05380a122c6344217bc09b099e0d9214fd08b03a10986003809b223e001c0af8d1d02b2342481a8d1708a608962838c8c81d3025c2de8185031a080468740078ae21594074909504c2001c17782b708e20a6411283410496052c023829f030e0bdc0e74471a12a0984003829901d215c42b282ef056e08941a08047014e43cc238815f1b7a017c12585bd0bd235b416489d88bd3052c04d80970b7a08040fe802504060e5c84083c71b5511c6023824b0532089405390f30682017c0ac814b012e439423883c922bd11c62de907f22ba080c0fe4341849605640a5809721820bde321870d0cfa0bda112c299049605640a5809b008e07940f1834108e234a46938d21065e450c11287d30d0234921a0c1e303ca0a6414fd0e5059234fc14b832f16a50a5e6b191431a81001e84a8d31000e07946c28d75065e0a7a003c1591a6234ac84a80e90ae2159415b815f0fc209848818d85000e056414b8d2a867f141c6b24297a06a366422989fe800f0564695805f0296024c04b80470b7a05b41979109014e08fc8798da30792420410181fd1aca001c1028ceb218a350a130c0e902b209840af829721a234aa14bc26106164254074829703ca434414fc09304d235d214bc0e904c21f8484a809b0ae2159469882b7217e4444060805f0296026c02382971b3602a41e0808f0c161834307871d0e3e1c342fa85e10c521a8432181d1099e40d46cc8453022e04bc14f8339000a0c361af836700b10a7e0498097008e00441c4802900560e640418cea852f440c14f829722220304023833f03a2191436590351b320f14186433f8136133c8958da0861b32d402f814b008e16d430985e9011e029c8b8830d00221a1419f83410e0f1c943838562a20740d46cc845316f542fe126916a9a6303a486847e1a1a2367a130c30b212a03a42b8856505de0a6415b826102be27b404981e504d235fa238c15f1a65098685f829916f6092c185910302b2052c04b80470b921f845ba841d08da11c46988b85206a45e424c8d2d011e0e143078b670e1a0edc3218261218145e60ac809b012602a4697917789320dd41ff510396f64394089895102de2e142368b74a1cb16f45a4509581d205642b885651a4643440af82b71aae357484a90f708a6439287bc5bd16f60bc45e050958136425407490d11aae15c42b282b702b2348c2de90f71aa20b245a488b301d62eea87bc15f1aba03a48688d57049e43dc0ac8d2300be052c04d8097008e16f410081fd004a064c10183971a7235642298be71aaa0cbc6a980a7220545d602180e6a2e7011c0f1802f00a945c60188d96a223025c2de8185031a44428b7c2f11165353e6b891431a9d09860ac81e503c60984693516d848e08f46ba516b8a76368a8b4c09b078e36f48b3c4e90a7d440e0f39080a12b14ec6af4d8b805600b4671910319f5187e1278d708bf7011c2fd86cb0c8a073c0058003212917ee02385fb0c3e362a83dc3c920f542ee85d81d2a2cb1bd433f5163a2a233728b0c3c5206a345a884cd7505323442112c09f0142337c1978224a14716f488450a18022023c85085e08ca31b2c3284d3f8b7a34fc8518d608d03063417b867d0d021c3436586430c26075404784cf079214f483d515f811e184437a867f05ed45768ae8d36a287064c8a1515d859235c234ac70d0d29456e0df9159832608da8abc0c322a5455616482f8a2a7056c07b515180ca16f410d81fca29f1a04365862ea29b430c047514b8082087c0c981baa29335841648d74a28f01a48595145a2460c5a8a1c5bd00d208640ff51418bf2180a89ec2c903e544ee22f840508da116289cc46d192d425e2de8d1382c60c1267cc06103e504a62f99133025235cc03385cb0ae215942e48159215a42ac89d82b0825344cc6b99139212e342c03385bd02b204a409d8d1319f1425e89985f3227a06ec6b985710aca00840c89097056d44fe12a8316a27b019c2de801502b204b289dc2b72166404c11b5139a266019c52081a502b241ac856802122722ce40d48ac4a273172c2e485bd040208e289bc233047202bc13446718e4a19c289ac09304d144ce6608d351a5241c42d4913306f21122899ca41120e014c2208c28a2630cbc157512f816609a2896c6af0d061822303c6510d96181a130cd21015e08961128260a2570ddc1b1512980ca02bc11290c4a24f427c69351238e261a1a689c0ff120d33de2cc8cf58b8a1c4439287229737199c324c7010c9117ce5c891230be62e6c67b8d7302b241ac67a80210532076467d4b9b8be642fc5cd8a41224e35cc0ac906b0042241c894832f199603fc6895129a25232fc68881e503b23432894c0ff053207646625127920e31ec89380eb02b63422893c90701f631ec0758d08a24716f4891912580ce031409d812aa247448468489071982040c6948d311a6a16a415f5121818603e288fc53b1a3d17ce2f99014a23b16f418f83028be717cc5c8511b82ba427c84b90ad0042005485381ba8d7f1c9435f466f89da131a1fdc37707f517ce13a85b50cde32bc2bd85850be519be13a8b390afe29042da85bd059a19bc39786612236) (ReplayFast.packedGroup 6 0x34007811b05920d8426781d103aa078c1788297065e2f9a07ac60d0e3e1934314814f00be41e407a829d0a05134e0a783bd00be16d46588d5d1ab2357c64684730906107c2698d0c82f704440bd8503191a305c1ad85311911140e306871f0d420ef4088805f0a0641e20bdc60d0e3e18a4305871d0bea053c04a811100be001c0238005001a016408d811703c60b240978297065e05ea281c38907363692269c0950ae2159407d91310301134629d82f6872f403c6cd424d80d60e5a121c243049a354a23ad00f08d6432a22accef22a235a21c3c36b07d50e0e03583950b9233a4163ccb701390a6e04a826485270f3c1ee8db684c3001c24041118222001c83340f58c1e1c343218d7100d242cc6af82ef0682001c02385bd1a9e078c0c38201039e0084148829901ea347a0fbc2410496354a0c7c00707ba1202088d0351a2a09846de8dab0222029c0508d7f19e2427c6cf9151031d044668a82611b7a36ac0888d9f03ee35b428382931aba11d43d1429384c20a4c6bf81e514810a4e00385bd1a620c120fbc007008e16f403490b3212235741008309060a080c126818503260a441858d4b03c6073c31f871d0cba097445841119a2a09846de8111228e063e1c38d6c822334541308dbd078e017c0a78047049e023c306871f0c9a35740888d6d0a0e0b240c681f6822309846ae8d151b7a0f1c02f814f008e093c04786110dea19fc2278455197216d40888d7f03ca15040c782f9202a0a6c14985031ffd063e2a0805f029e093c163818f09a613447ff411180d2183438f85e10c161c742ff826100be011c2de915103fa08046788203030a00ac17a8071070604440084d29a1323552674c06b08a132de05783ba88a30f2c05b809c85ef36546d14261a06a098217ac02b00e9063e047860f0e1a190c14f81d3031e0a6c2a08ffe84c30bd468a84531b5e1134228907b02a2017c003804705ee359c1248ce91a823664694808f0c1a183c308871f0e1a1bd432686430cfe32dc1304d29814e34a26a0cd670b7a0b243fd80b5013933a61e682f48a0b025413442f79a2a114c6d7907b02a2017c2828d4105ed141605380a11af2454467642f588a6369c0548d151b5e1134228907b02a2017c003804705ea0bdc6b38249011e183430786110e3e1c3437a864d0c8619fc13085051b3232de84f87a28a0b369c6d785bd05921fec04e80b30a8635e2130c249000e16f46ac82611b320c2418282911a8509866ac818d049232dc0a8805f0b6a0b240f981f705f21464282826085ef011c2de8069216608046ac8025030a064c1268d45011e078c017860b053e1c7426782f685eb114c6d380a91a2a36bc83d815100be001c02385bd012a35046b38249011e183c308870d0dea190c33f82f519d20c2418282911a8635641548d869a87011c84381e51b0e0c7c6bc42f588a636bc1248da702a20b2417a830b0a8609a46bc4d41813234542298daf20f6054402f8007008e16f485982011ab200840c28193049a351404781e30c1e1c3432181cf052203d41848d6305323662698c31f1b21339e05380a119cd052e0a5808e9a53427c6bc47d38b9617242de806903fa080404e81930fa534561ed853a9163427c6bf43d787ae14ea3e9c0b104750a56056809c8297183c2fc8058800f026c0ac814b014202a40038cdf1a5e423429d87d2800f026c2de815d02be40d414a853b000e22c46cf8dab1b7a0b2407448b1852a16f45e08007013614ec14a903502ba056c1648d151b46366428388b121ae3672458c15d0136052c0548007059234a46cd40078136001c0a580a9052a057c0ad91471a1e35b46b48c61083a35ac1ba8d3106c50a560a580a1015240d40af815d02b6001c8a385bd19d232d414a82c9116236ac6a08da9083a2eea6a0c09b029602a481a88b11a52369a458c15f0136001c0a580a1015214ec6a19147196a057467482c902b60a542de84530a0e35046dd8103116135060a580a902be36d404d8d29812645da68cc49907fd0a566b18cdd211a34620a5c0070136052c81a91670fa5052e0ac8007228e42e40a5809b008e0a540ad815d02be3504694808f0c1a184438f86f50c52193435086c922ce40d484a908b20fe030408d82c9215f08946cc508b9a3e422c6d150958b6a32cc6b290f11a1e35b46b8841f1919422e06082c9023541fe68a8d17053a0e3a809c5bd1b0b0b245e0429582b2001c8a390b90296026c023815b02ba057c6748d41196a34a4164808f0c1a184438f86f50c5219fc87990351a86358c14a80c102290a5616485b508c60e1c6d58cb708a2405414a82f8870f0b242de83869ac734742298d169a8736f422990789a833504123824922ce368a6a0d1471aca459c30f49ff8c3e27fa698c4e71add34a604d853b20f645a41864ce99b3e40d42298d98996b43c42298d6c93ff35941248da28a03404c15842958a02141414a47e1812609923e9c007228e0564365c1290d0343fc69b438f8a0e0e3a30fc2470c3d13fe14881d888eb42bc6c844218bf21ab21c3c507178d0a7612382c9001a003c08d838703ed0a5614e82951ffd107e06084530a0613fc08d811708e611d416384670842107c7ff46458e1a33a2309c25704b228222f4c60b011d11c68b682411ac90d061a0824d049e355a1a0cd5f0496368a186d0351b55))) (q (q (ReplayFast.packedGroup 6 0x11c68f8d070486357a08bc3bd0132011c08b8d511a1e018c14c808f217a43b219fc0a9077a02640028129008e16f469b903521fe34b48a1915103fa018c6908cdf0406023c017839f218601d2186c12d00420a7628081d8852f054c68f8d17049f141c6874243853243aa0ead0ad19e5063e03382968233001400380a1015233bc8568d2e8223001400385bd1a5635940338110822f001400385bd1a5a359c088d083025903d60a981571a3a35cc69940e98e06013e347868d062d0016088800511e2013c515400f8902367a006d0f717cd00160068005000e003c83d80e903860f1c23a830c81d300340028db7078e40d46d3400fa1c2003607a8111031e003468a87a3048628aa006c18f000a03d4088805f008e093c074914708e2023c306871f0c521934350811903aa404c6cd82f7206a366419f8507071e0e34006800f0732045c0fa812f0406081c67580b1010d075600280e9228e04446b484d31ade0ddc273836282330014127805f008e063c07a80e9228e11c4047860d0e3e193431481d50232366c1e8853f09c6368208cc0050222017c2de82c90fe2046c08c800b017604bc0f98203040e08148808d0519de351c29d8043012a02020ead1471ad20f4429f84e31add03a6002824f0222017c02380e90682023c306871f0d420a741c182f7206a36640ea838e87070444809429d800a03d4003829d1aa2356c1e687d2853b063c08881e5145503a600280e9049f053c1cb867e81d3093c07480f522da063c088805f008e16f4047860d0e3e18a4326829d1aae0b243f8811b0232002c09781f30406081c1028ce3218e34e214ec60f0e1a190c1e8804703ca14da074c18f000a04442de8d5b01d2366a127d101031e00142de8d5b1ad2366c1258069040207f40a78185040618ea0c7c00501ea04440038d7d031e360c6c983cd0fa635842838a291b020ddc60a805311d9063e0c782ef000a03d46be852f07a213420c7c00501ea35f41e68111000e0e0c3e98d60800b00141e183bf0a06063c83c417b85920a645a140e983ca05ea002cd15000a36542a180e88487079469440e981ea345400287a31b2a090c02f8007008e354c074808f02a2419c6bf40e9800e011c2de860d0c1e1c7c38686a10c8603a46b0806904020c2469f81850522078c0e740e9a06a35e4088805f071e0cec6bb4005849e150c68a8005228e27fc02f80470222093c458814f011e183438f86a10c9a18a4305871d0bea043c14e400581d2001c2398d15049e22c41278543083e01a468a834100be011c047860b0e3a17d412790791abe0794002805906d63692002c05f008e023c306871f0d4218a40888029000a0004001802b0712045c31d8cf3073204bc1018088883f34541a08455049d03a61278d1513e2451c4ff88b1029e017c023808f0c221bd4364860d0e3e1a8432686290c161c742fa9147012a3454088810f000e0f64074841f053927c61ec867f1a2a093c1a088b11a2a02642de8455040207f40c282030c76150c6af463b80be011c047860f0e1a190c08881e52102073c14890f688ab017c023808f0c1a1c7c350864d0c52182c38e85f51a2a04440878543053b41e46b8915d053a18ec1f28388849f03d468a81111aea360c22a80f500d242cc6a981ef049e053c088805f008e16f41008d3f030a078c864829e9163150c17b463b8222017c023811b0002002c02c825703e511562de914917810e0e8098d7484870d041218d9482f70b244f840f58222001c0bd914701ea0ef431d853b11620bdc1e38455070522c683d8111000e11d407443838706369a31dc3bd07860efc8b3907881eb427c07a817b228e044400384d30a7622c4809863a9163366c17b80b719d222c231dc4551ad1134e26990130c75134e1e68d6888e7120433f40e98b7a35b46de9035059203a46d540f589a6427c07a83d90cfd03d60bd914707b6044407a8d6505ee40d485740f582f6451c1ed89ff00be011c04786110dea1b24306871f0c52025408880070b7a03d420f8d8507b235b220fd14700be16d42de8bc1191a11cc164848321e232cc20f8d0f01ee05f405c90d48cff053c0a88d9e82f7427c0bd41b3a176023a0bdc17b0366366c05b8111000e19fc29d82f7206a22c66cc809d067f01a419f88228cff05ec0d9863b879a366a0d9c00703660ef424090e120f636f41e3830c88ab02dc413809c8367134c0a7817b0222017c02385bd01320f6c1a0808f0c161c742ff85f50c760f346ad8bc1059235a422a9143040207f40158d47002e00840c2820303c645cc0d9807101b604bc0738d048a831c7c350417b82f6001c2a084808cbb01a404e463f80d60e522a0c3d902f5140e1e083bf061905ee0bd84d38222001c413829781660272112c0b302f905ee088805f008e02641de817b1b3e054481a83db1b320d0417b808f0c16183438e871f0bfe1a8414b800509a608946b244d38b7a45440fe8ceb04060e7c03a4297871e0e246b2839f22a233aa0eac33b1b2d05ee1de811100be001c02385bd029e0f6c1a0808f0c1a184438f86f50c521a84364903509a605ec0ea8d8507be172414b847307c60e2461f90f122a20eda14bcdab1ada0e248a8839f19e10756023811107b60ef402f814f0682023c003860d0e3e18a430886f50d9240d4269817b06ce183c38686430672) (ReplayFast.packedGroup 6 0x7f41008193047602b41ed809c82230444003400f800a33440c78007201e00140078cd683a7001466441c38c22023a0c7c08d031d06ce1df90e2831f07dc0a7805f000a33146698cc71992012c05583bf05920634047860d0e3e18a432681f30406081c1028cbb19860194020907d015a32f404080bb025e0452046c005199a02340af85710aca063c15b8005198a32fc23d829916f5063e0ad808c82f7001466d408d811a04660028cc0811b023408bc0051999023602f8d150b7a023403481fd040645448a1814f0232045a094c5311721045e002811719a1046605b83cd0139045e0028cdb078e33140258005198a334c6618cbb049600d41cf80a5229a01d2046c005011a045c07a8119199a15c42b282b70b7a0b240948d591a2e0a645a44129859215c42b282b70b7a04a40c7817b177e093c28382991abd05ee094848102f5063e1ec901302f7114c6b182991ab904a616485bd16862d1c229850720ce36f208cc11701ea15c42b2808d056e35946a88d0f0532419c65a8b7a822f0014660808d000e43e4088c5710aca0adc00285bd198a32fc666847b02f503d63409132817300142de8ccd19a2336c1648507177e419c23d408d816615c42b280fb20220aba007c453000a16f46c28ccc800f331c002c00f213e001c0028119001d001e0078005000e451c0468117215a429c05c90fd2236338205cc005001e045c3d18007011a019c84e85bd060a0c240b9809d07ba0aac07a8d1102aa35fa046c00f000a001c2de83090556451c07a85df21f20a72002d03502220012045c6f50c2d001605c80f5011602340078005000e011c2de8d231a4e079409480692122080410183050612061481841299a2a0a7208cc3d70f4503d681a800f01ea045c68a87a2822f427c00740f5801e15c42b280f5022e35cc149909721460c7c1594117814e003c002912681eb003c07a81171ae6434208bc5bd001e001c18280051a4608fc8878d2681eb03d4088cd7321a2003a07ac0b9001e0bbc0028d271a5a348c07a83bd078e134207ac1e5000a34b4031800f000e011c2de808f0bca183c692870d0c86433418440b9801e001400385710aca16f41828309063e4454159400f81ea063c00280f5222e34ac2de8067000e04b40628d0101fe02e40108111052604a4031800f1aae451c6b281190a0e0bdc08b81b302aa43e46cf41b3808e06cc0474117877a459a007c063000a03d488b8d2b0b7a019c003812d018a340407f909d025e044414991051aea434c2fb871f0c02003c0aa8d9f072e42b4675839f00e5003e08880f51aea001488b8d2b0b7a019c003812d018a340407f829321a617d438e860b047e018c023808f077a0f1400740f5a06a00140948d1501ea451c14e8d73052e345407a9147053a16f40338007025a031405c802102220a4c6b9861f008e045c68b8d031ace03fc03081b3011e0ef483d84811b5506ce02383d0822f345407a9147053a16f40338007025a031405c8023004204441498d730c3e011c0318117011e0ef41e283c72109045e0028129228e093c023860f0e1a186c08b850709fe43b208bc60b0e3a17d40238d07005a03fc02b83671b7e139c1b040f5800a001c07a81111a2a0d040d985bd00ce001c09680c5052635cc08b82c71b25045e68a8341022206cc0338d73052616f4003812d004202e406281170ae2159415b81d503a60f141e383bf038636da0e9d10b0406018c2de8067000e04b406280b9213a04bc1498d73008e023c305860f0e3a1c342ff85f50c360e0c12181d31b16343467d807101fe338c02a821f21e9074e0318047011e183c38686430c161c742ff8203000a04a40f290810a6243dc14f81d3070a000c0c3829900ea342c10f8cdc8487011c6888cff0486354a0eac38d04c207520d9c005000e34dc14e8d271a5a348c03183c7036603d683380f48367079405380050252011c19f8d09053214c40d9433f80d216f4841800701ed093e1278d1e822f16f41008116858f356468b8d0303ca0a6407f85fa8527001c8568ce6823345b42388d60822300140948d1502320bdc0888507031f40d46cc41118222046668a80070b92046419f9147031e0a4c14e83df00d60b1c1ca433fa06a34541a08119000e063c19f438d8b7a019c003812d018a02e46b980050252011c03183c70a0e354467e8d0f01fe0a64078861d0dea184404780a1215a33920eac00501ea16f40338007025a031405c8d73008e35c46de838300c241ec30e86f50c220754047433f800a04a400380471a6e348c696829d00c60f1c8a1915120ce348466f80f5030e078c0508531053d075605081d4853b00143654119867e046468a9147052635cc2de8099000e04b401085710aca0a72149c0050252001c6978d3719d243fa08cc005067e0a4c07a80991a2a001c2de8341071a35cc0968021017203141009035022e0f3408c438d879a34ba149c099000a04a400385bd079e0a4c1ea8d2f1b4e04b42838021040235a219fc0991a2a001400385bd07b203d41c691470c3e0cfc096802103b640d41c743d183b2183c1488644871f451c002812909ce35bc6df85071b590e3600283d901ea34541a080a90132001c2de833f1ae604b401080b9018a080481a8117877a00140948047022e0184047860f0e1a186c1c185071ab2345c1218d028707)) (q (ReplayFast.packedGroup 6 0x1c6c2cc4cd78332076a66ac19f034215e2669c5cf0b8e0a04668c579034240ba667c6bf0d9e122a666c47f01260ff2665c0b302ba0272664c0b302be0272663cfa106d63eb2192c3db06c50c060ae83250601331628d88b099873fe42cc4cc184b2403265fc6cb0a1532f62a48cbb8bde1c5a353c6a7197603fc0828eeb0a0e3b1a65dccbb02063a0c2838e8c99773a742838ea89973175465bc2bb0b5d32d622983888c0f081c3034cb386de0dac771460780e2181c67c4cb1829a030408a40df8bbe102a01dc03b01bd305625a825d8b2215e2096c23d04ba04b467c40898996149c2948088977f058406580fc86bf0f4c1af4b49860a0b4c34649ffa08e1a1a08bc233046e04f41168119000e0b2408b49f185f609ec14f48b1894612fa3e9c4910db11cbe2eb85d28e5b182c367472b8ae613121afc34506bd1ca62bf83c68e4f0f1c2f7854e8e4b02c4042472384da1794144471f8a2a1b4a38ec56f0831143628c872109a2143238ac5d9093d194e26886528e1b1b3c244470b8e32165a382c3e70a3a0eaa380c0e508311bde25984b1004d1bd689183108de305d40b7809c8dd7096410946e985ca174a373c44108251b8e29b83c68dbf107c2a885968dbb0b8c2e946d58a021b0a167c26f059d1b4e03180610d891b2e38986ee8d9333d42cb46c5894a143a14ac06505291af600a81ba8d770eec31f46b9808606fa0abc157029a1ae20abc1571d5e0554784415782a6053c0ab8eb48d7305440a78edc824b058406581248d6f14ac1dc46b1814a00dc1d380748937126c2e946af82ce03da354c0b704c91a9e35380ff020a3b9a353ce8902063a9a1a4c349068e15e2350c335065a174a34fd0ef039d1a7605b82688d370084073469980560dac1d38057228201ca346c305060e0b9c346469388be0e5a348c325225d1a3e164814f02291a3613d902e8d0703dc011835c8d030f7429e467f87b20d9233cc3d906c519ae1ec835c8cbf0f341ae465b8512198c342830e8cb3024c182422d845e08b42e943238646174a32ad03f0375022e045838c8c9b0b1408a4197832e0702325c5f900b108d61c98660846308d42e882308c8b146c1e84643883e17b4188463d8816177c244463b814600d4105863887f302d41fc42b5818603da156c2ad0ad60ad231cc05d216918de030913c870f02a41c34633808640ca17ac05d05e918a62dd8d3a8c4b010c0dd4059808e016202ac04700a9015e02380568a1b16dc286450f8b6e143a285c5b70a1514262db850888b716e422d44578b72115a08ac05f0229073e02581ce80eb017403a41f580c207d208dc05f023501c602e80708717018c1c541d180960742079c04901e503c602480f08713018c1c4407380ba01ca146c57f05190a2e2bf828a851f15fc14742898afe0a222ccc57b0b3111762dc845c88b316e422c42cf8b760b3a166c5bb059916762bd859c898315f426044bd8afa12f225fc57d097d187e38a86bc8c3b1c54373461b8e2a1ada30bc7150c49184638a86dc87a31c941e8460f8e4a1a9a306c7250ca9182e392863287071c341c146018e1a18f22f4c71d0bd10cfe38e833e8bf71c7434f45ed8d1e1a322f3c68f0cf11796347866a8bc71a3c32d45e18d1e18e22efc6d50da5177636a86c48b8b1b5435c45638daa1a7229fc6d50c6d14de38086f08a071c0437445018e021aa227fc7010d35134e38086de87271cbc1c943438e5e0d0a268c72f0dd5124639786e288f71a0c37b44758d061aea239c6830d5d11c63418698871f1bd41c743418e3e0d0222ac71f0d25107e39685c488171cac2e243d18e4617121e3c7290b890e5e39385c4872b1c2c2b143938e0a158a1c7c6b108150d0e3488342802317b4008438d8bce00421c1c5e300210d062f08010867f1774008430d8afe443217bc5b922750b862c6906485bb010c81c408980ca0222042c06501090b6e0358392840301a410041fb80d207ea0ffc06903fd0b662de82da81070194041408180ca0202043c065010d0b1e2de82e0855716f416e429f8b7a0b62068c06701a1049e0338126824b019c092412b80ce04aa14ec345203d00160028cd6852f001466a4293800a334a130c005199d093e0028cc48487001465f421f8a4e174a0fec66703ef1c0432c41b382b603ea096c65f0c9904462ec82e91fe1023e29583b28067057c240400f8922405a006c00d001e00146688ccd00c6056484e813b025e42b46b98005199232fc8748cbb197a090402481530066044403886010e3e18340d9808f19a60f148078cd68223001410182072216331a006c00d001e35cc03385710aca16f40ac830c801b003c03385bd02b204b4010800d0b7a0802006c00f1ae615c42b282b7000a33340ac90ad021e17cc6b9800d01eb0014665400d865e003400285c9198a334465f8cc705320e142838b6719b644041db40b9835a3fea007c00f228e02e407a853909c634d205cc1170172003c8a390fb000a332466d81f7022102e60598269000a0cbc665408d800a3362007c119022e023400780b9201e05ec0f9c1f303a507de80781f3800a192a088c005198e11ec80940b9811a001405c8cc503a6063c002847b1456452c87340b98172056c08840b9801e02e400341d5800a33420c7c0690b9617242de90a503f9003e87985c90b96023400780690b7a) (ReplayFast.packedGroup 6 0x354e289851d0a36312a6a8cc270a6230a26a7c46320b9352e25b802687130cec1cd8388927f06640fd492f82b602b485b49239a9624fc49181ad125d24fe0d481ab127d352e485891d035e24326a3c5670ada15cc6a2c19b03b5037e06f848e9a87125c2e94d41862e123c69fc5df0d1534ee06a841a9a7315a42bb82b6862b0c54891859c8e17096418b4145828a174a2e2c583084617143854d37898a34d62b984189a67082c03a4d31895e1312697c7170b39158e0f882ca86e3158c1b84d2b8bca0a3a694c5830b2d349e2cc9055051513063a184c09a4b38dc1d18dca9a471d848894d218aaa0a2a68fc7110cc61cca68ec5971a2f0e4c3874d158cce19240f54d11894a145425f4813902638422b1c5630e31343e27e84fb095e132a686c663051d342e295807f077534263888d078cc60a223b3c7670b391156018805706ae11542fb474f8a461d3a681c51b0efd1e4e2c782b90f25196e136865a9a03096c18b4cf7846a0a22674c1e103c638724f8c743051120ee0f281051d2520ae6ef81011ba9208e2fb845506a9207e7148ed501fe3a92374c5bd0dd1204e0f08e1e8ff7198c14546958d2a1092356c1e503c63c9a351c52909991a5635986cc8c9715cc2bb81a28c6f09ec317c2e505b118b60b080f6847b0fac32586ac822b1a54351400b813602540c040018592081c31681150002002c11e462d8c5e18b432886050c6e000c038460785ce174a11ec23d0c0d1fce190832b053d1fc602184ca8fdb0f1c29b85088d8714dc36147df81ee0ada318c2e313e104de31881368dbb16f436e47c78a421f1a3edc5d920551f662c784f90b551f5622284128fa3157c14647c9894a12f23e3c35309791f163e284d3097e154c2af859920aa0a323e2c6670e2e0a343e1c5550b311f0637d854e8eaf12bc3ab47b78b9a0eec24b84128f6b14c425585088f5f0bb4295807f046d1eae29181ab04aa085a3d4c2510a9119962bf86648f3b026400f83648f3716343c9c5d70b591e3e1cb904705111db67b98e77040e3dfa07ec7fb01fa1ea40bb876d022e209c089878f03e220ea3c7c06900ce3bea3c5c4430b5d1d5e27784c48e9f06ac26040fd81fa206239cc3e50a8d03f63ab80fc86130c24729839b1c9d0c261cf83a31dc103f639c811701fa026404b830908fe01a40338f071f320b243a780eb1d911d5e413846d105d1ce63ab87d90fb61e3c67485bb08be1f5423687390f5610bc2bf877f81be122a3abc1170fb205dc3ab81130f1e01a40338efb03e21f7a3bec7110b311dd60d7830c8ee30e147f247678e22198c889476585161d862f2871b0b2d1d7628885d28ea714a42e947518a260a8a3a5c06500d208dc118852919e51d2625f874389a6199a39ec26d01b60a2a399c26d05151cc6032806702911996332830c8cd31c44331830c822f045c15f42cd8b0a0a8e2bd8cf6822f03f40358013003a175c0ec82a305d60cbc1908177001a0b3433487af0ee2045c0dd878b0e6206ac3e287c903e2174c3e18099012201a429387b707fa0f9c12b8f6c8e6301a4399411786420cbc17580690e62045a334c06b05d60c840068177065e175c03280670afe174c0a4851101aa19a439887930f361e742dd911308be1992398c013003a340429481be8cd31444136857f0026007410181bb0516199c2f2904709a619a42dc8731083d1cde1c285088e67340c39982c91e2e37e40f28f288e673c7c75c82991e251cc6035806908be1fcc3bf81a91a0620ac22781f11e4119a6288857f0fe21df440d85bb03520e5c23288070a4e207c4118629894a12fa23cc38508ad0b363e887ab0fb615fc13782cd051617942dd806b001a174c3ec85111a0d0b36032806701aa0522151c01d03b203f415182cd08f21ce406d87aa88f302442eb809708f21cdc39e87330e92044c3a186690c52110c0be46698e66004c00e80671d5a37640e481e30e963aac75b84ed037d18a604c809700ce19a43148ef7083a120477c46298532078c314466980ce37ac14c83211bdd11e606d87af0ee21f04089847901d61ef223cc0671d5a37640e480530f8e0b843da42cd8036004c07387570e621d4423c841a8547006c00980e701fa01a403382cd0eae1d6c398875304ea0a2c330866d0ec209d415144798eca026404b844508861d743b084790ece014c075846d1bcd0b3600d801301ce00740ec80fd0cd20b34684873c859b19a400d801301ce00740ec80fd059a1dd43f680eb1d02373c0f2832f1d090b36334801b0026039c16646698fa21eac137828b0cd214fc40984630fb1204e09a81130fb10a8e2c580eb1a1a0a8a166c0fd003a0764684827500d2019c685828b0cc20b3468680eb0532204c0898e8e9a1b3a0c1648e7e9a17019c3e087bd022603ac73f42cd84ea19b486f82cd0226204c384c58b0e11342613a80670e6e1d2414581130cc239fc74790df05320b32683c45f083d34161c2850e9a07019403480671cae3bb41038eee9a030194034832f046103f604b801b01f933fe1e385ef0a8d1bfe37f83c699fb0f1c26984bc99f714dc2854cf3802600740df4cf18dc6142a677c5bb07a133ae28e840a99b3179466c4ce98a321f7a1dbc3ff076d339e137902099c700ac02b914105e93386048826499bf17bc1e34cdd8af6165c3888cdb8db60f442ab84be99b3)))) (q (q (q (ReplayFast.packedGroup 6 0x1caa888c4030825443e37e87130b3135d606a8d7487b713ac1ed835ca21b05ac82551098a4e1d5a882c5270c0d440e2c28598a1ff37e420c4b7796ee11845b150fd834a4362808c63121fa40441c8434d8ae60d3287ec5271b0b361431850fb8b1e09ec85ec2e7217943e63438316a1ef15dc20c4d9d9b3a195a87ac25905ce195c34383139fc207bc14f82ef062543ce2dc8c8ca1e33be45bc50ef83523be2876c5851db943ae1e890e98d0a0c5a31ac6350271439628f8ac2a17b0b6414f811f024242f2871c527099543862eb86dc9e0f18c417d8f06a1af119c232897aa1ab147c56250d388da31ea54bc51d0a3e2a5a868c61b0d8143362c28b90a19310b463d50b38b063b721a6c4190a4e15d4259834d215e0934062809b079642cc0934d779aee15442ad87649a0f3fec388855f1a0d324e5598c93035e147c3e280d52191432e2aa89f0a193106c2148c671b4a160c2af8ffaa18f00fc04050c59b2e1672861cac50a4632a231ac57f0c6a1784823841f0ab60a2a09ac46702691cb6233872ca183101422b5099835e426285fc1af035a26e23e8d0470fa142f649f87dea177164425b8578990306bc0d689bc9323264464084631335264622f846713212c7e5838461163d42e649f829ea16f2c9422f8b2ca16b01ec1dd50b38776050420c50af83f640ba856d0ad127a118c58f50ad88be119c49d4d778af635da852d0a508be119461f50a5989211846414be19eaa07947124bd3a14a2f4c2308be0a14b117c2328bd0936f06bc4db50a38b06318248cc45f1231427e2c0858318f142763318500a13715ec3645099872e411c369828ca12f3fe42cb509583562722848c0d50e65422e23289969aef3b741cb85551aed421e2c08c50a10b06a451650838356273a83fc749051d41ee234891aa0cb4194624907988d22672832c46508ce25f282ecc9708ca313a828d051160e11a449e505188ca119c49b503980861062391c57f0e4540ce2de827b0b1e15e2818d0471df136166c281fa9987145466187c8a057094418b465b835a196a4d7c1af035a26ba756cead0b2d408e81187c89b0b12cc6c250158bca405268ec26d1a39407e0d58ffaa02b1554144501383de08e2808c02503f51e3e2bf878ea01b09ec31882fb0b1e0ae449f82ae9fff06b44df4f6d88623db42cb4f7389221c3a7b6c7170a061352794c4a30b023fea790c26d0b120e4a52ac5150a32295278fc743051d3c5e2f6913e9e271a1c30b810c9e1306bc684cd091fd5181e2de86069e0f24fc6b24efb835e3be613682889a5734ac20f4a958a2a2a5277bc5190a2e2932391c723083d3bbe2f2828c9ddb0b8c13d82fb05b1312e62585230a422a5a625cabb0a4a312a54ac5190a2e2a52775c583130d3b8e0d688b09dc301b411d4edd8afe1b22764c5b7094a145475bd023097d34261368d088fdb16dc25285150fd93ad61e584131d5f103412648c38862230a756c7110d7e3f92755c3cb07fd2d16889828b04da2d12754c5a306f61122753c0e3004d3a9682a859c9d1f160c746c58516e9166e449859b15b53a2612683cb077530667448c19087a23ca744c4370876230a742c09b060d3a0e174872e9cff1bbc30887c89cef10a42094e578af615f45994d7d85e235f2729cd0f0999358e2c18d629c9f00841004daf813636ba69fcd3f062d1c3635f870c859f043c1674dcb8a3635ba6d0cb2d166e2c0428985310f6a372c6d04e37a0be2cda6fcc0d5051537be136828c9bd70fcc04e4de78baa174a6efd1450b2d37662c18c728d8b14543624dcf8ac20a226e5c4d10df136f61a6824c99cf16ec2bf8ce69b6f1b0c22e4db58342064c2634daf840200941264d5b8b02356c3da4dad856236ae0b080cb024d36a605a83fe9b4f177c2474da59a121672690c3d1072e1c448238d210b3134c62768d309b471bb437d85469b430fa42a34d9f894a34ca6ced047051d366e33082889b3303ac8284d979a1a1c426c9c9ff062d364625280b8998f331c7134d8b8a2a2fa26c3c019037d1006200859c833b0b3c0ce830c9b0b064c2654d838b2e36062c18b1c9aff13ac278835c9a3f347c7f54d7d8dea3faa6bcc1b9099535de823828a9aeb06941474d7384b61c9a396c48f0e5a04d26b8c51b194d35be67a859c9adb161456d4adf8b7616dc56f4d6b9fd62b6a6b4c5b71671358e21686c8847b02a411e40018482000231cc0a30c711f1628d87c4999b0f3c6664d47848e4552699c51b1ac500d601a8d328d33029434c4389877e0e22316c0cb0c591ed628987b485eb028417a4d2d80be018c81a8d2c825716f409580232136026c12681630019166e2bd859a89bf137c6a3480588be11944024d6780be0184167476f8b9a0eaa371c3e709111b4e06a841884271f3410988388a1b06bc10a450181aa0a3a1d5c441093d084e288876f04260eac36987a70a5220ca1d5c5110b6e15fc37142138b6e15fc03180610a1a018c02e80611fea084c2a183c70a020eaa3b7c76f0a4e20323b7c8330a22359c3b7852b10161b4c25286ef0c22358c3bc4d678a22018402e81af042a195c82385e30afe0a242ad841e8edf14443d086d3094a1bbc3088d630edd359613d82ae9ac706b425f4d618b9a357e20985690b5d357620985690b55356e36585969ab3153c65d859c9aaf3eac7de85071ee5) (ReplayFast.packedGroup 6 0x415c6dc91b78afe466e5f88abf190e466c51d4db988ee223458a915f236e10bc6dc50578dbe15f48db8d9d9b3a26fc5579057150546de36f91b68cbb0b9c857802505b240bc0ae865ca2632cd45f88b8b04da44c26cec1af1b3a08528dbcaf314b642dc66051ad835a46b28dac531166d33462de8cd1215d430e28990c2a367145486150238b6e408a8d8c5e30dc146be0d58858a35b3be4878c7430c512a260d7825915120fa47f386fb0db6198c31490f09513364c54451ab8b7216dc55551a984da469e0d789f193e218a2074c0e90a9d46962dc85b71909466e22f919a99f70f1c2528cfaa2630c444ff828a8c47198c31150f58c2243d2800d00105ed37ae25585890a62072426b4b5987da37aa32ec24d0cba01dc1f983b495132d6477d8a88989710148984a95952a312a8d1c34906c93b262be8ec8a3432c744498adb22be10927b6c5831ed9467e12d8d58a33b033c07c46958d2a12221fec0b50302026c1fe50d1a1a23f92836c37f20d9466e78b841ea3330f5431f519784ae15228cac3cb0c7d464e12b8d588dff096437f4459a09e11628c8c5b90b6e30f28c7c40508da10928c6c1a91455462e49f82a985520a7a8c4c3850f69461e18382d8a30b09642a446f989221be28c1c5311939280612c8257140146062db8caea2ff09b4810517d83120e0c3278cf8a2f712bc26451558b6e43b277bcef722aa295a879c149015a021212ec4af04b91b7e2db90f28d931b7c2f282890ab615543645179a2f2145c28c8a92a2f331142928ab2997f32fc2cc51778af616042558d1720bd45ce293801900f63a228b8c26d0b0a0a828b6c255061d443604b910c876f0194035809101320eda7b6c4ab0a623db28b5c067229945a68a1829ea2cf019c00e90aea2c716142c08b8ea22b0f9c1f48af4a02310b457b4b0b964610b45884655895614c4285444b8892104a1a6c34d08962cb45858429082615cc6d084f30caa17342624da19b42220c2178af69b4310e421588868e57104c2e6872a9617112c1a68b2d22be11dc585844509e63f6a585c44b069a4044596915f08ee0fdc6d08b0b1fae0fa488a515f964a44ae2368b1c96172c2c5908b1907ce11b47eb4da189da2ce45928b0f070a368288ad15115ea2bdc8958af8a023149c882911501ca457c20985a31d4e13121a6c44b069a2a5c59d888b20222cb2445d161111610d45895161887610b4443515d85ce44cc0ae82d8a023454471bcd6919a715ec6b7434d85ce149c71b834d098a13342ba84b122b90d3688285db1c6e457c20984492212039429382e706f60ecc1dd9011069a05042c984cb19a606ea8afc52705ce15cc2bb840d0996457681e81411d1138de293844b05ce106c20c84490852100c2b985772212132c262903d06f6043c1d9837f167642dc71b8711164a1afc22e51558a4a2c2a8a8c46508be2c128a6c2d9055601a48a14ee780ce01a41554c5f81d63b9a477c8ef085e317a8a4c091012e06028a3c2e72286009c8a2c121215d302e8a28435087a302a8a2c8c10862236a87cc25921f1450e1408283004d1b8e23286e2a27b20141094ea78a4e12c475380651d1140862bf9020a277119422f88cca26705240568180a2570f9c895513188da400a895c3850e19449e2dc85b716f11b7e38d86dea23f119422f8b609d133a241dc50d58772434e05883fe9fdb160c2c28b6a9b0b11844674d5d8e42413c7f7481987ce119431e444b88ee112a32ac44509e63572225c44b0c37144c86a444b8896361481a8655214a186c61f8c6107ce23c42178c8d0b6e3fb230dc57f05ce186c214841b01ca434c21484130ae6100c2dc8721209e447c61b8c7d103223947f78fe90872043c81f8c1109e6132288fc46d085e400c46b50d398f610bc483461b8b7215fc1e3840b0a6e177c869911f0c3630dc1c28c7d0bae0f9c3da8c7909da0b841fb8fcc8c3716e4390904f072e186c2368fe5080a0bdc1c2810f1dda2d9c21288d6a23f16e42bf911f186e2f7c553825907ce1c9a88fc5b908da1dfa869cc5507ce434a32acd85206a0b9c29383b90caa447c22f85b9208a0f7c7f6c57f01bd195603d8065220a149c1738655191d3a362168437182136167f68d85214a3a32386c46d0e1a3f92746d1270b6e3a3461b857f1e230f9c06f4e8d8b6e42ca6c2c527206a0ee42ca91050bb644ac7f685b70afe0e5c3898f110b2a44142ed8527224e3614746909aa25701ec0328527224e117c7538d8509962dec0d28d08a24f10b4891c43b11c93fb6646845f21e615fc1cb8713120e3fb463d50d3a1a61222872c51321c9195675391150996050432a511f8852104c20d85730aee050481e84ca952f144c54b511b8a3e29a288bc43b11b143fe214841a9e1b100c2b090fe8897328455b85190b6e320c81a857f05ce3c346518c6b080a112c8528c49078e107c39083850a6e1794827845d0f6a043c64e84af09da13240d2903d21fb09ac144444b99422adc28c85b70a4e441482283b91a6244541ef8539193a0504298844a9e1b40d478690a5156e32842db857f0a320e5c3898c6b1e23160c2cc4f0d8b2a20bc29391050772176c03d8d851d4e2e14265826d0b0a43f23efc2fb04f61f7a753c573096612c47538418889f06a4144444b99fe112c7e7844d1e19112e225844f1e21445620d84190b46)) (q (ReplayFast.packedGroup 6 0x166e11a834d0b36146455f459b8b3616dc11a834d15571b4c639489188762372369c57b1ac5166e1a68235034232aa11ac1a1046a09ac13d859b0da62ca464f8ab3170206bc14485e50e36440a369c2350aee39dc44886d3094a16dc2cd823504f615f45558a65155234742028a9c955706bc6848b8491231b4c2cd8d9c8da70684651859b846a15dc73b859a8d872de47848aaa8b3708d42cd86c30da609ec13585770832035486687648da71b0c2cd82350aee06848258ac32302322c22f86d28d87166c59c46b596021f1c587459b8d6a08d413d826b0aee166c3618aaf216612942db8aa7080a420a361c4a50a2a16dc361845f217233dc818842d16d1166e11a86b5094a16dc13d826b0afa35b42cd8a51149e29148b084051a2d166e11a915f04f61ad40d088910b362b6a448cd6d161640344e646c38afa426222dc5090d86116a35ac4a50b6e08d413d826b0afa06844488a6b154a2ab42c5846d080a1c1c35a842510f522460d0857d046a09ac13d85b7094a15dc44881af0a2a106406a90f10519224656c8b1b0b162c8c23684050e0e1ad44484235965608d46a581a1193e0d346494d5d8b6e11846ae5001a19612fa6a5d033165608d428a84a51a962a742c180b91371352e81984a50a2a2cac11a81af200231aa25ac4b51a9540ce11a81a119453f7621a88fa96573f744458b2aa03f161480f4fdd846a2ca459582351b3b294c58985831b392cae11a81a1165508d6819823521923f72859c43b085a21ca819c2351fba10ec21691332262117c2dc88730a2a10a42be81af072e411c69d828e9fbb3f748999131046a0d3422f85b920662a8c86190b2a06715f429190329fbb44cc89882350a2a117c2dc91450a2a3f728a2d0b3154d3f762be90328b372c74449859b080a3f72806c5152019407e2528515203d44ce11a9161167244c48af851508be16e42be877e9a5f34bc25f5131846a0d348618b25222f323463084a50b0602e451550bb982a42ec8a34cf7835e15f467b8403035e161413682890bca1c6c73b85968da715f40d78397208e1b4c1474235a22e06848259131046a3bb4087845f0b7244ca11ad117034216e42be8c7d167632bc5638b93080a12940d7826d046944c60d0911708be16e48259131021e068422f85b9209644ce2be8721209e0bdc63e51318afa0b9c16c8bf70c870bbc3214891884a224288bc1a1191d3fe628a8ff8a173160c2c28b68a16f10b488b50838af6296c68e8a6ca0af1834342504b8a4614545615033835e1b22697c4d31a5d39fe73f90569b3b14546ce8ff89a3b161468e5031835e3fe268bcd171fd540360d58ff8a003160c7fd4dcb8afa372a7ffc1f703de08427fcc5971ff218a27eec4250d661c3a187c1730139068618781a1069a325a6dcc25700a607b2187c1a1061e32826cec1af210535fe13d90b91ac933de1368cf6861f0c3c80684a50b6e06842be8c831afe2ada187c1a11b3a43ec1778bed156e2cb412c830e9b430b9c0109144861f129418786850db634cc5194d9d956e320c25285b70afa35fe5c28c6b165a06bc1368405046b162c11a8ef8999f28442308a2298971844662465d835e19720d0c1a1201a0d3462586df18e6321c6548abf166a2e2c202846d08be14642bf83d10d6a109448049b7835a26da625cc4b034240342eb86dd0a22333c22f8c8d155e2dec25281af04da35fa667c6df0afa0f4466786b5191a31ec5c8918f120d35fe144866709a63682667c4a50afa175c1e883c7072e1ad436784d31b3a35fc202846d1b72333c4524db9885e10942448a6d07d206bc5ae8cc505c22e3a6bfcaa71afe2dd26cecaaf16f635fe0d79030999f09b42c5861e989715f40d0900d1ad22c7459c8515164a42dc20283d10d6a4682141cbbf01f2008414190ae8cbb3ffc52d41a1869a068432e8c87189e32a46398b35080a11b42bf90028fb3117c2178ccf1fc919761a681a1152a1b7c3ec865d0afa35fc54d8ac518962a9a6bfc25908be15f4875465d869a068454a857d0dbe429432e47d98afa2f5c5ef8be718962fd232ecc6111e230fc2178f1083430d3486181a0881712946998868834319741a686df0342043c6398c8705ee117c2ee840b0afe2cd232ec1a10afa043c36f8d7f0fb219746ce845f191a129412c83170d0a1b6c6d0cd331455367636f8cd09aff2a9c557887d1a0710bc22f82f708da333a668c3d115131a14385465d97ce2f7c22f900083430d34861834d03422cd42bf86df233506861a691b30342452432e80d504f609ac2bb86df0fb21f5454447d991262c7421787d88cbb0b9c32e913295131b7c810845f17ce2a2455747d98afa457c85b8d028cbb057482541a1869a430c0d0915d01aa0b9c16c82ef069a19742c791308cbb06848ae82e7205e24fc81e84770dbe0d3466884110cba46dc6dc41a185ce0b64857902f03421f648198fdc8fb30d348d9834d08ee0b9c16c82ef22ba42bc01284110cba15f42b48d7f1b42035481781ef0dbe46e43ec85cd1d1201b46ce51b985ce0b647eec15d230d368629c8da122be2ce48da8fdc9aff0b9c857902f034224fc012800b1afd415e252850a9aff14ec6bf4db984c636848af8e411f1e3cfc7b581e3138a09644d4465da2ba0b9c20880d505b20bbc81781ef0dbe0d3481a865d07da0ecc1da851100da) (ReplayFast.packedGroup 6 0xdc61b88596a103118c1e840ab81560f048404d6f8af611a46b74da39b46142267dc57d19f50c9e289851d1425052e023814a8337066c0ee431d864e0c742e950938df213527cbcf5705323e5a848c0a700b1420e2948756839b073426b5049a122105a81ec43b0ec940ce2dd826f072540c633185bb04de3c341c9501d8a5234d4265500d80fe1ada598c51516613dbe2958d788f9314543e44035814600d26fcc5291bf1395e2bf8e569077078c41d4f3986d600c402b4d939b26444a66dc57d19b53cc612f809c9e3b11841cb4d4f9a9e412488946f58dea1662784c26f0ecb036c3b24f058a2614746294ea39d46389c07f8ed29de3080411c4edd80ca01ac1dc4e8d98f632842368c8c8d1b0b9c0338069012e1a348b54b1fa2a22c7a73bc4b10989000605180009cdf103c8344e67872200326fcc4b3036e131a6dacdb50401373e0ac9068997332e45fb4121804e04848a64da188ca27226cec9cd070a2722108c1f104211c3622f870c9b0716e42dd8bc09ad7103420c465982ba19640c04d6380ce01a48174d4b9a963dbc73782091e55352e6a582050416399a6a5ce5d040e3c8a35ec0210d79351e1c884b10995345e126800c8d5f0acc35782ae99ef15cc265468f9c4e3dec0f28f56823b02ec347914f1a8d034e08e815b01a532e65e482f11725324e2c88c930af12b960d4819c8d5b2b946fb86ad1e29302e7468c0a83d306a40f44cb783520c3264fc2b31937033c2bc4c9384fa324a642cab7155e11b45534ae5990a2b92649c27f004d0f8e23283e3091d322e7ab8f3503c6389a642c1e703c23822606ce2b1efe2cae0f28f5a963323c4578c46d11c92b967a486ad1c2d2b5e06380c90af10c160ae830494af0f943d548c59462072464d488f8b0630da437c58314411eae28e87268c53427c2cc449b85a2070421481a109ea18a43e3849a8c53070421481a109ea430c24d86c30f561294437449b8342070421484f5093618a46158c7d08662422314c27b038210a4314486f835e1ad67fd855513e1126e0e084290342126c27a86c30382126c86186b48f8f30a42188c7a8d6b068421484f50d691eae580843116391b0e3618a87087a21ca361c431086a21ba35ac6b50d86303421e88e08d871b0c21e888723522262361c4a50b6e2d5c57b858519ed1ad62188435118a22548d488828937430c35a8caf09362cea35ac1c10852068435a85690ad6324c20a46b5834210a465c469f89820a220e0c1a102ee070224dcac723522e4a168c177034107060e082d109361674388866304d637e487b449b85a2070413d8d6b0e2235a4135849b1ada15f42528707164a101458e449b8d3e1b0a226cae5062312943e342d185a2106c0e0831101aa126a188c2d1038211345798d830e3617b42098569217a0bbc18844f587e2104c20d840d09ea17340a183ba889b0b4422644f5893e050c80e83b485a3430c0e081a108820b4435a84f5111d1ad60d082d108821ad40e042d1a186070416887ab111f0b4c59547ab894a197469742d185a207043d58d830e3617b420c8569217a0bbc1888af28f5707046b685970e261eac57890f914ad1eae0e090c31916047c0d08d6d0b2e1c4425286ed0c1a0b9c8b38307053e07bc287823506fe0ed40368af314b61eac4eb44f5894a16746978711035e1b6c27a46b59b061c4436d8b39094a1ad227aca8f0f8e2a6a208cb0f08c22c92168c1c1111e0b4406a90c505a706bc56242d1894a223c0e0859505a6430c69781af034210440728441193e14e427a82c305a23ef2447cb390382165416981a1082203942208c9f0a7213d416191b51f791a7e56b8b19111e35b42cb840501d61c3c3598426893719743e242d399260682141c1ef05a5099e2b484128383126c1418b3b03820b0c13d8da1034205bc07b81751da6321413d829105ce04bc162903d215e40bc7828f35030a24fc65881ad04ce3d5c3158f7b047e1a7a649c2e702de04ec8c342838382126c1414b499ef63eb42a18fb6955b10342094283955a0af41414aad8aee104a141c2e703420a0c769816f230e04ec7518e2701fe242224dc1c10342175424d856b04f632da24dc1c1093618a687d81a105ce16f46f3852d05fe459c2ea823520a61bc224dc1c1089b321464542d18a622b020e0c1a105ce16f41688c9321ee0b9c0e082d9023e437409e903507690b4e1bf850e838318a42bb81c108310b46296849a838318a414080e5038203540d0844304f60af4169826b2302412c1688b3b191e408456381af1de2113479b42d185a22ab45a446298342110c82586289927068422180d5195e0684221904b167632046494c9f85ce459c2de90ba992743c41474c8b83420b9c0b791868c5332bc5638b3b035e18a2642c13b08352de678e8f390a0e3cc2598c4a50a1118a6563862917ed2c860758ed28d871b0c5904b2b9b4a157c6974b298b2213aa591c0531c012c2e29884d495b317946e74aad85ce047c886445988b21c82314d0f50c5115062a086aa8e9f16342ea844720c50fd68498cc4869b0d4c3a7423587ea0fbc04e41a1846a0d340d08c968b3723cc21a8c62834308d40d0834d0b36329c56c8aad08be321256cc42d18dd2ab61a682350b3631bc1a681a1046a166c6538583166246948618edc8b3708d41a6859b08be321a448c42d1121))) (q (q (ReplayFast.packedGroup 6 0xddc262520d835a1a7a096c0a7025905360a7814d1db52ea65d4846712a9482e521825b17ed482613781ad13e1362e2ba84c497d7362c5f5520780fa039a902c51b11a1480e2c28b66848f092c1238f46a383162c5c951858a3e461213fc27f2381084628c821088f3118423c449b8972126a0e0c4b9038113d622084f48003053c00043f986ea0fe2900c3d9001d42f605090bca1ef00ac87b468d803e1a32311c1430c45056609d815882430b9c09051ff85d23bc24f8c51513e11b262bf86c8823b053c08e51a78a32469a286c5230a1942de28f919291df42dc477468d80261a32382c4650e0939fe28a8e7e87f30f341fc51fd85c6453282cc04320b103060a680c0a3f7110c2ea849ea3f3159c2ba856d238d100621d840120c147de244906d08ad4136232904ca3eb09441ef854ea3df0bc48f751f3834247c62958606a1d7096c8754ea381d63a8a8e1c51d2385068e0eb81a2a3df09d438451ed81ee030c0678414997b32f42cc51eb895e438a8f4c46105453fd629586e8964310d45904f1f89da1e4a3a1c4bf0e863c7a75cccad0a6232ba725c06f08d23fd410b43f989320fe2724ceb91c92392a8f3c0b303010a161428348a3cb03ac0834f1f84de0a32458cf1f1161331678f8cc4a3c706b478f8d32924f119c49342b39a8a0aca8f0c25b009d16ce22185b2a3bf191c0f551dd835a3b7a8edc03706aa42ec0394edf8afe0f1c20f84d30bca3b7a8ecc523035e1b6c3318edfa04612fa718c049008e042a717c1ad136934a62168d28872b128c2c383948d3f09bc34f439f9c620e7c7174ec586123b7a75cc06d1c923ae41058ec4a3af0d241ae51d5815a021a8e9c5d90db932d61788bce825b0b2409643c5878a32d28e8c043008205228e7c3970aae12f28e6c4c509623a228e5c5210a2e32a28e4c0c5024d05660628159024d188e0568083807e020a083c0db020e188c39951c786920d8283fc1ad20fd471637b84c8a3870f9c2a34cfb8a2a33ea8e0ceed0c620bec0658cd7056d364e06d8d92862b096c18a4ea38b3a041c31387189ce7014c7154e69927e36da72fc0230032039a3ecc46d0fb103c60788e731cbe081473443378b9a174419b4e8787e20eea6f0ced11d4203fc7124dd79d46375c74381051bc1375e08181011bad46fe2b48577056146f62c791bb8c5a0ac28b6c26d0ec919562898654a12314c42a34f718a52132a792c52b034118660588080855f01ec1dc42098aea159c15740f181e23dc41048f2e81e3082c1038f24805f03c430c802e8c5f14c4520447587ba003a0e7c40f0831000e0f284750006073a163c62f127e0b1a310c3770cbd11d60f29090887f188423a843e99ab3354100414b86ea43d2054c0a90295326e0668c9a80b302a402c4eaf87aa3aba4ffd16d13fe113a8dccb8b17e20bc45e2516f914a45bc45d51b79fd62e2a726c2e5236d39267248209040a3932724ce49040e3aea08ac39b0229338e0508ce29a83119c6a051b785be058c14f4d3f938a26bc501448b9a7e122a6aec5171ab93c462328f10a36716ec2db87f4a09b0f9c24742cb9fd64134165481b81b635da404c4410835201e40d880908be201a40dc46108ca206a8d8c595058546b603280690b9a173c11c47ed8afa1fb26fac52b2011330628f8cc08c7300ac31c4dc58a521f6a6e1c5271db9358e13d8d629b8301a4033827b05bd11fe6e1847f1b8208146e2447f840e08246fa409988ce037a04bc099012e11fa709c06900ce0b8c1554dc39b8637cc1058e12a35309a411851a1888a106a142c02500460a1269acd3521c5466e2db851708d20f428b5c5152359425e84b87c8a2d3170c88651679326119c641495b88ca11a44ad4d798a5235e28b0c239015e020a8aec4b3036e438a754c5290dd201fc685900d1d6a125c7448ea91ced45462db85132135453e13980d90515451e23383d0a26326840d6892099b3161466c8ef8a17f273c59381ab14a5421685f9085156142c68588a1aa047157c1444ffd8a36341a7cdc52322613ce60548f389daf145481146f58b0a1bd258ccb1911f536de2c882b688b7116c1c28ffd0aba36da22dc517070a118422d42999eb63b5c14c8f9a997f12ac2988cbe83d32e6c0f4514589221982859c53121661ed27f0c1f11a2246c47f0513383563442752c0d51d49327e15782b302ce327c07b4ea5a22610a47525131835e341a887c1f905bd1dd68238774a21b06b46834f85895e3d3629384c49e370dac7c24e0587ba3322409cf1b1026381278dcf1b03ca078c7974f1b9e36079c7a6427184e20a2a87dc025003a005c17391688d73064435c438b8b0611b4820411586760e2c08a83568e4b01043924479880a11e287cc527099943de0508058a1eb0f341b150f1816a127a86eca3913aa06bc4de4ad3835206ac5994a67a21e153a02ac05515a606a45334055835a06ac522402f805e0152079c4c10519030606080f2825733540ff405583ce015208cc12b0231432e66c9112a17b00ac02b418982d203ea096c189040a04b285dc4710c1142e629484c48cdf12bc33741998332076229ac3d3068a0d921d4c3a9042d137e26f907509950f261e485348097012402582a4a00309442a74d079a0e154c8004d079a0e166268ec57f1a3933762be8cdd0aa6154475b50b38736151a84ccfe90825) (ReplayFast.packedGroup 6 0x3daa091c01b024540c62bf919a9e4315fc8194e598b0647021c5c42d071532fe2898cbe965312dc59444b189623d326d1c05f1cb133ee22f91f699e315fc8184b878b6e33c2585c2b923792a8e2be91ce94e7144c6d14a478a4e473243fc5b719f519962c2916c800708fc001445b88c2116a30ac57f1e41158e2dd8664880f161c585433f8b3a1c3c3368f9b14e629fa141c86b0ac621fa0f8c51b0a262e1a0c5c0390cda09b402585b7080d03866e38283201902f606a85b70e1e1acc38886ed0db604bc25287c91a221c7c25e803d0832100c1c9818b017a038430a833f0092109c3dc41098b3a042443f81f110d5042638c86270e1e19b438b85ef23de03ac523810906d63f9a539c879038229a455191ef14e512f61a784a70979498e2308c8ca34f09b48d352618b3a1c4433185b722cf12947b54b0588c62c12057c569015d435e14e83b2912322444bd508b900e334a7f6c9a108c6321a622c95d08c62f0261ed16708be118c4ce4b479b06334a4c5c4630545102622f84671315061e20481869643118c166489188c611a461e47098b0616147f6843b1131190686b908b08d231122cdc441082a2c82256c5bb0b6e2d1a203c0d7030d0d06448859a8497313c0e8c4691341061e33680eb0e120a940c3824b03a219041a084ad080e0e4a6d0cda1139d497e2e685cf0465105607c9121081e10524bbc45f12ed49762c1858516d9481e29584130836103420792071d11496e021841aa29b039c76c412385ca008c00a914d0246027256ecb3915d22b745278563159d496664e843b1209495654d8465156d245692a846708d22d8a122c2451422119c48a52578032020292ac94708ca2532845d0d71331306e234908a9803306c2328c0096c30afc07a4a8d88d2118c5b042cb8a26147c54641f183e20b2a929caeb08ca2b9a928c5bb0b6e29ca927c0e301ca4712926c5d920090ace26485730825076e7a68d3702cf159c2ba856d0ae60acc06180f702ce076a560c5b714810c8e2c08ac086330c641914c3b88c611a461d41db8966076c104524b8a6a0ed2924c64b1db146fe234881a9a8b46fc6a25247936e2732734c27b05f6068477686311b5639a2922c4651659490e7f48c92a483472c62742ff85fe027291fc07d1d110b1e13d91bb058d295652a8b38a24710f46084fdd9fba448c6354fdd885a3f7291ec3cd23ad48ee0b5809c9b5b09ec17d8dad1dd9392e2928e4aa43b103433f51f58a3a3c72788c62d056d25ae28e8f1085fb0bf404e496592d625944b450ff857e3ed265acc2b1743308c580851b221a282a5cecba108ca2e725cad02b169640ac65a8b94a0572e941788b5c9f8f36ac15b4dcf8afa33f222ec467054504de09b845c97fb10bc8f24bfb81aa43fa4b5c46308d22fea4b2c46112c9254e4a984671741138e271846908ce2ff2271c96b08ca259226dc4e309b6327a5ffc51d0a362ffa6e4c1a903562bf2692c26f234d2bfe2a18e2c873f0e7c692839b074e37224e3cdcf029126c64d889c6891b11b42464af795fe220c21a8af69f7f47d46854ea39df206947514f6b9e1a3472785c43517f126c60d789b08717117c1c54ea3a0563e5a609cc1b08be304a6e3c2ed1b8d02be2bb91d6810f02bc0434e998dda1b92749cff509350fd6251858707e93a0e2958e829b3706b4251826d1e42366a6e3c52b00fe08e265dc51b0545303e7e38fbf08a63c2a463c5b71851131e27d84c687c3231c60740a987c202a22f8c5f1091d029e0329098805f029c0174b2983ae2ca239cc59719761ce264dcc9b01ed0e7e1cf8dc6961712ac5854e49886a3a8a39bc0d51a4d0bce2898cd28543145c39b41e39e7e39040f18f6a838f09d40e382f30541377606a88089bab3a646ea81e31d25299e2c28a669bb737740f08dda88ff11fc6a581031c91461629891849d63018c02f8eb0a2ef14a48044cbd8b0232f2811c6db0cc6408c6994cbd8a2614c465e4f1d8b723c72848c26d24393e5e176807f0a5608ea769c5b722ed1f7e7cb8ed285af144c848416183ca3902092c1e71c1d032e09280cb177e05843ef412b8af20b5c09552398b0216144f3523787d20f9c5ce523584ea09bc5684d7b9af61c9a919cf270b523caa69bc5271a6d1cae27984450e5616aa1d2c531074a151a918c5690fa91ce628e8738a17f07742598191098d421684290bea0f7457c5964e5980ba018c72c4ee585ca0a7a732c06100ba018c7324ed99fd21062762ced11d96150c76c4e519f6e150c7bd430986123b1472883a71dc9281e2958e86937b26f412c8a069ddf057c24f43958afe06b47778394997f160465f424588ca41ea0fac5bb179106360c6824503e902ae0aa80aaa03301a480c522f883a0302284c46d18210e961d2839b0a1119a633485968d97417c3658654a45b1974915c9d7035606b452d4f9586063e52914c2631ef1489e05b83fe918f302c60f842f118d2e6e5cd81ec981f302c4718c0f087231a2825c07f0a563a22653d04b157a14646535225834a0c32911c40f01cd4886209857321c533be2be851b19dd3b5e2be8ed6a43f17441dd465b84b6196a90ec5851a4d486e1f3854e9a4315ec69047fb862e377c34285550ff548662578f70a0a7173c1e69052a42f144c59c52158036039a909c51522192eae28d851d1755484628d91dca41f)) (q (ReplayFast.packedGroup 6 0x12940c3870680b301645c881cb00b216142cb87110cc63fe459c41cb8b0a165c388866303e2016459c8ef9034a0cfc39980d51a6a072c38d85ed0e2615ec54b8d0106210cfe0e585850b2e1c44331805916720cfc51b90ef1575072e02c8b390b0a165c38886631df206940e585850b2e1c443318059073a02e4654439d83e216142cb87110cc61c6c2f68ea300b2354c389857b0623284c78e8a2883e316142cb87110cc6016450281f114fe43bc59c41f180b216142cb87110cc607c41888b3883e328142c285970e22198c5f78b39017306b477c405980b2229402c80b90b3a1c6c2f68d0113d903ee06d81f1051d02e607d80b900b225144ed8a5d1592036c0d490c481f702e402c80fb13da29b42ce8f170e3503ee4ed8ac914ba06a42ce90c50e221c5c06a86630c9232dc59e81a1101236e45a540b9817203ec02c85130b3a1c6c2f6859b0e32189c2db8cd30ef20e744a84779921e118c4f0459b9a0227021cec31701b643140f8c1e7021902e607d80591592276c4a280db01722d3c294859d218a1d9c38881a5167a40c41728b4d23d61ea207dc05915b6144c0f880fb0b3a1c5c2f787110cc601642cd839d233e0f7c6858b668b3707c407d805913da096c8cf8cbd07ca2e3c8418b5c873b277c75489d9244a2d420f8c05903e20e7456d80b917150e762ce87170bde16dc4f284a51a5e06946e58b5113be11844f040fb80b22d4a05cc4a50a2a06b46974059817203ec02c85850b2e1c441ce85850b2e1c6c299c5ed1a0221a21cec57b1092466c45a888083170fa485b40fb80b216142cb87110cc602e407d818b073a21f48778892873b16142cb871b0bda1c2c42b418b8a2616142cb871b0bda1c5c28187110cc621a46f5919f120a420c46483e511ae3a8c44940fb817222ea05ecb0f07ca2c0205cc5850b2e1c6c2f680b91a02275c2bd85850b2e016405c91510e2e17bc38886630e1e3be439981a501aa34d41ce80bd0316118407d418b8ef2062c50640fb94321dec07d439d8e22198c188cef9034a072e39980d52039042e75481a0817b46146ad82d7073a26ca05cc05901722bcc2c285970e1e1c4433187170a0602f4289866d0bde09b487787331df203540d288091a6a407453b8a7b14f203ac1f282a503c2153a05ec5850eee27144fe8407206502e602c85850b2e1c44331915115e61ccc77c80d5034a34d45e94059817a02e402c890110b216142cb871b0bda1c443318d01123a1cf44e840bd817a16142cb87110db61f242db86631ed6224a05ec059017216142cb87110db61f242db85150cc602f47b58d110e3617b468085850b2e1c4c2bd890d13960e5c231810a817b16142cb87110cc6165416085330f02244a05cc0b9017a16142cb871b0bda340451d40bd8a2a270c88685850b2e1c4436d80590cc6165416080bd06223ea44fc8884817b01642c285970e2202e428a89c3221a1bb433884f503962e840e080bd15b90c464e185850b2e165416080590e221b6c28a910d0b362e841888b0e8b3716142cb87110cc6166c4b049f986222e824e1c5850b2e1c4436d87c90cc616dc7b589d68173016405c88599172280c2ca82c117b61e062cd8be2817316142cb87110db602e44fd885c817301642c285970e221b6c68881a5094a145437686630b2a0b048de80e10f0206b405c859b15d11e062c285970e221b6c25285b7138a27e468e818788061b9a02cc17f0b2a0b040c3878100b213f42248fb48f0316142cb871b0bda34042c285970e22198c2db886322ce216202cc059030e16142cb83a5a3c21c6a02cc585030e0d9c8a8805924c20e940e089c280b316142cb857b0f0228744e8805901f50e962c285970e221bb40e592611b41061e2c285970e221b6c0c383a513f52f8e5d084fd1ce527ee45c8d9f11010e960c385850b2e1c4436d83a50cc646f438786b31f7e2f6c8c78be2874b2fa46cf8aea830f16142cb87110db6198c8de87170bde1bb4387885d0eee280c4e28513094a34443e481cb036227ec1d28186922721744e2873d122535f607280e30ded2b9e69a90e301ca038c6e186f6938735f44e1410b8b0a165c38d85ed062e16142cb87190c4e03ac08581e7139911362338cd28173129428a89f90172113457349f993f60c444fc51bda37a280c53e90ef15d946f668889af935e34fc0d58a489f7f16142cb87110dda1c4c0e591bc830f129433685850b6e15ec1368d1d0172012c0c389fc96a33efc7cb47a996a2417c28985310d961c5c0f785ef0f5208ca7fcc9a50e7a241a7f5c46308c225f2724c3e9152533e61f482d68f6b14c48e1464fa0a20f4226bc7b5073a0b5a0e5c5151ff21294084c1a501c101660758feb0e1e19b48f787190c4e1c5c2f785030b0a12ac0849185197e14c416b84d7039633e43278e49021617e40168058a37b14542db857b24c2494c1cb4fa988821b9c404840d01aa0e443998fa9110a0e14444496188821b9c404840d01aa0e443998fa916060e1458848b78a32451a299c8b715d21cf44b041cd962a260c39e88dc821312ac29981cc817b165c38886db0af607043e49261017a0422819c57b2066342207dc7110cc61c3c77c818b0e65034e07c80fb019a034a45acd091a3e19940d280d51a6a22d28b6c463111140ce0c58d1e92ef145c494497592ee25d27b5cd090976) (ReplayFast.packedGroup 6 0x40ba4fed05306c527ee75583b8810b271c042809320d127e64a585311d19278625184d50fa612fa4a5c94b1939276e8c18ca09387458411948c19fbe23024c5c51d0a3631324c4c5d50b5d260628e920492e7118c2338c3892c715f475b4961885622724afc5b90b762ef24acd139190d255e23b89491f65252e644846d18f125266518c8f08da31f24a3c435087630ba35dc5c90d76003247cc4fd0119236647c8b549173236445c48bf917e251c1b6836f1f05251e70d83691c3122fe45f8e1c928b114c71c41e19ba207846e9491d923a25141b683691c7d251671a836f1f85219e1f483e5142121864a28867086e21824a2c43d087228c249dcee919663792495c4af02cd24767e28fd506d6390a460cc0507ce307a45ec8bd07ce2302489c62d055924361f483e5119d23e61f38b5a910f12bc12e85c909890f861f08c0b110d238e7ab81031d85236646c8e0d06da3d7a46cc36f06d2382a092c12519d238040f28f2a824b3d2c0928f1891873cfc7c781e71c8122fe78d8f8a917322e470748b7a1ea22dc31048b99ec20dac7b34349869240948eb48b789ca0d2245acdfd1c0e141c6f94895982e142461048899f6238ac1b58fa4910f221c21c842b11c5221e47c843318d122164408c3f08c625f2441cc2d08c625ca058c0b11a6922062308469132521f661d897890eb119483c40b19b86149c6b58e8900823b648ae8081012a02c4126904490b331cc21a8900909f10f421888dc9097255c2318bb285e30bc42348b0490932124234846112552126494846315212116422846908c22562422cba708c62552421c5832146118c23089728b37166c5e8846312bd21064a1846316491f2648d8463144512d660a84b519251ef628e8b648f732a344a3846112951ea61868b428d971b2c80e42f38b6e0bca3c0d11f16ed1de62cc87110e261b6c55146f59a6a4574365c1b91db1185603480650471042625281091a21146628c8cd28b3711a42308962873b0e14124438f88ca0a8a124c71f16621b14124917c871b31fc231899486ab11944c4433f8b2a13ea19ec5171add0bc649b846112750a0e2028614850307bc3654279a4ae0ed202cc2e500b109de2db84a5039744441c941a78b6e22da045c51307a1016614081f9205e39348e4404b9a1e43e201cc0590072012c451843516e1012e01c890700b200e42c284290b2a10542cc87110cc610a415e8b390e6603546eb40398072012c2db88990b06226c289808b13162112045c03900b2012c44c8431112a10b444e85131136160c2db84f523d2225a025c04b00b200e421d843d086a16dc4a48b5716d6202406a8b6908c6144c6908ace809701642148039086a10f421d8b6b0b6e2d5c56784f508362d7c06a851716d21184690403b9a76348201cc03b00b2012c01c808a817f146428b8870811716142cc87110cc616dc214808b0b6e210443a8463030d00e601c804b0076161402c857b073a166438887130cc602fc214906f0a3209dc66c81a5244215ec0d3843111963c7446c41a7917a3c7445f40bf901213d406a873311123bdc78e88848073016401d804b007216142cc87110cc616dc21480bf01171464166841b01aa1ccc8b688428073022c025803b00b20e740d384f50072230c46e40398b0a166438886710072126c14141a78b0a1664389857b152a069c4688f1d11d1069e2c285990e2615ec01c88851e3a222205fc86b007221da045c04b007621b445c901f10b9012e02c803b086a10f402585850b321c6c2f6808b0e162a1a045c059007610d421d804b0396022c2c285990e3617b4388866310120354399870b149d022e2c285b7153a2ed428c81a1054626042318c588097016421d843d086a2f642c28bcb101203542cc87110cc61ccc574403b8116016405f8278807316142cc87110cc61ccc66c80390e1e19b4136804b0dda16dc2bd8515094a1c7c66181a700760b34383914f2062118c19e838d00220e3c238843106a909e62c284290af6166438882751086466c903888484ef220c218888683e3232c21888bc839b213c218884a830f144c16640bf817e016421e84350116161421485950b321c4438b86630a06061c0e68af70e7a259a0e6c8092106035439989cb1bd62c5a0c3c5850b321c4433185b7039a145420d80d50e6624e45908b10817f0e7402c408b80b2061c0f8403b8072166438886ed0b6e15ec252871f1986069c38380bf067a022c01d41f18b0a16643888663085207c444942758b0a16643888663085207c20e5c2f10de9061e02c843d086a16140e585990e22198c3898429030e0cfc13b8275172a1bd213ac80904ea035439987bc84ef0cfc2148ea90d1a09d421e84350af630248fa8bf884eb202437380e50ae642640db8f70830f016421e84350b2a0af40978429073a32d427a85850b3609dc58a8275030d09de6a985850b321c4435f84150b362c5458187b90f7612940c38cc31ff6158413c8277007a0d443738383081a2c443158391070a3fbc6588ece8b3716142cc87130af609b40c38c3123ea316a1cec5850b321c44331833f8852222c0f8cd3b0e65072e45d81f100b210ec21e84350b0a072c2cc87170a062f2c8418deb17b9072e2c281cb0b0a2bac5f48beb1b2107c602c843513f9072e5d081cb04da2ba20e5cbdb030f166438885b70af6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334c214803b11151ef621e88a48f571e041e8472788ca1c9a3b2cfe30b390c9e3de900884eb09d43a885850af616643888a0f064e2b041e8444d8a261d921c7d26318a909d622682750ea2021c22685850b2e1c3c336838f0a52351c3d591770f7b46b43b0cf711afa40721c7c5850b2e1c4c3b0857b152e068492887bd071e2a4422f82a28f7b2aa478e8a928f570034177917101ea439c88e81d28ecb14745d6444d8b0a1d44587924508991d46043817700710d562898b0f14b6263c58042f392ee24c2122c5130f79066e289851d12f5021e04389250eca066c122835508760bcc7b884a11136228444b8a7311450bce3b28087048a24948938915152e458c15142458b0a0bcc0cd84290eca166438886630ea209142c285990e22198c8778a97109246ac15147518b0a4144226cb391ad21d42179c19b0852021c4928765247216643888717089a17bc46c88650cc62184122cf710ae641220cdc087124a1d942ca88711ee215cc2b685670336091448d82510b3a1c4438b86630bde224448a889d0f560bcc5b28b4b24351eae3d58b62913b2b5465e8b389123167438b85ef0e22198c496889d1122144c546921b11a619944bc48919122147490d489d913a19944cb8a8d133124b6828892985e62ce2122c087124a1d942ce87110e2e11342f788d9048a21964ef890f206227a2122c087124a1d942ce8711089a1c5c2f788d90cc609145a59155123e199443248d993922ce43da89d290e31d9404388d910c224942ca887103be246a492c4ef22f5236654b857b0b3a1c44331892911b224b454d8a69124a40c4530492d948a24d40d38b38925326ac4f1890f034e27a2438c2510b0a165c38b85ef0e22198c54b88d913ba2a6c2a783e712521994438491b857e1ab246cc6630af6236454d8ab3125a40c454948d9927a2c1c433d19b167121862c28a97048a2b04151444d939e246c2268a1086ab15ec5b18b2117020d542cc47ab929a40c45c04087810e14a42ca8e5286ab145c1aa45c18e32177c826444da06228ba043c765089a284c128857b010e10dc46384e30b822d5446c87aa8b8310dc27188c714320b32043c76507ee21842268a13010e09442e0886714ca2d8c4a68b5b03520f940378e5a90cf16142cc87110cc643bc8bc8a5e8b832bd44338ad115f6299a226c765152e294c4308b3107ee17042264a53966221843b2851f14a51d862c2876121dd2cc63b289dc964316042c28b7e94a7167482a8a9a942721843b28a13152e294c2268b2114bf2cc421b88c709c60b3452f4b31925a29945498469059a16e45544b218b2a095c0d482bf1e4d11361fb859d0e22198c54d8b3116420fa46d9844d19a52cc64968a6515162a4c23490ed07ca36ca529c3f70af641444ee8af515f635ec12b8a4b086e294a57dc3e5222a2bea509c76507ee2184214859d0e22198c5098a971536170659884290b3a1c443318a9b16420fa45a185c1089b24542c2844c968710a42ca8cd3057e3622598c765156d2a6e0d490ef122a1b22509c42913bb3bdc8288e36931f0f948c948678a3a2c1a430c76514f209142ca82bf10ce218446382cd13b9219e53c83f7048a334c59088671b1125a679a8e2703ce3dea3b2c765085225a440486e7056603542b98577081e13bc7b884cb01ce458c54b85d1002e284c6c185990e22198c54d82a292d3165415f80390bb225a417480f50ea525a63b28a970dbe25a45a1476580721d9429487db0ada3dc23b2c98f16621674389857b0eca334c42487b91a122d360d48b04950321244228cb71501263e5988d6905e2334a3b2c5b90aa2156c2db88ed0eca263a5a5c5130a3a22425a1cb3d059a2d0c2188b5496870b345af49698dbe25a41668b5d08622d0a4b4c46908c225a25a1c2cd16e92bd6583843715e90d563898f1d0e2216dc8cd835507a12cf6441843112c925a64b4843112fd25ce8c8897307a1263626b8c1a91232ce44bd8b650e7a235243ec57b23220f4239cc5970e26426c4b28739112221f47b688828e7315ec23491f50e722634298898e9663147428f8a4d125221c43328a60950b30841f28c489433147428f8a1915092c4e589843720212c4e589843115f52c8646384e319a52c1650b8f1d14552a6e3dc873305e121e654d8bd718a2461462a42a999ae0aa205fc0bf10f12bae27d84c883f707ec18f829e959f144c88d495b92b62ea2540c92108c628aa537c51f0a3a29ba042cacf138e010404249bd950226f2574c06900ca02448d4489d91ee23d4546889c9503096c540420fa0ae083a56ed0af140a0342567d1d121e52b2628e8c40941f283c6674a738a620e141f38a729503095c540424986a20922558c0d50161242e485846713712a8e25284ab14692a368818f731bd52a1e5438b730b0e2e32543c5890b1631da226c44d213611944944a7f887610b442f4a0f88be11945074a7b84b226b2204cc67086a23da1c6c409071929e628f851d136529de2528392943b146c50e46ff8a3e1bfa454c5b90b7622a2538c5131ae124366258396917b09447704619921a22f2040ce89007e186404083b3012a36f2489c91305b1297616b906d1ab5212e29a83b2908f212c21a88a908c6211a511c51b0a3e29c250ec51f1561286621b8a92942742bc50291c8941b40bc0b191c8940b07ec0b1c29f02c6) (ReplayFast.packedGroup 6 0x29fc13a4011835a004425286b4802306b47949169194220dc41c83e70f8a059c483859d1a5e356406b80dd0e2e154c25384a904a617bc8208011238611ec1e442c7989e469464b905d058d0bce25285151a5d0b1e8e58aaa83f705dc0fd424b8e2233c438741fb849607ec12f42b390de0a8a0fdc51b221a285c560892108d2348466980d5101207ea125c1770076313c8e591a50496376415142b1a21a285a12fcb0f04be2cb4449843b04eb17042ce425f82ee097a133c6d31639097e587894308d200ec59a82258a4235a4104cd810545059e8648408817f095c10b403b805e4864017892503f600bc01d8595017e0b0c54b84af0b3a1c4433186df02ce334c26585c9041215dc135841901aa0a2c20842098b220974207830522a60ac20b3c03b005e16442ca80bf058612bc2de827b193e0b1c177825d081a0e4449f86df0b3a1c6c2f68713152e15ec669917b09b610441048167169a2de20b3ca9702ce446418842098b3a1c4c54b857b160a0c5454141f184b629ea0b3cbd51e3a2f92017c02f017e059c574876082cf02fc84f85990e2e17bc38886ed0e262a5c2bd86df05460e3c43c84d723ea32220aac27b1e220b62017c57b005e055484f85990e22059c36f82a310ea08220b3c429017e00ec2ca8511099615cc20b82c302cd055601780bf213e166438d85ed044a07c437385730dbe3dc41518155109107c60178225213e097c0f885b7167a0a8a12fd09f0b321c5c28187110af61f1c8cd8987080e268a112c511044a33dc37342258a3a144c0f8cc350862300a017c59d0e2200bc0f8822520ca21f2112c0bf0b2a00ec2888a9709960b0c495901c83e300bc2ce87110dda1c5c2f7909f0a3a07c42db898d19a507c632086df213500be05f859d0e3617b401786e70ae6427c36f8f71152e426c0f881558e16166a017c59d0e2e140c0178c55186e101c628402f8076427c2ce87110dda1c5c2f782910af61474017919b04ea42cc4d1402f8a3a427c2ce870f0d661c5c2f784ff0e22198c59c8c7b134a30a41128469229e206c1f2855906e6109c2e286c90a9e055401742259ade2692104c97312e907ee0fd8435086223220fdd12311c907c642491ab064507362028f208197075c15b40bf817e032c29483270ec2007403291fe819702fc0bb8fdd017e05dc85280ca82e315cc6be841881972a5c0d08b46817f032c492803b03f60bec0b8831f063602fc2948f71099a137c2b9856d0aea159c66a81f0817f05c4128803b03f60bec05f82f282e300ec0fd82fb017e073484f81710ef907ee05f80cb007624940fd842905660cc412f82090fc2089212fc33104a2032c0fd8429124a02fc01d832904ce0bcc2948f7104be15cc2598417010647fa179ca9702e21bec38882f30b31099e13d8eed0552099a198c0cb03f6249405f83710e2216642c0925883f7032c49280bf007641940fd83310a520824266433190e221920fdc59d0e220dc4194833103f63dc42b6875283f702fc2ce871106e20ca4832803b0fc2219413d8eed03f6008409343718196249401d852505c6131c1b84525817e05c40e6c52905d2073411941719b0615ec8328170898f249413d82e31dda0aa431682b70ad2056420c42679b56099c15b42098a5208247b844ad8c623bb466b873886e309ec3188cd7122505c654b83d0817f032c37385731ee22a5c2b480bf10120354492803b02e2360c84f82a305e2432c423427f8a26147446a40bf81961b9c2b98f71110a032c37385731ee2103c2b484411012188c492803b02e2039c00b81ff017d07c63578015138507367b884b3040105c6776827f02e2049a065c1cd019605dc60541cd8b2a0dc40658c0b019600ec21484ad0d8607340f8806f0a4a11a46c1857b0836035420f85e1027112b6776817101a2104a065c59506e2032c26384ac8ea3005407289c6898f1f8414d8ce1061d0d5659c835513ad0bce2c084c7210d032e17984af1ee200ec17980cb152e360c669859d0e22198c54082f085e716541b88a970076222c83282f310e22d1a179c595111612b401d83290eca0bcc3a8488b895a2216670829b016605c404e487184f60b8c17d8631127e244a432ca97168d1ce66d582ac898f486c64e420989be0822256c4ad095e3dc4263803b095a05dc0d08595095e1ce484781a310c311243c0c41b01ca426239cca970e71131e25684af1ee2131a39cd1b32115131e01d84ad095e032c2c8908f0346165472985c91b062a5c26380d519a60bc43b38844898f475420c80450aee0d262078348834709f40d140cb8b2209ec17d86311dda24fc0658db6895b12b417584c70a5208cc0348760898f12b42ca81770342360c54b857b0b3a13ec38883d1100e2bac2b9924f083112b62ca8371152e00ec84f84c70b2a12b46c187388ecb2a5c6c1906519a51d4613d82fb1dda0aa47e344c786562a5c263803b0b2a09ec17d8eed055218b415b82f38ace2baa05fd09f1a96360c42482a31dee0bcc5378f09017d131e84f8d83110a0a8a256c2e305f635fc19b8567098d0c8e191909a86e314a472941cd839a10f421a896683e307c421e8f0a84eb25c44be83e506e100ee01c803b0b2a09d40439127048a15ec3c083d105461c448b190830ec90c9e29485bd064d021e2948b610fb500ee13a8087048a1d440d084ad0f02)) (q (ReplayFast.packedGroup 6 0x7ca0aec09b0372008c0ae8d16837314a476e887902ba0d14006418f87d21c32046c08d031e342c80684990696104a0c7c08d00fe0bb42948d0b07de12748558d16811b0234005900d00fe063c2ed91f31bea402c32c824d0d7612c43bc838f0825063e046800b201a063c258808d001609320c7c4f31b52342a046c08d201a342c1e5817720960d2c209838f1b5104862de8daf20d50236090808d0ec10486035900c811b14a409087af011a1a82090c07f096206e46fc85290432063c6da831d024122f62f685e1062e22f409c490d8bb637d247cc2c3096923665ac8d0a817f147c87781a90cce07dc05f48d788da117c3bf432985f6335c19444cb899617242bc48d399720a1c8dc48a58a26147460148a39ece3e2c0f28e3a913b235c1f388fa879f0f3c91d488586ce0d8487a802301f224ea34dc44707e20df200bc0170d351bde37b8f4c865322141944897912e437244dc0e51fd1225e44b8ad31902296244bca3915a62af2448c0f50b7a0d14844800c851b15ec20f90150545072e25281af0afa0a340e586608e131634384488b895e13b42c6907707b5221617182a890fb036c6a741e984ae07240f490ee855309ec154815483fb095c0d4821103fa32da383c70710f922062be857f15f9032e2bb8569019521f6501825714f90af62198b22854f0a9c15e487b96020c345d24879837206dc01348758576163c16148718b9a0eea1e4c3c91a7e2bb40d48a7c90df21bc84a8a4c90df3e6c88689b287eb16f46b183f489ff13fc4d8486d9c4638a42298dec90d725646394865885a3ab242ec51b1219215e85a81be909315fc0d48d2a908f06ac4f54843834a158a41dc57f1a5520de6f591450e65136625184d88a8320542a08388864b1384192481b834a2066871803a902b0efc1cd83868fc317ec1c447d184ae096c43647c9820a20ec0818e808f8f127c1ec91a28f8b3a7470a80ff1d8d1e2e89a91e68efb278c0758a1a8ef3002c6d44127940a049c85747658b1e262239cc4c706c11cae1f28e48805f43e401744b58ad212d2384c4ed0b591c1e12d825913751be642b825910b91b4e259865d0dcd1b260fc81a28d6b111482d46af9bf2009c0dc90f88ccb14a40dc8e52896714a425981b7099519762b98d791fd112362dc848c8ca314d487a83b28a4b163c292464b8b2e1c5c2f78a5c8a173a64285464189562e1a2f9c5830b0231922e2c51f19be465a2e0d1f90989166e13d91bb05b115662bf89d0895b0bec25685911b5914962ea878a89ff06b40d58a4a85a70b4c59c44dfa48e26dc0d58a5089b741d435744d793f60fda156c58f1a8a0ab2208c41110ae06b443544d19266036c43d44cd84f60bec5858eec898f397c6b54253885e094a25bc44907c23f6a25ac5730aee327a253c4a719f112a614e83b8894f1be4203447b8c96104a091c2ff02451096651846518ad10460d791ae864726e421689b4844b15f4112431186220c8a1fac27b09690f2625c89ae873b01e43a843519d922ce2194c2fb1ac90c6e209922308350a1e06c8038844b0e5c3e8896281b303642ca84b9044a0a1c295831b09ea0fd218dc0d902da0894143839d0e2214ac8068d0b1dba0f2c7988f97034a0ca2143c0d9044a126c06c8177073a1c3c3598711082210642018d831d1e1b6c2be83c906e612946888707050e41ec1a8831b163a1094449441181b203540bb83c888130f2c6d443f591f249321e4c3510b0a0f221b9c37316710f266c18351063632ec84883ab88be2c921cec59d0e1216621c7c37b1a15089600881a5044a0e3c1ce851b24063fea1cec5211d1e3fea1c7c5530abe4362112c011034a146c6b6822486e300946c3431b86362cb21a8c35115b50ca636d86631a222e4477c8b38862b06f400840d981b200e20c6c65103190b1e1f883ab0dce2024757824ba0fa0ed206cc0d9058e0e3c28a85b7187a0ca206cc0d9058e14542db85d906e23fd418a85150b6e0ca4622824b0b0a428c2318950862b35b418a437186e20e3e1638d6d0a2a16dc18ac84105450b1e06c838f0a56269418a91d31942146c23382c6862b43345e3839d194216642338314873b1f6c2f9811319190e3e1b88b3886e73e6c562437186a2197466c43519f3629b2198c1af24a10c9e17485d91fe61b9a162c7c908ce246206cc0d903a206947fe40d98a360364566858503a20694112cffb094a2ce20e8c1d10076089462742b3a07a23720e8c2250076074401d82250a3a268459a82750563036c480422581b2146c1588b0e836316e42db8c5c81b3220415982250a420b142bd8f9b1a0e09d419381b106a21b7c15187210b0613444c3881518f6318406c839c84971664252824a85670cc4159846912ba0dc44d28eeb19850cc62908ae3066211a44a1437186a64194137896510861cdc40442b38a4244346c182b2866316ec104432984ea2fec66943278af61de42a9855119f90c8e9158cdc863f2c9c47989950e7a2df218dcf9b156d0c5667787108623197466e4305886a1992163ce8f0dbe0a8a13acd210aa2156c69341a3896e068a12fd2310e55094e28e881881570124055413788c604da053c03f014d07ee2be83f48257442c09541678afe366a06ec51b2419011620c80452491035e12b8e4a8023097c01d81fb058e004450b921318a900468e580111466) (ReplayFast.packedGroup 6 0x31e0e4800e816b0bb403f818d1b8d027e0948b8e812338b40f28f808107098c0de8091013e02d40638f9b0106096412b89c4818f024404f851b016a031c0de826305863c9c12d8d071491031e68389a8816b0f2405a82590122027c12d89b509be031c21a8410818f02442c1859d0e261c3c0639085079202d412c825b1352027c28d8e570b72101478e8dcb10de118c49184f509fa0b0c7d284bb1e4207044d640c7879202d412d8259013e024424189b5064634a4388870f0b06120c12c825b018e425c16940c7935212ec063890b19e206844d640c78a360c4205ac0b5013e02440608f9b1c5d02d604f809104c6031c05a826305860de47bf40b584c613f405a40c78586104421a8f7a8183272c0d58a4e813f098c383809f037a0b0c79380bb1c2e040c0828ecb22ae3a7a05dc877111a06a443140b585863dfa04fc70704c60b0c7bf8f7b06f213f2048c263037a26f444b808385863c9a035cedf06a101a6289851f1565011e7c98e4703ce3d1201bc06500d2338407887a48067066c49b856312a9003e7a8800f06ce00cc74d8e09005a01ac7a98047016a00dc7aa400f813e02447aa80831ea23824007836d1a323d5a04fc047119102460358f531ea23824023836b1e72019c2fa84830bf611dc1c485091eb1020e7a88e0900d63d4c02383cd07b23d547ac836b1e72019c60885f508da1f82035c06b013e0a72035c0330835019e79c8421102900ce019838e806f0ddc7ad40339ea200dc7ab803306da3822019cf51006e00cc033800f1aaa02447ac849502be124c7aa80831c1201ac0608e610786431c7ae822d203211ec053409182b23bd401b8f5700ce120c023841d087e48ba035c047006e3d5c1b790bd0bfa11cc2fb90cf0142019c24183eb077e3d4c035823701223d2201bcf5100ce00dc04f8e0901820efc05d40c18066019c241804701063ce42108386806700cc0a18e6080673d4401980a11c1101ce1e683fa806700cc7ab8067025e011c7048699006f12647aa4033871e00dc20e8f5907b200ca01bc037025e0304302807307320e8c81b8f528183011c81380c102763bd2041c00f07320e9c0418e6081770a747a940b59e720e6c19d882280cf011c23b806681272524143886a80cf2c647ac40479c12019c0238f550932003c04983cd07fd02ce07380c90825024e0238f5506f63d6a023c04707be024c74d80b3053a02b2059c04701263a6c83e81430c46003c059815b125e0c9c0be40b39c12027c47140ada0fa023c31140939c123d4407f81051d863d5c0ad8093013f0de47ad40938c5a3bd41b5829d0d063d4c1ec8f5908a6305a023c0471ea1019e7ab88e3020a455c74d4047847239841d383df0126011c3488067225d011e0488e09008e0e9c348809f04061ac43048473070e120c3c5832d066a080c35885ff1e9e02446aa80ad048e08742e940ad9e9e029402e85e902a6053c0ea409f801e0992033cf4f00ce01a40358e131dea3d1c1da82c90fd1024e7048f491cc2024c1d3860304320bd2049cf491c1217e416780931d36455c47183790a860c947ae40939aaa041407f8f571d860de406691530046033c26e836081230f0c1e08f5d1c0a3d6203ac3a723b5003e0078f59015a02540498295016639847a480751d360244315809f0406081c0958f471dea05440cf81ff026202ec326409f8122180c0498095052a398405a8f550d623d42048c0751d36024c04a82951cc23824056824f0bf242f407f80cd1d8501d60498095052a3984704802b015a15ac2bb824f016a3d540488d55018e065c03a819520b20ce40df81bb0972080c7a883a70d6242ec1ab40758126025414a8e611c1200ac0598f49016a3d54127809f0d5a3c5487b820b0bee433c1a58074832f02cc7a48093012a0a547308e09049e02d47aa80430d5a3c547a890f70416450435840cd819a454a007cf51012202546648f4901260a547308e09015a15ac2bb824f016a3d5404f8d55074e003c77a81b90d32338c098820304163a6c78a80c7008641640cb8339097211520dcc093012a02d47aa8e09012233247a480ad0aea15ac6aa8c9b11c6150c23a8f5c801f024c04a82951cc202d47aa83a7012233247a48e09015a093c0958ce3001e3d5c0dc88e2825702b42ba856b0aee080c103812b1e8d06e60828bbf1d3609ec89240ad84c238240f98f57012606e41e28091012a02b46648f491c12093c1008ce28373238c08281b883e702b4007c095001d02b605a8f55012a35547ac80ad090e3d5c7ad837906c602bc26e40ad9eb202b47308e09005602cc7a480b51eaa0f04127809f078a0fac11e86ab0d5a433c17a8203040e07ca1e2c0b506963d521c7d1571d850d2e1d38f50859f2cac87b4261815a3982100c20304160802127cf51016a3d5411cc36b1c1108de6718219806a080c100c2071e2a07ce81d8f4683ab3bd43168ec283730ad474d418d829207bc167417b837a098c797415d9e2e1c0a08cc58d0b5502262898b86800f16f40038089036e0802044c5710ada15942b784ca800f15b47b785cb011a14a400380890471001e2e585291dba057400382370d6e11441dd4007811a0e64101912902f64234807800d04c2046400381d5000a44043d1833b078a365412786a50a0e06320bdc529076605ec04681b882f70f5c0bd41b9a252))) (q (q (ReplayFast.packedGroup 6 0xe862eb900708250706449889910e623748d388e0820305dc60882d320b610d427681011126226446581c111b904061fb8c1120b6034c0298475165a318c617835307ca38ec6f1810107422daa23ac43907d238ea21ac3f71822237c6198c6500a60f9424842d3899e10d46088475092a0b4c27c44958bae16ac2b28df5123a05dc1fb42d388ea175c046852905a6401223ac177082615bc17585d7086a133c2b485ab09f2087c608905b163a11d402983f7092a2a743958490892b06a424a81c91a2a43ba24ac57f16be2dac12b820108ca156c52b4491887238ea21ac435163a416c55381e916e911ee5318473153d11d644c81e910e510fe7738116886b10d42798b1d20b610fa239c1c90b12128c69986d90922136221acb1d20b610d4294843f96ea31cc63d84a31a661f4c6f544358bae16ac2b2900485a70f2482d832105a50fee1fd836d06d238f21fdcfc106de38ca1e4c5d71abd0e8613680f284eb10141fd4273898e0d72124c875208508266ce8b38828f15f42ac410983522a7a01ec429028e0efc0d281090b6e00f4289828d0411051e42c8109007a14542db84290546160c20d80d504ea2c72084c907086a31ea01ec147021200f423084290b86092421a8c3684932354252841b01aa224c83f8868828f0424214843f08ea13d45568147087a412c4498f9b0d85051e464843518210426214843f08ea042427a84730b2a370c1df9173028e104c84c81910b8e176447c8038821300f4230842902120efc20d81a501aa092414785e50e36223c2cc424988f62c0a084c03d08c2313a01ec43f08ea00f427a84952146166438886ed0db6170c2ca84b102121b0c7cd83c9087a2bda01ec495214612c466185990e221b6c688803d0af610a43878277094a1bb41398435162230b44078f9b049109ce36d8d11007a129437683c911261d14466824999e209cc1d082488963317421a88ec892b125462d843511d1125685185990e22198c21483bf034a106c06a828f162211ee21a889288eb11d421f842908f610d42c184310b321c4436d849510a634440d281d112e2106c1f88225206a023a24ac463086a23c223dc47b08c6318223dc475127245a448b4475885211d423d897f13061184059888288f711a42318c2d0166316a23ac4290b0611d40e881a5083603541788d970b3111d60598fec88e7213c61144558b86341a21fcc3d181610fc2148455086a31642308947155a106c82580d5165a068454e8bc31f3609bc1a08d27221217ca22ac8e711b611842c18599119e1c44556841b0cc6412c06a8893034211468898bc2887f165422f88ee884330f436f8c850a323a321cfc46d132507860f087c9084204046ed41e79d9a03fc70e41e19baa07840f381e51d210c261848103073d10863e4882a882328044dc440b861a2f0a1ffc52b00fe2ab474443fb885e1a521f5cd1116710f8e2c6906287af15f432240b3816202cc9104147955a149c209841b1d1215bc0a3821e83a7074c0038262879344cc43440b9894602e40d68748878b0ae407a43c1a08e1c4c3e1828885930b2433743bfa44200ea1d1c46523b90e7650b846114550e66279869a872f13b4821438f8ace3d321c4c1a501aa34d401d435185da0e721a5c43907c50ce66e186f4865b458c54341db9f0a076a193c57715b902be2b780ae8647147c375431188ca33aa17ac4b30d950836233820b041a18d2179c2e5117904d606d813485a7224473342cf8a2a0422164c4ed111641cc2948e7685430f9c3934295918a2e0a13fc4ab0541052644d814884cb145c682426180a63842127c7ed19fe0e6c6e742478a362b22099c23d0a4606bc12c82170afe091c147813319a1091e3318a88847b07dc11cc6890e1508de8c58154844b0fc4163907d10e108663e886f8840f12c4357420184ae06a45cd844e81e7146c0d680f283f7478c2ab921083e7385c2d48e1e83ab06b412d81ed2046191a0e0c3530a4206b426080b88373198c05c40f181e229aa0d5d0d1231d067e06d899a819b03342228908819b110447d842903562384449819f11be0334465910911ba0bcc0d6885e819b238428985b70199067e0d5889311c210a42c0905f0a62356c388871706fe1b6c2f782d723860f7c465819f011e237443981af1a2106ae0f9913b085206ac2c185970e2e17bc0e0889303e6117c23385c30a8e0f7c47687110cc611040ea81fb0372068442a41b98b2e1c5c2f78711115e297429381b883f709bc7868ed311d507ce2c18907085245420eac4290a56342c3258850838306ac4838531120906ae21485830356147423289070b6e426a0d5c4290b06165c38881ab120e240444986db081506e644986db115a367c42d41ab8cc615ec22091092106249446a827f034a16dc8a38893109a068418688a6833f10a446588e10a4e442432588de833722a4449819b11b6239c45588f5246a10140fd419b915244ec112419791e622b446884650ac504662768118832b146c2be8396831b202422080b3808602ca0afc01d00261d2c0dd41538ad215dc20784da82a312ac28b850b09a9050602a89c1135606bc4f2412ba45a28ec55f81a9166902ee20880ba81e3211c5c440d3a242467406940e787ce2d9a067cf4d1b8605c2066c46519a503262c1838b10ca0f7c1bf9044818b00fc062814101cd) (ReplayFast.packedGroup 6 0x3be2bb923c81db0154209840d0cd5015612f841b02ee0f24197905b0bae1d3c0168e5f002e18cc0ee8813009a188438a40018bae0404076811707920004449905b018204040d9832f005a041c077880900aa042415e8aca822f041c08080ef0792488482d80c103660004449802d044a01541978109159629142198140821303ac6cc81091d75015602a8d991b92292a080c0c10792416c08b81890002224c596842f020e00b414b8147065e0cac3978b390a4e06f40e0810103ce06643e2901714b60f741ea82050d4e22d20a3c0c10002224c596842f028e06c4059414780022cb482d81170312041c0008a5b020e06f40608001112610bc0a0c10707920004449802d20b60cbc83e8125033211fa08bc107018200044498b2d085e045c0d881bd025b03041e48893165a10bc016832f20f6230a08bc0c1079200044498b2d085e041c016905b0836005c312832f03b20492083c0c10002224c0838b2d085e3a0c83d84771b75041e29582e90182416c6f381b3022d0006060905b000206cc0838e83022f045c1f88051112219aa08bc3c90bae1c54777848106420f5400641078bae0004163810700020a7408b87150cd605e413c4117820e00041f78272820f05dc00040ef8bae06f4076c1190732149c32840a986ee492a028c005052e1074121404d87b219fc278901a800300040548aad009340a41ae40018836416c06082eb01a6175c0ac80a9005a0354083858b04da000402488c9118e308c075842f0486307474181cb151d0126219842b11e645ac47b4001820e035482d83c90bae47cc08b8781030a030417580d302b202a40168141037a00040248d9901750126861826d0b163afc7008def009203ac07780ed0cce198445984d30cda071c026887703fa23fa026d0df1ace1acc02680510afe12f413b8743214223dc2ae846f084500060de8c2309fe0002083c5d705d60564054802d0182416c0838141037a01540004107820e10cc4b04107919210bc5ad40a9805a03042eb905b04be0b8420d841301aa100c2b78e83037a02a48f98d83025a00040a381071709051e2bf858b04da37bc333866109a619b41c9814703c2344464c842f1205078647e842f1921051e136858b03920e5425582a501d623fa096c1a9035a015455d8837157100061e4905b025e00b4190832f028604ec79d81251e563974779819900023c8a054c4130ade15dc2b485d705c202a2083c42f113e331445040a9a052468a016c9d720b603042eb8869020e10cc50582e1025a097c0a3802d015209b449080db0e6619840f08a35144e28f42dc840514ed07860608869020e10cc505825f0bae0b840ff8a25146e2a8c0f041ff818221a408384331416097c2eb82e1028e416c096826d0946078413b8a2883c316e41414107805a21a406085d720b6078408382e90836448472f8141072207fc8f289ec83ff27041048c5e82830a5c7f841078836078443480c1028203ac083905b079203044349121005a005c312814101d63afc197907d03fd041e08389a883ff39541058ecc8283416c4e080d5005a175c72f81ff02820a3c33384d313ca34444f441ff8232097c1b041e1924200b60608869005a10bc0a6c177146500b643480c10bae416c016811904be282c44280eb13ce27a4253817713c504b62c3858b13cd02a682d89ec805b0f240a3802d10d203042eb905b06160c8419781b302ee02a409680eb0efa277c4f485b712d504b6101812f1a363b6c7668241025a3afc6f2814d0c7239520a6c22f028904b61208d1b025e21a431d8e55028604f40a282231bca3acc09687c4815306cc0978869037a02a475f8edb1d9a090431d8e550286106a054c1bd028e03ac3be89df028235244b5402d85d60f2443480c10bae416c18580d303620a5c6fa872f06420cbc0bb82d1005a03ac4e089e513d2276469289aa805b06f409788691d7e3b6c7669085048218ec72a8143027a0ec41d78de503823acc49d8ee91d6200b40a680a8838306f47458e9701d605020d8c2eb0bae0a5c10f4159a0e2087a060c0c11441042612b8a4a81e706643f940c1883603040ac85d70b1a16ac276863309e2397c06a8b1d1822416c08481b100a6226446e826d01e60db41b5865f1e79042606081590bae16342d5905b163a15fc2768109035a0ba446e898316da316c39e85b908c6104c2f2856f0eba107a0d8ce011bf60da432f8dfe82b307040f0905b02b22dbc58b81c118da45ac63a415983fe03540e0815920b62c740d88b5f16da1484169c1ad116106c60ff8b1d01aa070420981b10806059c41b8c6e83ff416c0e082d303660f2482d81df0201070612f81c082b307042eb815909e60e3c2d5415982b20786060843482b30f241d0815905d214ac197823a82b30f24197905b0366416c1e4847301820e840ef812505a60784080847f08260c8419581590aee0b640ff41e18042005c07c81e088e72a8423d8a4e886b18cc20d43a18182106c01f831a82030cbc08042d39126226446f847311b9070606087388203078409240c181820b4c08084f118f1040616985d70b56163463c40c185a6175c82d8c11018216ac2c68b1711be2dbc24a826d00a6080455040c19822416c0808177074214ac29381bd0382014c21a84391c0204240608b14821306b40844435965a2dac633916b18c5)) (q (ReplayFast.packedGroup 6 0x322429c8c8d0a6238b20a3cbe71456096c4788053016a051c64185d502a20f7c1f28c3f03a6174c0ac82630452487a0acc1f31c39055e1738de682a32f9c515825b01d2144c646414787d20c5c074868b0b86369a0a0c14716f61e4c0a08a2b17ce096c6448529191a14e413185311f25051e4788c891456051c2948aaf03d22c920a3c1c9052242fc130414186ce170209fc25b17cd04866418993187a036c6bb87fb0a2216743b390c50e362f040d2820d05e62aba063c03b22e63a9c40c40b591e210cc630408b8a36445a039d0e309ed018e5b980c7143d018606a80b480bf033420d405b907201cc02d86ef0e2604da02dc07300b6018c03085130a1e154c3c383a50b3101762db808a80b701cc02d859900e6160c40b405b8ffe016c388813f028201cc06c8831027e1c440a08b3902423714388860f0c16017c031805d10521c140a38769026a1d320a3c08d10150506174807301b21bb4307806300ba01842db85130a1e154c41981410bb220b4382880d011a11743b5414182421d4a09fc07301b21c440a088330dda018403185130a1e1284039881b0cc618340a3813f0f19051e02e80610429050603980d90e22198c306805d00c21f7441887a10a3e2ce43998389042904fe77c878880b71ffc388805b0a361bb438f8073167244343c1405b8e2220cc41c86ed0ce2198c039805b00c601842898cbf0a1e20d42af87cd0f0e359c22787f90f4e16f413d863103f204f632e825c826f00f42ce407380e61dac412805f00c6017440b8405026d04b6220909880e720f40968073027a06840a0813d028e017c030813f0f4d051e09e879100ba01843d6877304aa06a4107913e828304f43ca87e300be01843d8819d03521dda09fc7cd15ca1e1a09ec13d206a403209ec82d101a017c031805d104a205c38286d505ed01ce02f806300c204fc17681211bce01cc1118147027a3bf2039c5d5024237d403981411cc901ce2218147024217546fa8151093e43c4031805d00e639ea0a8c05d00c6051c6d182ed0242379c10e8e6d02ca05d424990191cf2150c73e4147824217546fa8141a33246548fd412180c6017403085bd1a5a0504672812119d905068838d2c827f0174030813f1a5a442c8838ce4827f04b40a08147027e097c296413f82821d3c6f385d5028a04fc29a8da2828f05042ea82c682831f3422181411bce084c0a385d500ba01840ab8159043e046441a81510ffa202c19186530ca905460308461102220842c3853102a1056641985d51d26203402e80610a1a195c308846110020d343bd415782b21e7c749815682b3087c0abc79708c21e620a3c7a7028e1f8c11e805d00c20c8a0a0c2e702821e9c0a381570fd610cc3f2415785ce17540a387e313fa163408c85ab03e2098c3b981bd035248ca0a3c05f00ba01846b3819d0cea06a40fb83230eed050602e80610e7e1cd439d8d670cea07dc191412d825a20f4097c443000104867278120825b20b441e805f025a117c109812f02821d0417b86c70bce359c870873a828304bc22f821300c605047f288168283017c36385e10bce04d46b385d702821fac303875e8283175c03181ab02821f3c30387548283175c2668759078a4012097c0010852018c22287bb031e1eca096c8110e8e1efc2eb805f00c204b43f78d67033a19cc33a8677034a411c29b853f222604d406a8763025e34d4410871f103904be40282130e3a4012096c7bf0e8e175c2de84cd0fae2ff43b1900523e644f2094c5231f362cb41d58b250b72099a092ce9f1d9603fc70b40138026485208bc893222622ca084c4511659041e03f84d71a1504068ad8f9681db456411d401b803a006c02840c1851e485a052c0272286443a03ac3711de101468a48026809b107c81085e504de0a3c4fa81a914e901265388f05011a4392016c4d114b1002672c8c7c800301d4028804d0092106c07283c9064211dc0968413081a04ec8fe80010c460cbc05285d70ade401428885690b56035482d802d09f20d9c81b8da303be18841b283bd01822c6400481a901d903062eb8049082615a42d580c1081a106c07283c9065e0134016905b01a600040288075014a077c3108125206e0c8423b812d027647f46c18623080610bc1848b851886059c62040758bae0f8c000805107ee0f24190804902da11dc20d905b05d610fc311813b065e0294209856f200a1034026802d072214b46d182030462066403a81e3061e0fec1de800881db066c0cb40a58bae104c12f840d01d90136209804d0092175c2b4856f0b56130c802404d834a01242eb81bd06e233cc209841b0ade226c35c9005045a064c1138001072239941018051005a01341fb807508ee0d741de800907f622fc0b088b880eb000402883f70092416c06080d3005a225458c84331b32228c1f48b84809b00042eb80490722399420985690b5615bc175875d0806080c028802d0182416c1b383e3009a18841b286df077a00244a5907b10d6161c0b3812913c10026024841b20b60f24069802d0202041c0048e3d1ed207947c64009825e02943588321027601d42ff815700120cec2f48f89047e3d92083ce631b9a079473841019c663d8c0f28f8681db04641b040498836397c02885d7205201241f1836480ab0e7c4ce405180aa030482d841501da1c5402884130ad2) (ReplayFast.packedGroup 6 0x102c59641138226340a0a0c2490b6504fe66b9136822b476454440bd88c20a3204ec26d0b0a33640d2803b0e6e34d2019c5b90d2500c628f81a90ac5000e01885bd095e164413d857900063704042865c8007000c0188591007a022c0198595058604fc04e8fb509322222019c115006200cc2578819034a02f40d09064822b00c425785911e9a022c2ca82c3013902f654b80aa813b139c0a0408b817a3c1a042c1b70d91001e0038dc4806300cc25781370e22198c40c81a50062021414780d5016204dc3888663034a0c345378166810b00cc09b87110cc612bc40c81a5061a00c40428dc323661fd43f4875b007a0cf2042c4af103206dc01881a5006604dc38886630cba02742da8007026e1c44331830d108a11341464031800600c4176808d095e20640db8033026e1c4433181a5061a1c5c2f7844d010a197404e808b214e023431182f4813b12bc2c890fd0af1022e09b87170bde09442a7811502ee141489a808b013902163f387e902be0f948004031800600cc09b87110cc612bc40c81a5006243f428084af1e9a10642b79035116e4112018c03d006604dc3888663095e20640d2830d006236942aa81f11bbd00c609b87110cc600cc2578819034a0c3453787130062140435e8084806315ec1758b971e3a2e62001c033095e04dc38886632212206484187570a22000c0c280310aee09f438081ba80631d5c2e884ef2212221c207808501ca00c20c2c819034a0c340b3c8450155000e2c88003210646c405ec27b05f60b8c11b4033895e02f459c85b72106206488487570ba22a5c01e81a5026e1c642ef87110af6059c018925b008211045968b1f1cd206148a38751006506168af86e2806313bc0dd80311651059e8d88002817b12bc40c81370e2e17bc0b380bd0a4e06145798a5b02f63f9a0c2cdc3095e35e40db808d000e0ce472f924282f70f7c86b40bd82ce2c745808b0f15e602f44eb84310a3a467a0b3c167007a24a20b3c16702ee21020b3c1370e32177c5968b1302ce44548af8b1f091105e632e844a82cf12bc40c859102ce023419c800715ae45d20b3cb13165a04dc388857b1cd2059c56f851f07a2117c4e6818b15f1059e52780c914a1013e09b87110af60f442dc804e82cb04a454741618a4e0eea055c28d0aa2156c86c405b80b602aa0aac05b0385054602d8382822b48dc5e14003800600c61ad853a8007000c2779109095e1644275903700620dd40c1917b21721aa4392893f0eda355c561403189de3ec425784eb221240dc2778fab221212bc85c84c51f4a24fc2e6839b1aae1c24629400389de045429784af22120d6c1ac84e902a2003c7d8803d06ce12e414884c51f4a38ac28882db00623eac19d839b0b3a0d5c38b869708e217bc2f585fd0006152208ac4af09de44241b384b90b223ef4275835b06b205447158fb1078642e47d2893f05b600c46ab81151f5505461ba803d1f6905062c884af0281051e3098a8304b626fa0a0c27b0b7a327a09fcb010b223c1c5058a8f179e06a41e08687227d04d60d68a0a8243146c2be90ea81a7087c27c40b59df21ea2045c0950de100be515808b191e00bc60b825f190e2c940278b7b04da06b44f88c8c809f022c647802f182e013c35a8be6809f2c9405a8c8901a6321c2518a2b1a66096c02786e081a7022c647802f04be305a05ac08b191e00bc60b80b504be321a05ac02f182e022c647874f09e22c9418584b91456096c680851b035a1a140bd80e919b60f7c61e8d0b2149022e592808b132602d406d88f0816b034c14785e50e3602d2069c0d3231a2aba045c02f182e022c6438121214616643888663018e35d4404412181a6022c64380c71fba0694851866903422f02069c08b190e00bc60b882721061b4c6448c8318c234a438b85ef01a630fc3da8c8c81a700bc60b8c61104e1b4c6418d290e22182c259865d085a428c0468413132603347848305026a04845e08b7b021e3bb45f340b5a1461662017c0b51456034c647859d0e221b6c0178c87164a06b46888c8c805f034c64780b50b3a1c44331802f027e069477c8b24827f00bc51580d3191e02d42ce87110cc600ec59290ef155e02344c9873d11e100be0698c8f06ce050409f84fb005d04fe592814119122dec0698c8f016a16743888663034a0c345e0813f0c620a04646413f9456034c64780b50b3a1c5c32481a511e2014c09f81ec82832dec5928a2b11e2014c2c880d3191e02d42ce87170c921c443318141034a07b418681eb1782071412d8be705f60b8c0aa4141895e034c40c8c8e81a7034c51588f100a605040a38f1f164a2dec13681510a520804557415186ce051c06981411e3e0b220a3cbe70282034c2768a2b11e216347c29043187e320c1a586d70bda44fc55785291a61034e51588f100a6321c0a88c87145623c4029836700022c940d680d30886320c1f48147132630f406d81fa828f000422182eb01ea38946fb872f07ee14ac0de40d391e22c94515800100a605042c685a905722dec8218c6119062ff4075899301a637a20a0ca2b0282014c47841418282321c5158c8906ce13e40a38c870f2605465f381d51649051e5bd8b25039206e40d691de828328ac64481410a4e14a461f8c8d155e0f9429882570a9a1bf430e840718c105060a38141000216a451588f100a6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc0cc4129a06a092a059c2c5132242b48b4838c80d3293c0948b1480270ad40e780f6800f001c03481e701b2165415f801320e602cc0c7806f0cbe22220c7ca970072069426191d31b0600f474781ab213502ce0038595057e01bc1fb8c0b0335004e2ca82bf01ea00e4003806903ce036433281b7010e02cc27d8013031e15dc2248416831f13941a484dc802706dc00982dd0cba1372059c3f700de38ac7d8836f031d001e03481e701b2165401c80b10166005c3128007089107a625483cd21a50156017805520f6118c146418f83ce06940bc818b8b3a1c443318d090316449c48a8245054501a603480d90b2a01bc01c818f010e00f41fb82bf03371124663418f80d201bc0c78893087a0d520c7c0d9013a01bc0f38039034a16540c780d5083605dc224418f8f7a4312034c0d90a4e079c0d2859500de00e40348b61249901a604681a100d22cb466c8b8480d301a46c184370336334a034c18f086e01a20f3c0d9007647ac19f90f8831715542c2828915b5036601c81e701b2165460c84fd0892062a0f3c17703ce03645c589a104da16141588d2683cf03644e8859509fa01bc2ca82bf1ce6224a0f0c1431d1106be81c90990376168c8bb4197888e1d9208ac11504b61f020c9c43900dd04b6380812c82cb0f94037415d8a36013a0abc469032d04f60d78cc4826b0efc7528d34810b021409e412783261af40934115835a408a085c2251011035e27d8f4c81130da4037c089184e045403781650592059458081151416042c2ea806f118e308c5ae844300022f3c32d902b01ae1ba44b88133151d045608a810b0a4a059208ac089184e059415c8a0b160204546118bcf023b06b40ab411582ca042c2c7839682172c040448c27022a059408e83c50215047608e810b82162f3a08ecc2102ca282c08e8c23022a01bc46385d7099a4014908846712a648244b7411d82ca01bc698410b8216308c0448135118e047460983d6821704d4505825b03c243a4044815d174630842bf88c7228e0f444b6810b180107860448513184904d603781651a6204d45058c2302af408c0ab413580de05940d2866f02690576505815d034a02240378165035a308c3378c2682bb282c186866302af1a14680411582ca045458088c90bae01bc6088157200a225423b800482af30845ae8bfd12e104565e78b0116ba09b461088c702ae25c40ae81150f1e066e22f802e822b3084580815712e2057408a8135826a308a08acb5d04da308408a806f02ca231c33784ed095e06943c784651e9a301a0aec51b0a3a0b2c611808d180d055e0ab85131851055e2bf88c7228e047634281ea822b309c044cb011852144c0448b5d022a231c39485031bd6282a044cc290956047408a84cf00de05944638b010afe282c6a8851300ba022420f86fb03de17942a4825104b62f3c17484cd0466069443d411d9602282c08a84cf151e15fc4638d510b89045608a8165000200bc0b2845f033504560378115005e11842318c0712e201fc2544115979e282c5478c2902ba461206bc5bd02ad01be580806f179e17442e48115184617343a98a8f03c2035c08a8c230a4e301c2bf8ef9208e47d401740d78ba2172408a8c230b9a1d4c54782590a4e301c614857f0a22231c5ae8a0b0352079c06b827b03e2158401784611fee357441d811d198104560f48a8f00de04545e741f184aa174428889ff05120bbc3338fff053d07b6252824e83d314ac4638c071416484405fc461005d01be61481ed0a4e17442e685c90ea6282c0f48511118e2c045ae8a8f180e15fc05f8257054201bc610817712e107b650581e918462c048b58b5c83d3282c0f485291102308c0b2852b000210a446381ed03e2300c4b58c1c83e305942668ba524122c020f6c12f02c907a65058165099a079e6148b01174a07f4547419b888630820bcd11516590596615857b118e05e40cd8c2b02ca05e40f481ed03ce308c4528007026e1c6c2f68bcd03d7340450541e9918e078e09b83d70e2105e60bc8c2b02ca05dc5e781370e364784505417992e2118c017416582ca308c0f181eb185607a4046803b100e06dc0bc41e982ca308c0f581e309c6370c0f441e382ca308c0f58c2b026e1c44389866303e207cc27181e3016203540f0828e83e7170c2bd81a103f6370c0f981710066438c9128bc283f700ec9128b9c83e7370c0b890e3034a0c345cf41f183d62cb422f8af883d730ac0f581ed8af6231c165819a83d705946118c2b0af6231c0f38803026e1c441e888a503d345740bc41e78af601740f2c711026d059661588c7026e1c441eb81e51856059409b87110dda1b6c6108c2908ce0b3c4b841e5985604dc38884b90af6231c5ff90a507a1078e4938a8a83c306a450541dd89f6033a0ecc57f1df6411c01941d384c63c9a0e5c1370e22198c52a830d1445071e1e885bf031316dc0558b38816b1c4433187130af606248fa80b4838b04dc388857b07a2071456f833112bd07162bd83d101562b7a0e1d217061a1132075c6b301d6109a0e0c8690c322f847bc419f833e2cb20dcc5b908b106c62dc908083570bc468487b8833b15ec0cdccf5026d0666842815e832f1474055418fa42e3424567418b8b2a43fa0c4cef9061a2cfa02ac055130d061633185bb061a193a0b3c02f1942327413f8c4882bf) (ReplayFast.packedGroup 6 0x1418a406b8ade12d2034c5830399019678e802e80c30a6c86d833680bf276c0b3405981ea0c8481a800c8043008476c40518afe1c8201fc02f10d611e2016cdc104f616f404240279f463e742298f00803b000c0ee401b861a444c0d28060802f0774002c017088a000400282bb002e11143ea85691ac216c427883771095005e002802f002e006c00e80270af600b4884803f065a10a42cb87110e26198c05880d50212032401992171a3e348c5a0402d800a0074013828724ba006c1c68341005e16e4049859721361c442888080804f009c016803f8a4e006c209841b063615cc3f8402d804e4424002832d005e005c00d801d121200b4214803f13362e0c634873d080a03ac330403f8852009c017801700360074484802d132201ac23687d906fe41141ef837b0136122469b81a5213a1b3a013c02f002e006c00e8909005a395c2638991000a29c4013852b1d12252403d807d08520c6a016cb2d12822b840898b1a804f29c44848069004e067c01680db03b2253a013ca710b7220ec8bf80f0803f2cec1378bc8803b00742e6852b058d00764048e87007e110418d801b89ea00140d98017005e006c20d841900be10a42b78573003a442429380cf21c60cb415f837b034a0eec6f0814508ee176c40f86a1129241ec092857b0b2e19a42a2871300662f0a00ec01700361064207800508ee024c00f82eb138e01fc201841b085200bc72b801d050e46dc38887190e261afc2ef8c970066144467d401d9cae00bc6538cab194616e446b803316362ee43ba8aa48037009c00d801d2212149c0b8920f1095009e002809308ee006c06a81b3002e0afc76a80270a5606f479b8e290176225c0818064804f00940f0401f8606016200dc14300363b743c083bb06f6291c072842901c6009c06a8017000a014417680748037039400b80050a5601dc00f80fd003501de00b852b0a4e0354002878108520146032805080b30b044698f98802f005c02c8f251dba47cc0d088d902da176a02cc4f5002f005c22088090216281c02c80a6802f00bc2dc800500ee14442938017050e00f41c68cd2802f01dc2938511005e26444a48cab0afa01ec2148017083501ee2dc83d10d9e01ec651401780ee14ac2e88413002e0c9a03bc17f000a01dc4a48909098e06cc36e84770b7a0afc76a8fb901520dec438808f103d02a6484894908ee255c0818e28812b0afc7dc4077800a01dc36e803880ef00147478287005e176c01e85970e22198c35f8095071a21ac03b4095816216f42638e89011f00fc062831d23f9020633186bf00ef0d0418f904107be0ecc1bf84572182158458a82b3130501a65998b89192a31c45fe899e80cb0a1c2ce87110cc62d1459a405197922cec6558ac71a4a32ba002c00500ca01a41f8817e800b01a4002825f05860202002c00500ca01a41f883df010646843ea844501aa038c072840d08ee066c8ab8051025611dc0de80771c063cfc0818ec080ef06f4041802f04c621ac83d857d198a0a3c28d894b0cce411c27881d7165217bc01988130a5e10442a54069800a01941f883df0d6a023c04a841b00ee068401780d5037a11dc0348909112e25247018f3f0206455c7604069826e1c443318199022e0e2c21d80690ece2eea03bc0d5037a02a4095847700ee00f479f40a988ee02cc01785b9037a329c4848897129220ec79f8b2d085e2c6a04ac6b5011e001403283f107da0f7c21480cd06f6032c059802f0b720254734853d2186334c0544095816600bc2dc80950186329c50e8a550396100489840cb80ca0dec214808f0d6a00141f883df0342030c653812b0395030e01785b91cae030c22f8cd3005e117c2dc89490c79030e23b81bd033242142f2871b026e25247a040a988ee06f444b89491d723d0a047c0650136023c020925b06f6291a04dd22106f643e2047c06507e60fb46e182fd000a06ec35e81910dee0dec2098d3902b647b2040d10900ca076c1bd841302a64882002c06507e200140408445058603d4486817e81030ffc90340058a563b741748081000a104c2b78ff1011e01fc3c0833501d9023e0408005240d02062958edd00ca0fb41f98eed024618c40fc8b59023e131c91f914c800b0194214808105d214ac35a83f107be023c03f8351000a2524435851b1ab20944080400580fe0ba4295847706a2040400286a0811f019421480810d6a0fc405986df011e025604a8948811f01941f8847700ca0dec174852b1dba0fcc1f682fd098e345c0478ff0812b372c435408f86663ee2040c0650a563b741f983ed05fa420c25983390cba104c1bd86a3040e3d346c580c30ace41d415b407ba0c2269a035cb1b130a21f45dc406580ca14ac1dd807d011e342c263806a80ef00bc2dc894910d6146c02a406b86361104814824c80cb04a405480652212149c0b09045049a026c009806b20ea41f420c856f096a34e418c82c280d7149c6e190e31a6a05c40404065a06a02a408583b5012a06ac1ad840f00ca020c734806b00ee01ec17e8fe9019605b407b406ba18600bc2dc80b3038a225c0358caa812b430c09480a9021600bc27b867f06ca025404d817d03020b440de8e57031e04dc4a488971e8106ae83e8418825304a46b540a9888a46841be84f120fa02a20cdc1bd04c62c6405d82191e59063e38887130cc6)) (q (ReplayFast.packedGroup 6 0x1ba08bc42b00dd01de00280768227119c09c410b8552166a084c45f0919041e2be885c8203119405340fd805e118c03240f9a412012205ac35300dd026e43f800280eb01d40248003013602d2078c91d00dd026e904809a81d7198c338801a8007000c655401f8006007a031c00300c5039e00189088013000c004404d80060132072c003052900de001803681c3000c65640d98006225a06bc0030849034600188c0819f000c4c540cd8006329a065c00303e9032600189bc818f000c90540c380063ae2060c003230102f600190e4816f000c53840b580061f2a059c003107d02c60018a988157000c58640a98006311a053c003146102760018a428137000c3c2409580062ad2049c00317ed021e0018c56810b000c5e44081800631f203ec003194501ee0018bae80eb000c3fb4069800627d2032c003134d017e0018a1480b3000c52c405580062752027c00313d5012e0018f048093000c657403f8006126c8828caa807b000c024403b80062e4a01cc003158d00760018b3a802f0b54689401184b62d4a003c00501ad000e01f8007000600bc01f801d018e069402580110b2a005c09b87110cc6057c389857b038600ca008c03f003a031c0d28007009600440d0808d007a04dc38c85df0e2e17bc38886ed009e017c8e189f90dc5007601c86df009630f409b87110cc600fc00e803d19a6069402c40398dbe001c09b87190bbe1c443768039009600fc0088631007614a401e801d034a452c032804f00be147402a86e280cb131c744405980d22ac4060403b800e00e401f827b0c620b8c77682fb095a462c6d582b70ace049c40c40078072012c01f80110b2a001c002803b034a01ec03a8065007a164c31487110cc6062c02c90fd0f3a12cc0b8865d0af101d601f8007000a00ec03d81a50096004403a81a1007a167405a806480eb01ec8b1803f000e001401d81a50096419454b807480f700fc003804b0b2a420c277803d00f6108423b809480f7012c01f8007000a00ec01e859d0e22420c54b859509de00442bd81a10d7a360c15f80f920ee303418082990f55019631487170bde2cb459c806516122a3407382d680eb06241514065a36a470a01cc595009600e401f85db00ca01ec03e80750a5200ec0d281370e2215ec0c281c70dd2256a03ec5290b2a176c09b87110cc61c4c2bd808d005e00ec0d286070066057a03dc07b0a262fd203dc1370e3617b4680801080d300ec0d281c280cb012c01c803f0022051c03a861b026e1c442bd803b034a071c01d81a50c3600e492a8b1f00f601a2025c065009600fa03dc1370e22183438b85ef01560ea42a7406980760694001804e80cb00fc01d81a5005e1b7c032803902ee3fac034851d00f60b3456d407b8a3a0a32034cb67030e3152032c03f005e00ec0d28011026e1c443768003009e019459c9189166d0196017851d0dbe02f2027c1370e221bb43318c55161e31441868cbd0caa2ec412d81ef0c622f5a025c00500ea001a01fc065007e004459a89a11202012c002803d189e49048df404b80ca268406d806f00a610f409b87190c4e043201fc04b00ca32a40bb804f01b22e2c88187110d7e0014032803f189d013e0328177192e00bc22f8ca90a26013a01fc03f18e5012e09b871b0bda01940088d0117e100762ca801d03a1004603480110906012c0d0857b148226fc49081a703c901a65208069000e04dc38b85ef00960204016806f002233e451f4069948200442bd8005007a16743888a1708ca0172025c08113ae04dc388866300d227da00ec527000a012a008c0110102007403ac0050a4e000c328401d80ea04dc388857b003a219c4e4401d803a07440d281370e22198c14780db10d101d6490801d80ca28ec00e808d026e1c4c2bd802f23ea285a00ec01d14f204dc389857b160900760088595000a0072034c30d034a04d401d401180720534034803913ae01d403d800500fa004203dc07b03cd01a601c806500d21654043808180ca28ea03ac07501b101f60d2807d013a055c487407d939202744ef4069965a01a4516407b834a33644f64069813a278a032c1370e2601a4290857b00c901a603d81370e221b6c0348011034a344462a407b80d22f5c09b871b0bda340450b4077810a3e5a034c28702ba01ec2e18d07034a01f403480771f2e00bc23189a480d301ec14385c31a0e069403b80691b820014042852b04f60b942de808f04360202047c3b907760f2c75a8d43244d021629582e50b7a371c0fc87811a16350c05b810680fb0a1c09b87110dda170c252807700f6341c0d280e10a5601a4374827b05ca37040028595010a023c1dc807d012607e47f48413092e1122049c27b0c62058c11a85da811f14ac1bf83ad20261b12042c07705ca14ac1d9837f0d8a07bc040ca0d05be058c068841880d301a46c181e280d301ec09b87110cc6020418681ad0ce201dc00d802f0e1e118c0428069026e1c4403d86710cc601dc00d8986810b00bc23184a5123d020603d8085035a01dc09b87110102360c04789f30a2a0672047c02f08c62442042c07b007a360c22a8dca810314ac03f80811ad63a22040c07f05da14ac06a8d0d034a3bc40128e8880f704dc38886db07d606943768b390a2a01dc25280e10af614544a181b1005d01de09b87110db60dcc9168d1080eb) (ReplayFast.packedGroup 6 0x69400a80370eae03441fb80e708920f8471d802f00a602a40258054802b001400a40638092000c06c8ec8808f020403e806517fa00ea01bc063006e011c29480691cee0de45564069806e018c09e8047018614e403540478a5213ec2e04037818614e401b8069000a0ddc1bc8073155a011a039c6e7243a1c52035c005008f00bc0248391027211dc7e78385010d00de0348063018614e47e48005206e3f4401b907306ca0f347ec839b010d00de0618539006e057c14d8047013901a603184fb00d247e42644069a0e60d82031c4f70222038400184a300d2007404e8d330286146c37085e5061a0214003806280d3000c25180d9037a033400e8d4d097e258c37080fd0bca008400f828880ab01542b18068806300e404e8031010901760728082807f00fc03c405ba1260b5a022c3e7005b04240174027822e037a009c12f09e2004c00cc3cd1b51004e27884ed003200042d4812f0bae139c02e9201004e0a7402d82eb200a05b400980610e62378401681c104560874113804480c304ec076802e804f13c400085a924020a740978027005e016c09d802480b740a4139402789e204bc02e861909da006400085a92402139c00783250bae0c2c20c840f005e02bc8a980272052207c0de90050406089c092823f00b6150c048405b80b63b1202ec4f1000216a400c829d09ce04bc2eb8e8307660ed40568419015e01ac81491f300c1009e30c8179103e0174013846d150901766fb8ebd01fe3a52016c1bd1bc202ec7994027825242c2012c02700de21b200cc0f50ade16a42094015853a0ecc004c1e907ed001e2668009099a001c01680b70406009400e86311dda043c07e85bd034a08843ed802f027201fa003c0070032005426682fb0c62030c1018025009207bc07e82e51ac6042c2b381630135001e26682fb0c62030c02481ef1dda043c172802f000e04f408584770272159c22d8087000a01cc25b40078c62088401784cd05f6030c02481f903de3bb408782e50b7a1f6c0858139037e159c22d8007010d002600e800901ca15fc07e80490182144c39484d300ba18c40f7809d014a367c2c88185000501762bf800901fa00ec02e812d2432000a096c00901fa0304908809c80bb012402e86e502ba0382072c0e50012047e0608003023e184402484a5003a34cc04e40e5803a012428980c10012024c07e857f0e52039429b827b005a038432a81ef0c863b92072c009003a03f4060814d01c9047e07e819481cb45fc01d404fa2fe013a071cf0f1fae114c7e640b99cea3c0c0988ea081633b447d681031c49029607080a5009102ae058805f015607f403d40a58186190203cc01d00f200940d4809c80f3009428f85bd00f24934010407f8b7215fc20f8ad9037101e6017807f00f2023e230808680ff181c2ed800521ae0b9c2de849c80f300bc2dc802505ce0074049857f0e46107c01d827b04b217b42f18312802f005c0104063807602e404e4017802e00fc004852c802f16f49268016807f1734004803e804b002401c40218012068200bc08300130124010802f01021014004803d000603940bb8017021e16f42be82e71aba021c295807f0f5e00140474009805e018c0728021005e043c01e800305ce009414f857704d609ec00480a5009216e42be84a50c3e1b0403c40a580fe1edc7fa402581ca05dc010802f023e043c346803d000607bc02484a5004a052437985dd00f33fbc04340258a5601fc11a83ba804303942de803d000615f4173802f00420aac31b82d903de09ac02484a502fa052437785b90012018c30f402181ca00840b581770d1a0b9c0718175230e0f6417f402181ca05dc346803d000601e4380818100420294012812d0092051405a8086828b039403c81770d1a0b9c380803d030200840a2802f02de09ec1538e850c7e009a0b7c00305be461c0f783f5018639fa071c27b060d0086071802082930994043414582de039203cc57701ca05dc34682e705be07e40a480791fd1039601780e501ae01f40248087070a00f4001801d0b72021c2908051209e3f9404040e5816647cc2ed807f02da14ac0b98d0b16b2135a031c405010100f601e802f011a0124031808708c216dc00e857f083e17b40498d010139018e017817708ee05dc024808d00c6420c1fb80d10272021c1c290371f95018e0a2818502ee0384061853903be0afc0078fbb00c611b407241858c6200b4194414582ee0124046818501c2030c043827f0dda1bec0a282d6830b15a4841844a828b0f9c03e40ed828a3e9a03bc0050a560edc03b808d01da06fc42b8409055d03b68f885d7000a14ac1db807f05da07e407690fb0a0a332a0c0c5bd05da05f6295849d1a1504f60888529027a0ba40be86150da505f609e81770319059e1d386b1225a0e1a09ec4fb0279058e43c8f70827b044429480c30a7236fc3ed411182c613dc09e8111018614e46df41638006033c04e80e102a60b4c00e413d81c2000c0a9813c82bf0d940118019238905766f5809c827b007409e8038829b053407341579c8a25146f84153825e039c0bb814d803a036c03241459f5e114c7814143800606b400e4141825e050209cc07d08da0202054c45f08c202a202bc36700ad01be1b5806e826f0db4037405380a601ba09ac34f00dd04a61f4806e824f0dbc03741238866))) (q (q (ReplayFast.packedGroup 6 0x74019820305ca3ec4279803d035a3ccc81f81bf005201040218e251cea02e405080712282015a01ec0231201007601c803d003a065c001403d8002008c8b78f94807300dc7d68e25026e3e7a019c023006500de0018443003b00bc011801d00d5008e01b829d0006008c05884430002008c6f0817f0016405c03040238002000c0ad8e25006e455c07b8ea1004604147d6844300160d7201bc0371c4a455c75081051f5a0de47d84037800638947688103088a3eb2019c001043248a2015c03700260fdc23b80010252006c6d98db11fa600bc236845f17be00ac61b40218002051c0e9401b805e21a40008a21006228cc236845f0036282421781470915006e5608a411442275c2bf80311466144c00d892108ce01140108005142d006e017803913ee29042898ac11442275c2bf80311466117c2368033080a107c80190470bce006c50b40399482144c5608a2113ae15fc0188a330072285c18885dd0ee200ba01cc0031442275c2bf80311466001403b8117025202644904035800206f4095814704c63caa018c6df000600d43a78a3f007a28ec0188a170a4229042be803f007100d601e8a3b006200d201ec00304be000c0188a170baa00ec08c8a3f02ca28842c3803c807f00c41ce403d948218bc255805a8077110c00140318006110c00185d500620464002803b0ca100c64eb8a3b006221a201dc00113ae28242958527137e04ac5208ac1147604cc7f0892113ee3a4c8828a3a807318bc0f64031800a000c51081230072110c14b80310006110c55685d5124200ec7f8905306b900ee0008a09097206f44df922d028e098c69e81328063000400180390886288409182970baa282425c851b1d2637d44fb81bd245a380434f806f006100e6009851b02522884016c57f005900d650b80b5073a3b5c52040318002146c07482511f2e051a009c00117da2cb40098c9711f628cc02981d48027000c009882f02e200c43b0808d05ea42e42598007150a226c14981ae8063000400188fb006e00c4519826300a60562018c00117da096c5194013800226740098bec805714746b94013806200dc01c80db0056004c519402b806e04a423380db091e17c46a0872d0d9e1b443668241029e182c331861702261cf48a7828f051609c488980fb1c620434051802b05f2082c2af85610cfa19ec8b2860102a242a48678155036a04d41a1811b070200d201cc8fb08ce04a424785330dad00de01b88e5022e23ea01bc123032631aa018c0310e72000c013800504be2c3c59a846913ae35a4090403180060004018874f02fd00c60018001163a009c449812302fe110c4eb912f04b6014c70e402780022bca009c0531e263402006d0d507ed0006001800d000211140098272803f00940174013800604bc814800d82da000c013812f005e11dc00f8321000211142d080130f26175c14e800d0062009432f83f923e60a12018c0030002007c2d080130f26111409d84191ad615cc2bb8e6f01e60f6a013c003025e00bc23b8001088a004c14e90f506c235ac09d802582ae303c03780e2803f000c01280130bae16b42b48419000204bc0178477003d009600180130f36052c000401380060bac0008445025e175c2d4801301ea009406983f6804b000c00084450b52004c33c8361005e35ac00fc003088a0a7409d802500c1007657888fa802f04ec0bf40159c2e04dc7ba40078006097c1fb400381ce005400e800701ca021400180650126031c6c94003802a000c01e808d010e02cc04280bf0006005428e801d10861d8200ac03b005e02f400a8039011e005c00e857f0b72030c37f4017803a005401c80810b7215fc1e385ef0006005c2358139010e3f9c1ef81650ede1d5a00bc5b900a2413c0248479010d005600a85b9000e000c0028527007e03f400b80590e5217bc064817b0a9d005e11c85ef0006007c0d291eb01c246140244015802a005c042401f84b2000c0fb85ef042e3f9c03683df02c1005e07e8461000600e400e808715ce0694186866703ee09641088048802b00c400e4003823e00bc00b8027002a00dc03e801f003a032c00180870a4211846ee9020806f005c0658003002a021c040857d01ce10bc4b54027800e017400e80150006021c04280b5006d005608f801d002a009c003800301d61bec68583df0a36031c2a7403b800e024a01bc0dd0139009e00b8084804304a401340158106001e0178015000e05dc00e815300ca353c0424015800e0054024801d02a616f46e28003094a478c04e40158072008401b8007002a164404580fd0b72054c00e857f017a013200ac01d017a03f42dc800702a60052010c177000d0056424804e800f020400a802f0272001c03e803b08be04a413a80e6802b00140178015009601240548139019600742bf8721010e413c1c290c1010100560108007003a011c0734007806e164400a80070115005600a805f0a5200742938049006202ac02a8465165a2f0c0fe809480bf005401b805f000a14ac03a81bd211e018c0d1886101f9017e06b809d003a000c065921080ab040402f401580d200540a1809c802b01a400a80cf00e6017c053846500a901ce034800300e62cb407c8bc280e700740348015019e01cc06b856280e701a400a80cf0006032c1d1807a80d300dc3ab80691ca501ae23b8fae80d3) (ReplayFast.packedGroup 5 0x124209840d0002005c001804d00c20124335835d093e002a00bc0010006012400acaad0c41000e00a80030932015c00c4003803e000c005901706b20d1c1a28419002e00ba00fc0150006002c02b835c802f005c012401d976e48444f7401580b2018c02f8015000a01dc1be4015801a016c031805f0013002c80b80190836005c004400fa0ce127a006c0370001002614e801e8003000402b80090026000402b80090252006400e4009807600060048001005201d403d400980fe0006000805900ca0134022805f0011000600d80010086003412d80151ef500360068001166e010c00d804b023a3292006c04700b6014c00d4001800200d40ef907500b601cc02380791e4e04ac0258008800314e400d868f0d5a303400781c90122000470b801500960ddc1b8801d1eea0f0c1b2802104060f641e98f7d1eee121c2a0806702ce114c0828e6b1dfe031474f40018036000402d8073008a17342a1801d06ee0032037cc51166e3294021851d0229014e0ef8c0c804306f40958020806b335c0ef907500b6497c0224029809a0192004c00921ea01ba004c059008a1734032802909c2002400e807d024e2bfa014c02900b20194022804d0b9a00d40298e5100120072029c02900ca013403f40358052138403240299b1e00a47d9902d0d02014c7db8b49205a025c23e83cf02d201c40ef87df013d00a6014803500fe0204036801c81030f7c040804b06f9020600d8d8d193a121459b9211194901fe036806f80de007201ac01b0d1e41d44b440298a723edc7da808300b601142e685cf01020d8c1b2807f00960dc4014803481073edc7da81df00fe020603a83cd169101fe1b1836500960dc4645862e801b0f341af800c80df01fc713806f1f4101fe04481271c4101f600e81271c2d01ee556836480231f1c00583648003000400840038282000a03cc001028d01de00083fc80eb000428240738eca000a038c2ad000501b6000869c80d7410c001400b8002002a034c2e1000501960c1800280c716ac00140618b4a000a02fc5d5000501762cf800280b7163c00140598b1a000a02bc445000501560008bd680a700041344051800222ea027c00115dd01362788002809713cc00140498b52000a023c5b1000501162d78002808700045f9404180022fb201fc5a7000500f68048a94807300040bf403780020aea019c25f0005008e0008bde802f000400b401d8006008c01c801d1e663ec4279889310d206b401e401d800600e400e84f1088a060a00ec01d0c5a000c01c8fb109e60dc40118ed1006600dc7d6841d11c900ce33f8fae8053000409f401d800600e4011889310d2)) (q (ReplayFast.packedGroup 4 0x484013400d801600cc006800100d2001400780570dce15bc2bb805b08361f1c01780d50036354c1ef8013002e00762308b0e802f16e400b81071669005e5978121009d004e00985630b722eac41d40138b861184147866709a601bc7718c4e801f002c02b8413002600e400780d50016001400080690066100c2b7802f0b72008c00b8b2d22562cd4596857d163a094c5874017803a005c5e1401d88be339c2bf85b9003a11b4217877e80470004288803c802f444c823826f0afe16e41238f1d142230bc62183951881004e00780d50016001401988b311262604673802f08be3612007c00b00ae106a005c00b001a016c00780098032104c2b7800d00b603bc004400f80d6004a004c001001200ec777800e8017120c004c003000f002c1b140018002017c00b8007000a0022003c0250046001c000805f002e00ac014804100aa10bc1f38fd5199a00bc2368fda8053006c000805f002e096c0148b0f165a10bc1f38fd500da3e42014c01b0a36000400b811507be0df2012c0070a36017c4498869113a04540284023800e008c28d805f003631ac61b8b1d07ce0452003c00718e6017c6278c97166a354c1f3802c800f000402f80170066001c078402188c2339a000c0610001007e02e8000803301240004017807e0002001c0010006) (ReplayFast.packedGroup 2 0x6000401d8057000d00062098009000a16f400085690aee018c02b8003238d0026004800100d2006400f80050b7a104c2bb840d0022006400a4005801a002c0198005001e015c20d802f1aa603540098031035a2f140108c4e802700742dc801b166a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27887 : (runProg 6 (evenMask 217) (s27887,get4 s27887 0) p27887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h98 h99 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s27887 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4483 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5120 u84 84),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z2082 u120 120),Z5658,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,(R Z6802 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z294,(R (R Z4786 u76 76) u90 90),Z294,Z294⟩,⟨(R u121 Z1279 121),Z5245,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5821 u109 109),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3611,Z7040,Z3611,Z3611⟩⟩,⟨⟨Z550,(R (R (R Z4893 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨(R Z1600 u87 87),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2723,Z6136,Z2723,Z2723⟩,⟨Z3830,(R (R Z7354 u28 28) u98 98),Z3830,Z3830⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5022 u107 107),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1873,(R Z5490 u117 117),Z1873,Z1873⟩,⟨(R u57 Z3020 57),(R Z6528 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4167 u84 84),(R Z7696 u28 28),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4635 u109 109) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1109,Z1109⟩,⟨Z2208,(R (R Z5692 u63 63) u127 127),Z2208,Z2208⟩,⟨Z3430,(R (R (R Z6840 u28 28) u68 68) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z335 7),(R Z4808 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z5280 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3663,(R Z7132 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z631,(R (R (R Z4920 u63 63) u84 84) u127 127),Z631,Z631⟩,⟨(R u80 Z1638 80),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2789 62),Z6240,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,Z7506,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5046 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1929,Z5525,Z1929,Z1929⟩,⟨Z3107,(R Z6596 u52 52),Z3107,Z3107⟩,⟨(R Z4239 u117 117),(R (R Z7744 u28 28) u98 98),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4734 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2279 106),Z5732,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3500,(R Z6878 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z398 1),(R Z4842 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5306 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2586 u52 52),(R Z5968 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,Z7212,Z3737,Z3737⟩⟩,⟨⟨Z683,(R Z4950 u90 90),Z683,Z683⟩,⟨(R u1 Z1678 1),(R Z5422 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2882 56),(R Z6364 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7564 u52 52),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5073 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3182 62),(R Z6717 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R (R Z4284 u90 90) u109 109),(R Z7809 u98 98),(R (R Z4284 u90 90) u109 109),(R (R Z4284 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4761 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5211,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u62 Z2356 62),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3563,(R Z6961 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1499,(R Z5338 u90 90),Z1499,Z1499⟩,⟨(R u99 Z2645 99),Z6048,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3783,(R Z7267 u98 98),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z742 71),(R Z4982 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5456 u109 109),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4088 u107 107),(R Z7608 u98 98),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z971,(R (R Z5094 u84 84) u109 109),Z971,Z971⟩,⟨(R u56 Z2038 56),(R Z5625 u109 109),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3319,(R (R Z6754 u28 28) u68 68),Z3319,Z3319⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4528,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1082,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R (R Z5672 u107 107) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,(R (R Z6808 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z298,(R (R (R Z4791 u76 76) u90 90) u109 109),Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5250 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2475 u64 64),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3617,Z7047,Z3617,Z3617⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5368 u90 90),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2740,Z6172,Z2740,Z2740⟩,⟨Z3837,Z7367,Z3837,Z3837⟩⟩,⟨⟨(R u1 Z817 1),(R Z5029 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5497,Z1893,Z1893⟩,⟨(R u57 Z3033 57),(R Z6551 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4191 u90 90),Z7720,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R Z4659 u117 117),Z35,Z35⟩,⟨Z1116,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1116,Z1116⟩,⟨Z2242,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2242,Z2242⟩,⟨Z3443,(R (R Z6845 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4818 u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R Z5285 u109 109),Z1372,Z1372⟩,⟨(R u57 Z2516 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3675,Z7169,Z3675,Z3675⟩⟩,⟨⟨(R Z649 u109 109),Z4926,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1643,(R (R Z5399 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u126 Z2816 126),(R Z6256 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z7513,Z3877,Z3877⟩⟩,⟨⟨Z875,(R (R Z5057 u84 84) u90 90),Z875,Z875⟩,⟨Z1939,Z5535,Z1939,Z1939⟩,⟨Z3117,Z6660,Z3117,Z3117⟩,⟨(R (R Z4252 u63 63) u127 127),(R Z7755 u28 28),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4738 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5195 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5737 u63 63) u127 127),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3512,Z6903,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z5314 u90 90),Z1461,Z1461⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z5988 u68 68),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3754,Z7235,Z3754,Z3754⟩⟩,⟨⟨(R Z703 u110 110),(R Z4957 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5430 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6387,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7578 u28 28),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨Z926,(R (R Z5077 u84 84) u90 90),Z926,Z926⟩,⟨(R u7 Z1997 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),(R Z6725 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4300 u90 90) u117 117),(R (R Z7817 u52 52) u98 98),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5218 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2368 62),(R Z5800 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3569,(R Z6980 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z493,(R (R Z4877 u76 76) u109 109),Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R Z5343 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u99 Z2658 99),(R Z6064 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3789,Z7283,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z749 71),(R Z4994 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R (R Z5473 u107 107) u109 109),Z1829,Z1829⟩,⟨(R u121 Z2956 121),Z6476,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4107 u117 117),Z7624,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5098 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u56 Z2047 56),Z5632,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3325,(R (R Z6762 u52 52) u68 68),Z3325,Z3325⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4591 u107 107) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R Z5141 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2166 106),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3386,(R (R Z6816 u52 52) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4797 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5260 u109 109),Z1341,Z1341⟩,⟨(R u80 Z2487 80),Z5838,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3621,Z7082,Z3621,Z3621⟩⟩,⟨⟨Z606,(R Z4907 u84 84),Z606,Z606⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2772,Z6192,Z2772,Z2772⟩,⟨Z3859,Z7396,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z840 65),(R Z5034 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3059 121),(R Z6560 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4199,(R Z7728 u52 52),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4679 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1123,(R Z5176 u84 84),Z1123,Z1123⟩,⟨Z2250,(R Z5719 u107 107),Z2250,Z2250⟩,⟨Z3451,(R (R Z6858 u68 68) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4822 u76 76) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R u121 Z2541 121),Z5902,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3703,Z7182,Z3703,Z3703⟩⟩,⟨⟨Z657,(R Z4933 u117 117),Z657,Z657⟩,⟨Z1650,(R (R Z5404 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u56 Z2826 56),Z6280,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z3976 u76 76),(R Z7525 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z884,(R Z5061 u84 84),Z884,Z884⟩,⟨Z1966,(R (R Z5541 u63 63) u127 127),Z1966,Z1966⟩,⟨(R Z3121 u122 122),Z6673,(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨(R Z4263 u90 90),(R (R Z7761 u28 28) u52 52),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R Z4746 u76 76),Z160,Z160⟩,⟨Z1182,(R (R Z5200 u90 90) u109 109),Z1182,Z1182⟩,⟨Z2308,(R (R Z5746 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3524,Z6911,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),(R Z4853 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,(R Z5320 u90 90),Z1484,Z1484⟩,⟨Z2626,(R Z6008 u68 68),Z2626,Z2626⟩,⟨Z3760,(R Z7252 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4965 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5438,Z1718,Z1718⟩,⟨(R u57 Z2938 57),Z6404,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4052 u84 84),(R (R Z7589 u28 28) u98 98),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z940,(R (R Z5082 u84 84) u90 90),Z940,Z940⟩,⟨(R u71 Z2013 71),(R Z5600 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),(R Z6734 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4316,(R Z7842 u52 52),Z4316,Z4316⟩⟩⟩,⟨⟨⟨Z268,(R Z4773 u76 76),Z268,Z268⟩,⟨(R u57 Z1244 57),Z5229,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2412,(R Z5805 u107 107),Z2412,Z2412⟩,⟨Z3591,Z6989,Z3591,Z3591⟩⟩,⟨⟨Z514,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z514,Z514⟩,⟨Z1554,(R (R Z5348 u90 90) u117 117),Z1554,Z1554⟩,⟨Z2700,Z6092,Z2700,Z2700⟩,⟨Z3806,(R Z7310 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5001 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z5477 u107 107) u117 117),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7641 u52 52),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z1032,(R (R Z5107 u84 84) u109 109),Z1032,Z1032⟩,⟨Z2067,(R (R Z5642 u63 63) u127 127),Z2067,Z2067⟩,⟨Z3337,(R (R Z6777 u52 52) u68 68),Z3337,Z3337⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1103,Z1103⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z5687,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3422,(R (R Z6831 u68 68) u98 98),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4804 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨(R u80 Z2498 80),(R Z5843 u117 117),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3641,Z7096,Z3641,Z3641⟩⟩,⟨⟨Z623,(R (R Z4913 u84 84) u109 109),Z623,Z623⟩,⟨Z1633,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1633,Z1633⟩,⟨(R u62 Z2781 62),Z6216,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,Z7497,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z849 65),(R Z5038 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5513 u109 109),Z1924,Z1924⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6580,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R Z4223 u109 109),(R Z7738 u28 28),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z5181 u84 84),Z1127,Z1127⟩,⟨Z2260,(R Z5725 u109 109),Z2260,Z2260⟩,⟨Z3458,(R (R Z6872 u52 52) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z387,(R Z4832 u76 76),Z387,Z387⟩,⟨Z1427,Z5298,Z1427,Z1427⟩,⟨Z2560,Z5942,Z2560,Z2560⟩,⟨Z3722,Z7203,Z3722,Z3722⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4943 u90 90) u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1659,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1659,Z1659⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6352,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z3992 u76 76),(R Z7530 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z909,(R Z5066 u84 84),Z909,Z909⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5557 u107 107),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6689,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4277 u90 90) u107 107),(R (R Z7766 u28 28) u52 52),(R (R Z4277 u90 90) u107 107),(R (R Z4277 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4752 u76 76) u84 84) u90 90),Z164,Z164⟩,⟨(R u56 Z1197 56),(R Z5206 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2318,(R (R Z5789 u107 107) u109 109),Z2318,Z2318⟩,⟨Z3531,Z6926,Z3531,Z3531⟩⟩,⟨⟨Z446,(R (R (R Z4868 u76 76) u107 107) u109 109),Z446,Z446⟩,⟨Z1495,(R Z5325 u90 90),Z1495,Z1495⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R Z6024 u52 52) u68 68),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3775,(R Z7256 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4971 u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 Z1794 99),(R Z5446 u109 109),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u57 Z2943 57),Z6428,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4067,(R Z7594 u28 28),Z4067,Z4067⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5088 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5618 u107 107),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3306 126),(R Z6748 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4340 u109 109),(R Z7848 u52 52),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4780 u76 76) u117 117),Z290,Z290⟩,⟨(R u57 Z1251 57),Z5236,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3596,Z7022,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4887 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1579 u63 63),(R (R Z5355 u90 90) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6116,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3826,Z7329,Z3826,Z3826⟩⟩,⟨⟨(R u80 Z804 80),Z5007,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 Z1852 99),(R (R Z5484 u109 109) u117 117),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6512,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4147 u84 84),(R Z7692 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨Z1054,(R Z5115 u84 84),Z1054,Z1054⟩,⟨Z2078,(R Z5654 u107 107),Z2078,Z2078⟩,⟨Z3353,(R Z6797 u68 68),Z3353,Z3353⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4500 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5121 u84 84),Z1076,Z1076⟩,⟨Z2083,(R Z5659 u117 117),Z2083,Z2083⟩,⟨Z3375,(R Z6803 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z295,(R (R Z4787 u76 76) u90 90),Z295,Z295⟩,⟨(R u121 Z1280 121),(R (R Z5246 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2454,Z2454⟩,⟨Z3613,Z7041,Z3613,Z3613⟩⟩,⟨⟨Z555,(R (R Z4894 u76 76) u117 117),Z555,Z555⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5364 u90 90) u107 107),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2731,Z6148,Z2731,Z2731⟩,⟨Z3832,(R Z7357 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5023 u107 107),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1876,Z5492,Z1876,Z1876⟩,⟨(R u57 Z3021 57),Z6532,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4175 u84 84) u117 117),(R Z7707 u98 98),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4636 u109 109) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R (R Z5165 u84 84) u109 109),Z1112,Z1112⟩,⟨(R Z2210 u35 35),(R (R Z5697 u63 63) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3433,(R (R Z6842 u28 28) u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4809 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5281 u107 107) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R Z7133 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z637,(R Z4921 u90 90),Z637,Z637⟩,⟨Z1639,(R (R Z5395 u90 90) u109 109),Z1639,Z1639⟩,⟨(R u62 Z2790 62),Z6244,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,Z7508,Z3874,Z3874⟩⟩,⟨⟨Z859,(R (R Z5050 u63 63) u127 127),Z859,Z859⟩,⟨Z1931,Z5527,Z1931,Z1931⟩,⟨Z3114,Z6600,Z3114,Z3114⟩,⟨(R Z4240 u117 117),(R (R Z7745 u28 28) u98 98),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4735 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2280 106),Z5733,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3501,(R (R Z6879 u52 52) u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z415 65),(R Z4843 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5308 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2599,(R Z5976 u68 68),Z2599,Z2599⟩,⟨Z3738,(R Z7217 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1680 u35 35),(R Z5423 u109 109),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u56 Z2888 56),Z6368,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7565,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3191 62),(R Z6719 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4288 u90 90),(R (R Z7810 u52 52) u98 98),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5213 u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2358 62),(R Z5796 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3564,Z6968,Z3564,Z3564⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4874 u76 76) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2646,Z6052,Z2646,Z2646⟩,⟨Z3784,(R Z7268 u98 98),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z745 71),(R Z4983 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z5457,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u57 Z2948 57),(R Z6456 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4091 u109 109),(R Z7609 u98 98),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨Z973,(R Z5095 u84 84),Z973,Z973⟩,⟨Z2041,(R Z5626 u109 109),Z2041,Z2041⟩,⟨Z3321,(R Z6759 u68 68),Z3321,Z3321⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4539 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1088,Z1088⟩,⟨(R Z2105 u42 42),(R Z5673 u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3382,(R (R Z6810 u68 68) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4792 u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5251,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5833 u109 109) u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3618,Z7049,Z3618,Z3618⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4904 u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1606,(R (R Z5369 u90 90) u117 117),Z1606,Z1606⟩,⟨Z2741,Z6180,Z2741,Z2741⟩,⟨Z3841,(R (R Z7375 u52 52) u98 98),Z3841,Z3841⟩⟩,⟨⟨(R u1 Z819 1),(R Z5030 u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,(R (R Z5498 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u57 Z3034 57),(R Z6552 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4192 u90 90),Z7723,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4660 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1118,Z1118⟩,⟨Z2247,(R (R Z5707 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3445,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z344 7),(R Z4819 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R (R Z5288 u109 109) u117 117),Z1384,Z1384⟩,⟨(R u57 Z2518 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,Z7174,Z3690,Z3690⟩⟩,⟨⟨(R Z650 u109 109),(R Z4929 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u80 Z1644 80),(R Z5401 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2818 126),Z6260,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3878,Z7518,Z3878,Z3878⟩⟩,⟨⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨Z1948,Z5536,Z1948,Z1948⟩,⟨(R Z3118 u122 122),Z6664,(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨(R Z4256 u90 90),(R (R Z7757 u28 28) u52 52),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5196 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2297,(R Z5739 u117 117),Z2297,Z2297⟩,⟨Z3517,Z6905,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4850 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5315 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R Z5992 u28 28) u68 68),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3756,(R Z7238 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z705,(R Z4958 u109 109),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5431,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6392,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨(R Z4032 u76 76),Z7584,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨Z932,(R (R (R Z5079 u84 84) u90 90) u107 107),Z932,Z932⟩,⟨(R u71 Z2007 71),(R Z5589 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3199 126),(R Z6726 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4308 u90 90),Z7834,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4768 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨Z2401,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2401,Z2401⟩,⟨Z3570,(R Z6982 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z503,(R (R Z4878 u76 76) u109 109),Z503,Z503⟩,⟨(R u126 Z1542 126),(R Z5345 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2661,Z6068,Z2661,Z2661⟩,⟨Z3801,Z7289,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z751 71),Z4995,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z5474 u107 107),Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7627,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5100 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2052,(R Z5634 u117 117),Z2052,Z2052⟩,⟨Z3326,(R Z6766 u68 68),Z3326,Z3326⟩,(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4592 u107 107) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R (R Z5144 u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z5682 u109 109),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3388,(R Z6818 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1352,Z5261,Z1352,Z1352⟩,⟨(R u80 Z2489 80),(R Z5839 u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3633,Z7084,Z3633,Z3633⟩⟩,⟨⟨Z609,(R Z4908 u84 84),Z609,Z609⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5383 u90 90) u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6196 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3860,Z7489,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R (R Z5508 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6564 u28 28) u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4200,(R Z7732 u52 52),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4691 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1124,Z1124⟩,⟨Z2251,(R Z5720 u107 107),Z2251,Z2251⟩,⟨Z3452,(R (R Z6860 u68 68) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1391,(R Z5294 u117 117),Z1391,Z1391⟩,⟨(R u121 Z2542 121),Z5906,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7184,Z3716,Z3716⟩⟩,⟨⟨Z670,Z4935,Z670,Z670⟩,⟨(R u80 Z1651 80),(R Z5406 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2838,Z6284,Z2838,Z2838⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7526 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨Z885,(R Z5062 u84 84),Z885,Z885⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5551 u107 107) u109 109),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R Z3123 u122 122),Z6675,(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨(R Z4267 u90 90),(R Z7763 u28 28),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4747 u76 76) u117 117),Z161,Z161⟩,⟨(R u56 Z1189 56),(R Z5201 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2310,(R Z5748 u117 117),Z2310,Z2310⟩,⟨Z3527,Z6912,Z3527,Z3527⟩⟩,⟨⟨Z436,(R Z4854 u76 76),Z436,Z436⟩,⟨Z1485,(R Z5321 u90 90),Z1485,Z1485⟩,⟨Z2631,(R Z6012 u68 68),Z2631,Z2631⟩,⟨Z3762,(R Z7253 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z722 7),Z4967,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R Z5442 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u57 Z2939 57),Z6408,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4060 u90 90),(R Z7591 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z942,(R (R Z5083 u84 84) u90 90),Z942,Z942⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5601,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6735 u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨Z4319,Z7843,Z4319,Z4319⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4775 u76 76) u107 107),Z269,Z269⟩,⟨(R u57 Z1245 57),(R Z5231 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2425 u63 63),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3593,(R Z6990 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z515,(R Z4883 u76 76),Z515,Z515⟩,⟨Z1564,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1564,Z1564⟩,⟨Z2706,Z6100,Z2706,Z2706⟩,⟨Z3808,Z7316,Z3808,Z3808⟩⟩,⟨⟨(R u80 Z798 80),(R Z5003 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z5479 u107 107),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u121 Z2961 121),(R Z6496 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4135 u84 84),(R (R Z7650 u28 28) u52 52),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨Z1044,(R (R Z5111 u84 84) u117 117),Z1044,Z1044⟩,⟨Z2069,(R (R Z5646 u63 63) u127 127),Z2069,Z2069⟩,⟨Z3341,(R Z6794 u68 68),Z3341,Z3341⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4624 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5158 u84 84) u107 107),Z1105,Z1105⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z5688,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3425,(R Z6834 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4805 u76 76) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R (R Z5267 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u80 Z2499 80),Z5845,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3656,(R Z7097 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z625,(R Z4914 u84 84),Z625,Z625⟩,⟨Z1634,(R (R Z5388 u90 90) u107 107),Z1634,Z1634⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6220,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3864,(R Z7499 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z5517 u117 117),Z1925,Z1925⟩,⟨(R (R Z3094 u28 28) u64 64),Z6584,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4224 u109 109),(R (R Z7739 u28 28) u52 52),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1128,Z1128⟩,⟨Z2261,(R Z5727 u109 109),Z2261,Z2261⟩,⟨Z3488,(R Z6874 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5299 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2570,(R Z5956 u68 68),Z2570,Z2570⟩,⟨Z3732,Z7204,Z3732,Z3732⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4944 u90 90) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6356,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z3995 u76 76),Z7535,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5067 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6692,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z7767 u28 28),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4754 u76 76) u84 84),Z194,Z194⟩,⟨(R u56 Z1200 56),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2319,(R (R Z5790 u107 107) u109 109),Z2319,Z2319⟩,⟨Z3534,Z6954,Z3534,Z3534⟩⟩,⟨⟨Z452,(R (R Z4869 u76 76) u107 107),Z452,Z452⟩,⟨Z1496,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1496,Z1496⟩,⟨Z2640,(R Z6028 u68 68),Z2640,Z2640⟩,⟨Z3776,Z7261,Z3776,Z3776⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4972,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u99 Z1797 99),Z5447,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2944 57),Z6432,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4068,(R (R Z7595 u28 28) u52 52),Z4068,Z4068⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5089 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5619 u107 107),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6750 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨Z4344,(R Z7849 u52 52),Z4344,Z4344⟩⟩⟩,⟨⟨⟨Z291,(R Z4782 u76 76),Z291,Z291⟩,⟨(R u121 Z1274 121),(R Z5238 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3608,(R Z7025 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1580,(R Z5356 u90 90),Z1580,Z1580⟩,⟨(R (R Z2717 u84 84) u120 120),Z6120,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3827,(R Z7333 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5008 u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1861,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1861,Z1861⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6515,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4159 u84 84) u109 109),(R Z7693 u28 28),(R (R Z4159 u84 84) u109 109),(R (R Z4159 u84 84) u109 109)⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5116 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2079 u120 120),(R Z5655 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3357,(R (R Z6798 u68 68) u98 98),Z3357,Z3357⟩,(R (R Z4420 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4523 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5123 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R (R Z6804 u52 52) u68 68),Z3376,Z3376⟩⟩,⟨⟨Z296,(R (R Z4788 u76 76) u90 90),Z296,Z296⟩,⟨(R Z1282 u90 90),Z5247,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2456,(R (R Z5824 u109 109) u117 117),Z2456,Z2456⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩,⟨⟨Z561,(R (R (R Z4897 u63 63) u76 76) u127 127),Z561,Z561⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5365 u90 90) u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2732,Z6152,Z2732,Z2732⟩,⟨Z3833,(R Z7358 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z811,(R Z5027 u107 107),Z811,Z811⟩,⟨Z1879,(R (R Z5493 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u57 Z3022 57),(R Z6536 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4184 u84 84),(R Z7708 u98 98),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5166 u84 84) u109 109),Z1114,Z1114⟩,⟨Z2212,(R Z5698 u117 117),Z2212,Z2212⟩,⟨Z3434,(R (R Z6843 u28 28) u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R Z5283 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2512 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,(R Z7134 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z646,Z4922,Z646,Z646⟩,⟨(R u80 Z1640 80),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2792 62),Z6248,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R Z7510 u52 52),Z3875,Z3875⟩⟩,⟨⟨Z864,(R (R (R Z5053 u63 63) u117 117) u127 127),Z864,Z864⟩,⟨Z1936,(R (R Z5531 u63 63) u127 127),Z1936,Z1936⟩,⟨Z3115,(R Z6628 u98 98),Z3115,Z3115⟩,⟨Z4248,(R (R (R Z7746 u28 28) u52 52) u98 98),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4736 u76 76),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u7 Z1141 7),(R Z5193 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2282 106),(R Z5734 u117 117),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3505,(R (R Z6881 u52 52) u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4845 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z5980 u68 68),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3739,Z7227,Z3739,Z3739⟩⟩,⟨⟨(R u80 Z692 80),Z4953,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5425,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u56 Z2894 56),Z6380,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R (R Z4017 u76 76) u109 109),(R Z7566 u52 52),(R (R Z4017 u76 76) u109 109),(R (R Z4017 u76 76) u109 109)⟩⟩,⟨⟨Z917,(R (R Z5075 u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1992 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6720 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R Z4292 u90 90),(R (R Z7813 u52 52) u98 98),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5215,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2362 62),(R Z5797 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3566,Z6976,Z3566,Z3566⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1535 126),(R Z5340 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u99 Z2647 99),Z6056,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3786,Z7278,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z746 71),Z4991,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z5460 u117 117),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u121 Z2954 121),Z6460,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4092 u109 109),Z7620,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z976,(R Z5096 u84 84),Z976,Z976⟩,⟨(R u56 Z2042 56),(R (R Z5628 u109 109) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3322,(R Z6760 u68 68),Z3322,Z3322⟩,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4551 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1089,(R (R Z5139 u84 84) u107 107),Z1089,Z1089⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5676 u107 107) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3384,(R Z6813 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4793 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1312 u28 28),(R Z5254 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3619,Z7052,Z3619,Z3619⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4905 u84 84) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5371 u90 90),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2743,Z6184,Z2743,Z2743⟩,⟨Z3854,Z7387,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R Z5031 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5501,Z1895,Z1895⟩,⟨(R u121 Z3046 121),(R Z6555 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4195,Z7724,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4671 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z5172 u84 84),Z1119,Z1119⟩,⟨Z2248,(R (R Z5717 u107 107) u109 109),Z2248,Z2248⟩,⟨Z3446,(R (R Z6847 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4820 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1388,(R Z5290 u109 109),Z1388,Z1388⟩,⟨(R u57 Z2524 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3691,Z7175,Z3691,Z3691⟩⟩,⟨⟨(R Z651 u109 109),Z4930,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u80 Z1646 80),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6272,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3879,Z7519,Z3879,Z3879⟩⟩,⟨⟨Z879,(R Z5059 u84 84),Z879,Z879⟩,⟨Z1954,(R Z5538 u117 117),Z1954,Z1954⟩,⟨(R Z3119 u122 122),(R Z6668 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R Z4259 u90 90),(R Z7759 u28 28),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨Z157,(R Z4740 u76 76),Z157,Z157⟩,⟨(R u7 Z1148 7),(R Z5197 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2299,Z5741,Z2299,Z2299⟩,⟨Z3519,Z6906,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4851 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5316 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z5996 u68 68),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3758,Z7244,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z716 7),Z4959,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6395 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7586 u52 52),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨Z935,(R (R (R Z5080 u84 84) u90 90) u109 109),Z935,Z935⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5594 u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3201 126),(R Z6728 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7835 u52 52),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z247,(R Z4771 u76 76),Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5221 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R Z5802 u107 107),Z2402,Z2402⟩,⟨Z3572,Z6986,Z3572,Z3572⟩⟩,⟨⟨Z509,(R (R (R Z4879 u76 76) u109 109) u117 117),Z509,Z509⟩,⟨(R u126 Z1546 126),(R Z5346 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2694,Z6080,Z2694,Z2694⟩,⟨Z3803,Z7308,Z3803,Z3803⟩⟩,⟨⟨(R u80 Z787 80),Z4997,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1833,(R Z5475 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7638,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2057,(R (R Z5637 u63 63) u127 127),Z2057,Z2057⟩,⟨Z3327,(R (R Z6769 u28 28) u68 68),Z3327,Z3327⟩,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R Z5146 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5683 u109 109) u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3412,(R Z6825 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),(R Z4801 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨(R u80 Z2490 80),Z5841,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3635,(R Z7085 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z620,(R Z4910 u84 84),Z620,Z620⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5384 u90 90) u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2777 62),Z6200,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3861,(R Z7491 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z845 65),Z5036,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5509,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3071,(R Z6568 u28 28),Z3071,Z3071⟩,⟨Z4203,(R Z7736 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4707 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,(R Z5178 u84 84),Z1125,Z1125⟩,⟨Z2252,(R (R Z5721 u107 107) u117 117),Z2252,Z2252⟩,⟨Z3454,(R (R (R Z6861 u52 52) u68 68) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4827 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1392,Z5296,Z1392,Z1392⟩,⟨(R u121 Z2547 121),Z5918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,Z7185,Z3718,Z3718⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4937 u90 90),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2851 u63 63),(R Z6288 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3983 u76 76),(R Z7527 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨Z887,(R (R Z5064 u84 84) u107 107),Z887,Z887⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5552 u107 107),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3124,Z6680,Z3124,Z3124⟩,⟨(R Z4268 u90 90),(R (R Z7764 u28 28) u52 52),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4750 u63 63) u76 76) u127 127),Z162,Z162⟩,⟨Z1193,(R Z5202 u90 90),Z1193,Z1193⟩,⟨Z2313,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2313,Z2313⟩,⟨Z3528,Z6913,Z3528,Z3528⟩⟩,⟨⟨Z440,(R (R Z4855 u76 76) u117 117),Z440,Z440⟩,⟨Z1487,(R Z5322 u90 90),Z1487,Z1487⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6016 u68 68),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3763,(R Z7254 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),Z4968,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),Z5443,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2941 57),(R Z6412 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4063,(R Z7592 u28 28),Z4063,Z4063⟩⟩,⟨⟨Z943,(R (R Z5086 u84 84) u90 90),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),(R Z6737 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4336 u107 107),(R Z7844 u52 52),(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4776 u76 76) u109 109),Z270,Z270⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2427 u63 63),(R (R Z5807 u107 107) u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3594,(R Z6996 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4884 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1577 u63 63),(R Z5352 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2713 u120 120),Z6104,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3823,(R Z7322 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u80 Z799 80),(R Z5004 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u99 Z1849 99),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u121 Z2962 121),Z6500,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4136 u84 84),(R (R Z7689 u28 28) u98 98),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨Z1046,(R Z5113 u84 84),Z1046,Z1046⟩,⟨Z2071,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2071,Z2071⟩,⟨Z3351,(R Z6795 u68 68),Z3351,Z3351⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4627 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R (R Z5159 u84 84) u107 107),Z1106,Z1106⟩,⟨Z2196,(R Z5689 u117 117),Z2196,Z2196⟩,⟨Z3427,(R Z6835 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4806 u76 76),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1360,(R Z5278 u107 107),Z1360,Z1360⟩,⟨(R u80 Z2500 80),(R (R Z5846 u63 63) u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3658,Z7114,Z3658,Z3658⟩⟩,⟨⟨Z626,(R Z4915 u84 84),Z626,Z626⟩,⟨(R u80 Z1635 80),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6224,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3866,(R Z7502 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5041 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,Z5521,Z1926,Z1926⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6588,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨Z4228,(R (R Z7742 u28 28) u98 98),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4731 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2262,(R (R Z5728 u109 109) u117 117),Z2262,Z2262⟩,⟨Z3491,(R Z6875 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z395 1),(R Z4838 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5301,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2581 u52 52),(R Z5960 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3733,(R Z7205 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u80 Z680 80),(R Z4945 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1668 1),Z5418,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6359,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z3996 u76 76),Z7557,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5071 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R Z5560 u109 109),Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6708,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R Z4280 u90 90) u107 107),(R (R Z7768 u28 28) u52 52),(R (R Z4280 u90 90) u107 107),(R (R Z4280 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4755 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,Z5209,Z1203,Z1203⟩,⟨Z2320,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2320,Z2320⟩,⟨Z3545,Z6955,Z3545,Z3545⟩⟩,⟨⟨Z454,(R (R Z4870 u76 76) u107 107),Z454,Z454⟩,⟨Z1497,(R (R Z5331 u90 90) u107 107),Z1497,Z1497⟩,⟨(R u99 Z2642 99),Z6036,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3778,Z7262,Z3778,Z3778⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4978 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R Z5453 u63 63) u127 127),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u57 Z2945 57),Z6440,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4076,(R Z7596 u28 28),Z4076,Z4076⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5090 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z5620 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z6751 u68 68),Z3317,Z3317⟩,⟨(R Z4355 u117 117),Z7850,(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨Z292,(R (R (R Z4783 u63 63) u76 76) u127 127),Z292,Z292⟩,⟨(R u121 Z1276 121),Z5241,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3609,Z7026,Z3609,Z3609⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4889 u76 76),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1585,(R Z5357 u90 90),Z1585,Z1585⟩,⟨(R (R Z2718 u84 84) u120 120),Z6124,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3828,Z7337,Z3828,Z3828⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5011 u63 63) u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5488,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6516,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4160 u84 84) u109 109),(R Z7694 u28 28),(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R (R Z5118 u84 84) u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2080 u120 120),Z5656,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3359,(R Z6800 u68 68),Z3359,Z3359⟩,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4524 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,(R Z5125 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R (R Z5662 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3378,(R Z6805 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z297,(R (R (R Z4790 u76 76) u90 90) u107 107),Z297,Z297⟩,⟨Z1296,(R Z5249 u107 107),Z1296,Z1296⟩,⟨Z2459,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2459,Z2459⟩,⟨Z3616,(R Z7043 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5366 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2735,Z6168,Z2735,Z2735⟩,⟨Z3835,(R Z7359 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5495 u117 117),Z1888,Z1888⟩,⟨(R u57 Z3032 57),(R Z6548 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7709 u98 98),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1115,(R (R Z5167 u84 84) u109 109),Z1115,Z1115⟩,⟨(R Z2213 u35 35),(R (R Z5701 u63 63) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3437,(R (R Z6844 u28 28) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z340 7),(R Z4815 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1368,Z1368⟩,⟨(R u57 Z2515 57),(R Z5858 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3672,Z7159,Z3672,Z3672⟩⟩,⟨⟨(R Z647 u109 109),Z4925,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1642 80),(R Z5397 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2815 126),Z6252,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,(R Z7512 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z873,(R (R Z5056 u63 63) u127 127),Z873,Z873⟩,⟨Z1937,(R Z5534 u109 109),Z1937,Z1937⟩,⟨Z3116,Z6656,Z3116,Z3116⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7754 u28 28),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4737 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5194 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,Z5736,Z2285,Z2285⟩,⟨Z3509,(R (R Z6883 u52 52) u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z421 65),(R Z4847 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1459,(R (R Z5312 u63 63) u127 127),Z1459,Z1459⟩,⟨(R Z2608 u122 122),(R Z5984 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3741,Z7234,Z3741,Z3741⟩⟩,⟨⟨Z695,Z4955,Z695,Z695⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5427 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6384,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z7568 u28 28),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨Z922,(R (R Z5076 u84 84) u90 90),Z922,Z922⟩,⟨(R u7 Z1993 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3195 126),(R (R Z6723 u68 68) u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4296 u90 90),(R (R Z7815 u52 52) u98 98),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4766 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5216,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u62 Z2364 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3568,Z6978,Z3568,Z3568⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4876 u76 76) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R Z5341 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u99 Z2649 99),Z6060,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3787,Z7279,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z748 71),(R Z4993 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R (R Z5463 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4096,Z7623,Z4096,Z4096⟩⟩,⟨⟨Z982,(R Z5097 u84 84),Z982,Z982⟩,⟨(R u56 Z2044 56),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3323,(R Z6761 u68 68),Z3323,Z3323⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4589 u107 107) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R (R Z5140 u84 84) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5678 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3385,(R Z6814 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5257 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3620,Z7055,Z3620,Z3620⟩⟩,⟨⟨Z599,(R Z4906 u84 84),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2744,Z6188,Z2744,Z2744⟩,⟨Z3858,(R Z7390 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5032 u109 109) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,(R (R Z5502 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u121 Z3048 121),(R Z6556 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4196,Z7727,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4672 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R (R Z5174 u84 84) u117 117),Z1121,Z1121⟩,⟨Z2249,(R Z5718 u107 107),Z2249,Z2249⟩,⟨Z3447,(R (R Z6857 u68 68) u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z363 71),(R Z4821 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1389,Z1389⟩,⟨(R u121 Z2535 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7179,Z3696,Z3696⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨(R u80 Z1649 80),(R Z5403 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2825,Z6276,Z2825,Z2825⟩,⟨Z3881,(R Z7520 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z882,(R Z5060 u84 84),Z882,Z882⟩,⟨Z1960,Z5540,Z1960,Z1960⟩,⟨(R Z3120 u122 122),Z6672,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R Z4260 u90 90),(R Z7760 u28 28),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4742 u76 76) u107 107),Z158,Z158⟩,⟨(R u7 Z1149 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2304,(R (R Z5742 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3521,(R Z6909 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),(R Z4852 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R (R Z5318 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2613,(R (R Z6000 u68 68) u98 98),Z2613,Z2613⟩,⟨Z3759,(R Z7251 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z719 7),Z4964,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,Z5437,Z1715,Z1715⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6400,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7588 u28 28),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨Z938,(R (R Z5081 u84 84) u90 90),Z938,Z938⟩,⟨(R u71 Z2012 71),(R (R Z5597 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z6731 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4315,Z7841,Z4315,Z4315⟩⟩⟩,⟨⟨⟨Z267,(R Z4772 u76 76),Z267,Z267⟩,⟨(R u57 Z1242 57),Z5224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2406,(R (R Z5803 u107 107) u117 117),Z2406,Z2406⟩,⟨Z3589,Z6988,Z3589,Z3589⟩⟩,⟨⟨Z512,(R (R Z4881 u76 76) u109 109),Z512,Z512⟩,⟨Z1553,(R Z5347 u90 90),Z1553,Z1553⟩,⟨Z2695,Z6084,Z2695,Z2695⟩,⟨Z3805,Z7309,Z3805,Z3805⟩⟩,⟨⟨(R u80 Z788 80),(R Z4998 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1836,(R Z5476 u107 107),Z1836,Z1836⟩,⟨(R u121 Z2959 121),(R Z6488 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4123 u84 84),Z7639,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z1023,(R (R Z5106 u84 84) u107 107),Z1023,Z1023⟩,⟨Z2058,(R Z5639 u117 117),Z2058,Z2058⟩,⟨Z3335,(R Z6770 u68 68),Z3335,Z3335⟩,(R Z4391 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3417,(R (R Z6829 u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z324 71),(R Z4802 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5264 u117 117),Z1355,Z1355⟩,⟨Z2497,(R (R Z5842 u63 63) u127 127),Z2497,Z2497⟩,⟨Z3639,Z7091,Z3639,Z3639⟩⟩,⟨⟨Z621,(R (R Z4912 u84 84) u107 107),Z621,Z621⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5385 u90 90) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2780 62),Z6212,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3862,Z7492,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z847 65),Z5037,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5510,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6572 u98 98),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨Z4211,(R Z7737 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z5179 u84 84) u117 117),Z1126,Z1126⟩,⟨Z2259,(R (R (R Z5724 u63 63) u107 107) u127 127),Z2259,Z2259⟩,⟨Z3456,(R Z6869 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4829 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R (R Z5297 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z5930,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7186 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4941 u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1654,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1654,Z1654⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6292,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7528 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z897,(R (R Z5065 u84 84) u109 109),Z897,Z897⟩,⟨(R Z1974 u110 110),(R Z5553 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6688,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4272 u90 90),(R Z7765 u28 28),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4751 u76 76) u84 84),Z163,Z163⟩,⟨(R u56 Z1195 56),(R (R Z5204 u90 90) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2316,(R (R Z5752 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3530,Z6918,Z3530,Z3530⟩⟩,⟨⟨Z443,(R (R (R Z4858 u63 63) u76 76) u127 127),Z443,Z443⟩,⟨Z1490,(R (R Z5323 u90 90) u117 117),Z1490,Z1490⟩,⟨(R Z2635 u52 52),(R Z6020 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3764,(R (R Z7255 u28 28) u52 52),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z725 7),(R Z4970 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5445 u107 107),Z1735,Z1735⟩,⟨(R u57 Z2942 57),Z6416,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4064,(R Z7593 u28 28),Z4064,Z4064⟩⟩,⟨⟨Z958,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),(R (R Z5607 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),(R (R Z6738 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4339 u109 109),(R Z7846 u52 52),(R Z4339 u109 109),(R Z4339 u109 109)⟩⟩⟩,⟨⟨⟨Z288,(R Z4778 u76 76),Z288,Z288⟩,⟨(R u57 Z1250 57),Z5235,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5809 u107 107),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3595,(R (R Z6999 u28 28) u52 52),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4885 u76 76) u117 117),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1578 u63 63),(R (R Z5354 u90 90) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6108,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3825,Z7328,Z3825,Z3825⟩⟩,⟨⟨(R u80 Z800 80),Z5005,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u99 Z1850 99),(R Z5481 u109 109),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u121 Z2963 121),(R Z6504 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4139 u84 84),(R Z7691 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z1049,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R Z2077 u120 120),(R (R Z5652 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3352,(R (R Z6796 u28 28) u68 68),Z3352,Z3352⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4628 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R Z5163 u84 84) u107 107),Z1108,Z1108⟩,⟨Z2202,Z5691,Z2202,Z2202⟩,⟨Z3428,(R (R Z6837 u52 52) u68 68),Z3428,Z3428⟩⟩,⟨⟨Z334,(R Z4807 u76 76),Z334,Z334⟩,⟨Z1361,(R Z5279 u107 107),Z1361,Z1361⟩,⟨(R Z2501 u110 110),(R Z5848 u117 117),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3661,(R Z7118 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z628,(R (R Z4917 u84 84) u117 117),Z628,Z628⟩,⟨Z1637,(R (R Z5390 u90 90) u109 109),Z1637,Z1637⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6232,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3868,Z7503,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z5524 u109 109),Z1928,Z1928⟩,⟨Z3106,Z6592,Z3106,Z3106⟩,⟨Z4231,(R (R Z7743 u28 28) u98 98),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4732 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2264 u42 42),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3498,(R (R Z6876 u52 52) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4841 u76 76) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5302 u63 63) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2582 u52 52),(R Z5964 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3735,Z7211,Z3735,Z3735⟩⟩,⟨⟨(R u80 Z681 80),(R Z4946 u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1677 1),Z5420,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6360,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z3999 u76 76),Z7561,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3181 62),(R Z6712 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R (R Z4283 u90 90) u109 109),(R (R Z7806 u52 52) u98 98),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z5210,Z1222,Z1222⟩,⟨(R u62 Z2351 62),(R (R Z5794 u107 107) u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3546,(R Z6957 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4871 u76 76) u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1498,(R (R Z5336 u90 90) u117 117),Z1498,Z1498⟩,⟨Z2643,Z6040,Z2643,Z2643⟩,⟨Z3780,(R Z7266 u98 98),Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4980,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5455 u107 107),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2946 57),Z6448,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4087 u107 107),(R Z7607 u98 98),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5091 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2030,(R (R (R Z5624 u63 63) u107 107) u127 127),Z2030,Z2030⟩,⟨Z3318,(R Z6753 u68 68),Z3318,Z3318⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z4785 u76 76) u90 90),Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z5243 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5817 u109 109),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3610,Z7037,Z3610,Z3610⟩⟩,⟨⟨Z548,(R (R Z4890 u76 76) u117 117),Z548,Z548⟩,⟨Z1591,(R Z5361 u90 90),Z1591,Z1591⟩,⟨Z2722,Z6128,Z2722,Z2722⟩,⟨Z3829,(R Z7343 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5021 u107 107) u109 109),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6524,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4164 u84 84),(R (R Z7695 u28 28) u52 52),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z5119 u84 84) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2081 u120 120),Z5657,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,(R Z6801 u68 68),Z3372,Z3372⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27887 ok27887)
