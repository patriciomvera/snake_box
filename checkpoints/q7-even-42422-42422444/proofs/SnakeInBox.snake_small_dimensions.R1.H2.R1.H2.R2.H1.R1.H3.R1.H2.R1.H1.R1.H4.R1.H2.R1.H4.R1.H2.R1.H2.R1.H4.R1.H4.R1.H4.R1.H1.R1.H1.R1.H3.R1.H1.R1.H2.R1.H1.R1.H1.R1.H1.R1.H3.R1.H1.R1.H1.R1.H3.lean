import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116554004594699) (lf 90117) (lf 90117)) (node (lf 1450149) (lf 8412670159695316156468) (lf 1450149) (lf 1450149)) (node (lf 129207314784459) (lf 134701180551188) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 91262283989012) (lf 679987) (lf 679987))) (node (node (lf 42333143932933) (lf 7527082313574408159256) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953460909) (lf 136351656640566) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 1103492970520854566) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 8191246163922941165590) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 7527082315773431414812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288703129) (lf 9150611993433217990732) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126020317460381850) (lf 972852292208459784) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178833) (lf 7969876236634862157862) (lf 3178833) (lf 3178833))) (node (node (lf 12953297049) (lf 7527109346167288709164) (lf 12953297049) (lf 12953297049)) (node (lf 15235342531) (lf 126458870415456) (lf 15235342531) (lf 15235342531)) (node (lf 16712081639) (lf 76968632680460) (lf 16712081639) (lf 16712081639)) (node (lf 94567060389932) (lf 8781541996272953114686) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 1335431) (lf 1106006) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 123157382692916) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1130493676490096662) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 118759604551700) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 105563317338136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907479) (lf 1103489672657010736) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 102265050841116) (lf 100065692762246) (lf 100065692762246)) (node (lf 34088820293658) (lf 8634085149367948017748) (lf 34088820293658) (lf 34088820293658)) (node (lf 14967062734) (lf 7969687068957837836296) (lf 14967062734) (lf 14967062734)) (node (lf 112159246352395) (lf 909834881834975274) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 131956831289446) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900334283) (lf 693631311247785996) (lf 130307900334283) (lf 130307900334283)) (lf 954862082686615563))) (node (node (node (lf 2483200005) (lf 15301959780) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1130500273828397082) (lf 6375989319) (lf 6375989319)) (node (lf 8121139288) (lf 7231817313704694988822) (lf 8121139288) (lf 8121139288))) (node (node (lf 927837190414745734) (lf 1008889885857857560) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 134152768102564) (lf 9150539929242110165056) (lf 134152768102564) (lf 134152768102564)) (node (lf 66526963769429) (lf 1103492972131467326) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 909817289648717860) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667656) (lf 116558702215196) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691372719) (lf 1117012562409111638) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 828759097586614280) (lf 15369789603) (lf 15369789603)) (node (lf 83571944112152) (lf 7453376415266868084784) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 125905692565667) (lf 8634103141776224976940) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834057990211) (lf 137997836435464) (lf 47834057990211) (lf 47834057990211)) (node (lf 8855504637150434525356) (lf 882806691430170636) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 7822122132363240767512) (lf 1368199) (lf 1368199)) (node (lf 1071961176731410598) (lf 1008906378532274230) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7584096333) (lf 1103490771363348516) (lf 7584096333) (lf 7584096333)) (node (lf 2007277) (lf 855785094336987158) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 9150611964845915668504) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204568) (lf 630578715964833800) (lf 136354006204568) (lf 136354006204568)) (node (lf 3309873) (lf 101166210170918) (lf 3309873) (lf 3309873))) (node (node (lf 981886983751221386) (lf 128653330300956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248559295) (lf 123159932829786) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 7969849198544423469064) (lf 15369543845) (lf 15369543845)) (node (lf 918820095219302428) (lf 972886383511928902) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 11745419427) (lf 9150422829054728552500) (lf 11745419427) (lf 11745419427)) (node (lf 565257) (lf 1130525561388253192) (lf 565257) (lf 565257)) (node (lf 1076488969238724782) (lf 101165136265236) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 105562176667712)))) (node (node (node (node (lf 286727) (lf 1080980467862077524) (lf 286727) (lf 286727)) (node (lf 12416589961) (lf 9150539922645040398388) (lf 12416589961) (lf 12416589961)) (node (lf 129207314768067) (lf 138000520839188) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 96760244813844) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 9150395792063801491480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 9150503897146556252218) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734747664404) (lf 1103512761730449446) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227913) (lf 6493992588950267789338) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 8633886960198017777692) (lf 30238650343447) (lf 30238650343447)) (node (lf 136901614280857) (lf 126457528238156) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034767) (lf 6124994647185017716744) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 7969903258232626429990) (lf 3318163) (lf 3318163))) (node (node (lf 15101075613) (lf 8855301941074556616748) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 882782497342128140) (lf 2040037) (lf 2040037)) (node (lf 1053936877918584843) (lf 8781623061066245931070) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 1597579) (lf 1117012563684425818) (lf 1597579) (lf 1597579)) (node (lf 26391299309580) (lf 8855473082258443518004) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713499443340) (lf 138001058545686) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007253) (lf 909831583300042772) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 8412634115505134338072) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 8855491099955487916090) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 1071957876719599642) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346057) (lf 9150449837458353291292) (lf 48929945346057) (lf 48929945346057)) (node (lf 137451705688218) (lf 8855464092651374805076) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101321433) (lf 7453223270889304653832) (lf 15101321433) (lf 15101321433)) (node (lf 702645114081869848) (lf 1071967769371164714) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 15235080355) (lf 1026915279752052780) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 136355146301546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1126029664987136202) (lf 7453178237092054122508) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 981883684142137396))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 8855355989767643299894) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1130512368456482842) (lf 14966972619) (lf 14966972619)) (node (lf 16712130777) (lf 7305649325995941199894) (lf 16712130777) (lf 16712130777))) (node (node (lf 139277) (lf 1116976278525362200) (lf 139277) (lf 139277)) (node (lf 34638307581975) (lf 119859653066816) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1130512371275055172) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 882806693040783396) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 119857237147676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583406) (lf 15033172054) (lf 105565935583406) (lf 105565935583406)) (node (lf 15772442819) (lf 7969786148149640167432) (lf 15772442819) (lf 15772442819)) (node (lf 1080947482513244184) (lf 882809992917844030) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 15369347237) (lf 9150620983040286703660) (lf 15369347237) (lf 15369347237)) (node (lf 113263053914246) (lf 138001058430984) (lf 113263053914246) (lf 113263053914246)) (node (lf 110620845065368920025317422) (lf 1071957875780075532) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080963975187660854))) (node (node (node (lf 9739988966106397196292) (lf 9150287705672744402968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695672337) (lf 119858981978166) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473472877428752) (lf 1103503965503078436) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 17249018049) (lf 972878684648833046) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 8855491081263790243864) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8855392030659290234956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 6493884492663606050824) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277119) (lf 7453277330577507614758) (lf 3277119) (lf 3277119))) (node (node (lf 1946370060) (lf 7527082324569524437036) (lf 1946370060) (lf 1946370060)) (node (lf 1153027620231119024) (lf 8634112174264247173210) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 531485236082262086) (lf 7969876220142187741192) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 85771235803164) (lf 999910180299456586) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 8486322024707295297670) (lf 8633941016587685855284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1103472078054785036) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 738675003700232212) (lf 16175194349) (lf 16175194349)) (lf 954875280517398604)))) (node (node (node (node (lf 548899) (lf 119852807929867) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 1080962874132316212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058123378647646346) (lf 138001997414420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 101166881308692) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 9150404799263056248856) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 116560715481146) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134154915848402) (lf 138001460477994) (lf 134154915848402) (lf 134154915848402)) (node (lf 3244301) (lf 7453232287984164061210) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 7822239228152575868956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622809) (lf 131955086458956) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 7305586267904576503816) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3285391) (lf 108863999754282) (lf 3285391) (lf 3285391))) (node (node (lf 105563586494608) (lf 8633995055385167888428) (lf 105563586494608) (lf 105563586494608)) (node (lf 5704884293) (lf 8855491123045232099428) (lf 5704884293) (lf 5704884293)) (node (lf 61030076801099) (lf 999876089398591500) (lf 61030076801099) (lf 61030076801099)) (lf 1116987274916986924))) (node (node (node (lf 7158066364012550996100) (lf 1080987064931844192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 128654940913716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1103492969447112726) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 972885277557686292) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 8043735262827291246616) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 134703463465030) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 7969903251635556663322) (lf 3277079) (lf 3277079))) (node (node (lf 10268893321) (lf 9150503880653881835548) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 9150621005030519259220) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7231871349203642138632) (lf 1859683) (lf 1859683)) (node (lf 819738704125280280) (lf 972878686393663536) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839556) (lf 137997836255240) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726093) (lf 7305658327697637818380) (lf 15906726093) (lf 15906726093)) (lf 1116991672963498036))) (node (node (node (lf 882795696314450053) (lf 15704342539) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7449468967) (lf 8265096208204882935862) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1130534358689366042) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812229816) (lf 7453232285785140805654) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731940489) (lf 9150566928849641881624) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091763) (lf 123158187999296) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 1130514570432561222) (lf 8120901657) (lf 8120901657)) (node (lf 3162411) (lf 999900283352629284) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 8634103132980131954716) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362584112) (lf 15301640278) (lf 4362584112) (lf 4362584112)) (node (lf 55531981545509) (lf 891813890416492552) (lf 55531981545509) (lf 55531981545509)) (node (lf 774704900767711243) (lf 999903583229689918) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 125905692565637) (lf 131952938975276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1130511267736879112) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090831) (lf 8191210129628363997196) (lf 132507192090831) (lf 132507192090831)) (lf 981886979388424203))) (node (node (node (lf 106507) (lf 774702704563159064) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 8634103147273783115830) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 137999849701414) (lf 6107619411) (lf 6107619411)) (node (lf 1157561459784024256) (lf 7453340372176197894166) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15944596496403) (lf 131951596797976) (lf 15944596496403) (lf 15944596496403)) (node (lf 136901614297269) (lf 9150566957436944203852) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083914) (lf 7453115184498247565320) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227975) (lf 909828290939273254) (lf 3227975) (lf 3227975))) (node (node (lf 10537353356) (lf 8855247897879028072492) (lf 10537353356) (lf 10537353356)) (node (lf 5033746499) (lf 128657491050586) (lf 5033746499) (lf 5033746499)) (node (lf 16040911015) (lf 8191246156226359771144) (lf 16040911015) (lf 16040911015)) (node (lf 1116978478823964700) (lf 1071978769453793374) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1368229) (lf 918833285802065972) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 137998104870924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177905) (lf 909811792090447892) (lf 16175177905) (lf 16175177905)) (lf 981896878281670732)))) (node (node (node (node (lf 1204357) (lf 125351037157387) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 119858847760436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 138003608223764) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 104465953177620) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 9150422813661565763608) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187603) (lf 8855419042361449857082) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 138003608223786) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 909811792090578970) (lf 3162383) (lf 3162383))) (node (node (lf 819738705199775878) (lf 100066027552796) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576115739) (lf 1053958868151484500) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269373646) (lf 828747002958528520) (lf 123160269373646) (lf 123160269373646)) (node (lf 3187075) (lf 882809985133166634) (lf 3187075) (lf 3187075))) (node (node (lf 123158188458128) (lf 8265096202707324796972) (lf 123158188458128) (lf 123158188458128)) (node (lf 117111747289283) (lf 136354743648356) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 7305586270103599759372) (lf 60480320979018) (lf 60480320979018)) (lf 837768496066019380))) (node (node (node (lf 4630585349) (lf 1053967664244621323) (lf 4630585349) (lf 4630585349)) (node (lf 129754184654988) (lf 837769592020877366) (lf 129754184654988) (lf 129754184654988)) (node (lf 909391) (lf 1130534358420930582) (lf 909391) (lf 909391)) (node (lf 16712130791) (lf 972888576092618772) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 8634031073187070640152) (lf 1695883) (lf 1695883)) (node (lf 3557064724) (lf 9150503900445091135552) (lf 3557064724) (lf 3557064724)) (node (lf 8120901719) (lf 134704671424600) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 7453232293481722200100) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007063) (lf 8486457122796149047324) (lf 119309428007063) (lf 119309428007063)) (node (lf 96111964126363120197550110) (lf 128657088397396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 792708304429465608) (lf 7181492323) (lf 7181492323)) (node (lf 918817895927611416) (lf 7305766433879904206896) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 10773348927598900822020) (lf 8634085127377715462188) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912794691) (lf 1103472077786349576) (lf 6912794691) (lf 6912794691)) (node (lf 16175177901) (lf 909804095509184524) (lf 16175177901) (lf 16175177901)) (lf 954863185889493046))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 8855392018564662329398) (lf 16040468655) (lf 16040468655)) (node (lf 794703) (lf 1130500274499485732) (lf 794703) (lf 794703)) (node (lf 2105595) (lf 999881586956910614) (lf 2105595) (lf 2105595))) (node (node (lf 11879456905) (lf 123155503644696) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 8634112159970596012096) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 1130525565817438282) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309867) (lf 7969849213937586257956) (lf 3309867) (lf 3309867))) (node (node (lf 837755303000948874) (lf 8634112140179386712092) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691389105) (lf 15704342614) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778552356) (lf 1071957875511640072) (lf 6778552356) (lf 6778552356)) (node (lf 810733704162213916) (lf 972885284000301124) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 10846928735012479320070) (lf 8855256909476329340980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 729159) (lf 1130514566271811592) (lf 729159) (lf 729159)) (node (lf 1080995317913796814) (lf 7969903243938975268876) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1116994971498381370))) (node (node (node (lf 1155211) (lf 8855211858086892765208) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1130507971215212582) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 7453367393773962166294) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 8633850931400998748188) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 123158993305676) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 101164196724744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 7231979452087373643814) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 8043600165833586163756) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 8634103170363527299168) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 8191327221019652587528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 810742500255236140) (lf 8781532989073698357310) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 12416508041) (lf 8855355988668131672116) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 1130512367516958732) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 855774093314916372) (lf 974931) (lf 974931)) (lf 1053954472319729740))))) (node (node (node (node (node (lf 155653) (lf 116557561380948) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 8486457135990288580660) (lf 12416491657) (lf 12416491657)) (node (lf 120410416439491) (lf 137999849668628) (lf 120410416439491) (lf 120410416439491)) (node (lf 64877763379250) (lf 101166210138132) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 42334217805837) (lf 8043591147639215128600) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 8633941019886220738618) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 1130514568285077542) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7969903249436533407766) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 8043591149838238384156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184565) (lf 125358016593996) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956382669815962) (lf 999873890375335944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244369) (lf 7453376409769309945894) (lf 3244369) (lf 3244369))) (node (node (lf 15100780697) (lf 8043618180232095678508) (lf 15100780697) (lf 15100780697)) (node (lf 14161633475) (lf 9150639026026098540640) (lf 14161633475) (lf 14161633475)) (node (lf 1974503) (lf 792710503452540940) (lf 1974503) (lf 1974503)) (node (lf 94567328825388) (lf 7969903271426765963326) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1597575) (lf 704523) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8634103146174271488052) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 122058139484180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 7822338305145354944536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 8634112156672061128762) (lf 12148170899) (lf 12148170899)) (node (lf 4353854988144777773126) (lf 1103490772168654896) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3326223) (lf 909828290133966874) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 7527136358968959959068) (lf 1253401) (lf 1253401)) (node (lf 32438948806682) (lf 9150593983432754987092) (lf 32438948806682) (lf 32438948806682)) (node (lf 1843297) (lf 738665108498317320) (lf 1843297) (lf 1843297)) (node (lf 9060401163) (lf 909835981346619434) (lf 9060401163) (lf 9060401163))) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 136354877866086) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224444023324234498250) (lf 6493947545257412608012) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 954862086377865268))) (node (node (node (lf 4630683653) (lf 1053968763756265479) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 138001058578458) (lf 7449731143) (lf 7449731143)) (node (lf 991350) (lf 7305604289999667413014) (lf 991350) (lf 991350))) (node (node (lf 1187857) (lf 1026904284635775000) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1130514569895690302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227941) (lf 828759099465662500) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 1008892084881113116) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 14630469718) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772475619) (lf 7231916385199915925512) (lf 15772475619) (lf 15772475619)) (node (lf 981868287690473483) (lf 7969885249331675054128) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 125906229436579) (lf 9150611975841031946284) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012419) (lf 1103478674856214536) (lf 56630151012419) (lf 56630151012419)) (node (lf 1957999) (lf 891813890684928012) (lf 1957999) (lf 1957999)) (lf 1008906381418037302))) (node (node (node (lf 1630343) (lf 8412417942723020161048) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1026920777310191670) (lf 1450033) (lf 1450033)) (node (lf 925793) (lf 1130512369127571492) (lf 925793) (lf 925793)) (node (lf 140754267570412) (lf 882806692101259286) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 8265096220299510841420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007576) (lf 5534653800828964536328) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326257) (lf 909818389160345638) (lf 3326257) (lf 3326257))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 8634103167064992415834) (lf 12953526449) (lf 12953526449)) (node (lf 9003074083391570215076) (lf 8781505937789120135176) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 954848888546885643) (lf 999907981276201030) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 12282290339) (lf 7527136372163099492404) (lf 12282290339) (lf 12282290339)) (node (lf 5973254153) (lf 1103512759717183496) (lf 5973254153) (lf 5973254153)) (node (lf 1974385) (lf 855766396733407252) (lf 1974385) (lf 1974385)) (lf 1026926277217255488)))) (node (node (node (node (lf 286731) (lf 1117009265149542484) (lf 286731) (lf 286731)) (node (lf 1515697) (lf 116560312827956) (lf 1515697) (lf 1515697)) (node (lf 8043708269824413548682) (lf 16443179028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 12348375060) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136196747268) (lf 98966247473176) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 132503030833297) (lf 954865381355978810) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216432660) (lf 1130534359494672422) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449))) (node (node (lf 47830836387863) (lf 8855247889082935050268) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 8855491109851092566092) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034719) (lf 6493929528659879837704) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342687) (lf 8191264187117543702566) (lf 3342687) (lf 3342687))) (node (node (lf 12953264273) (lf 9150449846254446313516) (lf 12953264273) (lf 12953264273)) (node (lf 6778560579) (lf 8634112179761805312100) (lf 6778560579) (lf 6778560579)) (node (lf 2040049) (lf 891789696731086860) (lf 2040049) (lf 2040049)) (node (lf 1053936880133685292) (lf 7969885260326791331908) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1335443) (lf 14630469643) (lf 1335443) (lf 1335443)) (node (lf 24741830492172) (lf 9150620987438333214772) (lf 24741830492172) (lf 24741830492172)) (node (lf 129756131049612) (lf 1130507970141470742) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007221) (lf 999903577189629972) (lf 2007221) (lf 2007221))) (node (node (lf 385055) (lf 8855355973274968883224) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 9150639005135377612858) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1130534360165761072) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7453340374375221149722) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 105563585773596) (lf 48929945329673) (lf 48929945329673)) (node (lf 137451504287898) (lf 9150611997831264501844) (lf 137451504287898) (lf 137451504287898)) (node (lf 17248821471) (lf 747672307753074696) (lf 17248821471) (lf 17248821471)) (node (lf 774702707851493400) (lf 855785096081817648) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 1017911383462019235) (lf 1053936877918928940) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1026932878448541828) (lf 136355548954736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1126030764498763978) (lf 828752500785184780) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1026919677798285323))) (node (node (node (lf 11074117765) (lf 1080992560946429959) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1103492969715548186) (lf 16040714443) (lf 16040714443)) (node (lf 17249018073) (lf 7453223278585886048278) (lf 17249018073) (lf 17249018073))) (node (node (lf 3288473609) (lf 10201251864) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 8412724209487914467392) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967257) (lf 1103500669115629636) (lf 8120967257) (lf 8120967257)) (node (lf 3260711) (lf 891813892295540772) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 8634085118581622439964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 1053967664244621398) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442787) (lf 8191147077034557440008) (lf 15772442787) (lf 15772442787)) (node (lf 1116976279532273688) (lf 891817192172601406) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 12148056197) (lf 126455380754476) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 1103486371437723656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143398363182) (lf 7231979437793722482700) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116992772475125814))) (node (node (node (lf 9731907717) (lf 85772107743256) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446929) (lf 8855446061760190873654) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1130525563267301412) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 999900282413105174) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013756563) (lf 9150638986443679940632) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 9150539935839179931724) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 828739306377019400) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887))) (node (node (lf 15944663597068) (lf 7822230229749414133804) (lf 15944663597068) (lf 15944663597068)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 531485236082262054) (lf 8191237149027105013768) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 981870490002604060) (lf 1071967774337515594) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 11879637157) (lf 9150449850652492824628) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 1130493675819008012) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 792718200033984532) (lf 132507192107185) (lf 132507192107185)) (lf 112159246434380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 1116991671688151092) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478159274122) (lf 134703730999316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 855780690384781332) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 100065759117336) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 1008908577555529786) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 138001863180330) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260685) (lf 792718200034115610) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279848181766) (lf 8412535038512355262492) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9150449853405433594008) (lf 136353133035596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913153249393756454942) (lf 7453160220494521352200) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309935) (lf 111063023042602) (lf 3309935) (lf 3309935))) (node (node (lf 123155772539024) (lf 9150503889449974857772) (lf 123155772539024) (lf 123155772539024)) (node (lf 6778626117) (lf 9150639028225121796196) (lf 6778626117) (lf 6778626117)) (node (lf 61030076801067) (lf 1071933684510261260) (lf 61030076801067) (lf 61030076801067)) (lf 11543085067))) (node (node (node (lf 872488965) (lf 1117015861950873696) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 647243) (lf 1130514567211335702) (lf 647243) (lf 647243)) (node (lf 7986798679) (lf 909835981346619412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 8265096191712208519192) (lf 1433745) (lf 1433745)) (node (lf 3557179428) (lf 136351925076026) (lf 3557179428) (lf 3557179428)) (node (lf 6510288983) (lf 138001998348358) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 8191264180520473935898) (lf 3293463) (lf 3293463))) (node (node (lf 12416393367) (lf 112160655638556) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244527) (lf 126458065109076) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 7305658325498614562824) (lf 6913040483) (lf 6913040483)) (node (lf 819738704393715736) (lf 999900284157935664) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 55528894275589) (lf 119858310889516) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 7453232280287582666764) (lf 15906726061) (lf 15906726061)) (lf 12080701492))) (node (node (node (lf 1105927) (lf 15704612970) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 8412670160794827784246) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 1103473179177041956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056427) (lf 891795194289405974) (lf 2056427) (lf 2056427))) (node (node (lf 1187981) (lf 119856968712216) (lf 1187981) (lf 1187981)) (node (lf 105015777091751) (lf 8634103152771341254720) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 1103500669249847366) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 1071957877390688292) (lf 3195179) (lf 3195179))) (node (node (lf 120407060603027) (lf 8855464061865049227292) (lf 120407060603027) (lf 120407060603027)) (node (lf 532542) (lf 15435874390) (lf 532542) (lf 532542)) (node (lf 6778798148) (lf 909828288926007304) (lf 6778798148) (lf 6778798148)) (node (lf 774704907143184412) (lf 1071961177267748926) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 125906229436549) (lf 136350985551916) (lf 125906229436549) (lf 125906229436549)) (node (lf 581701) (lf 1103490769484300296) (lf 581701) (lf 581701)) (node (lf 132507192090799) (lf 7453367388276404027404) (lf 132507192090799) (lf 132507192090799)) (lf 981886982677020730))) (node (node (node (lf 221195) (lf 8264916047727113371672) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 8855464076158700388406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586627) (lf 1130500274633703462) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 7969849206241004863510) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 136349643374616) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 119860458373196) (lf 12953526455) (lf 12953526455)) (node (lf 51683154083866) (lf 7969624018563054534664) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260743) (lf 972878685722574886) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 9150395803058917769260) (lf 2080595991) (lf 2080595991)) (node (lf 3615931174303144902723) (lf 131956025983066) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 16577781959) (lf 8781541966586139164680) (lf 16577781959) (lf 16577781959)) (node (lf 10470088732) (lf 7305793463174249873470) (lf 10470088732) (lf 10470088732))) (node (node (lf 12416589991) (lf 8265060178308352278580) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385855918090) (lf 1130500272888872972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248952497) (lf 90162772344852) (lf 17248952497) (lf 17248952497)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335429) (lf 131950455947350) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 8412724202890844700724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167947789) (lf 138004682096660) (lf 5167947789) (lf 5167947789)) (node (lf 2056371) (lf 107764488110100) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 102264782405656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 138004682096682) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7453277323980437848090) (lf 3211535) (lf 3211535))) (node (node (lf 83573018345606) (lf 7822257242551085383708) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638576050203) (lf 1117009263874195540) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212570) (lf 7231817306008113594376) (lf 15034212570) (lf 15034212570)) (node (lf 3219847) (lf 909831583300042794) (lf 3219847) (lf 3219847))) (node (node (lf 2617548835) (lf 8412670155297269645356) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8855491124144743727206) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 7453160222693544607756) (lf 60480320978986) (lf 60480320978986)) (lf 864790093561856052))) (node (node (node (lf 1409392645) (lf 1080989262411497483) (lf 1409392645) (lf 1409392645)) (node (lf 129753983254668) (lf 8043618185729653817398) (lf 129753983254668) (lf 129753983254668)) (node (lf 5302214727) (lf 1130493676758532122) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 1071967769371164692) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 8855392002071987912728) (lf 1433735) (lf 1433735)) (node (lf 1098979476296319140) (lf 112163071557696) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401625) (lf 138003608961118) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 101166075953188) (lf 3277083) (lf 3277083))) (node (node (lf 12416393353) (lf 8634031075386093895708) (lf 12416393353) (lf 12416393353)) (node (lf 11732412989545260630046) (lf 9150666041026793046100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 101164196904968) (lf 6913024067) (lf 6913024067)) (node (lf 918817896196046872) (lf 7453340386469849055280) (lf 918817896196046872) (lf 918817896196046872))) (node (node (lf 11611185315) (lf 8855446056262632734764) (lf 11611185315) (lf 11611185315)) (node (lf 5839118407) (lf 1130493675550572552) (lf 5839118407) (lf 5839118407)) (node (lf 15906676941) (lf 828759097855049740) (lf 15906676941) (lf 15906676941)) (lf 100064618528822))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 9150539923744552026166) (lf 12819226791) (lf 12819226791)) (node (lf 925775) (lf 138001058660388) (lf 925775) (lf 925775)) (node (lf 2056429) (lf 828759098526138390) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 8486529178191163850776) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 126456722931776) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 1130534361910591562) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178801) (lf 7453367401470543560740) (lf 3178801) (lf 3178801))) (node (node (lf 981870491076804746) (lf 126454307012636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575609) (lf 1117024657037197398) (lf 12953575609) (lf 12953575609)) (node (lf 15369789637) (lf 7231979435594699227144) (lf 15369789637) (lf 15369789637)) (node (lf 819740903416971292) (lf 999906881764573252) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 10847144907794593103878) (lf 100067638165556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581641) (lf 1103500665089097736) (lf 581641) (lf 581641)) (node (lf 1080995317913796782) (lf 8781559983183671934988) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 12482723851))) (node (node (node (lf 1269899) (lf 9150359763266782461976) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 9150639002936354357302) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1103489671985922086) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7969876227838769135638) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 8855211860285916020764) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 8486529206778466173004) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868874) (lf 882780298318872584) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195211) (lf 7305766428382346068006) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 8412535047308448284716) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8855464099248444571744) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 675616911396077580) (lf 16175128805) (lf 16175128805)) (node (lf 819749699509993516) (lf 7453376422963449479230) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 1515687) (lf 9150503893848021368884) (lf 1515687) (lf 1515687)) (node (lf 129206509478091) (lf 1130514566540247052) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 882795691481792532) (lf 974899) (lf 974899)) (lf 1080976069815566412))))) (node (node (node (node (node (lf 286725) (lf 981901273039798283) (lf 286725) (lf 286725)) (node (lf 1515685) (lf 8634031088580233429044) (lf 1515685) (lf 1515685)) (node (lf 129206509461699) (lf 16442015764) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023669) (lf 891803990382395412) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 8412526029114077249560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 7822338323837052616762) (lf 16174686381) (lf 16174686381)) (node (lf 48384216547396) (lf 1130522264866586662) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 8191264178321450680342) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840616371454885892) (lf 8412526031313100505116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 8634112166567665778764) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 5682272789415183171592) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 7969885243834116915238) (lf 3342673) (lf 3342673))) (node (node (lf 12953297041) (lf 9150422824656682041388) (lf 12953297041) (lf 12953297041)) (node (lf 15235375299) (lf 128657893703776) (lf 15235375299) (lf 15235375299)) (node (lf 2040039) (lf 101164465160204) (lf 2040039) (lf 2040039)) (node (lf 981879286095626284) (lf 8191264200311683235902) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1204363) (lf 1138774) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 137998775959574) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 130854232637460) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 918817892639277080) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 8855473085556978401338) (lf 12550856883) (lf 12550856883)) (node (lf 4353854988144777773078) (lf 1130512369932877872) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3178773) (lf 972878684917268506) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 8265006121918684200988) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 123159530176596) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338137) (lf 828752500516749320) (lf 6510338137) (lf 6510338137)) (node (lf 136348502523915) (lf 972888576092618794) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 15235063971) (lf 981879282807259180) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 9150666053121420951658) (lf 125908377182341) (lf 125908377182341)) (node (lf 1126030764565946594) (lf 828747003226963980) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 98965106901044))) (node (node (node (lf 9463472261) (lf 1053968763756265483) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 7822338321638029361206) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1130507970409906202) (lf 7449862223) (lf 7449862223)) (node (lf 8121139288) (lf 7453178242589612261398) (lf 8121139288) (lf 8121139288))) (node (node (lf 1140957193) (lf 1035911484024733720) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 1008911876090413120) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 1130525565012131902) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 1053928081825906716) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327662) (lf 1053965465221333078) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007363) (lf 7305703361494888349704) (lf 15504007363) (lf 15504007363)) (node (lf 981868290979348504) (lf 8191246178216592326704) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 12148121765) (lf 125355869110316) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1130500272620437512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 909828289194442764) (lf 62129856929895) (lf 62129856929895)) (lf 1026920779927552054))) (node (node (node (lf 1122313) (lf 8486204919017992585240) (lf 1122313) (lf 1122313)) (node (lf 35737416605713) (lf 12214517814) (lf 35737416605713) (lf 35737416605713)) (node (lf 794641) (lf 1130514568150859812) (lf 794641) (lf 794641)) (node (lf 17249018097) (lf 891813891356016662) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403111059) (lf 9150620972045170425880) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8486457149184428113996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554264) (lf 6051162634893771505672) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211583) (lf 828759099599880230) (lf 3211583) (lf 3211583))) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559289) (lf 9150612001129799385178) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 954848892238331932) (lf 1071965575314260038) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 12282355879) (lf 8265006135112823734324) (lf 12282355879) (lf 12282355879)) (node (lf 729097) (lf 1130534357481406472) (lf 729097) (lf 729097)) (node (lf 7584210993) (lf 891795194289242132) (lf 7584210993) (lf 7584210993)) (lf 1116998269764829248)))) (node (node (node (node (lf 286739) (lf 14228217940) (lf 286739) (lf 286739)) (node (lf 1450121) (lf 1026919677798563892) (lf 1450121) (lf 1450121)) (node (lf 8634004080183119200394) (lf 16845832212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007219) (lf 104457765732372) (lf 2007219) (lf 2007219))) (node (node (lf 95117487743109) (lf 8412535036313332006936) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174817457) (lf 8412670162993851039802) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530437) (lf 138000520839210) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 747682203357724698) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 9150395794262824747036) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 9150639015030982262860) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 828744803935240200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211631) (lf 101166881308714) (lf 3211631) (lf 3211631))) (node (node (lf 15101075609) (lf 105564659515436) (lf 15101075609) (lf 15101075609)) (node (lf 46734412128323) (lf 8855473108646722584676) (lf 46734412128323) (lf 46734412128323)) (node (lf 136355549855972) (lf 909804095509004300) (lf 136355549855972) (lf 136355549855972)) (node (lf 1080958476085461003) (lf 8191327255104513048646) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 26391299260428) (lf 126455917625396) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062962225558880396) (lf 1130511268676403222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 891820483057057812) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 9150503878454858579992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (node (lf 5973401685) (lf 138001461477438) (lf 5973401685) (lf 5973401685)) (node (lf 3211543) (lf 8191210137324945391642) (lf 3211543) (lf 3211543))) (node (node (lf 48380189523988) (lf 7822338307344378200092) (lf 48380189523988) (lf 48380189523988)) (node (lf 1126004372998078618) (lf 125358553464916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821465) (lf 6494001586253917896712) (lf 17248821465) (lf 17248821465)) (node (lf 774702708119928856) (lf 891813893100847152) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 1351717) (lf 1080958476085805100) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 1103458883646619656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 7010501415318493364236) (lf 16175177963) (lf 16175177963)) (lf 1053941275965161483))) (node (node (node (lf 13221601413) (lf 1080992560946429963) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1130514567479771162) (lf 14966972615) (lf 14966972615)) (node (lf 17249018041) (lf 828753600967917590) (lf 17249018041) (lf 17249018041))) (node (node (lf 139273) (lf 8412697165899917639704) (lf 139273) (lf 139273)) (node (lf 65424633159703) (lf 8634085138372831739968) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288921) (lf 1130525565414785092) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 909828290805055524) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 9150593952646429409308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844192430) (lf 1080989262411497558) (lf 105015844192430) (lf 105015844192430)) (node (lf 8634112179769926238370) (lf 855785093397463048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1116976279800709144) (lf 909831590682116158) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 15369412773) (lf 9150638997438796218412) (lf 15369412773) (lf 15369412773)) (node (lf 126457193447558) (lf 1130507969201946632) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503516619794991923246) (lf 7453340366678639755276) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12214919222))) (node (node (node (lf 10268778629) (lf 7527046284777389129752) (lf 10268778629) (lf 10268778629)) (node (lf 11215908654132681342992) (lf 123157516910646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1103512761596231716) (lf 5839167571) (lf 5839167571)) (node (lf 17248952513) (lf 1071957876451164182) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161240211) (lf 128653061865496) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 116561923440716) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 7231754255613330292744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 1946320908) (lf 8412526040109193527340) (lf 1946320908) (lf 1946320908)) (node (lf 4765294659) (lf 8855491117547673960538) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 7453376393276635529224) (lf 15504007367) (lf 15504007367)) (node (lf 1026906486276390940) (lf 999917876880851032) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 12416508069) (lf 105565196386356) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1103473177566429196) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248952559) (lf 101165404733460) (lf 17248952559) (lf 17248952559)) (lf 112155958018059)))) (node (node (node (node (lf 1106053) (lf 123154362794070) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 12080300084) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 138002265882644) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 891809487940616212) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 7822257240352062128152) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 12482953274) (lf 3691421747) (lf 3691421747)) (node (lf 134154915848388) (lf 138001997414442) (lf 134154915848388) (lf 134154915848388)) (node (lf 3293453) (lf 101165404864538) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 8855256896282189807644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1008922871206690900) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 7969669054559328321544) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342703) (lf 118759604551722) (lf 3342703) (lf 3342703))) (node (node (lf 123158188490904) (lf 112161729380396) (lf 123158188490904) (lf 123158188490904)) (node (lf 6778691653) (lf 128658162139236) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 5682272791614206427148) (lf 61030076604459) (lf 61030076604459)) (lf 11543863340))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 1409359877) (lf 1409359877)) (node (lf 96768634421388) (lf 136351522422836) (lf 96768634421388) (lf 96768634421388)) (node (lf 647239) (lf 1130522263792844822) (lf 647239) (lf 647239)) (node (lf 7986798647) (lf 972886377069330452) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 8412670144302153367576) (lf 1695889) (lf 1695889)) (node (lf 3557179412) (lf 7822338327135587500096) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769431) (lf 134703731900490) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 14563877015) (lf 8043735265026314502172) (lf 14563877015) (lf 14563877015)) (node (lf 35738356244511) (lf 8855491114249139077204) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 7453232278088559411208) (lf 7181475939) (lf 7181475939)) (node (lf 837753102903230488) (lf 1071957878195994672) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 10773132750418740527108) (lf 8412724198492798189612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302181955) (lf 1130485978969063432) (lf 5302181955) (lf 5302181955)) (node (lf 16175177957) (lf 792710503452721164) (lf 16175177957) (lf 16175177957)) (lf 837769595577647158))) (node (node (node (lf 73735) (lf 1117024658043895920) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 8486457137089800208438) (lf 11879702695) (lf 11879702695)) (node (lf 647245) (lf 1130494776941264932) (lf 647245) (lf 647245)) (node (lf 2056411) (lf 909809593067323414) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 8855446045267516456984) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 9150611986836148224064) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493337) (lf 1130525565549002822) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244331) (lf 7231979450987862016036) (lf 3244331) (lf 3244331))) (node (node (lf 120409073885339) (lf 9150611967044938924060) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362584112) (lf 1080992560946430038) (lf 4362584112) (lf 4362584112)) (node (lf 6778798116) (lf 972878683709308936) (lf 6778798116) (lf 6778798116)) (node (lf 810733703893778460) (lf 891820490707484740) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 8412526040113556504708) (lf 8043600170231632674868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973270597) (lf 1130512367248523272) (lf 5973270597) (lf 5973270597)) (node (lf 131407411994831) (lf 7453376395475658784780) (lf 131407411994831) (lf 131407411994831)) (lf 1008908580441292858))) (node (node (node (lf 352267) (lf 8486276976612030644248) (lf 352267) (lf 352267)) (node (lf 11216124835161333678096) (lf 9150611981338590085174) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698586323) (lf 134702523793446) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122323) (lf 6641602571436743295004) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719513) (lf 8634085144969901506636) (lf 106115288719513) (lf 106115288719513)) (node (lf 50033282596890) (lf 8190984947447971807240) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 999900283486847014) (lf 3293511) (lf 3293511))) (node (node (lf 4228112411) (lf 98967589650476) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 7969903241739952013320) (lf 15503777959) (lf 15503777959)) (node (lf 10469212171) (lf 7453367415764194721854) (lf 10469212171) (lf 10469212171))) (node (node (lf 11879637129) (lf 8412634130898297126964) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 138001058463756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837104) (lf 792723697592205332) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1035940073541779532)))) (node (node (node (node (lf 1597573) (lf 136348502523990) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 8634085131775761973300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336164282380) (lf 1130488178931875862) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 108863999754260) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 8633941001194523066392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 123157785346106) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 138001058758704) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 855785094605422618) (lf 3244303) (lf 3244303))) (node (node (lf 819738705199775878) (lf 8855274910680699322396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 32439015923739) (lf 14227783764) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 7305604282303086018568) (lf 123160269373646) (lf 123160269373646)) (node (lf 83571943604235) (lf 972881979022753834) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 2885984291) (lf 8634031084182186917932) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 9150639029324633423974) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830449360938) (lf 6051225687487578062860) (lf 58830449360938) (lf 58830449360938)) (lf 918833285130780683))) (node (node (node (lf 2483134469) (lf 1117018061242564708) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 8633913996089433210934) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 1130494776270176282) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 693636808805924886) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 9150539907251877609496) (lf 1695879) (lf 1695879)) (node (lf 134152768102578) (lf 8265096213702441074752) (lf 134152768102578) (lf 134152768102578)) (node (lf 66526426882073) (lf 138004682702958) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293467) (lf 855774093314965540) (lf 3293467) (lf 3293467))) (node (node (lf 14563877001) (lf 8855392004271011168284) (lf 14563877001) (lf 14563877001)) (node (lf 106115691405495) (lf 131955623329876) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772459235) (lf 891787497708011528) (lf 15772459235) (lf 15772459235)) (node (lf 954846689523597323) (lf 7969849220534656024624) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 12148056227) (lf 9150593961442522431532) (lf 12148056227) (lf 12148056227)) (node (lf 6912860231) (lf 1103473177297993736) (lf 6912860231) (lf 6912860231)) (node (lf 15906676909) (lf 7453277316283856453644) (lf 15906676909) (lf 15906676909)) (lf 100064886964278))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (node (lf 794701) (lf 1130507971080994852) (lf 794701) (lf 794701)) (node (lf 2105589) (lf 7305703369191469744150) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 8634103130781108699160) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 128655746220096) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671256) (lf 1130525566756962392) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211569) (lf 7453376408669798318116) (lf 3211569) (lf 3211569))) (node (node (lf 981886983818403978) (lf 8855491083462813499420) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12953575601) (lf 16107044950) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 7305766411889671651336) (lf 15906676933) (lf 15906676933)) (node (lf 837755301926486044) (lf 1071964475802632260) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10847144912193109417990) (lf 7822257255745224917044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973270537) (lf 1130522262853320712) (lf 5973270537) (lf 5973270537)) (node (lf 1080995317913600174) (lf 693636807732150292) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 12483387450))) (node (node (node (lf 1663115) (lf 94568200896536) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 128655075131446) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1103490771497566246) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7453376400973216923670) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465157) (lf 9150359765465805717532) (lf 29139004465157) (lf 29139004465157)) (node (lf 136901614297241) (lf 8634103159368411021388) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331868826) (lf 891787497707831304) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244363) (lf 7453340380972290916390) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 8855256905078282829868) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9150612004428334268512) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 693631310173995020) (lf 16711999717) (lf 16711999717)) (node (lf 918828887084204043) (lf 7969885257028256448574) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 1368201) (lf 112162266251316) (lf 1368201) (lf 1368201)) (node (lf 120410282221763) (lf 1130525561656688652) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 891802890870751252) (lf 811091) (lf 811091)) (lf 13690830859))))) (node (node (node (node (node (lf 548869) (lf 1008922874092453972) (lf 548869) (lf 548869)) (node (lf 1351817) (lf 8855392017465150701620) (lf 1351817) (lf 1351817)) (node (lf 129207314800843) (lf 16844668948) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056437) (lf 909818389160312852) (lf 2056437) (lf 2056437))) (node (node (lf 81000833945388945089052676) (lf 8486313005409049673752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 8043699252721969889338) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547348) (lf 1130525563401519142) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211529) (lf 738675004102967322) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 8486313007608072929308) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9150621000632472748108) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 6051207670890045292552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277151) (lf 8191246172719034187814) (lf 3277151) (lf 3277151))) (node (node (lf 15100780689) (lf 102266124582956) (lf 15100780689) (lf 15100780689)) (node (lf 8338874188302428700867) (lf 131956428636256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974501) (lf 855760899175251980) (lf 1974501) (lf 1974501)) (node (lf 1008900883859898412) (lf 8191327250706466537534) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1335435) (lf 1008926169741606923) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 125356405981236) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049668) (lf 1130500273559961622) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007269) (lf 891817184522125332) (lf 2007269) (lf 2007269))) (node (node (lf 385041) (lf 8265060162915189489688) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 4353827965996922093590) (lf 1130514568956166192) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3195157) (lf 999900282681540634) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 8412580074508629049372) (lf 48929945346069) (lf 48929945346069)) (node (lf 137451705688242) (lf 8634103163766457532500) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510329944) (lf 7305649318299359805448) (lf 6510329944) (lf 6510329944)) (node (lf 702645106632753163) (lf 999910174259494954) (lf 702645106632753163) (lf 702645106632753163))) (node (node (lf 12013854883) (lf 1008900880974135340) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 131957099724906) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1126030764565946570) (lf 7010456379322219577356) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 981883680853491723))) (node (node (node (lf 11074084997) (lf 1080990363466727526) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 918834385313693750) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1130511268944838682) (lf 13893198023) (lf 13893198023)) (node (lf 991320) (lf 828752501456273430) (lf 991320) (lf 991320))) (node (node (lf 3288473613) (lf 1053925882802651160) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 12885606464) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 1130534361105285182) (lf 5973385241) (lf 5973385241)) (node (lf 3211559) (lf 855785095276511268) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 10469687324) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583414) (lf 1117015860944044118) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007331) (lf 7453277314084833198088) (lf 15504007331) (lf 15504007331)) (node (lf 1008889888475185176) (lf 8781560002974881234992) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 11611185285) (lf 8634112148975479734316) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 134702523547656) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076833871) (lf 972878683977744396) (lf 61030076833871) (lf 61030076833871)) (lf 1053942377691824182))) (node (node (node (lf 1677860873) (lf 8633778871607937433624) (lf 1677860873) (lf 1677860873)) (node (lf 62126769446957) (lf 8634058111277509328950) (lf 62126769446957) (lf 62126769446957)) (node (lf 925713) (lf 1103500666968145956) (lf 925713) (lf 925713)) (node (lf 17249018081) (lf 909828289865531414) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8634031101774372962380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 7305703377987562766374) (lf 3244351) (lf 3244351))) (node (node (lf 1946370068) (lf 136349911810076) (lf 1946370068) (lf 1946370068)) (node (lf 17248559281) (lf 125358956118106) (lf 17248559281) (lf 17248559281)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231)) (node (lf 85770967367708) (lf 972888582535184458) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 15503646887) (lf 8412580087702768582708) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 7584202800) (lf 909809593067159572) (lf 7584202800) (lf 7584202800)) (lf 12885426187)))) (node (node (node (node (lf 548883) (lf 119855827861590) (lf 548883) (lf 548883)) (node (lf 1515657) (lf 1053941275965440052) (lf 1515657) (lf 1515657)) (node (lf 8634058124478226456714) (lf 138001460477972) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056439) (lf 111055640805396) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 8486322012608304431128) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 9150539925943575281722) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098997070630109380) (lf 16845832234) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 98966515908636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184537) (lf 128656551526476) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909938719) (lf 7231799291609604079624) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244399) (lf 909823886718533674) (lf 3244399) (lf 3244399))) (node (node (lf 15101075601) (lf 7822338316140471222316) (lf 15101075601) (lf 15101075601)) (node (lf 55530505150531) (lf 126459138850916) (lf 55530505150531) (lf 55530505150531)) (node (lf 1925227) (lf 972854491231715340) (lf 1925227) (lf 1925227)) (node (lf 1116987274648551468) (lf 8781623065464292442182) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1597603) (lf 1035951068926492768) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 9150639001836842729524) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131000460) (lf 1130512368188047382) (lf 129756131000460) (lf 129756131000460)) (node (lf 8121147479) (lf 909834881834975252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 954846689658306584) (lf 1187979) (lf 1187979)) (node (lf 6863008549520194945170) (lf 9150666026733141884986) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882133) (lf 134703329247300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927))) (node (node (lf 48380189507592) (lf 8633995046589074866204) (lf 48380189507592) (lf 48380189507592)) (node (lf 1564735) (lf 8634112170965712289876) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 828753600028393480) (lf 140752589668568) (lf 140752589668568)) (node (lf 810731505138958360) (lf 909828291610361904) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 55528894275619) (lf 11543429164) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 1130480481410842632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726117) (lf 828753600296828940) (lf 15906726117) (lf 15906726117)) (lf 1080962874132037643))) (node (node (node (lf 13221798021) (lf 1117021359777448042) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 954863182332723254) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1130525562596212762) (lf 16040714439) (lf 16040714439)) (node (lf 16711884985) (lf 7305658333195195957270) (lf 16711884985) (lf 16711884985))) (node (node (lf 401425) (lf 8486484142194890063896) (lf 401425) (lf 401425)) (node (lf 531458844581576726) (lf 9150593972437638709312) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526963769369) (lf 1130534361507938372) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326247) (lf 972878685588357156) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1117018059967332438) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 882806691161735176) (lf 1876069) (lf 1876069)) (node (lf 10201686040) (lf 972881985465417790) (lf 10201686040) (lf 10201686040))) (node (node (lf 15369281669) (lf 128654404042796) (lf 15369281669) (lf 15369281669)) (node (lf 126457663250566) (lf 1103489669972656136) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192090855) (lf 7969849200743446724620) (lf 132507192090855) (lf 132507192090855)) (lf 918836587893719098))) (node (node (node (lf 684626317392527492) (lf 7822194189957278826520) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11216124835161333678124) (lf 8486529194683838267446) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107603027) (lf 1130534359360454692) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 7305766419586253045782) (lf 17248821441) (lf 17248821441))) (node (node (lf 945853788618670227) (lf 9150666008041444212760) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107974297) (lf 13690912844) (lf 101717107974297) (lf 101717107974297)) (node (lf 50033349713947) (lf 7305541231908302716936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 891813892429758502) (lf 3211591) (lf 3211591))) (node (node (lf 10537361549) (lf 8633886968994110799916) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 9150639022727563657306) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047)) (node (lf 1053928084040663068) (lf 1071975470918910040) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 11208532105) (lf 7822338320538517733428) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 1130494775330652172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 891797393312530452) (lf 16175194289) (lf 16175194289)) (lf 112159514869836)))) (node (node (node (node (lf 1138821) (lf 123151745466379) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 9150566944242804670516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 138003205521428) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 909823886718533652) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 837753099346460696) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 8634058113476532584506) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 138002265882666) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 855768595756826650) (lf 3326221) (lf 3326221))) (node (node (lf 100615582834835) (lf 9150404801462079504412) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115755) (lf 1035944469373567060) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195727) (lf 8191029983444245594120) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 122058139484202) (lf 3252619) (lf 3252619))) (node (node (lf 123158188490896) (lf 954857684774584364) (lf 123158188490896) (lf 123158188490896)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 7231799293808627335180) (lf 58830516477995) (lf 58830516477995)) (lf 819754097556504628))) (node (node (node (lf 2483101701) (lf 15033524320) (lf 2483101701) (lf 2483101701)) (node (lf 129754184655012) (lf 7527109351664846848054) (lf 129754184655012) (lf 129754184655012)) (node (lf 778319) (lf 1130525562327777302) (lf 778319) (lf 778319)) (node (lf 7986667575) (lf 999907975236206612) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 8486457120597125791768) (lf 1433739) (lf 1433739)) (node (lf 29140413874196) (lf 8633995066380284166208) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287348761) (lf 138002266783818) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 7305658340891777351716) (lf 3195163) (lf 3195163))) (node (node (lf 119307280507017) (lf 8412670146501176623132) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356211743) (lf 9150639019429028773972) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 7969741112153366380552) (lf 6778806339) (lf 6778806339)) (node (lf 864774700399067160) (lf 7231979457584931782704) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 10773348923200854310916) (lf 8486511174787770613804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839052867) (lf 1130488177992351752) (lf 5839052867) (lf 5839052867)) (node (lf 16175177933) (lf 101164465340428) (lf 16175177933) (lf 16175177933)) (lf 918834388870463542))) (node (node (node (lf 188423) (lf 16107044875) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8634031089679745056822) (lf 12819243183) (lf 12819243183)) (node (lf 7583948877) (lf 137999715483684) (lf 7583948877) (lf 7583948877)) (node (lf 2056379) (lf 972859988790034454) (lf 2056379) (lf 2056379))) (node (node (lf 1187977) (lf 9150593950447406153752) (lf 1187977) (lf 1187977)) (node (lf 105015642841255) (lf 125357211287616) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762026649) (lf 1130534361642156102) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260715) (lf 7453340379872779288612) (lf 3260715) (lf 3260715))) (node (node (lf 120409073868947) (lf 125354795368476) (lf 120409073868947) (lf 120409073868947)) (node (lf 532528) (lf 1117021358502264918) (lf 532528) (lf 532528)) (node (lf 55531914428452) (lf 999900281473581064) (lf 55531914428452) (lf 55531914428452)) (node (lf 810733698323546123) (lf 909834889216999492) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 1368103) (lf 8412535051706494795828) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 1103492968507588616) (lf 4765294601) (lf 4765294601)) (node (lf 131407411994799) (lf 7969885229540465754124) (lf 131407411994799) (lf 131407411994799)) (lf 1053944576715079738))) (node (node (node (lf 614411) (lf 8633850929201975492632) (lf 614411) (lf 614411)) (node (lf 11216124835161333661712) (lf 125356540198966) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916739) (lf 138001058676774) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 8412490002516081475612) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 9150593979034708475980) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 675614712372822024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 1071957877524906022) (lf 3342663) (lf 3342663))) (node (node (lf 6375596059) (lf 7527091331768779194412) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 8781559980984648679432) (lf 131407143297191) (lf 131407143297191)) (node (lf 10470121500) (lf 7969876249829001691198) (lf 10470121500) (lf 10470121500))) (node (node (lf 1450151) (lf 8633995059783214399540) (lf 1450151) (lf 1450151)) (node (lf 113813212455107) (lf 1130507969470382092) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 101166075904020) (lf 974947) (lf 974947)) (lf 1053954470104891403)))) (node (node (node (node (lf 1204359) (lf 136348770959446) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9150593965840568942644) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1103472078725873686) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 111063023042580) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 9150449835259330035736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130507971886301232) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 882806692369694746) (lf 3260687) (lf 3260687))) (node (node (lf 100065759912070) (lf 9150422815860589019164) (lf 100065759912070) (lf 100065759912070)) (node (lf 34088820293674) (lf 119860995244116) (lf 34088820293674) (lf 34088820293674)) (node (lf 15034212558) (lf 7453178234893030866952) (lf 15034212558) (lf 15034212558)) (node (lf 100064618266635) (lf 1071961172301299754) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 2886000675) (lf 8855392013067104190508) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 128658296356966) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407546245347) (lf 6125012663782550487052) (lf 131407546245347) (lf 131407546245347)) (lf 918833289358835764))) (node (node (node (lf 4630618117) (lf 15301640203) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 137999044395034) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 828747003898052630) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (node (lf 134152566751396) (lf 8412670166292385923136) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288981) (lf 1130512370872401982) (lf 6510288981) (lf 6510288981)) (node (lf 3326235) (lf 891802890870800420) (lf 3326235) (lf 3326235))) (node (node (lf 14564139161) (lf 9150539909450900865052) (lf 14564139161) (lf 14564139161)) (node (lf 106115691405487) (lf 136353669906516) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 909801896485928968) (lf 15369789635) (lf 15369789635)) (node (lf 954846693215076376) (lf 7969876242132420296752) (lf 954846693215076376) (lf 954846693215076376))) (node (node (lf 15369281699) (lf 123156845821996) (lf 15369281699) (lf 15369281699)) (node (lf 6912925767) (lf 1130494775062216712) (lf 6912925767) (lf 6912925767)) (node (lf 15906480301) (lf 855785093665898508) (lf 15906480301) (lf 15906480301)) (lf 981884783653765174))) (node (node (node (lf 1237127) (lf 6862891440528599253016) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 981884780365398070) (lf 16040583343) (lf 16040583343)) (node (lf 925773) (lf 1103489671851704356) (lf 925773) (lf 925773)) (node (lf 2105581) (lf 7453277321781414592534) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 8855464059666025971736) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 1130534363252768862) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244337) (lf 7969885242734605287460) (lf 3244337) (lf 3244337))) (node (node (lf 8043618171440365453450) (lf 9150638988642703196188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744817) (lf 16643981398) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 7453340364479616499720) (lf 15906676901) (lf 15906676901)) (node (lf 918820090991050763) (lf 909835988728627270) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 88859811120685952352403462) (lf 8633913994989921583156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 729157) (lf 1103503963624030216) (lf 729157) (lf 729157)) (node (lf 1080995317645164718) (lf 82466190835732) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 954868683179196480))) (node (node (node (lf 1155085) (lf 6862999526919656341528) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 131953610063926) (lf 132504104607919) (lf 132504104607919)) (node (lf 981901281160872082) (lf 1130512369261789222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3285391) (lf 7969885235038023893014) (lf 3285391) (lf 3285391))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 8855464088253328293964) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331803290) (lf 909801896485748744) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3342667) (lf 7969849215037097885734) (lf 3342667) (lf 3342667))) (node (node (lf 10537345169) (lf 100067101294636) (lf 10537345169) (lf 10537345169)) (node (lf 14161600707) (lf 125359358771296) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 747674506507747340) (lf 1892581) (lf 1892581)) (node (lf 954857688331354156) (lf 8191246185913173721150) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 12416589989) (lf 8043735278220454035508) (lf 12416589989) (lf 12416589989)) (node (lf 129206375243971) (lf 1130534357749841932) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 909817289648668692) (lf 811059) (lf 811059)) (lf 116557292945492))))))
set_option maxRecDepth 524288 in
private def p32057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c1138270a12f01e4022809aa12b195c553509380be424c848c04502e1423e34e80ac8de31c5c378508b80be0b5408f506b8d8a3022552c6570ca62e6c552821504e1412e02c805b18fd30260cf81da8cff412c83580c30cfe017c6049089808a424a604c0cd178919fe83580a5209602a43708c7304a201646138c8d033e42245e29059211631040ec80e30d9619fc358810f024a3022844c20f193941ae82586e118e602a48488c8d212a02fc844906b211d42260cf825100b219543299027188242240ed8567194a3f6c6538595210a32a42768b70a113409c620908904a20164364867d0d3a02b40bb9085195142563708c730152412c646819f00f24244844825100b2195c32a86530c36185c3078349069a0bcc161901b01a60b940ec80c1204e1b24620867d0d3a02b40bb8ca9089a11242bc8ca5194e159c2ca8aa3028e2da2849c13100dd424603a8c8ca11f42241288059015a1a7433e86c9211601648168c8ca117195c161908aa0d74164835508d83121472825d04b0cae422e1a3835b1939412e370904b0151422632a8653087e110c843cca71fb63292825cc73191a067c128805905860764364867d0d3a2fcc03880c9087202b48259027188205dc8438ca8a04f01ec813508780e210e436386790df64214224844d194e32942ca841906e20fc2842c6550a41412e613906b02f641048258ca88dc302a432b825b0dc2413482e8349069a0bcc64e8bf50446196c32c85f50bca2742004c0750446031c00450839fb63352840c0dd01c6404461f507f98923f6c626507d80d2000c087427384e602b283dc08504da41e634790778e361b72832d065015941d638b86aea0e71abc838c7170d39419634f8fcf021d1b860f8906484e71a8413986838d061b82837d06f189e05ec60e506f82e605dc61b4009848e1954329826d204a1b6c004805700b619d46128c2f0da23f6c10c8595186541b60398075187d419612d807900c202a432b8349069a0d3c16982d901a6030482c9065191e30a464e8c43049a05cc039843100ae033c8125067a0ce41a4110906b988205cc6135069987e05cc6125067984205cc61d5065993a316c1108c8ea0c71c64355506180d2408605690210d09417e24f8114a0bb07ec64750078e221aea054c0a9208a32aa054d0070152196c82dc263046d415e12180590cae02b4812869d069e19f41a386c90586076282ad02d069e0b0c1a35035a06a1b12828c173021d401e82b82c320a202a41178cab20aa2f9406580551936090432b90070692096c6458c1b205a00d436286750d0a01a465e812505aa30e282cc16f2081415e32b9007068d41561018cbca0a71c64362505181524114826504f8e361ada826c65b0471412e32b86550a42146c05f8189069141262248520a08f1c6c34d50458cae410e12b835d069102a60548cbca083195c32a903f80f6057280dc61b0c1e017c03082e5203502a60549028a07719d43428068a053195c1ad83488153195c81480b3016e326c054825719560884637822317fe012c04d825b19160b0c16a8c3902de40ea81ec6b10e221b2a81dcc5101c605cc02c8c1b04062f940928035019640e60878069206f1aac81ac7190d09404e38d86a6815302a4803c35b197902a632b8347200e195c64d834904b60d1c054861b0c1e30e4172901305f60be44e98fa510f9404e81a80dd01c6404a81ac0570cae0d1c1a482c3047e096c08a8c8b0d66067c0ec90338d061b32818c5350b3140be36680ad0d061a82813c6570caa409a054c0a918a205cc61c8cbd0cae0b54814c35b068d02a605480a50cae195403d815d02c605bc60d8bff0076021434786790dba02ac052865720520d241a7835d04da32aa816c19f03b140a632a80b7017e40a4815c52119bd40a632b865502f605dc61c8c51204f03940b0502584da408e05686db20431c6434c501f8caa194c220843d203b335c7ed8cdaa037195c05d834ca033195c80bc0b3069940562548640a02740446284fd9839a3f62808c6570caa403e03d8160a01b1134290500b8c5a190a804c4b9135d401e16a8cbca00b195c801c25f069106a60d381a90c45400631686409fff05140b34ff78c563fda7fec26306a1191625a86449ff711b42434ff98c660efc2514ff7853a0af27fac4b70a4d3fce1a48ff1817e147a7f7c63b0c4a19a417b86509fdb189414f830905793fae1828629053e0af27f4c65706510a3e7f2862284ff0a3c13f80c09fcf17a43314fe5805600b42a64fe38c6e12dc08684a49fc316ec1cf84269fbf12b47eec46d09093f6e03e844706fa104a7ecc62b05fe0aea7ebc6c51fab1c6436d432b8cae0caa7e9c0b503253f4603183c89f9f1c443584fcd8ada15cc31141a5817202f401841a3834606943114fcb80c6111c1e44fc98c9e04fc2724fc781ae04c40c84fc588a203027e1c43308d13f0606b805d1f7f04f40374fbd8162065a7ddc6530cae2ab27dcc0db05213ede12c85de9f6b2f642768be09f6706440c98fb18cde198a7d7c06306ea0f2a7d6c631099e19127d5c3e909e1182e30c860b1f5316fc3314fa787d213d27d2c62f097a19127d1c0ed02b53e8631886449f3f11dc23c80309f3b19142fd82b29f370a6c198831e9f33141c7cbc47109e13e5625c84cb15893e4e25c84cb14c13e4622f846315ed) (ReplayFast.packedGroup 6 0x30bc61683d707aa2ed47df8c348b8f41b432986551fb601641238c8f1966310c0cf84430ace05cc85281da84cb04240048cb6821308140048147015219fc32a8653041e09947ed8c3318ca2f640cd80370b8e032c02c82470cb619642fa84390bca09c436d86df0cea19f434c86c50d120764034810910ae02b22e3c221192d0996107826518c60f6c5dd4265815219fc0a382c704ca196c32c85c70ace17142fa865b046e325411089d08b8f19fc067819b0dc2183c30b857900b202a412381db0d8a19d434285c717aa00dc0348125182119e61bb842e8b8f1b1433a86db07b602a433f82470cb619642fa85e5154a2f02163cbb507b630ba132c009028e02a433f82470dc2195c32a86530c36183c132834705ca1c3c1638c2318663f6c1028c2f1842159c11090ac858f1b8433f81470012099438780750c1e186c32b834705ca0b0c05486550ca6015c421807d058e40a405f8413005a171c8088c3c858f1b8430786530caa02a433f80090cae09941a382c30c36051c172870f00ae210c7ed8075048e067c81686c70cf21b4c10c82210446083c1028beb18c62eec82c84430196419c163484380ea091c641819f205a1b1c33c86d3043208841028c648e1f309464b80570cae0d1c16180a9048e195432986170c1e01f47ed8579108602fc2098c71192a00b4221856720222b6442281dd20d21b2433e869d0e1e02b413585c89087195c1a4426584ca0d6c647426580120d6c65b86e106b602a433f8c770c1e185c32986551fb615e41238cb30ace4254856400980120d6c4218c5520e2067c054859500b201dc33f82470cae194c1a382c3205a1b1c33c86d30432099456e4843815241c42ca88430012315421f80770cfe091c163817320aa08841118205187641645f55055833e016432b82190da21b4c33a86790db61b1c82a826c858f067c02c82470cae194c82b80ad04421a7433e86c9205a0b0c163834721770bfc1598a30a0e302a433f814700ee10fc62a8009108642ec83890bd21020164123865720520d6c05980bf068e0be40c88163218241645f88227217d430603b865520d230fc056869b0cf21adc0a584ed0a423262838c0c30196031c5e08bf100ba04ec83850bda18242f483450c1a0ae066c85fc20518ad42f6603904102c6016412386570ca60d6c82c834717e20b0c01d80850d1a1a3c33a86790d8a1b740ee82710b8a273a85dc0090cb642e610282369087002405481470cfe309432d86530b2a0814610823710854226369907704e100260a38c290dc2051c13780bf0cae183c30d82e5068e00240b9817b0caa310c8448cba80131b840a386570c1e186c1728347069e02a421f867f191e00245fa9059188602a4647859518aa10fc03b867f048e196c32c85f5019e179485c50b584422faa62ac6e118aa31da859c03500d1423632a817302f630f46439089a11a410262ac0a90dc219fc63885950cb6194c102823718aa210e11089ce84df195c30d860f20520b941a641479086409c054867f048e1b8432d86590caa194c8369089216642d41378c831fb6412c63f8443019e171c2e285f5028d42c638d868e828f195c32a8b73156208540a39023a04609c22e3c67f019e02a42f280a90dc2194c32a8fdb18fe110c825867f048e196c32c85c704e21b6c33a90b10bea2db22e3c22118aa081463b426f81521b848138843216642d4844906d0152067c02c867f048e195c85d85c704321b4436986750cf21b6c363902d05860d1c1a785e504dd171e05485c70b8a19fc32d86590cae19542fa8b731562033c0a39056a17702a433f82470cb6196432b85f5019e10e42f290b9042a2ac285cc19f00b2195c32a865316da2aa485781470cea02b436d869d04ea19f41a786c9068e42de161902ca16b19543298c3d189a159c7ed8c48a167422433f80a90cb6196432985950bca17d45d350b18d321b4410c821b033a051c62a80ad040e032c5df50af8d321b44056814704394226813906d108602a433f82470dc2195c32a865318e230fc02c8567192a3f6c8429089192e326421f817709da02b434c869b0d3a19d433c867d0db61bec36490af03b20b0c1a3834f04ea17145b850af8ca619542b38c951fb6325c21f865b0cb200441fa85c50bea2dca84fc04b0135210e81380a90cfe091c37086550ca6427c7ed9085108631c464c8c3f192e111403b908900b2421464c865702ee42bc05690250d3a0d3c33e83470d920b0c0ee508980be030c06580c7178242245f850afa10a3264276817700ee0164813821f215e02b406180cb018e2f045f89093212d42be10f807700b2195c34d869d0cf219f435b86fb0d9207740ed82c3001a004480c834d02960fbc05b8163082a020c0508bf0a15b01d402c819f181242ae10c90a98d8e429e38d86d2908702a4370867f1086427a838c04500dd210e2f2884296d341c43644843a10a409c12390a7087e16542e4870f0cfa1b244218c871097016460448438caa194c4258583108642a45b4484b8caa194c4258b6d215330242768c3ca14f01d484286530caa3f6c8138247189a320c66c8059181211140bb90a58d9219f434e90a3819e02b2842c44d210942861c98558a12b194c84a8215173d427e32d86e10c1e185c2bc80a90cfe19642fa85e517414276056808721371a6438c868ca133)) (q (ReplayFast.packedGroup 6 0x194c21e844120fd43ee2b78ca4a1f343e4128825318f143e6645824f198d420e8418cd8a1ef159c60450f58caa194c32b831b15360cec55684ed09d6164c64182cb85960b14301502fa05e076a879c59516e1436e86d80aca1e307747eb8274a1df067c18d821f042d437632a865721ba0cc454d50ed8caa2b22873c05521cd43ae18d8338a1d319f436f43c986ea0f22873c03700d1439602a9060993f092c1208c9ea077015481d45778aee1782871c0351805051e32a8653028d43861298c9aa1bf15c42f0503980aa41f438486cd03b200340029038a0fb015434586b320f9407e222901e96d32da40ee50dd8caa29a286dc69f21b31c44374503ba0761a6286bc65704ae0d3286ad0750d71411e00980ad208e19da869c7090db143468688c508237017c08d50d18636326a866c17500e6433237bc6ed0ded433e12c85ef0bb9433619c814921971bac864c7090d79426e84d80aca18f1a6c05650c5991a0c6c64f50c3824a3032860c67d0d2142fe071810ea17b11c428384f2a177195c85cc257069142d603a8216a1671c4436b50a58db21c2434a422f80f20354117909ea11b41146205081a10203dc07d893aa10322e407f8866a0e31c24340506988de13242434c3b8d4202b2615cc45204e30aa541cc29062f409c6214273852e0ad20aec317187609cc0ae90688f17160c2f046d1995a181e1078bcc82bb1e2c3038c9f0caa195c0ae905902c62fdc6078071018e00ec042868d0e321b445fb8071193e32441208219033e067463c8c5d03da32b2303d0270cb2196c303908120e22a0c1b49059040a08f2840c61b0c1e196c17482e303da08dc83846078c36183c32d90711f760ba430382e2a0d309cc6229081211a3eee1a790691f75423618b8273188a42048388c3b1882091432c865b15060da461f906d211a08dc61e8203033e2edc10c80cb1fab1b447ea826c9507194c32b8a82a103420461d8c4104e631141228317058607948528c3c9553179455450ab852e0c8a852c059187e41b484ac19f215640b2840cc3b062e42348408c3ca1270bcc1b4508d8cb641c411b81ed18852a0e8348a82a10330ec139865903ae420484683688f17196c329807904721e2a846cc3b062e196c32990b9139d42067dd8273210230f461d8c41188a0c5c30d860f20d20b8417c908d0186032c0c89093176d423683482c300b209143299095066a423436686c50e121c6435086db04e2178c85288510159429632984310bba10e4628508d80b2423284ac05904da1b7c38b86c9211b40b461f5081987a311430d860f0ca6195c60e82e9059241a451e427398760c5c13982c71881181e0f6823684e7412c30d860f204e181c81482e504e6327261dc3171875419e1ac8c42987730ec82586530cae273c140834898773eec30d860f20ce3114838828120d2082c61d50718ca6273a834c65320d20cc456e50698ca629f2833c20b204e194c8338281139d419e3298add0c36183c1718fbb0ca632b41988a7c862f0c5c7dd4c5983d60b82303c65720960d3218bc607065e0c5c191829b187e409c8334c3b83ee0b8218bc317187608146214c3b98760884620820b18850c5e18b832f0ca641c41988add20d242041b190590cfe2fcc1128c58a10341645fa822518b541a632c9069035a194c85d5071a04e0cbc833506984020da2833c61b0c1e194c53e82e303f60ba2303c6070c36194c190829b052e29f451882ed0579417e01a8c0ea097097c12b8008a037409c30d860f0cae098c004825f20520d34172905903e219fa353c6a70e361a1a80ccc3f0b2a31327dacfb5176d0b1e13186570012097c1a6901904e6098c004825f0ca6195c1618349069e0b1c227856f0bc10b1e62b80cf058d4016329901a98af09041218c70858f412c13686df0e2e1b241638c57205a31da62bd04b18e207640cd820718ad0b1e13686df0e2e1b2482582c7205a2f04635c3db19290b1e63f83db177d09de228851c84e7098c004825f0ca6195c802834f069a0b0c0f382d90bb617842f1844f08a207c40fe80cf058e09dc36f87170cf61abc635824104e531ae02b8c99192a42040bd905e84e7015c12f86530bc21144227844b00ea09cc837817b202233545f08c6b19b203740ce803706e2004a0a3c441087a051a82bc65705aa0d3282ac0d1212d406680c825f2051406e2f085830bb909ce32985db0bc2178c2188272a033098c0044fbf82760d6c06b819098c70a5c1594c55843230d605690470da530b638c86d08cff19fc85a8bf0984319543298c971fb632525f5c34f04e92b665b4902c954b1c5c3644845984a301c5e08843824a043a387c0cb018e2eba33fc2270446315a33ec7170d1119d632a865317b23f6c5ea45c780b242ca0a3cc831fb631fa084c057015a41cc08a40098dc202a432b86550ca619fc1238147001204246418c23019e01f47ed805718fe110c2e38c7100ea19d41a382c3205202fc209802d202230f40b980e3015a1a7433e86af022a127c2908c868ceb04243708009190602a433f814706b6171e32986551fb631fc2218c2300ae033c12386570c36183c172834704de0d3c05f908d18e201d4132c0ad0d3219d42f286db04e904260a380a90cfe1b8432a86530c36183c084901b05ca406413780b7017e09947ed8413003a00b41bb90110b8e) (ReplayFast.packedGroup 6 0xfd42188435087210cc667901c87eb0c6432a83f50a41144e03e840e87eb05d418c82cb00e601542268451089243e4056869b0e361bec1fa8c7f1906322c1b8911087eb01cc0ba8055015a1a6c38d86fb0da6112422682cb07b6335c6688bf907e6165464a4319859601cc02a86550ca60f6c18c90fb0a26331463c8cbf02ee018c7ed8cc3199e43e405480ad0d361c6c37d8cc907e943ee32a8653086e10cc841451386320f6c16586550cae333c87c91150a262a6c18d8c70a1e7036c06045138caa01cc0ba8055015a0b2c32b90f322161a7c38887070d361c6c37d8175059601cc28950f380c601cc0ba805519930dac008910d07950a2e14580c0990b036c0c9431987b60b2c32a8653063232fc7ed844f198602a48798c9087eb0fd4648431988620f6c165807300aa195432b8175199243e4056869b0d3e1c6c38886fb0e0e0c6488585139932144c22e83ef18410c661ed805505963324218807302ea43e405691170d361c6c35b869f0e221c1c32986551fb60c6434e87170d9202f41b58011079a15940ed431982ea10c403986550ca6321c6418c8b16e2144c291852506323214611813521f5445e16591158caa195c877ca9b06363252664c175086201cc225844f19a231fc12780ad0d361c6c35b86d30df62fe41f7849d19292fe612780b5017201cc20a8417083233245fc804d192a43bc04f511187ea31c287dc0b5017a186c307811f03320d8c17050f1815a41cc0884cc780aa194c32b825f06920d342ee85e1069e0b0c2f185650ade43ec8788c7e85970b2c32a8cc70a41443e16c834ca21319543298ccd80fa104a663cccd0596113422883db197e002405f8657199a0b2c22683db198d43de16485951479433e03082550181333632a82cb20923332250c25d0941333e32990ce999b3334165865507b643dc8848ccea1ef0f6c165865519ae148286fc65321bd43d602a910c89df05d403984ee99af11342288cd6a1bf097486f4ccd999a0b2a667d00d19a1333632a83db201a325265dc245049e31ca551c65508a21482277c0e305920422165c2cb09de194c32a8fdb2229164e2b38aa289df0b2c66c8593198a13bc16580090cae095c65d83488b2713bc1658cdf221232622c8c6370c050b2e88784ef0596164466685930dc2446a2c9c4ef221e0b2c2c88ccd0ca619542c94ccd863607dc66686530cae19547ed86590cb617d455885e507b63292666c1fb19791646066910f09de1644329865505963f6c6668ccf203e01cc0bb80a9049a0154056869d0e2e1b2487b800918f1333e0048cbe999b164432986550596164e7ed8592998f32fc1a483591965164e1ed9045197d164627782cb221e05dc039831b0b22195c3298aad0c1e19547ed86170af22a9c2e28ab10cb2196c2c985f48dd30ddc06a842e8b27194c32a8fdb07b6082c6594591819a322c0cf824b0ca619547ed807d203e0154056869b0e361b4c10b859319561644111837717fe10842084593841632f2054c0a9198d164666b83d7199d13ae0198088859713bc276901f02ee01cc02a80cd059608fc056869f0e221ba464b84eb2096330a275c4ed19b6196432d8657063613ac12a859289d713b42c88cda859713b406684ef19b613ac80f817700e601546668c97049a02b434d869d0d3e1c6c38b87110da61b2437482cb00c243d466190450dc143d666d86590cb6195c18d87dd0182036c2c9c5f5194e179455842cb849a195c64182cb19860d3416190f48597320c0cf824d02ee01cc18d821d0676164c1654ccd89da03342778cdb203e05dc03980550cae114c1d98c97049a02b434e869f0e2e1c4436486e9199a440c1a682c321ea320c1698cb6a1eb01548164ccd89da336c32c865b0636164466681f70be9333632b8ab10bca07dc653459182ee093487a44ef8caa194c2c884ef00fa3f6c225841319aa0ddc1eb8ccca00b19f436a44ef8b223364277911100e601540668433200a08fc12e825f190e331464c819f02ea02b434d869d0e361c5c36986c9043a40b42cb82caa00b445c8024fd784ea3f5c8164cbb86b232ea88bc591089e44561ed8cd4a0af032c0628bf28b23164412f911b0b22097411f80bf016e13ac2768177222201cc32a8653222a415c7ed841306ee0f6c1f08cc8a0af015464180cd086e067c056902f0d361a7438d87170da61b2410e81d90a720b2a2c8d0052222445c276844f0896334482b8590a22f4454125911909da05dc03980550ca6033421b80ad0d3a1c5c36491170bc215941ed8cd109423024641511789da113c1ed8cd0a22b13b41ed8c20a223444488b825f222a331288bd115198a40a465d5111a222445c12f911b87b6440a88bd1172233112c8025117a22213b4661825f205232da88ac31b1931415e661825f20ad444e06980c0a0af415c65b51118636443e1ed9100a21b1594817510b86362a6a351c6a30159442618d86530cae16545565107986e13b461951058e2e19ea870c51521c1407632a86532039440e32a8653197e33147ed84ed1985440661084ed19314386648824d198d164632a865715362a54276849f186515de0ae901918a10fd62ca83f48a2b092c87044a18ca615da24ec24b0636003c008814f07da087218cc0e309da16440a785150632128424e8602a1ff1a6405650fd993e0914648507f8caa))) (q (q (ReplayFast.packedGroup 6 0xd240a68c3d0486419c62042cb8152409c12f826e84ab02a412a904b204e09bc0544255829a313461e8433029a313403b80a900aa195c056869d108a30fc38b825f0d9242dc1a641478152053430d860f0cae095c1a4834d06b20c5c17240a98caa194c0a386b1029a051c6158c45181e049412a8bff20be057403b82cb18f23244421859501521274872817b198a128622890de893b10c421d84a1197d0b2e03b814d028e30ac6228c0f024a41040b1825517fe417c2e386870e361a3c82c8bf70832021a0a3c255029a19540a3851510861ba42cb86530caa3f6c03e83e7029a015432c865b0cae0f6c80e82cb18923084065816100ea00b420984110862112420a80ad0bea127434c85e522421c645ae87010a0e11a2374c44b21bd145632a8147029a14542cbd04916d9145612a8cbb0ca619540a38fdb07ce05341ed82cb189231fc06590270b2d13a624f8a64858b194c32a8fdb029a112c884802d06ee404462383d71891051e0a6815d028e21148139083028e211432a825517fe409c28a8055058a30cc60a8c97006a049403a903b015a10c480f852119b10b160a388450caa09545ff90270a2a015403b82c5015a10c421e843f20550b160a6815d058a015434c87190d0a13a42ca8c93180d13a634c87190d0a01546498c1a858b3f5c61c41478dd2437c3748c510dd2195429082550dd20b148138bff197601542748c7121c6308c6018c8700ea04940a3906089d3095437483db058a01ec8138bff0caa195c0b0801f005a32ec274859707a232340cf807500aa159487a8c09087a1b3461b8c190e120b24092907c8b2f30bc62b8c1089d3301c62b8c24858b32ec0a68655189a30f4290814d187e067c0ae859700ee310406580550caa194c32b8b6d189e41fc81780ad21ea1a742ec87170bc61b24811902d042a18d41628a9b09d2180a646cc33182a315e1648125207131460a686550a422db25ffd05920ad1ba612a814d00aa10c4228844f019a2db4374902710860f6c6688c2f182201dc01a812520c1210e64f90fd19191ba60a6840f889e0f6c6244255829a057432a865318ae0954054840f0b2a1ac66618fdb1991103e648825598ae195432d865310861ac412a8c51108a01f420784130dd2433a358c843029a1954329865707b61ac403e8fdb0826312401681608d630f6c62b90f91086195430d860f108a409c62882e90a42195432b807b02c20374813814d02ba01545b68bff19ae30846418c33182a067c16481251482043c10a86b112fe1c4413e86cb14fe17140ef4cd78caa195c03d816101ba409c0a6815d00aa01dc21f859518e2301c61281250592043c35887110d3e02b40628ca5a0b22fc25ffc14d16da195432b807b02c2037481380551936337c80c8075203e1ac4388869f015a03145ff4c518caa195c6524845829a15da421c1f7029a0f6c4228b6d18ae43e44214845829a057466b9085089232542ca8cd09087033421880b900aa1954329865718a2409c0b080dd10860f9c7ed8c2118fe30bc6088075059204948324843886205340ae8055108a01d4056869d0e2e1abc80c8595190630cc4218c14a033015461c8c1b1086322a422c43100aa019464b8c71184a01dc16480ad20e62112628c14d02ba19543298c4918a23f6c80c508382f230e46198fd78b2a3092421c2c910852ffe82c8bfe998f326c2b38c7097cf195432d807b00f201f45f3842b2236313262bc259029a195432b8c57188a01ec0b0801f21e6113c6644ca580f6058400f90f298af0334667814d08a22db4227843118ae092c03a8055015a1a6438c868507b6053402a8c49204e30bc6088c93806a31ae092806898af333c2278c6a96db05e40be8c37204e313a0a6c0cd02992b6602a8fd69533058c0c846fba1ba43b224ec6550ca6420a0a6c14d086a10e421990fb1546407218cc31b059228ea165c6550ca6421a0a6c319029a002418c86590cb605342fa82cb218a44840a690e100e6015416583db0632196432d85f5218a2a640ba80ad0d361c6c37d86d30d6e050c32a865709392a6632a8653015232fc64885e51fb62db224ed01d1936434424e8a9908be0fba0a6c3db0cae053412f834d15b2437c169911895b30c6462e8ad918ae331a56cc65704be0d34161807300aa11442278c7f19aa090c0bb80ad15b2325262ecca5089e1284663911f191905361ed82cb0caa195c0a690df089e43ba0a6c3db218a195488a911d07b6431488a82cb00e6015432a8653192632fc63c8fdb0486330c64880ad033e1a6c87a871b0bc2176435b86fb016e02cc2f19023043e088c1108bf718ba012c04f809b082a058c1f982150299324e16586550cae442c1ed90c5222a3254031856f07c20f2c1ba8c92a22b0b2c03980550ca602fc228844f222a31fc65f824f015a1a6434e87190e2e1b6c36491230aca176c2f1827521ba0b0c8168c94a24731fc02a8c091929431618c82cb218944862f2912096db330c2ca8b6ca18b195432b90c51535448632a8b72a23f0924639511d8a42445288dc4190fe10c668228318a233113c65951178caa195c54d50efa1de32fa88ac17502ee331218cc319191e32b416591118caa195c885431983e6411418c510d800a01a25b4cb6901590fd6124902c86330fd418c86550a421134664c3db197d2fe638d86fa87eb) (ReplayFast.packedGroup 6 0xc5e37d80a90cb62efc5ec8bb505920fa42158a4c84cb0fa45264217859231da037c0a900de085c5db81f91885095614b8602842f01bc054821700de07f4132831b04aa01bc0548317081e10fc0f68bc8887f02a45e286550cb6195c5dd82370b2d103e05484a11f690c5e0548bc517b2196432d8be50bea0c5a132d05d00dd095603781f5015207cc5e44217979a07e46564147986a0872037c06f188602a41078bb680df01bc0a3414d8152181a0a3c0a90da101be0398147015205d465d814d042e2f646418ca719b6016421c80cf0bca02b434c87190db6095428a80d700ba01ba12acbeb194d085e0a681470cb2196c32a82170bea141465d817500e6186c307825504ca10fc2c982e1081e1a747dd8c7707d2016406785e506321a6438c87011f86148c293851d07b21134659469d8bca2b7a2c9c147029a09540548593177e017406b813b00df0644848806e8b27051c0a682170cb2196c2fa825504ca10fc10780a90c36183c2f2859301a61a741748bb5059229fa34ec0a9210a04cc5ea81990a520f645ee45938152196c5d7842b08322c4221fc69d1939099634f8cbc84ab196465d817500e60d3c1b48255087e1a7410780a9177e033c02c8264862f02a4329865717820c6c2ca8aa884ab0d3c0548be51956080c21980cf18de164c1108c9a842f02a418b81470d62095410b8c8684ab13b4888825518e11ac60548bc11f6a444234fc0a9041e2f9234ec0a9041e2f1212ac14d028e1a7410b82548d3b02a410b8bc08b2f08844c1459399160164812457780b2076a18bcbd9041e32da0a6c147029a325c18d831701522f6402284e90a2b04ec65b44e981ae127602e806e8827033c21b80ac862f325c653865b0cae08e45fd8223130d09be34f80ac829b051c32a865b062e104c638831b029a114428e849d04de08dc1018c76893b31cc638865b0cae08e42158bef0832088c4c0414d98e20c6c0a68c868827051c18b8aa3042d0c6621990a284df011406b805d212e060c037421780b232ec0ba826f06320c6c0cf814d0866035c0398ca9019e02b434d871b0d6e1b4c10b821f212e058c60c80e102910c6664c84ed041e103a137c65b047210ac137831b0632196c11c86550cae2fcc5fe84ed130619fc101840f8c36183c32c82e106d21bea18cc6550cae10644c08a87044613b4654426f8caa2fc464c84ed04dd0c5e65d817500e602a45df8bc1178a016406784330636067c056869b0e361adc3698217043e088c1108baf177601e402580d31762026c070816302910b4e2388faa859711b430142c580264414348426f88322bca0b0d09b0111051e054814702c215dc13780ab0c36183c174865706360b146418c3305922902162c61b0c1e0ba418d820d0152194c32b8bbf176a43dc5f2426f82c215dc30d860f028e0ba432a8c9118e23094164826f0766403432a910114d109be30b860f192a15e46638a7882c3186c307814705d202a432d825902c205746228c4d176e30f460e805d01b20b24162844f018201e41378be6858b30f460e82c905a631242748c4e82c3051c0b082cb00c60ecc227908504b2186c30782e90caa196c16280d9018201e421583171986440c88d8bf6862f1954329865706361ed43e987d70f9e441c1f482c919050b2e30d860f05d20b4c16282cb041232b2165c2d30cae0c6c88b91070596320c6688cd90592127c51c42cb8cb6194c32b910709da321c66a82c9147a28e41f4849b146e337421580451f810b1630d860f05d202a432a8657177e2ed45e68fb50631058612c861b0c1e0ba405486550cb6194c5e08c91192e31c4612805d01b20b240b0844f018201e43e387bf04df10ac1f487b682c3309432a82d3192a326424f84ed14bd051e0a381610aee083412ac0a90caa185c30786530cae2efc5e68bd917ca0c6c2ca8a971f6a42142bc859317a9058666780a902c209545db416188a202a4137816104aa2f82137c0a904aa2f620b0c14702c20956098805f0c36183c08f820905c1058627680a90caa195c8858bcc829b13b488b414781522f041048c8e815708345e640a98152411416280a9028e1a7405580a90a2a1b840a3807b04b60184820865706920d340c280c108a20b6412a8c2702f632a20a3c0a90156195c12d834d05b2095483784a1108902ae05486550ca6195c165807d0156409c0b0802d082602fc13740ab829a30fc0a3814d188230f416580a90012095405280ab0152194c32b825f08960d241a685dd069e0b0c2f18ad885970c5c0a380a90596002218bc147029a30f4620814d04aa029405580a90ca6195c4228c3f04be0d241a6834f05862b642f1840f0bb90b4e2288cce84ab02a412a82d30a2a1ba437042d384aa051c162c0a9058a002212ac0a904aa0c5c8228bfe84ab02a412a82d3093a145437085970d3b406c163459781520f6c62e449d8152053461f824121190b4e05482550cae096c1a4806100aa195424e807b2082058406e8185018210c416980ad00ea01dc64b42d38152195c12d834d05a60b0c02a869d0e2e1abc2cb90c3021d165e054865704b60d34169814d1505145682280a8893b02a412a865704b60d34169814d18850956054861b0c1e095418b902717fe42ec86b835905c90c5e06580a9029a423212ac0a904aa08fc18b902704dd0c5e32b80a9047e)) (q (ReplayFast.packedGroup 6 0x387c2e3c0cb0b8d1bfe1b286630b760bfc0ea46fb833e016403a86d50da61c5c38d867b0d921a6c0098c09015a0ee42b2843107963aba375c0d300f20c6c1328163013a026c0c981910b7e19bc331862b0c52182460985a92102277a374c1db023e1b960998ef0823f017c08f43c981a601e404e83c901351b8602f813102311b3603980dd0292059470b46b98d72076a362c5bf046d1aee10c86d30db21c6c38486dd0d2a09b4042834f15311ae602f8131023d099603a8175063609940a443d1a0ee1b4a0edc1db07a21ac235aced704063d32358c20f1e990f461e88e9b1dd23c3c72f807302ea0c6c127819f05920fac10e46a19d82080c7894457818e01640cd8227007a076436686c50e121c6435086950db602b4044845704e10f460ef83d10d33083c78943d1848a0f4472282c9033e01d402c902d0d921c5c36a82190442104e74582031d450f460cf8075048a0c6c10e86d50e2e1b2402c8245205a083c0fc431782ea016416490be83bf083c77841db83be0c5c77e8f3b1d563c6c6af8e710d32104c0ed8e28879316fc7d941db81c6032c0cf80730486016401a85c70d0a1c6433986c5215e004c0ed843106d60f0c7bd806300b20f241e886850aca1c6483543c980d200e41e48f748827104c34cc1251c51104e07181730196067c03982430826086436a87170d12171c714441381a6032c0398079043e088476b8e290096171c04d868502c61c6435a814a862f077c2098ee91dc634d47488e5100ea0c6c0ba80e30d32053c18b81488d5f081475c431782c6015403a824501a61aac36a87170d5e0c5c78586b11f2e044218bc6d30e361a6c18b46ab80ea01e410e821b033a087c84f8eb88d33032c18d8075048a1ae435d87170e221a2436b821d000a01546358e068a2b038c0ba80cb00aa0c6c03a82450a2a053c0a481630d323c2c35580d30d611aae0ba80cb00aa0c6c12290bf0d561c64342805500ea41f438486d9221a0872358c1230252085c78446998d32045435984a106751a6628690db0675145602a86b90e2e1abc85f81251c0d104e02c824f0a2a0b247228e5f1a263954039817501960c6c0cf821d0daa1b4c36c87170e361c24344869b0d7a02b4218869909ce104c74280cb0a3a14a46f38e830256171a34cc073029e03846f34515849e145468f8e9b1c8a032c0bc90390cff04946f84515849e0164039851502ea093c7878e551a7e032c81c8593824a383a194c52d0cc5085e294819283bf0ca40ef82171dd23b8c69a8e911b66091403a831b019600cc111821b0db21c2434a808502ca381a18bc055048a104a10bc2c90b2639120efc329062e0ca410b807302ea077c7748ee31b66091418d822304360fae369871b0dca0cea0efc17500e6016412783eb1a8e3c3c72f8dbd0636067c07180c50066087436a86d30e2e1c6c33d86c90d36004c0ef80ad06d60f0c2b284311e82181e03183d087d7093c02c807307d6145618d819f043a1b5438b86c920590fae127817500e6139c72a8d3f019640e40948f2507d63c9c0658175049e016403987cd086e13bc5b4849f0aca3c8c1f083cd06ea3c821f5c5290d621462194cefd1e763aac78d8d5f1ce2373402c824300e6067c06581730446145410c42178cfe085c18bce911d3636a474c8059049e01c41119094842f19fc1f5807302ea181c0ba8073049e085c7878e5f0636067c071814f04cb165c10e4217849e05d40398217069e0c5c06582650d3240e409481251e4a0ca435886b68da3193c27146b78a52147a358c059086211342288b691e46159c794469f9fa6147a194c32909fe28ec17f827313a90c5e0ba80731a7e344c18d90eb01c6432c0a74217862e085a34ec0b50a3d0c5e127805902ea01cc34c80e3062e34fc6dc80cb207200cc09181291e4a14a40ca816302961adc35a871b0e321a6c34680ad08aa021a18bc24f00b205d4039831b062d1a66127805900e639546cd831b205a088c854821a8d1f16cc11c467f8cfe3a441648e448cff01cc0ba85930c0f3ba47718e511b66091418d80e30446053c10d8597a1661aea2c9c17500e6016412782c91cbe344c72a8d9b01960c6c0cf8223043a1456369871b0d361b74056845b04e10fae7518f4d03f20fac77844a18e121baa132c24f00b205d4875826520590fae127805902ea01cc7898e670636038c18bd02d029e432436642658d921c5c373421789fe29a20fccef103eb0b2473341ef82f240e20aec6ed0dfd02ae38c86b480df07e465b806f03f232b2037c06f20b201dc0a1861b0c1e409c0fc82e302ba1964055836903ea1bec1f583e9042e210c614805702f209940f7867f18b630345fa8041018e0582132c0ab03f2327210bc06f0286186c307902703f20b8c0ae865901560da482c865b042e10ac13241f9815601bc81380a9062e2f646618ca7186607e41018cbb00ae320c63282c90336076436687090d2a41648208bfb02c610fe03880c7044e00f40424317841e0c5a18cc01320e21b3218bc0a9179a07d603b904102c6416481380a9178a2ed43878baf1762091402b8179007607cc042868f0e361a6c18c41f38152088c5e040ab815202ac0f981f5179102ae03790270152186c30782e9015641640a1815d204e0c5c106840e862f0d8c104831684cb099437d4217842e30a2207c0a91791) (q (ReplayFast.packedGroup 6 0x1ba20efc1df1de1086e12f834a83bf077c69a80cb00260d6c10d8e071d72012c1ad80d31906320407080350a2a048c099813f00d23944784868502e6104c83181630222026c0cb849904663c2c29586628a2b0d6c069819102c6104c08f8e50882700d40708173024a01a4342868720c6404c0878101076b0a54159421b8196090401b8221033a086436a867d0d8601a40da812305620c4c703864f02563c22056c1b50d861b52009c06f015a086c0098e9b1e1e3cec0cf824b06360b0c20942e782ca1a6208ac243020b031c01e82270e29004e03780ad04360b9c74c83b51b72004c78d82c3022a041469f43bba042171a082c033018e05d4039824300b204143639033216230ec1dd8455010d04160ba8243058607640ee800d03360eec7078033018e01cc12180590d62431c84790b12026413c33e80870292052c034812b18c604142378457872212121ddc1651c1d045635080c7048600f40cd822703b21b1c82990b10db602141368163069e3f1a009cf1b05be395416180c7048605d403980e308ae34fc01986e500b2076436590331f9e30ec08a843100260eec1b586aa88af090c10184571d810b9e10d819f04860ed403780ad05860b9c6d4822304321b541f5caa507e90b9e0cf824305ce087410c831b044637321dac21b00de02b4161851507d6086c03780ad0cfe3a641da8d3e8dcb066c1028ec0876b3c6c0ba80730586383c07083b503363b041028f128d6310c42b283bd079e3c8a1dace0f006a032c121805903b21b1c8198c3b086219dc1b583b50d573f44791467f84360fac03780ad033e01d41218059058601bc069867f1abe3aac66080cb07ea1b1c8198aa5214e1a2c10c821f04423b5c714804b01c200d42e3809f0cee048c092812b1ce23d347c186ab211e05dc3588f848d570dac21883b51fa23dea33fc2c300de19fc069819f00ea090c02c83f50d8e40cc8298aa5214e1a2c36d821d04320c6c10f82211a3e312c74580cb1be2012c2e3809f024604ac7518eb10d56423c0be8eb30d63046c294802b0dfe0662355c0d308b609d41a781990a5210dc759467f833e090c1fa86c72066429c10e831b1a3e391406581790cfe41f234cc0e104c90fae10d806f015a0b0c1f585159e763a6c787824b0636067c209c21d05cf1b5455281d885bf0b7c30a82e687d71a6410d824300de02b4161819f07ea1b1c853821d04320884358831b0825086e03780ad05863a4477e8ee31dd20c6c12581750a2a36cc11183eb0435145677e8ee31dd201bc05682c303be34d474885151ca21b947038e91063605d438b80d304960644355834f0dae436419c47179d22038428a8e51019601540ba824b063601cc0b18149209e431c08d8431005a3f441ed8f02866f090419b471580e241ea0b0c07102c11c4e02c902e8e2301645b4470f84862b62132c24b04c913be12784ee89d701c4275470b849242b2034c05500d10526039814883b301640ec408980e20222045c0710115086603a8218829701cc0a5414f80e6053a042c07101090fc603b83f0878b016c1e241dd80b2077208ac0570229044602b81108227015c089410f80ae043a1f7c07707dd0fce03b83f2810f01c4043421d80ea087210dc075043519ee38b867a8d871c5c36146a98e2e1aa2384c71921fd19ce38c86728df31c6437c46ed8dda1c52383c6ed0e151c1637687048e031c2438946c18e221c1a33bc71b0ced1a0638d86c080271a04009467b8cf6004a33bc677002519ce33980128df70c6c0ba824b06710fd602c83f48dd3038c02b9050881701f420540a380f2028a04fc079013d0afe31582be881b01f4206441180fa10422d2c6530b4907a603081e8892318a424844fd8caa13f22d4c6530b5113fe32a84fe8a03195428044fb8caa13ea090c05f0241027603c809c813701e404d40a180f202822b1c6270ac512563148494891f18a424744938c52124a2d3c6530b4d16ae32985aa8b47194c2d142bd8c560af2160c62b05810aee31582ba8ca31894328432d8cae0cb2193c657064d1b6603d8fa282b701ec0ad415980f605620afc07b02bd140e32a8502879b018c1e643cf80c60f3a33ac0a90ce91b4e1be8fca8d9b01247e046c981522f7235cc0a917a91a6e0548bd08d1302a45e243cb81522ed20edc0a9175d04660548bcc815b076c0568118866f3f5410c4119823e04cc7a640f18b76198a056c1db0d721ba40568e9b1dd23c3c6de807302ea093c18d819f043a1b6438486bd0d9a3cbc02f8133023102b6387824500be01d40568df11d22347c6d4803500b2067c065822304321b5436986d90e2e1c6c38486890d921b7434a85c7205a09b4042812301e20cdc08c802d0df502b603a824500be05d418d87cf033e087436a8717015a046409181330e0102b612280750636067c10e86d30e361a6c36a87170d9219ec02c8175005a037413287d3019602b460484310aca1f5c0b2803500260f0c1e58dd48faf15942188d8d0066004c1e183cb1c651f4e67f816519e11f3e03a8db31c0e088c07081650436165c0a446e983b61ba474d8ee91e1e093c0cf8f2f00be04cc08c801901ba039c19686ea8dd3076c374870e8f9b1524018411d80be0472387c11f02663c4a374c075048a1ae40ed86e9033e047c09181330e021c5c36a821d06363a8a380c6891aa6) (ReplayFast.packedGroup 6 0x3047f4873496db09240cf9055043e086436a907505023f1c1048f4d062e399a5b4c17502e639c20a3c163028e2a1a56fd075062d051e124819f00b2004c12c807515be2da46af81471aed2da613c905495bf01d46e68ddb028f0c6c0ba8439028d2b662998556955303140198068954716dc331400395461a140348003000a0992551c31b049602ac6168a97001a087254cc35d04ae297a54bc31b02ea0522543cef11507082c0094a5f869229061a58a3d854a0caa51dc5df0bba17462a185a88317174406040138026062c7974a3985860fd20c5c01303163c4a4c0c379075921de22686068d43097c7e2467f889a0f3a1ddc53d0b51077e2d685a88317004c0c58ea282030dd42268fd08027004c1dd81df02023ba22c9c2250d4104067878e9b1b7a083c6a38e170202048c092908b1cbd04060b280e1006603140cf824900d21a143438c2d2026086410e82250201080e20d808683bf077c12183bb0026164c74c8da9033e088c063821921a61a5410189811a3d080e1018fbf1d16058c350459383be0eec009818b1b72083c69f867f0246164c8458e548d5716ec215467f841e34fc06382430cfe275472a467f806601a4342835b00e601640b984130e120b0c21c821b1e51077e74881df1dc50eee009820f07763ba46a38e9b1e1e275472f8e17024a00d4039817306b6034c03c80cd04920164034868510ee1c2405d86aa8777083c009867f1dc634fc1dd8e0e8b2f02cc1a443bb81963a64039824300b201e4069859713aa39540b9812507752756099908a8b2f165c21a80631e45260e11986628cff034c33f471786ea3f42357c02f075519fe4ea81230e2e067c120820f0316347c3578133027e3a2c6f88e450cfe012c01a85c701be087c3428687013630b48098163130528de32784e093ab1c5c0cf8241041e004c0c58d1f06b606440b18df1211600d4722812501be1abc4ea85c693bf044483186a48e2f077c74846ab886210e4060825f1e8d165e21884390182097c79443c984be177a19bc431086a10e46b68d7700c61c6a0c5c3370e2e077c1208013079202cc2cb812303161aaa2cbc597033e090451b8dc50446277c6168218946f067c120835b10ee277c6c681252116366a4efc68d0196088c4c0c4eb08be1c622cbc0cb033e09042cb824106b61aae43b86850d5521de0cf9053185a1aee0ec821d05860c541a246ab8196171c03480331b19165e6e2822300661aaa1e4c3370e2e077c2cb81230792048c065819f00b2090403a8133027e19fc1118d8d1b36376407080350b8e05cc342870920c6414c33984310222212c1b5849b0aca181c6ea467f833e090410c86d50cfa19fa2cbc1df033e1c5c00986bb066e165c6e246bb8196090403a822300661aea2cbc35b02e206421e4c19f0482371470f82230b8e401410c436d8292165c10e43378e2e077c009836d0792048c06980cb0152067c1978e1f024a04ac7338cb51ece21dc7668337033214b4331869907c23d5a19bc04b01a601d41a78361066e198c10f809f0b761f3c08d489d834607521e4c12301a60d6c0cc83c921162604025889c9303034c0548125025630c4741852d0cc61a641f08e78913b034c0548c131bce04a471c852d0cc6227460980a9025238e42968663084a0f8471743c98246032c1e480e1006a04944c082212116392a4c0c19f00b2090403a870b04321c6436a8aa50cf6076429d83b90c6a17942b443c98196067c6ff82210e161c642b285e507c20f6c71d8e2f1c66113c7d7436d879226041b6804b0d5e034c0cf82411c3e03842e380350d0a1a1c61690130432087410f809b02c604024c0c36d00960d6c099813f130240cc345867e93031abc06980cb033e0164120807503b20b0c33f86850d0e30b48098219043a087c18a809b068a058c12f898101c200d408049819bce38ec0b984390e1119fe2e38a3886db1abc76686af01a6032c0cf8059048201d40998a37130237fc7258163043e03842e3803502e6026c34286730e120074026905308623b6c425836d0aca181c76e43c98cfe28ec02586af0152067c1208cb50792387c0b189de947719fc76686af8196090411086ae8cff034c0cf824106b606440b18a370cfe1a148298c2d03b208741618315068d19fe069867f033202a42e38c130cc614b451cc3e51c7128de0cf8241130208846ff89df81c2171c01a89d58d0a1a1c616901313070874080cc6302012606065819f04821abc10c8dff0daa19f42e3489d8466027a43bc3530a2921160698123008a127238bc0cf0e2d210e10d85a68e33090484482188e2f077c00987171aa61c6411082051a511f5e2d886628e330d6c0cf824104321b5455281d90586429c36e8271043617946bb47178e2e088410787188f9f00ac07382bd03a91ba61fa903d0dd11c6e12f80c08e2f004c38b81de8e33081c7664717833e01d419b8715865e0d4a372c56107591b2e33e80688d630dd41d646af833a00dc355c219200a01a2350c03d033a021485282188a2b01d4110819d066d077e00981df1de20cbc6d986af018e088c03a819d06a60cda0efc1df00261454778437986f60de43114699809608cc212809e8cff012c119867f013e16c443b8267113919fe0258233013e16dc2d888e88a2b0b0c16a8e511c0e083c69a80cb024a00d4209c069206e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4215481f816e01f41a6806e9017130437a47a387d216623b2c07d00f6319239fc80b06b6378a397c7650f461cbc07f873e8f4703e407b87a28ecb1ca43ac80fb0ec9202e6ef831b1bb91dc623684b1090d1d363ec8c5d18e21dc40a288290f960a6c03e807b09fe140440f850508d611d440584a50e9a0c043d880ff0569129631b810d09621292638c07900f605c2635c46f098603ec2434c5d85fe1ec46358c5d0f220d8c03e807900f631bc0d8883d0432213c10a8da1044e3a4a637c07900f6367474382231d1131ae17f87b1035a318a632c4750a01317603c83630469316e2dc823898af0854191432185360c82628c5350aa9313e3158662864305141904c4d804a0482625c4c11f413126260846f090d311e7108ea502ca371a622d037021d310e026809e863f085418f4c41849e05f48474c3f833606d261ec41f0cc530e61f08f58986f0f8470d4c35889e0f3a619c36306b63ce2023c047093930c61ca8558985f11bc2794c2d8a6a155a615c07b0655309e1338350984b16ac2d8840a802716540094c23806610640434c2187ca0f8473d4c1d82e6038c0a44c1b8d961a4260cd0c1010930562d885a49827032c0344c1180ae43c2607c173029243540884c09833a089485a4c078a8a18f43114c03816a02cc2ee4bff812208e21e8c24104da0f4485a4bfd8bca09d25fdc0e502412f462238bd097ef18ec178865097eb0cbc1934bf3867a2fc6152832697df11b4255848697d714cc2aa4be7860e0af25f2c30105792f86334866286130c2415e4bdd8b5a198a5ecc4510bbd2f56334830f0ca12f461be8606979b19543314bc98cca198a5e2c07100ea0ec60d8822a874f0e9c00e83b09783187c2b14bbf88ea12425ddc38908392ede14f832a976b11d42494bb1853e0afa5b6c099085d2da618082c095bf0e7c2494a99839a0b02543c66f0a5d2a0e335866294730e7c2b149d58a7a168a425c15509f91f4e03980770a751f3630083228e3319b433146f5890e1bc62fc86408dd70e242a946e988ea13ea145c27d05151b860c380c08453099c11446d781fe05aa36ac4af0c811aee31786408d6b18a4331467980ee01d42c9467385020da22f5c07300e205a22c9c5350b3914ee23784f48017016437a86f12066423c005857688e701e488943c3809a02721dec5130cf233321ddc5430b450e36098811a86e717bc148436d81d60a7c0ac435982f20b2408743398ac20eaa10cc5af0775004e110819d0e31000e009800304310c5e2a587cc83eb139c28c40ab89ce1482001c0130156004c0018a8703ea0c5a19bc54d0c450b9e2f58290843b0874092812b1d0508766f381291c7107d654c820b033e3d3417381230152082c7a681f5033e036c0c88163176107d60cf82490636087436b90d902ea0d3c19c8fe9058607d470f811d01c20064375431780260c5c1058d52862f0834009426587020dfc31140038026000c10cc20b1e2507e616480df07ea40f4087403983f23d32001c003019a00e2104c3670cc5029e00c811a8073004c132801315322a1c00980030186029c01c8bb5150e067c00980030186029c01c8209177500e601c8d5302c62db410c8fc7062e0d646e64219833e0cdc6e29055043e086436a8f4d15be399a01cc1630072082419bcd5f1a260b24374400380062a0c789431d8336439c81a81d8828f0a7415d400380262a640014107887210d47b58f5f0ade181a001c003002602ae1058ea280730d8c09981908007051c5438013066e041c00181750492067c7148035063a01a2001ca87028e09240cf807500b2000c01c821d0636373401980690d0a1a1c82987092162404c4258e2901560dca01cc24900ea016436a90a70cfa2a948638069109610c401c8033077a15946e98faf1ba9000e0098a87028e0cdc0018f4d0006041c1c6836c878316c42d4438d8492067c873831d8d0a414c61683f51096087431a831d059d000e124819f00ea016418d8003043a058c36a90a7045e19f455290c721ce01a4425843100720ef42b28edb1f5e3b721b9c0e102ca19cc0a58087020614ec1e18473071a0dca1acc19f05cf37141738e1e866f09240cf83591ce20c6c001821d02c61b5433e90e700d2392c019833686b309245b4903905923d34071835906db07fc76b4359849240e4164819f00ea016401b90e70d0a418c82987090ce60444425843106d60f042b286071ef50cde1178d9a828f2a1c009814704ca036c10683371a2627546a943379aa60cdc3e9836c866f0d640b982570b2601e419b45938492067c03a8059211e30ec55290d30d750db61ae82570492067c0b980e306da0c541a282c30dd1051e00980db0026051c132cd1f04123a8a0a3ca870026051c0cf8b6d04ca357c1738cfe84cb09242c986b50492067c18d8265043a037436a8aa5176e28e43704b6d80fe058c0b287d316da09240cf831b043a1b545528bb71f8e0d8c70f4bb7841207e41fa4147828e2a1c0cf8bb71777357c13280e119fd2ede0098209028e2a1c5dacf4d033e2ec613280e11c3d2db61048f4c862f0a0482a4147828e058c5438249033e01d402c8b6d1abe33c418d817500f2087436a90a720ea431c18b84311a262ebe02f80c096db2a1c124819f00ea0164009805d16da373418d8175043a1b548539075218e0c5c2188d9b0262) (ReplayFast.packedGroup 6 0x12123fac7eb077e1fd262dc1b10ab1313601180150b6e15741d54c058b6e16b4206472180ba01c403b872119d610846a94bc18e463042500c251048635642f78d408f93214c6a847c18f921f0249bc0b102460662482c2950ec122161ca848a90c70f8473b480380c6200c1ed83e11c59200e031805d19fa0f4c67d47c79006193c05e851f0f8e01741ed8d568f93118c3e4485387b60f847aa4837804600542ae83ac905f16f4331481f81f6122a401c80310271fa4406c06300ba35e4403c3db1f19200e3a383110fd20f643e347f980c6018402e83d907ca34ca3f9c4bf095a20523f8c0b103311d1e3a384bb099a20523a3c74709661d023f7c06300be01746bc8d17093635c23f4c0bd0a3d1f762d7840c8fab0c340cc47cb9aae39ac0928e228f8f018c7b146a782061a9c03447c597820aea005c24300151f0e12187128f7f04dc08d47bd84a215da3dcc04501a212723dbc01d004600a40178f9f091d1ed60d286068f53113c303479f84b6443a3ccc42106ee102a3cac0db06ba065c0c885290281053e276814e8f0f015c0bd8c3a8ddb03a409045c98ace01dc2ca819f0e2615dc38586cf04d21bb42e447858f0a1e1c43180fb126d1e1e07b80ff11691e16442890501f228023c1c14509e51dfe32b86628ef718ec17d86508ef30e543bbc5350aa50bbe1778ff68edf0e4c2a947658aaa1d6e2fb86428e9f14cc2a9473b85460afa2ccc5c50a721662399c5bf013208e22e8c07d0ba11cb67708ef10b2a3bda394c1ed00f20a040e282348a07071416044a58cd2135c32841ed83da1f7222bc5070e6507b639684570e521e540c4877703da19bc2818c4d094a139c0a2873b0ca21d3c3ad821510a51d6e03d8e948e7701ec03c8da50106134c26c85291d4e1d6c35587f90fde1cec10a810d1c791d6e0578017093a01f4014807b0b1e08643a98003075a1fbc39d810d0eb512960f684a48e9f02e405b807d0c2218e43a644a58cde1d94416807d00f613fc2808825101a14142358613094a194426c874e8ecb1d94416476d81f21dc2394c72910b9115e394845710b91d8631a85390c051d761138db688af115c412475b80f201ec3ae87f109da34141f08e4088af115c282875b00fa01ec27f475d8832105c6cb445788ae1cb40f68c4d017202dc1a6851f030201ec7538f5106361d3c0868e5888af07b405c807b08ae14643ad8ea7105a05143bb475b905a141c41b4733821a39aa281c0b7004e16140f4445783da01f403d87650a0613fc280850508d6188433486510d56115c403845d0fd1115e355873308ad1aae03e80790052005c3ad807d00f21aaa22bc4a908ae1d747fc882e8ebb01f403c8029002e15f43adc3ad0851115e22b87f28a0702e403e807b0c26147c281473388da12ac5f78485057a1ccc07f83910ec11cce1c8879e8e5b01f403d872d0f861ccc3df87650f721ef43ac850509fd1d6625585268e671f0c3ac875b0f7a06042838ff50e651d660a287590f851cb639487cb03da207c396866903121d6c0a286250eba1dea396c66903da02e403e807b0f7e13fc28086130d6e1942394c1ed103e1cb43948c710e7e1d6c3e1876d0f721ef436ac62f0da91db633786290eca1efc0a2875d80f201ec74a8da5042a020c3e387d70f6d1d4e03e821900f200a400b85b10eb91d161cb85528e531d143a9872903021d143bb476b87d23e62394cc711f5a1ca23a9cc710eb51d163a287530f721d943df81450eb342f43de47538e8a1d4c7d084b510051d4e3b286310ea605143ac47538eca18c43a987598c8a204a3a9d0bd10491d362d485ab0b5a177a3a2c4c11f421304320862f0f791cb63bd872d0ed61dfa396c77b03da31343a287650f0a01ec396874d0ea605143b68e3e8e9b06247d687868e8b18c43208745031a1e1a3a2c4b50f0507b6626830d0e9a07b43a287590ef60bfc3bc830b0e5a0a6c3b7877f0f2f03ec15a476f80f201ec0b887650f0a0bfc3bc830b0e5a01ec3a980f7028a37743b6c10d0f051dae3188641095e1e0a3b4c5b710511d761d6842c8eb30a0403c8235035a0bfc321863118c61e5a3a2c30d0e9a1ed439fc6310c851cd603c828918b51bfe14a86fe86470a5415a41ed861a1d340f687b506160bfc39a8799052a0c8c3ae86ff81ee0ad2191c73503123eb43ea41ed98e20bfc185821f061a1d3440f8c4d00fa01e400b802700f60d8c1ad83230e7e08543ac874518fe31943978c6f0c5207b40ea86ff18f2086404187f88e8b01e40a2831b0e8a361c1118e128eb3085410f807d00f2005c01387970e661f1c07b821918fe07543e2831b0362317239fc35b06c6005c10f8079004e1cfc3cb873301ee30146c08e090106089c3db86ff1be51cfe03c807b0eb2051463987451b02089c39f47458e5e1d943a280f70f511cfe39f8e0d1be60b240f68e008eb3368471e8e931d2e0b241138e8d03da3a1a191c75b05361d64191821f00fa005c013821518ca1dbc637821903a91d66394807d0ed212f4086876b042a0c6c3b782190eb11dae057807d00f6395c72a821709fe3964276876a8eb31d6410f8079002e009c0ea876d0362317475e4c818362318a63fc07900f635f411182251bd607fc6f44c799b2a367c1648da698e701e46da81651c11319603c807b044a08846d14c5d9b5a088c762482980fa)) (q (ReplayFast.packedGroup 6 0x31cc02e806300be34441ad8d5d02f2018469983631a8a090c16480a5019e116408484ef00e234740b78cee88b301740318bd30d721164219845b1ada20c46028706829f0174031805f1a22037c00f8d6f014a06242948d710e46327c02e806300be34440bd843700c234cc05d8243019e042416182c906963572052c13f00c2018c02e8d3300be34440588217032235c41b1835b02f635146ae8243019e0b2421b87230211007e02e8063003e120424184c51aca029441b805d00c62f4c35c866306ca3ef4333881c814b007c031805d00be3444093874103061fca00fc05d00c6017c6888127003e1c440528cef029e34740b7815a829f0174031805f1a22049c38880a519de12a406f8bd30d7202f4058801502e60444356904f0e8e027404d85bf0ece1ffc4078495028a1e646b6814f0cc61a946b8474780ba018c02f8d11024e037c0b981110d5a404c82780a519de02f40b181030296010c0208d651a4e1e646b684ed1ae202c434c805d00c62f4c35c80bd0cc61a962958518814b0174031805f1a22037c0528d1d02e6277c3fd40a580760174031805f1a22037c00f815b02c6040c35286a920c61a4408880a5010a321c69e471189522efc3ff41b980ba018c02f8d110e8e06e46b7849907be35c46b2852b0e211fee01d816502051c46031805d17a61ae405e84678cc60b9e64a883683730174031874700be34440308d331aa22f4c35c80bd004600542548833021a042c29685291ae210dc327866305ce16fc2de85b90b660eac2068d651ada06e420b820b0b1a1fec6a2856508ce090c38842e7886e0184031805d1a6602ec0588a37193a090c12782511a8a30cc1738d72993b3274030806300ba34cc029908f154a0fd469e4c9d80c6017403a8d3c946f02ec058806300ba005406480cf19de351404f85b706c60a42419c8330952017403187471aa228dc2698c9c90670174031813f1aa1200e2db8a828fab1874249474780ba018c6a8874700be34443ea813f1add1f5624c84b309721f1c419474780ba018c05887471ade1f54271412f825e200a662c3d319d9323e1e98d429917018c02e8c9b1aa1321e11182251a8a07fc693474984861d2263cc05f00ba0f4c6874749849234e2392c3d31a611c1e5418c8a8d471a140344465844e02220dcc6470e4904be0dc83db025d0ce6323881c825f323c662805d0372119402f8cf7093e12a409f812f0e8106e66628ca9191e12a423280b100c6017401180150d72193c0dc852308c6117409f819906ca321c63c41b980c6017467e8cd50c9e017c6f2817b086e03340308e0500a6008c00a833919a2423c351867d0d862a9438281b90756105423485e30b1a15941028577033637f20dcc54f0ac237f401b819b21ce06e40ec812305620b0c164831306b6389a19cc4e700c6017467e8cd50c9e017c6f2817b086e033435c8ca90a0a014c09f8cd7211e1a8c55287070a221384271848d0a5a13ec61e806300be37940308e05004600543a48339021a37f466cc19b03b1335e0588063002a01c403b80731b1638cc6f7816f0842027266ac06100c63814121820b1c29334605e806300e201dc6c587991c65333e10a8f9a999333e4663c3db1c3933162328cc500ba017c1ed8cc31a1933160318e1c9987127c4104cc1817a02ec0119109205201ba647c063191e0f6c1f28e34991f018c02e8c8f19f932de0318cb719770f6c65d4855833e1c4a404c1b105711f7e3ef84c50b121f923efc7df04ce20223f2c85504ce1f92275c0cb00c6018475b8db1006e089c60d84ea997f0f947a14cbb87ca3d82395c06300be0f9473f416182c21cac0858780996f018c02e8d5107b2355265ac5b90cc532b6030805d048609046954cab8446089c69147e190361f8413387809953008c00a86290c4e0eb2653c4a90d75327e1058d44993b1aec3a54c9b87a6353a64ccd6f19230f847c545fb8bf60ad23fcc06300c21fe4782481587ca3b7a232c4651922018c02e8cfd1c3a0f9471a864f193220cc35d881499333244031805d19fa0f940318e370a5238d264bc6bb0e811d26031805d19fa0f9471a8803004600541d483ab09aa1ce422f85870e9132461ed8c90992b2efc2904c938afe0eb2648c05d1a06324464987c70e8e138c6804c9380ba14a46474c9180ba33e409f8c8f87b23402232c52308c9002e00583c4991b19b43bf4c8b8e3231ce0588c728f1f191c3c74813806641823cac4cb0c8d1b9601180150dc911960318c6f10263874409806318de01746a883e51ec2214c7b1805f1cca0184777845908ba119423187c7024a00d406f8c8b0d0a1a1c34590632162404c34183591e9632346e18c8f0f2a058c081848109b5323e02f80631cca018477780b100a60054796824304e2087c04f809b08423d7c03b870902e605bc7504c8d80ba018c6a8803500be021c27581630f2a3c441118f2c991701740318d51006a017c732812500d1204e63f8c8b027e0f944094c8b98fe0f9463787c700c6017c2718e7f1c6a0494323874a990f189c33185bb0b6a1fea641c55d0cc531e633183ab0b6e31e263fcc6f00ba018c3f48d7089ef13dc28e4b6d8b7e2db263cc64710a91f0e0cd87c298df0f6c1ec87c7017a017428f8c6e98e704fc0cc4c6f9af2355c09f84e2980b02f40118c0498cb0dc41f74c5d88de) (ReplayFast.packedGroup 6 0x20dc62684910f82184c31082e88217010c02e8bdb0d9202f4085836508ce14ba085c01f00ba04bc0218123086a018469b80b100a6008c00a819102c60b3432f820b106e31342ae8d4909220eac12180cf0c16105421287e119e6042c038803b21390b3600f805d17b61b24331852b198635e2021c12f00ba0c7402182cd024a049c6aa42cd8086007c02f805d1a1a0f74734404380ba007c02f804307b63432021c12f063a048c00f805d024a322c021849f1aae14a43e384e28087017418e812f024a2f1c2078061059a010c49b852d0cc613bc10842c5802a320c1d5404380c2017418e812f024a34bc1668d250336010c011801508aa0b141d5855d0671115618e812f059a0624160876701ee1e92162c31d025e049420a872101be048c00f80b100ba014c0c981630672109420f8ceb1aa60324043837105890ce618e812f00ba04945e3840f08a90b3618e84a90dca0b3449b84d306710b3600a8023063a04bc09285610756017422c8ceb0192007c02180611a5e037c1a785c7083e354c1008d3b0e920dc41668d4104461b7413645c780ba0c740978125178e103c7d884558e32018402e831d025e04946978bc7081e017c331836108a91166030805d063a04bc0928d2f178e048c20780b100be1162021c06100ba0c7409781251a5e2f1c091840f0162017c01d8043008233ac6a78d2508b31a64331852d03320d84336845585be353416487c0863b007c097805f00ba06e468680df086a11540bd849f0b8e350418e86a3082a1a1c02e81b9025e017c68680df196e007c21a83d31a9e11540bd849f0b8e350422c86ad202642c40308d2f178e103c05d80b100a61a9c41b86e51a4a066c33b83711aa610841048ceb01920224608821f14020a42353c05d00be343406f80611a5e02c4240810302c61a9c0cb835d05be353416487ba8d4f13543a046a380ba06e4097805f1a1a037c65b801f086a0f4c6a7845502f6127c2e38d4108b21ab48098bc7081e02c4011801507520eac240855d0ac2082469280410206058c7de868b89aa0642343c4590d5a404c0dc805d003e0f4c6a7812f00be343406f807100021c846758415029d171e02e805f1a1a01846978243019e2f0222ac1b900ba007c22a8cb688b306e402e801f196e04bc02f8d0d01be019c22acd570a5231ba18ec04104023492166c06100ba34bc02980a51a7506e61ed801e82eb3dc47b485951e2d019e0bd849f0221007e031801f00ce214c097805f00c6019c732801f024a00d406686a300ce007c097805f00c6399409280df02ea03340dc85291ec605ec21b82cd0a5a32c402e86b9063a3cb41ae84ef0cc50c7603180611dde014c12184548373007c0338063025e017c7328125019a0184777805303723d8c0bd8437063a3cb412185c70d0a115638480751e210c76033801f025e017c0318e65024a037c01a8175019a06e47b1817b086e0b34058835d032e058c18e84810d4d0c760118015075a162426d42cd80be018c73280611dde014c16f8f4b049e0b2438f9064837305d405e86b682eb007c0318cbb00cf007c031820b00ce32fc0338459195204bc00f803500c6017435c8023002a032c395812501be05d43fc82430b8e1a14343868b20a6404c3408683040a20540cd831d0aee0b342b2814f084a06e41d6854f036e198c1b2864d0b0e1f7c32087e48373053c058801509020e7c08181630136087c1368271069e178c0c883110b19053e0588023002a02741d48163029d05d63958125019600d403187f90b8e1a1c8588681040a20540ba83e51bad05d60cd8023002a05d41138415036e153c1d5417580c6022423282231d7d019e22c8ca9025e007c105803500c6017435c805f027e193c1028455024a019c72e8e49037239bc3618d990e8e05d40b780e11c851b0e02f806300c20494727813f006a02c40298071044e116c0b180f7042e30fc74086c3086e310222dc2270336090c0828731069e1a443618aa5187e076415882c3062505d602f806300c2393c121805d0d7232a409f80b100a600543a3816f0e6e390c35e900700e605d4341826f08b610cc1388e7d043e108404f4747816200540c88193013a10947d8473780be018c0b1816f1c862a5c72941b980be018c0308e4f00ba1ae41028e490336090c327813f195202c4011801506b61cdc0c882c302c6076436390b10e6236640dc855d0e7310941d54731844e021222ac01f025e082c0318459040a193c09f84a9006a017c06680690d0a418c22a87311cba037c1ac8c331e7231cc39b852905863d14275c17b021d115603182050c9e082c01a806100be393c77380df00be018c0308e4f019a04fc38e805300d21a1483187471df609140bc870908aa10cc39c84eb08423c0a3a3c05f00c60184727813f06b61cdc63982c30a52043c0bd8f068e6303343a582430b8e1a148319053040a3e84398473781760d6c1a28bb106251cc6031805f0e620c740ec82f31c92003439b835906a51c1e254864688b3007c031812f08b2193c09f8707024a1d2c2548c968e47081415f471184ce0d5a383c06300be218a352c395095a3e2a277c0bb0162008c00a8c4d052216fc2de83aa88b30f9464841b9865231ca0a7c4810205007e031805d025e35440dc801e814b01d40cf8676803f018c02e801f1ade017c68880df029e))) (q (q (ReplayFast.packedGroup 6 0x2f263258662978b3e7c24846e580fa1b940184bc1832e056c05a802d19992c865bf8b511f322d9a582c3a109252af617982de946f132c25c8b44940312d47d0480f96e20f9c40747678ece28ba4efc58b173127568008a2c926f403c0b8484d909a23b205ec02301790056312801490d7098c1ab48638cd614ba426c0fb20d1211e0a1853a90771fcc5d4483987121dda05ec0bd199920de0a290aa906703fc1394831895e2d12410c5070a4d207625789449037130432345fb8bf6190a40acf9916b9203e5c28f9916b11f864b08b390fc22d62406cb7918622c82405c5e51c491ffe61b8cf88ff703fc07d886a8ff30a142fa47f781fe05b23facc391aa91fce3128bc8863b112c18e47ef8c4a2f823f5c5c51665191631786448ad30efc2b447e5872a3f7a3f0c0ff17dd1f7e07f880a8fbb013c21747c781fe0c8a3e0cb9916fe312c53b47bf97522e146258a7c8f7b07442b147bb8952122c24280ff08da25123d7c96301fe2cea3d6c18d09c11eae144831c8f4b12ac5ab479d81fe0ae23c7c1c90ac51e360a181668f130e546164781890e1df630082b48ecf167429a8a248e973e844ed45c9848217223a4c3930e9d1d1e0678bfc83f305e40fc470f81961c3a3a0c5b3046d119601e84648e7300dc61f42038192080a39bc25721e512960718c0e85d310cc174430f861e1292398c0e50f7d1cae17f8a988e4b0a7c19346878b5e27522e3c09d009a171a28cc5b90b5a16dc28c80b50142027c368801d082114662dc85ad0b6e144c20686d1003a028a115c5190b5a1a1c2d7883b09ee16cc3c681b104551c8602581d4845701c403a822b0f191c7e2c186068e3b144c20684750dcb0ddc24946d182aa1b0e27e86a78c420caa33cc07300ea42aa2e3c01d176a104228cc68709ee01c403a8519109a1a9c2da83b11071146627b86870a3201dc03a8583109214e42ce45198a3219e420a85c100ee01d42ce85390b8d19e62de85b90cf220ea353c84d0b721e22351c1b10ec91a1e27b845f0a31176e0aa83448a3314642dd87fc8a3320fc5e285db0b6616fc28c45db8efa16c42ed460b81f61dc22edc6790f11146633c87f689ef146427b45d989a6194228cc51908be1eba2e3c57f1091151e24786130ca113de3ce85bb0b6213da28cc5ad0b6a13de3d686790f5513be61285a4896318841724467853e0cb222cc397185911565f585550a6a2c121e5c39316110b3601982cc86df40f408943638336093c0ec434588ea13f219cc62306f2151c018431d8cda17d2174c36f082e0fba173c56f0f510b360628c1900d10b1622484f684d316c42a483ff0b4506e63358cb482c300d4609414f829e2af42578ace829f12ac25a8ac0825f176405f85da82171a04363405d809a026a029c4b1096e12f459140438092127200fc2950c05002e2b387bc8003007c000800b07b6017c02e83d91a29005633386628017017c02e80010796010c00f80b100c2008c00a805307b62ecc684813f05ce31cc0c9800b069e0d8c0b18d0b040a341c33181150aba1ce467140538952017c02e80010086007c0118015001606e4327820b1a16014c2ae83ab084a16fc1028ce31a0e089c3c7405380be000402e83cb003e002c654832880170f6c63c4001803e0f6c029810b0002010c00f86d10c9e330405e805d00461384314849308ea14a41e984351ad605ec24f812f0652002c2d88371199a359a097c80f07a602f4058805d004600543f5840b1ace10642768cc51a3602960b7809c8017053c02e83290b6e082c2dd85bf1036323c2c687810aca09a400540538216000402186d100a6007c1ed8001008614b429480a5086a32a4030805d0c9e08140978c4d084a107c2ae820b0b1a339c67a8ce519d233c42b2817b0336033c12180770e2504be6608662814b00042968023002a0eac0218cc11952320a029c01f0216000409780df008600ec16286d10046005402983ab0b0e15fc3fa845f10360efc42340538a52032403f843507b6105421585bf00e2018402e8053040a082c0b08d2d1a96351c69c874902f60dc4052416180ba014c6568cab02c10b1616682c5004602f48848001008632a433182e786ca31ca166c0bd0046005420f87dd07550b160008023017a4424654852d187a008c05e910919520b12052c0a5218d053e030805d0e49042e000813f0085000600f83db0002007c24d88208003042c021801f025e01741e984351ad20ce41748455059a037c02e8053021e4194356807100ee00048098cf31aea10840a742cd80ba007c1e98d69063a02f40bd880d05ce0b32174c05d003e010c09780df021610d417480611a6e02ec16182c90696358218ec043003e0ce409780df0216017421a82e9017a02ec0588053032e058c18e84591ac2115427782c3068a0c54233826f1822401c24f87ef183a14640aa8d2089df010c00f805d025e037c085843505d211540588197063a0ce4029906508cf05ec63f433980c2017469b82430671115602e845488b3017405882e9032e0c740308d3700a6093c164817920ca115606783398416352218ec07100e633cc0b78d2085d3018402e8d3700a60d8c1ad8d491ac2090c06782c902f2419438e82f50e3d042e02e801f02160f4c6b4410b80ba048c5ed80611a6e1b2402180b1021606641b2835b1ac20b24331806100be) (ReplayFast.packedGroup 6 0x274c0d883b50a76262c54046bd88de178c18a89912062164c2fd824d01ea13c429d844502ee052435e87012016172a4c8cb7f09821904318853b14ee262e0a18a3c92b32d845ba8b671366254626081b11f391d2e50c8a350e961e2e152878a9247144c05f83e71246250e29d814314be3fa249dcb9913a61164589492395e62d9c22c89b28f1b1e344ba48f9815a23e4491892f8912017a491c3e70a2610c44918b99189a2c4a491c5e3062a248c5bf8af916c211bc2628bc09247242410f84c10b2640c412690010b961c3485390b5033a3e72484cb67160611bc7d5850716a123e613e80ad121e289c50c8a35144211bc2608bc113fa1226142873284fb161c13e848911f228c215bc1b11bfa37ec15b860107aa121a47cc0ff172a20244e744898b0e02b40b1805f04fa2dc45ca8a31161e11bc07f8397091123d65818b51171e0efc1c88e2c908f03fc47a8323101229dc5b388470f7523d64d98c49137d09f62c3827d0ef2277a40ec92713a51fde069809a84fb27a413e47df81f2222a3c5c847065509f63bc827c829f056c0a7427d8b0e289a0a7c27d1fd102b6056814f0b6e16e4368878b15ce24ec4ce80830d86050c0b4478b8f1602b40a785b5165a249c2dc89a28f17282c056c14f0b6e16d42dc83e70da202b43c58951121223e440e892e8f1716dc2da85b90fbe1e2c07f880901fe248a3efcafd14461fdc4e040ad87ce23d405684590fbd24ce32f84d90a5d1f7e0a785b50da2255c05687df11ea1fde04187f6815b053c36880ad0b6e24ca056c7df11ea053c2db85b501fe02b247ac14f11ea31fc2db85b9132923d62da85b913891f7e3ef86d1029e16e41f383150b6a16dc47a896d010225a241dc63b05ee0b823efc3e7029e16dc2da878d93fa1164513414f8b0e053a2cec28d06d1053e0a7859d1416256459c459d8b0e167237ac63d05c9167637a865710761bd42ce814f0f1a1b44487879d924e23fa3c6c6570fe62e6237ac59d0dea19ac383852e8deb1b4432384af0982250a2cec14f13ca167437a89910f1a06c43ce478d8b16273237ac0ff0fbe1bd425484af10c62d122cec14f13ca03fc4f9859d0f1a202407f832312fd1e362ce80ff064629da2cec0ff07ce1e345f9859d1012162c4c5459d854a16742c589d28f1b03fc4fb8a1b0f1a1eea50dc58b15a927de15283e713ee167607f82b9056a17fc2ce822504421b5c1a88143065e0cb24fbc58b138527ce4f289e981fe17ea4f2c9e514611d2e51084c10e9527963bc8a2693c718d432149ab83622b624c8c58b172525be02580a292b3268c59689278362314240ec1b1072e20744af85570a6616044ac481d8aae17f440e8484924b06c41da4459872e164c20e822508b1248e4c889c1072e122423689aa906303fc4048b94815b202458140818b260e5c818824d083a11640418081033a02b460447bb854a0cf4196478b92de288c4fb839701061072306c04b0139053e2c586d1029e250452086d1029e1e2c5058ac302db1e9414982b3035a21ac11b414f94821b444f9814f0c1a05b44b0460d94821b443c589e9156e2b343358c3f0c4e2b4c1cb87bb0a5d05b61f3816d187e18343138327065e20c407f8b79172631cc5864831944627dc1cb8285186505b65c18a1d01fe20c437a414f93e62904368878b029e05b44918925187e189c63f892682db05b461f860d0e331c54193416d8e3225320a7ca410da21e2c0b6814f187e1b0c3138143183a278a0a7c16d13e62904368878b13ca2b3c07f86f5029e2b120b6ca4102da30fc361860d0c4e050c193832f1436307636b807f01752de63358c1d0de9286e1f38c7882db2904368878b02d927ce52086d10f16148c0b6c9f302d91e2e3368289187a08dc11c804b013a02cc3c549f3850a1e3a3d2c32b064e050c197816906aa01fc131823882db290436883e702da1e945bc894b15ea28741cb89e781fe1df23d2c7a516fa279c57b47a58f4a1c6638c86468f4b1e9407f82b9056a06b4149823b065601fc0a186d68f4b286c4f389f282db2904368816d10362e4c5178b0d12be03fc1cb87a5091505b652086d107ce206c0b6895513ce24c20b6c16d15aa279c55c416d98de03fc0b3816d028601fc7f48239065e3ff2637ca2513f6279e1cb841d18de30b24f1c9e713c631fe29a874498f327f45138c73872e3ff46194c6f835a01fc11d4c4d88b2312e14281ad046d31060d682b2987f19ac3bf4c3d889617d261cc47d02ae13f2619c41d00fe08f4612c1ad0ab11df63be8488983b12a42974bff88da2f061cb848494831b4402fc58700bd1e3e0e4823685170ddc3c7427d82b6290202fc05f017a01f413e866b0efe18341938c0f05151efe23886028e3312bc4a1427d8cae1fcc02f871917823fa419582a5069609f411b81ad0f7e2ce46288b2c8f7f1efc62887c09783017c5e087198cae19b4144823704720c744c18ccd0c1a00b4058c15b0655017e03e83f90e32017c7de80b081770a1411c40b180fa0fe4361815707fa304a02fc66b0a5e1dfc3068605064e0a2c02f8061016202ec0c8834b027e0b92145c28b17fe097c2fa4c19851600c404b823898270a2c11b8239012e06ec018471987f2195c38c860d064e0cfc3c5c78b0f552ffe1458bff0181303e22587f8980b12ec4754bfd8af216325f0c63114c9)) (q (ReplayFast.packedGroup 6 0x176c2c487a48f5715f45c047a58c4e195c33886630b761e2a3a5c4830c8d171e5c2874b0b8e1f823cec2670bcd1d2e368880e8e1b06c45f545c7901e11d42e3849307122e5462d89ce8b8f022440785db08ea0f9c2e3870d0e0f1c1c2308b0e8e0f117458545c788ea2b7a208c377082114664d88b63124a299a0b6c707092902ee31786428113017c04480bd02da02ea044c05f017619ac04484d30a5d022602f8629017619ac3a585db0112171c5df84d50a32257c4a28fa510cd14663d285188b8f017c31480bb0cd611d461c85db0cae2a8c2e340bb8b1602ea28cc47507ce2c3c28c89ce8e9716e43bf40bb811202ec5c2470d95ea252c28c89b88dcb249453d450998b6273205dc795175102262c5805f011202f405d816d8a121044017802d003a0e0c37240bb81121e7438680bb143e022450b83e71f32284a05dc0bb0912017c386808902da188423583e70a1613d45ba441d8362274a0b6c587173214d44e981b102d902ee02f870d0112107440e874b0176124a3d2c6290b6e3232386c0890e1a1e7602f878b88220ddc1c184928e1b1c3402f80890a6a1e2c3cdc6eb09251e2e1f3846b0c420cac0a184f50ee7190c3b3c62f16851d2e310847901611c3602f841d0a1316dc3148c3e883b02241f3858716410ade316862f16a5059e1978fe8817716dc21080ba81fb187c193408980be18a41f384750bb6022464685b90b6e03f40b3890d13f614644b9416781fa017c23a80890c5232342da85b90bb6059c47e895503621dca0b3c0fd00be02240b38629191a16e44e9416780be022407e892702cd05b615b855682cf11d427e8629191a16dc2da85b90286270c580808302d223845808bbf09aa059a0b4c0f702d5059e22e8b7c81fb017c2ed816701fa243a0b3c08900be03f43148c8d0b6a16e42ed874a81fb022402f84750c5232342db85b50b720f9c0b38bf30a6a1dbc07e4167960614644e240fd8e7e2932044c58700be176c0b6847509fa1c343b3879b083a1e2c1f3847509fa10540a183152062164c126816902ce03f42498389185a03240d88c09214a022220ec05f0bb605b423a84fd0e1a1d9c3c5805f08ea176c61c85c70f3605b438683e70a1226f457b8083072610723cdc70d17311e3607b81668ecf050c1f38973121a28943b38169044a1dce15b8c2c8e1b017c23a87070921171e2e3840d005e008c00e86e48be7135424845c78cd602d4345852e8a33020c20e82b78712124a0b6c2b707f20ff402f8c390bb614640b685b90c521dfc38685f30b72171a3aac2a506860c9a386c5b900fa1f8c609416d87f20ff461c85db00fa05b42dc8773182505b62dc816c8a330fe41fe85b900fa14643cd8c128a330fe41fe85b900fa14643aa8c128b8f08dc0d68c508a330fe41fe807d0b721ecc60c82ab0f490ade2dc805f0c5230fc15b8b890a13117458942b7856e017c28485190b72290c14a8c4b056514662dc805f0c5230fc2ed900b0a32160c5c0451982da24647d084b5128d142628485b915ae312c62845098b72176c28443398c7a0ce2284c2a5064e0cbc1a882630472171c05a871c856f017c2ed82b689e311d422cc04f09250ade2dc8a3513da243c3d282a50b06276c4f18a2c80bf162c02f427d8c4a195c152863b0c4502062dc87aa80bf017c0408b3e829f0d2c193408180be0202056c471163502062c1900b1665017e056805f0b7214642da85b701021424499814f0822007401781d5146210447ed858106ee0f9c13e82b7036211640a181710ff60ae222cc459072e14ec6fd80fb11a5116629d8af2856f23d407d88e284fb27144ca89af10fa272c1cb83bf01f638b20a7c0ad00be0204284827d0b6e104400e851312663f6c32f85b9017e00bc2da81d506ee14641f3852f095211640a7846f128613c40c487fb056d09f62db85b50cbe14bc254827c8a13017c05680810b7216d42848a31139e20c43ce4509815a017c2dc85b70cbe020428c85b50a5e12a41f3827d0a5e12a422c814f08de13c40d88f9d127513c65e0899488b32d9c23784870a7603fc0a1817112ad09f64fe8a27143203d61cb8c5c8103017c2db85b50102160413e80ad00be02042db85b90b6a0f9c3c685130b0202fc1f380f5029e11bc4a18bf309e211645268905161103d64848b7e810302b402f85b70b6a1424056805f0b7216d42db85e307ce1e3428980bf082200b4040831512462fcc3e0814f0e1a03d449d470d937e116457c414f936611645794081862a058c0a78081108e24ea040c9fd0102289a02fc58b00bd09f65ca8b0f0e922e7a02fc0ad04fa017c386879d96e228c45d4896103062132386c05f0e1a161c5ca8a31139e2ea44a88b848a132dc42848b948e1b161c056805f172a24bc5b8850997522e14587846f09822f0202fc58b00bd13c64e587491329017e2c380ad09e2017c386866b0a5e12a4284478b91fa249c4aa45098b06142440e8b988e971e744ab470d89e219ac056852f0952289c50c86bd88de172e1ca848480bf13c433580ad0b961fe422583bd0132017a2e5c66b181e144a285c143065514261f385090c8218b4318878b14f114268008b6a89e3161c35e4149872212fc62e40f5898211bc8188593049a400424384f10a7603d4284850b0b960524827870c8d7b23e413e80ad07ce1d2c4ac86bd1732) (q (ReplayFast.packedGroup 6 0xae60d88c2d09060ae2187cbff15e10bc617882bc817b0c3c05e802316fd0c3e05e830f170909be13786c10a210c3e05e830f17e60d54378830f909602f4187850b054a2d845a48af908e20fa422b450b817a26441aa430f817a26444258355054a195c4a88ad116c226fc5a4830f08e2115e28584f486ab26fc536892514410c3e5108b87036208b20b3c905170d02f60b38bf3004602f422b884b16a22d9c5ca8a2714ee11c428382950ec22e3c7f1863911c61d641878b2c817b02f40b38bf31096219c1aa859116e22d6453e890911d9164629a89bd138211c42c8892712fd27064d7892514c926f64d9892514d1219e5f9886716e22d6459c85070eb1219e29a89bd12c20604433846f18d6232c4498591852a1642433cb1d14ba219c45f49bd8a6a25842838927135d25865a18a69163e0b2e14a8637059502f60b38bf312c228544258a1908e2060405e496182ce1bc614f83030579115e0b38bf300463fb41818bb70de2055428d8b6716a229dc22b88e28de32fec08e82ad06550d56187861312b1059e425802302ce0d545b38b03172a1dac5a8435582ce0d544c886f112c126e61ca8aec8de326e437889bd0b162e9a4dec3e91f32249c50a49b993fa2bbc4ca81b1217a0ed40a18a3d1499264614f8be692c30d5442584678b162dca1aac167109626441aa871112c10d56425846706aa26ca233c167109626440b3884b1362119c4b0c9950de3273c3b589ae88cf178c378814312c2119a4d8c46115e5264655d8ac715921dac56e498b81f61e024b0c32f184d08b61f38267045a01fc616838908510d5650c892716e1059e0b381430cae254442589610de20d524b0c9af217a26ca378c71116e642f45ae4355959242f4563416782ce008c32b895115ae2e5c38889c482cf1eac7f6865712a2212c1aa81670de1256626b84908de328f41a98a4315922b1c3788adc8c0714d43014355946627b44ba826702ce0d524a8c5b70fe5212e0aa86a70c030554383884a89e713cc30082b2929706c44a1c2b30bfe15522cdc5350b3524ee2c585c091f303ec191482186f20eaa391c5c10cc51bc629a829508e2164205eca151116276c4188fe28047008c05e829f0da30554195455f8e460af21d1c0e90239052617682bc817b1624410829f1fb2162405e855f02922c940a48589074505262af88f90b1205245798b750722132c37841498b1205243688b12918312b426388c0926712cc26688ae925f23d4491c04d02e1242623885071fc524162e28b8080471624011481b92122e22011c81b120a008c2c3890997561184589490590362e22423c4490819206e01188471036161c57c845f170d211e2af884711f3117457648478abe2c92410c8210046211a378c6f10909211e2af884711f224145ba8149162524162608fa114d213047d08c5d0722293247cc55f108e0e8e1d18b88908f2c9459f84cb1f422972410c0231042157c59f82a5108e0caa47ac17101a6027a423c143108e2bc41c88fdf1681211e29d8b1307d22ea2410c55f101e191a368c81b07472d841d184c518b90e8e1c88af880c3131452840238b76008c2af86d102aa147c03083f90a0211ac1c4880f0c8e121459f406187f2109a011c0bd0f160d94011856118e2189c2dd80bd07460e6c3c58657030208240c28361093a084403081ef8fc20c9a029c1ef097e132c45e80531635203e0f784bf09962cfa0f7c1ef098a2e220f7cb1509722c8a05ec78b0b0e19c202fce691de635547988e211e9e093c1648125019607ba011c51b00be02f43c586710b7606141b084270b7614fc2b1857f025e08040f8802300520fdc13080c08fe319042dac6310c5a29e205ec51b00be1e2c33885bb085e01e404a80bd0fc20d84193459982360b7a05ec0bd084d15ee2a081bf0ac5017e2af85bb00be109a2afc55f073a0e942bd8599053e3fb415e8c71057e0c0c0e187f1101d16662af839f0cae15ec2da8599104115ee2af83a5073a15ec14f8c71057e070c000880e8af716642af839f0af620865108463108d15ee2cc8a2111ea15ec41048f5899612cc509486788e23f8a426c5390b8a166a423c45d13f1157e2c4855e906328642838a148abf12542718587092618844188495095216642af82bf0c8e28d2418c6270cae198c0c086709043275451a481d80f63fa240ac0af0331203e3f080310ff3054419547e389a212e446047e185560ab401847ab82e2034c0cc47958c5e18c453045998b3211d42ed81550e0f14042e3c4490a3d16663d58599073e171c22e8af28b8f1c1c25985c68e0f20842e3c45d073e2bba2ccc7950cae171c2cc8af316ea16d42308b728b331ecc3f0870710422bbc1f48b5f16ba16642be8b528fc3195c2da8b1317520fa47cc8b5e8b8f171c7f047c18b122dd23d9c4a909291eae5c28b610b8e195c3d28b890b6a2e1c7f08af907d216643d545b58b6a1fca3d2c0bb1691171e2e384490a39171e15885c68f17189c2dd877e8b8f1ecc2ed85c701120f9c3f080890b8e1ecc3d285db07ce1e2c7cc8b75140229a23c5c5db01120f9c5ae85990f1616ec1cf87c10ac606b41da857f14f11e962ed83e70f4a1f862be87e10b322dac7cc8b528fc320545b947a597e61e923d9c0890b8e1ecc5f983e70fc215f45c3859917011f865c4873f14d91f0630e8ade8f67) (ReplayFast.packedGroup 6 0x90413a4c139dde0b247a54c0f8b660052604c0e50235301606b8198908f0ddc42345cd888a17325fbc5b9046d2f9e28b852e96f3013c0ea4b6381f2122a5a2c6530b621fba178c29d05e12d060e68b0e96430bac7fb4b0f85d6051a585c0cf086e409257ec04f13ed1b8e38286e295eb0d843314ae39de60b247a742cf85360b3a56fc54306c52b6617c82de95ab051485e4ad3835a2faa567c61f0c220b92566cd2f0ace3542562c5bd0faa158a55dc0fd06c716cc2d2431983360c641b14747848e1d1a2e7c5ad0b9d28e62dd8a3888cb031c2324ab78c76199c17e8a6088b7031422d437380ae4192184c25906e5041e2198106800b01a40028576850f0a84184427b850e09ec0604a678c52138465c4a6189b21942528c121149b0a8c15e448781f2121a520c25921e528be7108d55024a39a208acf311d9e371c08a8ef2885b01e403e842c944b01ec05b8a5f10390346068809e9447187c30882e2943f15040df8a1d83c606aa4eac7e113a924ee1d2893a943711d423c900e93ab3e7c4ea8030942f02cc0cc49e18552403a344c9e115c1133e0e989ce83e7133c57141db8d1207cc0ed45cf8b9e1692507c59703311d76786875d1d75281678a8f310446371a4fbc07d13ed0cfe0a9833e9403147c27f42c784b21692101cf2b1b7e089c76341f383e60b1a01fc03f040527f614f82bc93f3039408e49f786ee00c24f9c0df022127a6144823c93cb442403741a189261254309862108f23e7c26a81a113c7046c172428b8a7a0a2a2f0c25f0bc125464a889d293c32acc1988a8093bf211c28049d5978a054407781350f55273e15082bc938318f44998622937b0dd415047e389961f8a4d2c2e5133b03a431149919e623b3c1108f1492c3278410a8a2e92a32ea410a8ab285430a84151803092770e7439d4933854e24ca145c28b0b4924ce1548030924f141c58e473b8e760afc1508030920b0264215484b9aaa0b346e347e98662226a3acc4bf12651c9646986eb8a0e232a361c45d162117be31d85088b3702d40cc450985520b820bfc17f01810a2e29e85b30b52112c0e482370bde0a2a19fc47d09f90ae615b8642851708dc2bf8fb6829314f42d985a502920a2c0aa8fe904be297a0a4c53d0b6616942d4807d0c4e0ae40a4828b851616cc04c823b0ac210ba145c53d0b6616a42d2844b0516102a177c33f018105260a481550d863fa43f486a0857316cc3298fb08293023c143823881eb03d426384ad119503d658e84bb117d02f607a814912a203d425480bd02920ae415282ef109628bc24a83890a110bbe17882ef095f30145ab414981ea02f425781490b364022257c0f5095202f4257884b13a5166e493893a895f12bc05e859b12c203d2257c14901790ae607a802305721c945d4818312090ae607a80bd0dd61d6415c89a3095e26ba15cc979095e0ae450a497981762c723acc0f5017a1d644e989618952212a3acc0bd01ea1c943ac4905920a12bc26488c68eb3166c375c2ef115e1baa392c0f50952212c05e46bd8d7a1d62375c4a900461bac17785688dd7199c5fb40bd81ea02f439286eb12a312e45ac48399072125249dc4b9142922be25c84c509a222ba25ec4bd095e132443844bd932e12f44374905963212f445c455f81761cfc5274457835a0b2e1c48558817b0b2c05e855f08ad02f607a84a9017a1c9448286130921241601184a90cce19444d784bb062221f2392c0bd01ea008c4d18183120902f616580f5095202f437584950712316c51846eb8a6a12a43758494817b008c16580f5017a1c940c186bc8e4b02f449384ad142902f605e87248d7b131c25688c68ad31af42638568920b131c25688708eb32c6425d88b88d7b2c6c25d88bc8ad312b446440f58046062432380f4883b11dc02783aa81eb1af45d480f50d7a0b2c2b48a35083a1d6235ec56901ea1af4433c62109211af601186670ad21dec35e484b80461e96333877a8d7b008c3338569065614bc0aa8521017e053a2f3c0b30695172e12d82108ad303d401184d305962ea401184d30abd115e22b89cc8abf166c4e9451986ea0f32165c29f0abd095e12b834a81eb191c07a422d8a160aea07ac0f5045a0a9414f85e6845b172c11682a5053e1c9416585690d7a14622b4c56900450b2e14f846f141d08b601182a5053e08b42b486bd0a6a28643d289a5059625e23d2c1b10f1115a632b80150c420554280842302e10c3e2e28568845b0a7c05e89a281eb08b42e58b3f0da20c3c07a8b128b97008c32b893b002908b61168b5f167e11be23685ca845b008c0c4846f045a1af459c422d88de1af432b8951167a0cac0a189a315862c7423884f5045a06b40d88a0b060e0aea237c0230312195c4a8846f17e20cbc3688ac91366309c5b9446f8da22dc429a86d112c22f9c50c430f861e2d0200fc535003d02b623780ac86ab17141aa4725940a295c492899c8047008c39287a48ec30e6424947258046132c39247598d8230b2392c64700451b96179859d8cda16722f3ca350bce274a360c3890929142e0de81cb006102f64938a0a804702f4011850b1731179e4928a808a1702f44e980bd175202f4285859b924e28d22c8c5b7085d142e2858511853e0bfc15e4149853e0522285c0bd0e4a0cbc241c35315c1115e3728a2e86ab31442f382210b35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c461c45c985522692083c431020d110e22185c88ad300643e743c3915e15a218ec5b706390d661ba8d2284e31b4c215422381a60f0a052c0d3014904460b98110801b41d4552800d06b10216111808483af015c0bc8c3a8017002c0eb8dc68017066c00583db1aaa00441068f3083af066c00583d31eb22a9436f8251035a075c4248f67084232a47988211019e179413880449093066c00588490d8e016c1b883db1aaa35943dc48498ace01c403b88491b8e3d9c2bf83d31eb2365e026837708420eaa6b2c1311c4239a402080df0ced32a61ed820d1aa90d7e1af86628963184c2584c9999320f646544c9999320f7c1f28d649b2b134c6c9c6670a5d185e308861f0c2e35a22fbc6410bee1dba6c8c5b90d690b3e19882ce9b1f2c540114d8d89a612426c5c11b156e0482376c6ed092136260f38abc962b16fc3bf482f8c4e20ba460c46d090d0b3e31b810d059d204e2df86b48f1f16e47d846818c522a0a21fc5bd05021e3a0dacba3175617145d4403d80e2015406288128023066c02c8227007a01c4363801121621a0433b843f01e606d2459c66f189d1d663ac88c1116612ec58a4c5580ea31526c3c0db033133a66748264825b04340964d858422096e12d81e89b070aec30a86509b0316c43bf4d338b5e34ca6bfc4bf0966265a6beceb51d8e0b247234ae9872a0e4c57449bd80c626f26bdc07f04461d72443c0b3032121964328d7b01f203fc4434d7b916e03dc5014d7781a602824c0c04d130135d60578196909b08544264d73860a1244310847708f208b26b6c157029202c26b5c5b30fdd04b607b812c9ad309941e64d679712135c46c4c838cd6174a3ccc5a90476112c3cc4c59860a0b025eec5b30475174e3298bdc8317174c0c549ff838a320a49ac5bf04790bae14e8b0f05d631641b44903920624d407b89fe920703e407d89029a9701f422480c0945f197c1b449e18a0e2d72094c2a513c1049e51781271bc204ac68641278252049c67c4d459146229c26088ac85c7184c31082e29a7f16742c64d278a8614f42c6483b8cd2330441d471380e209041119022849309243894d218b7a158a68fc66d189d346e2d985a89a2310041e0490580623e7c3b046bf8b6216fc01146938b7e241218cc0df05920c62003c43701921064276814b0d7e401c0ae869307de001c0434d0f809a27da670c12f0bbe112c2d4485580a638820cfc5b1077504ce42a8d8b033e338422681331b21338642a8d8b1a1e33841f08d20833f343c670819f07c236220cfc8551b160dd442a8d8b1fa2346c42a8d8b1a3e34446bf8d27088e363403b83cd0aca067a69ec56f186934e62f68fe684e3087c1384d338a7a158a696c37505cd076616481d8826705ec0bb8d7b1afa0394099811a9a57007424e4d278196343c6704d2386fe124a690c7171b11347e6c1820b1b092676073899c9a3b179413841338266361268dc435086610e46c58d8d1b2615bc5e84d17826a046a006c00d03b121561ed83d907a633846c786cd1b111c4e03a8854833f090c389819f1b0134460fd8d849a1f083c6c24ca987a60f6c6b44ac18b720a1414c498d95b62a9c1988a78930f29dc56b8331154125fe4c6897f0662261a3f4c8930fd222824f5cac1125203fc4f549f58ff622fa49cc0fb13e9243e06f8372849701d412543af809a189c3148377075d241e0268ca890cb219449c80fb120d1fee3fd87df121d147628e8a010181342e07581589a132974548833115852a5654a8a6506622b1a683c01b005e0eb23d1c5390f45340e2dd839f08591cd639a8c2b0046187c0dbc1b70e990f466fb8e111c16033c1e84d0180f21a3a500c0b900fa01ec500424b84960dca67fc225044637d267ec5b30ba11ca65db8728947728ec2d34cfb824a386267bc07d00f6184c2804cf5842a1d723a6c0b9016e01f43a64ced8172147a5dbc07b176d33a6017802d055d1fce2dc87f299cf0e7c3ea8a3899cb00b423d8ce382b214021fcc3f90a2e13ea0abc53d005a0ab41b182190656112c0ab840a8f7b01f410c40d58b7a0e943de409d8e8208ec06a809c99bf15040e08a388533071411b40f3853203cc15a4cdd84be169266dc44b0791335e06b804698c30f6c6304cd58e6a07b2668c6250c5213840c684da998b0f6c6694cc3a1d209d22ffc5ff05651d6e3ad8552998307dc1b44cbf833632ee1218576996f08145e343af88420eba65ac1e9042132b60bc89f299571894314880e9953189c31486b0993f24fc07d890c993b284c07d88c891cb239407d8a2a8e4b1c9446c4c9785fe1672648c30d0ce5323e198905b06a1323617289a502351abe00d86ae9917138c2474c8781ae064a520c3e11e7d27961cf848e8bbb1144520433992660ce22e7c6270cc610942de8c4281a3015402b805b1a21008601780270042006c0f74045808a034229bc9e506ee01ba1c7c4510bb906de2a185ce8023089c00880070d8e42c43408465036e14dc1c7855299070bb40a347b1907a1e440d887b08bbb097c2ee4c7980520eaa042c03301090446071811098e7139c0ad4c6f84824092635c223048209b2626c56116f1312e127870898930564619c019186530fe01680190b6216bc1d54c3980ea01cc6d043d1833a08841e84c33805a0eaa616c02f005a0abc1bc4c1d80ea090411090249833) (ReplayFast.packedGroup 6 0x20ee3348c908ec311dc3b047998cb608ea22dc7990b490bde17b883a8633016418c40338066116a389c0c70e2535ee1318d7a800f05dc003409d8b6602722e7c0d30b9d0a2e2d9828a83df20740f7430f8c660c3a267c4cf05811e5617f8a990f292936526811c927731c449d4e2d8da6109a5f0c20b1269042e085857693ff0e541c988a28c6318c44ff8abe8c6315fc31849f593ea1d847134a85872a0e4c5424a93812a014222bc4571ad522ee26284d1117518c6318829d0c7a0bb40f382d505c118c65498be11c5e18c43ca8e2c9c5f3fac716c6410f6712e42628b1c8c632f8432084b9098a18c441287b316392a4e3238a378972134446549a783960b0248cc6210ec217e2318cf951f2612e42658a37134e333c549450b8a160b022fccb050541132632085f90c62224c52e84c9123138a658c810d1171385e18289ce845b0bfc310847908ee08b255fcbe10c852a4659c8a911586333c4d141d39b32124c0e98e16949f047423c849089830c144fe44b583962da2030c061098212d45274a53951a294c593899b199e2afa01ec17b088a00f2713c2c10396273a70fc01d013508e611c82369c2f070c6ec4c59839a316270ac3911605384e26884c51169383e23c81cf037e00c2706c34105bd381e5e884288473183411c4e058a0e2e02700c0b5032d1b9619e86e498932ed4624834485ab0b541724dff9bb2188a6fec6290caa11d43114dfb828a3e9a6fac13f026a0b921a1c34301810b5614e82d5057937c62488def9bb20e8424a4981884e260421544f188ea18a432a84f1113937ae80b81929bcf31c44fa4de598e227d42484d9f85fe140a551c5d50bae03021ddcaa3077535ce6c886291b3d1ece26a8d72896f12dc096428387121eca077c0ef160a00c213cc27905060302165c2cb0001378e05981969bbf02d40c8468b8d16065a6e2cdc50832105c6e04dc59eae106c6e24ddd89c6125220ecd9d092a10742484c2d985a0eaa6edcc090f55327e298855290432084000c001193d33960008ce488fb000423e49f5800227d2441c00111050ce600083389ae700046b94d4b8002352a0c5c0010315343e0008d0e95fb000457e471b80021c6a482c0011209270600089c08a3b000428e41ef800207ba13dc00104f50a1e0008286939f00044e745dd800217720bfc00102fd275600089d493ef00044fb41a180020682267c001099d0bbe00082ee978b00045e242a180020a8249dc00112751cee000873a9267000449947e180021f8239bc0010e6d11ce00084728dc3000437046a180021a8213fc00104fd030600080c0806300040184dd980023e7a6eac5b7189d21ae43589349ba72c546c080bc9b9b18ac2e94dbd8b7e1fba264c4c9090d36e63158fa89b6b16fc04c823a8e971d2c2fd4db3901e19026d8c6250b1903f607e8d1a9b5b114428f431780020c5a116c001045936a62d986629b4f0e64247499d933a046a187c539061d36961ae82de9b4716c445942b7856e1902433c8670579368633686b49b3f174c0114d9d90ce0afa6cdc4e70815366615f86210925363e2de86b48933126473a4935813224d26bfc5bd00292b8e5718e689ad7124c31082bc9acf14cc1ca85529acb18e43284be58b72313a5bec4991ce5086e1958fe90c3e0a9410d8362948f11d436c479597ca2da46b282a30f2a142e000850a8f2b2f9431087611a46135c26a8795148e2df422e8b00948f348c26b8b6917ca18843b081ad21422c4a3cac30b17ca18843b08d2309aa3fdc6b3862f0c621e5422e8a469acf40546914d6586023fdc3944d2390ce2f924d3c4b9134d33fe0f88bfc99f702fc1a64ce580f60302418c8311441329e06480cf1b7508861108daa8497037c1254be18c5e2f8264fcf9f0925126664f849f09323df264fcf7f09363e1a23ec47d08f600c263ccf6f0bca3cc2125c17904952c2e68d844b06c52bee0bd8b0a95cb33ec6a6436f824a00f20ecc17905920dbc0ec492195ca0e5457d485f90be2482551c6d30af128e667f8132943b145c27f47f78cde0da21b6c36d0579012e02587f680173dbc7678f6100163bca4cccd7f133127d6310847708f2142c15f4497892e126473749dd88560174213492b8a96287248dc9e50c3a28e2481c46520f24262458c01718f12226225840a8ff71fec4fa894101ee282a21ec04f0ac21ac2137c07309da10f413748838376071c018485f90be24aa43fc903116203fc441476b91121dac43f488981ee03e44ee478d828a1e32434c869193e03e407b8a0890d322f443480ff1111217e19889188f2f0a5c3cb479b9a160a3c0ac41f3899207ca3b5c76b123603ec42f476b81fe03dc44a47679866338a35dc19b002207620afc0eb02bd0ece25483b28a6b14d43cd40638da60b9c30f85ab00c50ece35d8be10c81018e3b384d509ae048c1d98ca716923f4405c862100c640543188a6512662c1422e8aee894718a455143b39752359c0318fd101722d7c23884a90766141c25186210c6e24cc582876a8c6f18dc540476b8ed62c4a3b3cfd10da6113437484d716ea1d9c80a4339822e0ce2654cd811b1d076612781d898d70ff46724c65818e31aa05ec54f017930ee21d8c648c2f182430b4c398ca635aa39ac1890e69303e182850293d3194c607428985122fda4d2c131180921262dc89e88f9f)) (q (ReplayFast.packedGroup 6 0x367c243804f132d0a760f3829c932f2c8415e81ed0c360a842fc88b3073a17020f6cbb703d918c66b58060895f16340f8829c890f0b0403081cb0f2a064c05789cf095e0dd424384e3099a2322257c0610f2a064c057822d1916121e2c584af090e235a257c631095d121e24380609157117423188aa8a2319a46b244cd8fc61332257c34f0a2212ba030c2ff0582081c030496380fa0ffc70b48dd8e3616aa0e1c66d0ba5018617f82c100c207340e5886f0385235e0e6858c90df0e9c1d683770c2f16c42a485a88387018446e826503863262132c6d3186a185c2d541c390de070c17f80610ca618ac2708669161e0da432488d7112e0f3414f8264869b27f41a648dd85fe2374160494d869a28ba46ec0610afe072c46e8543074e0eb41bb83c091bb070c2c284e100c2326436985430ade16aa437c2ff1c71070e0e18b688a2730d42d541c385fe06340e18512896b0f941ef8d308387018425a820103e221bc3948e170a9200b433482ff06d216140e68fed112e235c1d381c30781235e17f87c891933d84463c3db1aa90db61ed8eee860333842d242e185aa3edc670854903490b562d285a700fa0c5a030c2e10602335c17f88c7060201840e2858b07860b540f888c90b6e17a46bb812706d92326030830107861b2468f48c7860201842c584e086030c04429830100c206342c5851389b6144a1b6c28d0bc60d3c1b648c5918a34da289cff70a2523161f08f0091833ad46d782251dc1225e67d83ce912b3d4473582c91de91f1659b839116191af635e88c7117211bc46e406180c20b8617f82c080c30d3c1588061039a0b82289ca51028110be4af8aab06422dba170c2e115b9059e217851280c3059c31f806107860b843188b410fe119f60598192828f16ec1cd87c480c3059c33e818d0602051c0304871878e030233ec1cd05c2059a002c0cb048609b436f867d154a0012170c63f0c62163216acff714990a7614e863d05c20a7431e82d483872bf41bb81c3075921be7f7829d0c7637d235ccd8506d114460b3848705fe144234dc69b07a61ae2023c047058114462888853840e0b02288c5110cde103c6278d9f10a61f24369886f08521cac2e0486f80f208b424948538aba27f47fb85c103da17e23e4c8530f9117e61cc85f88a231e5428884cd90de133425988c890df235c25d8b46909b08b4248476d87ca0f646a8451185fe1e54271880d0aca1e542888f6107b635543dc820703fa08346e38ecf1de63cc4378c19b002232ea288c6d30ade3d9c7b785951e29121e24384d315cd121e3788303161e19a42438369060638e2243c7951bd508be1178b8685d7187c1c3416782ce03d417f88c1090e1384337880d0afe144414e863d05d6079c16a4511949a39a4288876d1636043452d45118a2222f23b6c76d021a2aa23b6c77914e9121e243876c8a231de447144878b0a04bc2c48303164229346cf851110de2134243877916a1121e2c4846d10e21de4243891290e316240868e6d0b8a1de45c7484d92c62132437c3030a2216145908a4d10de21c44a6810d112921c609787eb1cd921be288886e909b2314438884d112d258e3bc88da929b2a2c2c28d9f162e21344cb48b7951a08544cd4895861e2952437c8950b0a367c45b884d10dd1db659e876d0b121de45a6476d92ca2cf43b685890ef2237a460c2ff12c629c43ac846311ae253459188c1168d258e53888ef12c62d6c3b68b3a94e313745384167831a059a554c779169d23a610a89a082cf059c474857f167e27863bc8b9891d30c0426d880f1019059e180816711d10db67b78d551e623bcc6e382510196330c55441679642059c5aa894e82cf16140b3422f93c22dca0b3c669060204bc5aa816716ae0da41608e25045e0db46e481651d512d5e5aa812f1fda0c040b38cfb079e3d94180813d07b635625aac4630b122d52429c85319352d5618082c1035a31445cb4b4b99f6147a56ec4af146120360da8e2e895f2b74257880d031a2e9459ac46317052c9e3f28b56901b203426b8d22901b203418088e9928a2f52406c58909b20c042c282c1035a20345cd8b911ace2cd2406c463101912be56e88e9095e12a457348e995ba2ea44748ba6961f18ec14e8b0f0cd20c0c17581f105a923a6474846317092c661ca85fd890a17f42a948e98cd20c0c4748a5695cf0c0c538c66914af19444a2c615057923a62698945166a2d544748ffa928b0c0c2698b21149a162453883a7128a295c7148b2715ce0e4c7314a718b0a0c0c2698b21149a19a44a28a57163238a45978c29077e36e473286d3079a14640c78e1e928b1614097858906062c845268a71128a231c5b18b4a94e338e471d8a71021a1f9446e4a718fca29c271dce6d0bca396a71cc20105812d8e1ca8b6296132e8422f8b0891b7237c18788da93bf11d44ef83770a01054e0a9803080c31cfc0304e378b6a190a030c0610c8d38ce673839f19be07440004def9a06337c6f789e49c3f387c21445f98bf20af24efc47513be0d1222bc4570581133e6b58c71073a133a4aecb6d13ee1a4a474c8e901f22572717c12f1edd368e2728cb89ae7221c2394a838c562a0a537cde70925074e0e681d294c729cc5378a71061e298a2fcc6210bf124ee32b8d728c6f18bc31b4085818a02120e9c93b18e2074a648c6531b45) (ReplayFast.packedGroup 6 0x274c5d5879d15c10f2e26289a712c61d4c30b8e1686431614001834d037a0c8455f815f0d120a6c2628abf058206b46288b27166d0c864d389630a860f020deca99069a057c4d383cb0b6a199c26c88c50ca206f419086670c562f3467b84030b810c86001898714ee255c550832116cd16d61e58b990e7e29da2afc1ad08a9100e2da8e168797100c3c4815f0abe23140d683ca907b30941604789869a057c26c855f88061632262c4d510cd100e20188670b0a0b040d68c3114ba1cfc59f442f8d1213142af4403869a057c26c84d509520b040d68403116615620afc42f0b1610bc2c4815f0bef2e5c2318b7e82bf17dc0af842f0b0a0b040d6872b97d62ccc3bc8b9e8e0f2a4452e45f7869a17dc47682c08bef10bc2fb85850e0e0f3439582c08e0f10bc2fb85850a9205d4383872b885e16240af83a711210f2e2ac8beb07951c1e0018549085e17dc2c585851b06197c6f183008bef17dc217858902be0e9c1a680030e560b040e589cf01723f44383472b885e0d342fb858902be0e9c00185490b0a05d4383c347027a0bc22fbc15f085e162400189870b0a237214dca9f14ea2e4c14d85f68b6b00b4204847d19c510be16081cb039a06f40d6800302be16d4344883d0e0e10bc3958c6b004a273a217c42f17321e2459f4707858220f42da80030d12057c0e68347074e1c1c40787c59eee1f1478e483d8b6a21bc16081cb069a20f44b181df0a9221744e7483d8b6a000c344815f10de0b040e581cd035a0d1c45b85310a92273c2aa883c8b6b21bc2c185b502be36ca45bc1cd074e160c0ef8bd1040e0bc2437c003058207340af81cb037a2afc4b78bab1f220af43448293054621bc28547c58f8a22cc46188b692df2afc160834d103623b60e589630b620f042a48829139d230e1c88395160122ce1c9839515d521be39589e1085d1c1e0af84da8bef2a7c18f89c28a1721bc4d044038bee2c64576415f80060d1c1a682c1057a188415188b312b21a246ba850b0ec2100c4b7815f0a6e146c7568e2b1ba205944b344038ec21c1c67184030e3922ce1d98866912f40044c6434d83860d3235ec20705750d364fe86bd112e0af430a834d1157199c328434d80060d3435e834707862afc3448f4e8b2b3e0c78e85951f1121be59b831f151d1af6254834d0006377c16081ad039a072c52684e10b0a162c1e787c9071221bc1a388ab099e1af445988c291b72afc34448c391b6230a3ebc6530fad23864c388dd931a14cc2a98749072a2a1452283311569235634481b51ea519062688640918b199c6c1434d869a219a45ccd6107b63df21a6c897000612a426982c1057a35ac0d681cd05460e2408e83470c8e1a24267834c91672c6462888b8915715644c348a78b16138a44bc00303290bfe17f8d6081b3011c3dc80d9046922461038c988f531ea45e885a6909b15a408e4707805a1c1a3cacd6107ae3df23b6c61f0cfa0a82395cc6b140200c222acc510ab211545f58397165d1ca61ae82108e0f1024671469982f63a9a343c1271121027e04f89368ae3146c2b842b78a360adc2b841a58a920b540d285de8cfb0ffc1e046318a9216aa2fcc5c5171d17c638384fc8ae33db429bcb8916ea141c5af45138a0e2bba267cae51cc1059e32a865b0ca601bc29b8166885f10bc53d44b5896a231225ec3db1cc912be25783e507be350a257ca411a910c0e2728919057d0bfe1f08f7685e30bc4030c3e100c10bc66ad83db1ee509be25e89a1098e21ea0f6c02d0759000e17f81ed00060b040c08cd683db000c0f685130606060413784af18e227d2137c0030312000c289866903020c0c0f684dd05e235ac16084cf13fa0af4619861b04de313c0c28699126e1ba41008b4b06d1144e0f680030312136c3ca84e283db2b9c0f644439842345214ecc710bf107b622182ff0a2607b4001844305fe06040c484cd0b1a0a744d38729109a1ac446445138ac20b02243cde5074d110e001849503020f0c17f87f483db000c0c081ed0b16121a0f6c1ed0cda0c0c52b41ed888619b42c385131b3a07b424845138006161c221866d03020f0c1d386c91ba9110e22180030302121c1818d6b095f062426e4487800606242714443993219b417f80031ad606040c487590d92313c2f883690c56174c5f280231fee160c44b400385fe000a0f6c61908ee013c25183aa80c30f4c6ae400380c21e5400181c381ae011a001c62b0006070c0f6434d8ab22382137c9a700fa0ddc4e741ed83da0b0212dc571042107b631889a700c2000c0f6825b039a12bc39489cf06ea08b212dcd270ca61e542718c910cde22cc0c782c1164227f439588b1187e06f41008afd06d233ec46e41ed85820184334879504022c3c1b481ed14ad08b63b688c883db134c33e834c83b722ac46a845f114d05d6369851281371b4c61a868680070b040308d9f164207b41168491132e325c14681cb1b3e121c0c7809b03b601843ca8b2103da096c2c186810bd2162c52689cf0c620dd40688377005a148c254852913fa114c0ac80c1047e329c0ba80030886355c68c8d511a1a266c24f826e88872944476436d86da34ba0bac175056e23ca0bac72d02ea29446a08d511ab2354c69d899b088529461ed8cc7024a399212dcc97037a160c12d499b82ee05ec68246e38dc611a24cbc0610c62))) (q (q (ReplayFast.packedGroup 6 0xaf447a86cd0526050c267889911d6315c43d4061874e13841e187c4807327f4051809f02ea011c31582870b12199c01c847b179a140c15e85c10c2a0ff4328852909f500e602380a30306011c1438589005a05d4001834700c2028c08e850305820af449b81ad0c42186c3dc8d8d002a07c42e0829b08461094175867f201e133c4498e9d0072225427688cd17d6233a143c06102ea04bc0018abf068e23520bac2bd0146018430f874d1c4e0074310804705820734143876d08120a746c68175074e130214ec06111ae0b02143c1c505461db480788f480c327f415e80a3008e16140c180611c4e074e55f885c80c316141518003068e047403083750aea35ac1e184e115c6070e55f8a8080c30a8c08e80290b0a15fc30f861500060d1c02380a30a060b0410381f119fe070c55f806103a627d41e184e115c61a1a0e9c62b0b822f3429684c480c3000c0518abf0d12140c151811d003a00a41a3900f11ea27d403084cf078622f462e88d0838700a42ea85d70dc1036605f834a808f27f4051809f01b2162c2c18587157e011c1c48b990e9e2e8a023c0d9057616dc5608003008e0a1c55f81d30b0e162c2c183471ad62e640e18b3f072a109c1be8f7305e20a742b381fd1df1070e7bc8f1f072a070a15dc0d9008e0a1c55f85870b16160c15d83a708ae2e6215dcabf1ad62e64459874f053b1ddc5ce4287803a00b42d682d483a7000c2c588da837b166c35b40d981b206f41cd85f7037a0e2441e41c3966e23a454741bd814603640238269037a074c2c485f7050e000c1a38f490146011c06c82691ad6070c00183950e0d0a1e0de8003157e1a242c4828707120f2a143c003157e1a242c48987037a35ac1fb8d08838707146da41bd81b215fc001804704d22afc1a385850d1206f40e183751ad6203c26d8b990b2a3ddc1ca8b36837b000c051804701b209a455f85850d120d1c0de829d06ee2eac40784db0b2a2cd20dec5850a8a0074014802f1ad60a1c1c3847d03790a1e2c283fd037903660518047050e0dd46b582bb00060d1c1bd81d30b120c7c4708381181e071406c85891ad6137417f8b2d098e238a1c0c00301460a1c1ba8d6b008e0aec1bd81d30b120c7c60788e1038a036410f83811b06197c11b81f706ea0d1c19084b5069a0e543bc8f190e9e1c2a1c0c8e109520d1c1908b1906990c7e143837505760dec18f8003068e028c02381d30b1235ac47082c1035a081c22a8b7f14a612fc17f431f8146011c14381c30576000c1bd81d30b1217041a3806f063d0dee1c081748577161455f881a850f000c1a382bb00de0a1c02380a30c560dec0e98589070a121c32585030e450bae31082ea870b028c023828706f6074c6b585890709074e0018abf068e1a242c681b503a6316427280531f110dee2a2837b03e20b0215dc2bb0b1216141bb8d6b070b000c1a388e110a60bc215dc377070a028c023828700062afc3448347057606d47c083d31ef10a1e02382870c610dee4a28578850f214c1bb828706f616146b58003068e2384178437b81460ddc14380470b1a0ddc2a482bb9ad615fc15d8cff05810aee30a82bb09b61312023c0a3008e027e6388e26808f011c04f844f0b0a0f3a04fc04706ea35ac1bf81c300060d1c55f8689013e06f2143c1cd1a65070e03e837d1c4d011e0018347008e070c037837b0b6e0a1a1bdc1c3008e028c1ff837b0b0a04ba1bdc5890806269c14e83ad06f60f02201c5b1085a389c2a4867c87ff2afc5d584631711070e02381c30c560af430d8d38850f17b462741c3814601f471383ff157e0ff4016812f050e161400183470d1219c40e18c4e850f108c49b41c38c361af408c40478386162c023409f9b5a13ea023c1c30b12027c0518047134e0af4310861f12b20e9c1c38c71050d0cc654e8ad1066229b2023c5030386162404f80a30006011c4d383a7090e30cc6f3853711e9011e0e185850abe011c2018c988abf02cc05a85de8a6f166c80786b709f5069609783170b3e02dc0d244c18c42187c26041c38006027c0e1834700de18ac69c44c5890e2242260c3870e9a389a0e1c0a303860b040018671181e31641a3809f00de18ac2c684c11162198c2e085d50bae05fa0efc54903bd096612c82908387028c2718de500a6214c001834711b622e204fc4c50386028c607858b00fa389c00e802d089616142ef812f0166102404f44c5858201f47138377112201f471383771ad6136a260c2070f91070e03e8e2709820ddc0e18c98898301f47138377080735ac26e434d967a1fac59c40a3814613041a640a38a06028a1fbc3950797261c3a7898c8643358c1f08f78863f192c627429b930e34246b3898c837b136c407851b0a6e3e1a0afc9871a1210bc44241479166230c59540a3828e162c2c3814702be000c1a3834d134e18ac051876910060f2c2db8e170caa01bc55f83f7077a1a2482a81188147000c1a689a702be131414d83a701460d1c18f8abf037a1a244598dcb0abe22cc15d8ed50526142c78c82250ef2273218fc15f028e18ac641429b8b06051a0decabf0d120a6a0a3c34d02be000c4d381bd07962afc1908589039a051c34482bb1c2e0a4c42787d9063e1e42190c34d02be06f41e584c500060c8420184d9118a06b43958a6315ae2e545508ccf1389100e0018abf036a) (ReplayFast.packedGroup 6 0x157c12c44578a9e0e4c49044558b6e030418e89dc885f06ec49544118eee15643a78a310362271a205c411081610445f5842f0726264a208c4110e9e2722217c1b10aa21dbc4fd442388ea17c220ec3a11525104662d874f1455102e1c98b0688070fec2d343ff9632282a1c0c65307010ff63298da8859706b40dd81c705950fe6106820712690fde43888828797079c31e8d890a12046a11ec5b319fa2a8c11e428983e20a221e3c02b054e078c4f143c180920eb21ddc0950fb90ece6848f4a87371a3c1008bdc871b16c41fd842682ef05dc34c8e3e82ef05cc0bb8e6a84f709ec34741f38c7e07cc6a2438793f20474156832c870b1abc5bc437785ea2d420b6c2f502da02ec5a8428385560dda0b6c283006605b43ad8385070e17ec07f8aec870f27bc36a89f0870b24043a5892c8703150c4e0416d8eb60e240b6875b072e25e2141c75b0506191a1bec8a9072222d21bdc3cd0f910dde2a581aa801b0b2400643698c521f5a1a5c4771b4d0cde820879a81df1d84077432980ae2bea190c03311390c660208318863f058c3b5430782c621fa006c24f001902c63bb874f173d027604e826f003200745da83070c3e02c2183cd1b1616102a023c475008e2ed213dc0fd1576112c13d43058b660d8c551830085df19b449d427f84fe0bbc1b44303817e0d2217ac57f05710bc617a82f085d7132c175429b88ea0a6c6fe42ff803224da178c21105db04c455e42eb89722d22160c38d15790afe3fc803085770a0400442a3831e062a150c463053b117c57c429b9a1617c214ccc4702290a1e54a83bf131909be04e804d17b909a6090814083470de40d14261828e3d6211ec543077508565808b6507d22e4a0efc6d90655068e0d1833683a72bdc57584c3115907361f38218839718742d141c5815e12720d2cb1b077e2cc201cc1e5060100ce0198ff70071028e0518b92833f18742a483ab0925020e4d08aeb010624fa0baccf307b6375a0a6ca391be5042e1308bae81f312e45a1403385da00cc2c3800301f2042c0198039060e1a2418287e90b06134444b40f981f2000c0858347006600e40ba85b9029905d601980f90cd6000c0858039060e373410a414d829a2a0a07cc039060e042c07c8abf0066067c0ba8ac112a105d65598f9b1501057e3f1864681f300e41838003021603e419886890c8a2a5207cc039060e03e4001848281f303e401c8307060a05d42548de500a503e601c83070006042c01980f90b0638dc344815f17321d245d140f980720c1418384cd01f200cc2d681df034a000c0858039060e0d1c182829b09ca083c45c41a5800600e41028287057d05d607c87f082bf0d4c55c410b807208145d840f98b0600ce01c8307157e2eac0018039060e03e455f815f0066073410a85bd0215057e0cf80f9157e00e41838175036a1e740af89d2833f000c55f8039060e2b820bac57f006503e601c8307034a000c0ba803904160c1c0cf868915c2309c07c89d2834b2eac0cfc0330afe38da0bac033039a2ec20afc1c51761042e5598ae1191e2a02019c039060e00cc2c640f98b660a62030c0bf03d100ce01c820f01f200cc0308039060a0c1c001820b040a07ec6388bb1057e042c6f289190952191c0d2410b868e0e9c55f868905461884638810b137a072a085cc71009a24dc0c383f9018209842b781ca81f3000c01c830701f207145d8834700c2087c53785650562082c0fd8935157e1a240a38d5b1daa3be479b87390336090c08540f980c200cc001815f14de00e41828307041608140fd862b17620afc30d8abf0d120d1c63882f10ade098407c8a9305420f1c37040f98b820ca407c415f80c229bc01c8305060e000c10582051762138464c856f0da6067c07cc34701f21a240a382ff07ca356a07cc4af068e03e4217864681f30bfc19085e51175018601c8305000608140fd806101f2057c0ba8c030d1505d66cc82bf0c2a187c2bc8ddf0e2d057e01c8205060e057c07c8d9902ea06965d5845f162505d63b085b10742174439d415f8766018207cc039060e0c142708061807207ec102820b00060c1c1828d9d02be2ec403080f882bf2ec415f829302be1b140308abf02e9057e30f8061068e15942d8875303a608f404b82a1034a09a42b7815e834b26f40d241d38b6216a4030834704de22bc0e9426f9dfe3cf476c8243033615dc0088dcf1b2e0bfa0e9c26f03a623bc613889e83a7131c59f40338072083c01c830700060c14105820503f60a740e98bb100a613943648671068e06540b18c4f157e1a2477f8f3d1db235840198dcf084a0bfa0e9c1951bca074c181429d80720c1c182829d00a6191c40d4047808e1d9a14ec039060e0c1414e803900060c140ca429d89c637920efcbd103be1ea2143cd751231027e2a5809e842b2afc4e98abf17522acc5708ccf1501057e10a815f0f2908567b98d5b07ba3dda0e5c4e1034b0f0c45c417597522e643bc850a82bf0f8c1ea8d5c81f30e9c07c406190be3424030815e81f30d1c07c84e107863dda07cc14701f2384c26440f993fe0e4c268873f0c8e292a051ca9f042a270a04fc1a505a9018607c87e8808f10444238c48807327f4023862b00720184401861b0579018602380a30c5600e464182c1039a07140c1884d0396000c2c58347157e1a240308d6b083a)) (q (ReplayFast.packedGroup 6 0x21619e866f05e6302408d80e917ce12441e18ea51c42021418f8145060d011e17980cb06ba020431e83c703ce01540c780950aca0844025823d038e087c1a080c10862062419e866f069e13842948cd11026260c6538047207e1f3c05186f502ee0aa41fb80d101863c441ed8d3a818709246378ee48147345c61981a080970bcc0c4833d00960754626801902360564258849309c20f0c62380848103032c1a08055012a0bcc0c4818f06ba0304051858d01021ee424e804900320c7408d816d0962124c27083c304c1020602a80cb0682063c060809505e60d74051858d0422030c082808108a2218a082c35d05e608441a0818f0b1a062454384550cfe0e143e440c38b1a19bc2708cd109461e3c1c280c30962124a061c5691a2d028e0fe80950b1a0a24065833d06820154337835d031e02540c480c30b1a062c0608a8708aa352c28b816d207e102c05140c381960cf416d82d706ba01540c781890cde025417984e10a5233446b4858d0bc6200c2e9878f1aee011c653903f0185032e17983cb012a032c146858c81970154337909281870bcc1a781e503e203040b68431019604140618ec31b7608944e9410585ba140a061c0d102ee030a065c75d13a5030e60e87131b55015604a82f309c613340a98163018601542c685650c7a079c1e3808585e63bcc1a782c306ba3cc412181dd154a1b7c04287b919ae0452042cef31e62090c6aa8211019609b410f8721140901561a0816305e60d3c14681851e62030402a8d550f72335c6e38ecf020a090478a405588623cc42f1833d069e3c54065805502c60b0c03a870f0482306477986dd0db61e7c85887091cd202140b98dc702de3a92061c2f3018634fa0a9cc87012a133427182f302a6138c2668fd3042b0f3c46441938ff638820a9c2f31e2a0bcc0f38ef3069e0b0c1fa8aa50dbe32140c980d31e6231946e340c385e60f2a04ac2f30b0a162c04a81890b3e054c09780c305020aec10a87b9040e08d210ac3a70ff61ffa061c58505e602540c4859f1fde030c3fd8fc10d9a00741e6821481870a840a9863b0c4a161406185030b160bcc04a83c715ea130414d85c10e422de470342a182a618ec31285850186025416b8d6905370d042c58585025e0bcc7f78625031e14a457a80c108a6170420f87c881870bdc179863b02a602542c281890b3e189423c82f3069e07c40fb8a2f0a060b8c19b80c282a702540c4858504ca0bcc2cf8c390a160e9c0a98785042b386c1e98e1c82a70bcc2cf858b0ff60d52061c7fb04290256179863b0b0a0bdc3348fef0c4a13741e88095096a030c35a818501de054c28182e505520a6c1408211035a08cc49b8bb507120a842c587770bed0a865188c6315590a6e1798fef09ba061407782f709e213020a9cfef09ba0bcc17b85b309e21ca2061c09507a20d047f784dd09520bcc31d82f70732030c1408fd308e61544165823481870f441ae8095190e030a077c0430925030e1798fef09ba15e4108409587a23fbc26e82f30c760f1c2c5858505ee19a431282d703fa07c40fb8d6901861ad4077812f012a0aec11a80931041025635a81530b82025431187610a9903be1798341030a03047f784dd09520bdc5a285b301de101c37485050a4e3fbc26e863b05e6121a077c4cb0f91030e7e9863b0c4a16141e881f703e20bdc1a08fef09ba030c14d8473046a03ba14dc475084503be2c583d105ee07c40fb863b0c4a161406182f3078e3fbc26e8669207e03bc39140c38b1e0d0406080c30a3e162c7f782f30c760bdc1a7831b09ba2d1414d822f854208ba1e8c2f309910c6e7998f170a2a3b4210ace191c1637b418d83d08147255454f8b65042a028c0a28e988bdb136c3388d8e81ab187406a8dd88bb3220c11a45d7877e2dda2e8c39f158915462a885278a4e2dfa171c61915ea0b8a1bfc67f17a20f341bf84fa8b6b2f4428c84268b3f18ec29b459980723834180457b873e339c2bd81cf00010d2e1a5891b1c1e27922cac463172d15e631d83c7096a2de424944f18c7613c41e381d50e420bfa2bbc957144e03fc596455593ee10aa2a8c8310e4a255c07b895715423ffc5b342e1858e0b822a4c46b0be515164d080ff11f914de33385d8863b0c742144153979a054c2e04509826628e41138e0880f301e400b802700f61ec43c881d51be637a451c831b06ba37e2268ca2305be13442d4445791fa03dc43d43559fde134c25485850066115c58c83551012268a22bcfef09522c647f784d30952161431280330a12115c4d181b107fd142e31285098cde1f5a1aaca31140e280c1aa896a857720ec15d8dbc88af15642aa853308ad140e4ce8fe50235108e19b842281df1d8409783410c520d747e984730012333421485030742123449980ee8a07345c7f2899c89a307dc51742f7854a0cf417b429b8536108c0ac8019033d0e661cc829a899730cc6218936890f194c31480330a9e11d45da84f1090e0e2436684c105ae327c31144c98cd2330423c418b8b5a03040c58c3d0b4d10be153842e898b248c24944c3830a030223cc5ef0b310e6630e8acf181217c204ac479091a02520a9c475160a2ed42f8839902a502560008095126d13066d282108973232c3f288be896b18ec31284af8c3a188464644879812108a241c9ff0e9d11f61c989b884b3) (q (ReplayFast.packedGroup 6 0x15cc2b6858106ea136c271848d00c6188a113c22706ea096c02483ad0afe146212dc22706ea1b4c77882611a5e033470180350a46001c12d8fc30d961c0a12dc22706ea1b4c778826104b60b9c77b85191fa202fc10d85e30bca3b94136826f074e0bd42be8b1284df09c42df82910b0a1eb2136c375009a324a130c41508320ea40268dae84b734bc11dc3e51de5089e1138eed07c234bc09e84e10b0a0412113ceed02570f7c779411b8066001408f40dd9bba1392053c0a70939001e06e836d108a001a06ec00702461ee469780dd07c23bb206ec12318ea31dc70181250256393477980e7023e01547e68518800f089c77680071c9a048c10d8043047634ba003c2271dda001c1b681230436010a003ce031b5e048c6048e8f02ca046c06e82271dda04043698ef5000e3bc2124c415074d089e6d780c90246086c20d83d307c23bbc6978207093a083475a801d1dca089c23282e70d2a3bdc34182471a39039e0738d1684830f84697423b824a380a10dc21b016a08ec38b8eec84770f8406b8d2e8437035c1b642199d1e1cc4726416788021a4a078c15504350256145858901e20fe404a40f183922f8204ac0f10306161c09180950132058c10f81670ba2103c2f6880f1095059e2b08b6c81e303c4017802d003a2572078c1c9013216f4215816710520864223844b16da0e7c31389350f3203c46bf852d0786082c0fb800a843316f431383bd179a14ac19f81cf0475059e2c380950b36026431385890ce232a47d48a0f02cd078632a8004839b073427a41b7957e21a20b0c16116f9069e0828519079a00b408e8442832707840d3814e829b14240a6411789ce146a01cc7bd0066194c0028039054e287a01cc2f30b0e15fc04d85af0a7a166401c8301022e0d0410c82c705e20bb457e8192833f139442a40798066194c0c68005031a09040198bf3002e00a40c487bd208634040cf858b0ed206dc1d5816d0c3a124c3ec872f00f1067e5f9824103121ef400b8033031a410c013834105e6075412485b104b601f42d580170f7a00a40e283ab033e1cbc3ff425b81720bcc2ef81c504b5092605c807d147509060c682f30066194c002802500fa046c268423d8a8a25ca117c66714c107b62de853d029234cc22d8d1104dd079e5fa8c26838b005c0e241dd85a20c4a0e7c1d1038200c20dfc0df09d506d602d80770876423a0d2c24319b106866a98d5709da34620c9cd171931062e19282ae82ef1b442904161892e126208cc657068e01bc1f38119050e19d20afcddf079d054e00c81ec8253049473f4105879e0f3405a8d2a81d3049c08d8019005a03a424883ac81a318ec45540cb86b20f32062cdc307b633aa061c80b1c21028e0af8046810b3cc4767801184860042028c8e7077e232a023c0a3000a01440238c050b0a13342b8863d078e160c7108d55006a16145df886902c632e477982c3103619c420a8fa9010a1c846e380c5010e1a441f58f14810b361c108404780a2028c0028047099a030c2b84047896a301424887591c4202140658ddb008e180416f90b91e61032e3ac819280a3138c2c280510146001427184dd096a18ec1e386250926012424e864b08f2165c152827d13c60de42a687d71865014600280a309c61374028863b078e12d431284931bb60b7c56782e504fa17243d58ff3217204a43748afd0421028e051863f09c61f8c0fe81f703ce00140288f31008e125428c88c88147028c2c584cd09c615c40f380c386fe3d845df81a51c4223941df8c9c8147028c06181e70b1a00140fe81f703e2065406584dd0eb2011c79840cb8c4a376c0658bbf176a192c11a83fd02de277a065c51b03b608bc3e540c3800a07dc0f889350329028e00281fd03ee028c26e87591e620654023ce211bb60214734804702e605e47528f4f02aa283a051c1e70b1a18ec0f881fd0c5207940f1800501461874310847708ea37646b48051083a030c011859b0bbe13ba061ca1b125e1f22051c1e70b1a0014051827d0a62124c1c480c28147032c0f3800500a2028c314858d0b822f2424840a383ce03445da838901461d3c58440d183c6079c2498c33126e310c687804d0abe067c2d540cb83c6079c2c6863b0c522c14065890505520a3a065c1e70b1a078c6f8864b06d1030e2a980a38b2a2b2c5bd8711136901460ca8005800a0bd417980050186162402884e1078606244348e2080a30bcc002862700a2015406180a3031e03ba061c58905e6138c266857f0b0e206c2b8880d0a7a3442051c00500a2028c0df81cf0ac20002051c2f30422189c02a84930aba0822028c1fd000a162402883c30c8e16241e184e103ce07941798587101a14f42d78300812b0a040e4893480a3001404a8189000a10fc0f181f701460b5c16d862703e2339c6bb80510ab60e946ff405180a20002051c2f3000a1fdc04ac1e70b120bcc27184cd177e0ada008c01119b1021628d8f6d0e4a20c407d8b1f124e2c92040c64710d1015630984ae80970ae40da40479cd2355416181271c42058406f8c44800b02040f380cb067a015404a82f3069e06240c7835d000a1ee466b849d0086006408d81590962124c27083c305310016065834100aa063c060835d05e6020431e83c703ce159404a834f0422012c10f8047010a12c424881270786355479880051de5) (ReplayFast.packedGroup 6 0x1ae146894c80131ee414684e9009201ac18e8009089607140f087b90092371417f8172801316740e2828d00120012035c28d09d201ac0e281fd0482042c1a080c08217042c16f42418b0613a400c81fd0bc20b020b9c16d02e5069e2698a4f034e39fa11ec5b70be908ee03e80b7017228ea0eac02f0b66152c0ea42278fc20caa111c66d1b2107562d288890b5105ce0ea8930808b01146e281730229086e6058c0d0cc5086624a80491789085e31b8b5e80b70c3402d418b80b2312a053c3cd0a321eda02dc58b0066016c7f789db00b6029c445805b031606340f9c4631441029e02d81f3014e14447f78a15024604341df84bb034e38d20c5c0331466016e2c5818b0432016c0c6821680b707cc2c48d670b16016c5cb418b831619a42a34219831619a43288613091e03d40538e208317162c0c5805b0b122e5a0c5c05b014e3fbc10c858b031620244be418b8a9e19a4328860f1b7a19a4328861309220e9a02dc21900b5026e0c58c3280b716247f7805b071207cc3a78a7680b719a432886131fde0864532805b14ee1f9404d405b843219a47f78a650bc607cc32886130a220efc02d84ad0137123c52e405b9ec230d404d805b1edd0866053832280c30f341e7802f00c107ce0f985110b162e042318ba083e719a43288613092207cc2888b531666182c0c688e683e700cc2888a2c814f19a42c580a70ca2184c0f98491042f2c94109c463167907ce33486510c2612440c48615057a06343fd40a783e603fc07d80a7128e060446540a7890207cc07d86690ca2185415e858904260604053421389021f942bb41f38cd2194430a82bd142a16243f28a2683bf275c07f891283ab22b44fd8af10f1a2a2205dc0bb05ea1ecc2548b5910722d420e9c0331465062e01580251be2054a095c12b02de377a023c63b0c7e0bec2c480470cb21942033c7bd00cd03ae075818a83a3340c71941c19a060d2a01bc03721c9067631081de82e707cc0e9409f8a86027a0abcc2b057d019e03381ec8297302c69c412b82de35ca088c973134208f43be41038722207a073c53f0ac5038601989d8818f2a8c56f40a78972238a045c8690265021e27c86d880cf14f468d81c103a2055c204803080c700bc00e81d480b729fc53c85c514f900ee5668d588027048c3ac400780263bb400382408027001c697823b00760dd47e882e70a3231d463b801301ce04d408f80551f99004e01d844d1dea10c42b28e4d000e34bc0668ef701c23bc403b8ee10e5a09343c387010b99001e01d800701c23bc46968207041a3bdc75a8ee5019e17940098ee0800f3bb409580e11c06001c10d813d0d9a1ee46d78dc5085200cc031888102c6059407f8e8f1146291c077403b86da029c777821b1c9a0db401d849f09363bd4779813d042e058c3dc80631b5d00ee1b681031c06393406f80e11de23bbc1b8843b00b601dc03386ad17f242c461d83f109ce021c77a84ed1d1e031c0b1816f1b5e00ec045867704263b82063c15b00323f040a540879dde03847788371087639340818173078a019c3568bf907e214e42c78c3b09ce1acc25090b1209e15940ce8ee1010e04440638eeb04323a3c0ad903f003200b40f74219869e170c37d86350ad5031e22885e0810f058c0438e8f0432062413b408782c6380c03d816f0bba36bc772803b018e021a10ccee11c06037c00384a5152e0c548018eea833b3bbc0708ef106e210ec08180670d5a2fe439683f08223086c0cb85290295019e0708ef11dde3934081837108760db470180df00b601dc0038067022232b477a8e8f1dd6081c75a804104320fc437e867b033a3b8210cc21b00f61a84070872c82e7380c06f80e11de20dc421d800704361bbc3798bf91f9e0fc40338111195a3bd47478eeb00f61a8439641039c9a10540708ef11dde106420b8daf1dda013411180a502c63a3c08180cd1a5e1b340a5c3d91de5040e0b98e0301be3bbc0708ef102061ab483a904f036a052c11f84ed1dea11cc2288ef7049a3b82081c1731c063bbc00389f30936040c779410789ce3332070c0e11dda0f4c11341038d9a0db2070c2190d9a096c77940a7843604c4053406384c2018c0838e030206038474780df1c9a34bc027807b18ea31dc1b683e506ea10f477983cd18122fec2468338820f041c130ce030206037c7268063043604c40214107820e34bc00382cc820f01fc4604103820e3bcc081825b87b2089e3698eee8207041c77980630192380c01d80071de2106404386910d2e1aa4382810307ca34bc1ec84bf1dde3f0c1068d2d1dca179477b41078192380c01d8007020e34bc1138ef11836308a113c10704331b4c1b641078d9a018e0318e03007601fc0038eed07c200fc69786910d520f4c1ef8eef1de6041c369810308521204113813d03b5041e70180df01c20862031c0631de6041c1ef8eec820f018c77985e30192380c01d810706ea096c77884190866021c34b870508d2160c29288771de9096e083858317a1041e0318ef307b23bba031c0630bc60324701803b00fe041c77786d31de2106421980870d1a1a5c37c870508d21b3429186d31de2001c776842905d2139c28d8ef50a0e04f44524107820e0f4c77641078d9a018e69783e11dda178c0648c7518ee0db436983751de2041c61184190d2e1c1423485230a32))))) (q (q (q (ReplayFast.packedGroup 6 0x2afa08ec30d0011039e1ce80e68177191c3d980330c8618bc50a811d135e209432380bb095228dc175818302da10bc6f8411d8c8618bc3518376823718243138bfc808b01140c54115808a243a01bc045006d042e0228328821301140eb40fd808a0c6207cc04521c903c6022904681d301143e140dd808a0dca062c04518210306022908e8143011433d4093808a042203cc3a11bb101de0a281cc80e7134c02d40718ee62dd4049877316ea16145b580770ee62dd4188807300f22b240388b1f09ae2d0c1df809f814e3d8203cc77316ea01dc02d84d716861f9458f407780ee1dcc5ba40778066234c5a18077163e11b404f8ac9061a016c2c2800909ba2dac5b98633077e01cc253830f021a2dc403c8a68813f2c7c03880938b122d9a03bc07701262d8401988d3061a00242318b7280ef01dc233409389a6024a03bcac900ee134c2318b6080ef178c0198a19168618944698073105a024c5b0804714d201dc08682cf096e070454d894916ce374c08f864d1cd1024e2c287a516862dac1df88d300e629a408681a680ef2d844d88b7280e701cc5b380f90f8101ce03988d309762d0a039c07301f22dd455b8b6109662d0a039c0730952016c564858500e22dac58f80758d821d3a039cabf16e901c60388b750daa2d0a038c58b006601cc5ba8481143201c43518765136606b43ad839710d62bca039c07300662862039cb73072a15640d889b308c62d844f4877916e101c658f8949143203fc2fd8b7480d71d746bd82251d85019e2ff855680c72fac2c18ba2808b0114321862f104501760f681ad05660a4c0e880671ad901162f5877510b60114031805d0fce1e4c03880750b1608a442b405d80ba01dc039405d80ba05c4035805d013e1ccc12b80931b0d027e010815100d61afc4ae83bb1b69024e038807505fa36da035c65700d501de049809502ce01dc03a883f0b262142049c65500d71fcc0354073905601cc03b807509ea1f343ed4089813e346a040c08f0126026407881510e82031c0ea809f05c1017602e8665013201ae41a87fd08c2215a02ec62500d60174331406b80e201d4035406380e201d4031806b994a41b2031c033010101160228189008a216c001806b0182018c27b87ee80c70304031805b00061364254866f018a36f40508088818b01cc03886d70ea10306820906c814318941158bcd02061f4c3a1408980e601c436b875e80d7011442d805b09b2134c001807300e21e84035873c80c7016c00184d309b201cc03880630f421cf40c4806b82d21d8a031c05b00061364031806b03121d5a035c05b09b2000c031806b03121c9a035c07100ea0ec4035408184560052035c05b095203ec3e986250cde040c3b8881110321fb42dd8bcc80c701cc03886d70fbe05aa022c063008a216c019806b00ee3e64411406b90221e9c04087a700d61d0c30588050cd2195c11586b480d701ac41540818cf21f42035c05b09ae01cc03b853b1f322002031c045104e205c238807300ee13d2022c04510b50176019822a808b00cc11586550fdd00e601c8d9715fa2f7201cc5b3108603f2004c1230072162c271858b0246002401c85870dca195c33680451fa6321c03584a300ba30cc08e812680bb1edc38f822c808b162c02285870dca19b41778ca9074e014c7ac8abf028d00e62c581230012195c3728039031e06242c38523051a19b41a785e30b0601742db85b90bd2028403185870cda048c065811f0102049c294808908a609fc45887c88103010c0778bb50339018e65381b7074e384471281331c361d1c21c841b0dc5017634085f5036e052a01cc1890cda16b4340858b036e086a004c28d001200e403c8cd50b5a19b415185f48073048c02e80090b16018c01c80810ca6048c00281c5018102060298081033d018e091858b00ba01ac03180d700863772035c1b7033d01762c5866d0012194c2d68189024601143314009851a0d3c2f181230b16161c004805d058601ac0c4859d018a203c27281271e62355416c80070e1e3c52062c1890183048c27180c080d701ac0918583001201742078587000a032c00b80290ed20eac3e440c181d21252035c1230b1601ac1e1812309c23882035c5830b16048c43488650c5a190202ec1230b1601ac02e8629036e302a02ec06b0b16161c66a81230012103c2c1828d0cda0d3c2f180dd031e042c09380c10a52033c3c787cb086e045406587c900ba0314038811b047e09d43418787097a343208dc28d08aa1abc1c28cb4822b06dc3ff8cc9074e3ebc227823c8217103c08d40dd99aa048c004840f01ba046c09340dd8246229a060ce111cb604946a0406b8246162c004840f0b06161c146866d0312047c09384e501ba128c11186af070a1ae2031c063008b18a402240638b0e16742078583051a19b457a85b70b72018c35c802f0d5e0dea031c063070a0dea022c80f1b45002609187b901ae010c2c8820702461ee442480d7093a007402180090b16161c0fe828d081a01140b6806b018225cc4c989c308ae0e4c70d40c18eba053407b896080d7257c47e8cf5123d01163dc8849051a0d3c0b1818901ba125402240098246162c00482070f7207f4146834f016a010c03581630312037424a8053022901ae05a849d003202fc3dc828d063a19b4643815900d630f450e8dc502e5) (ReplayFast.packedGroup 6 0xcac06c861f0e360d8c142408f818e023c11382bb055e0adc0e7831d0b8e01c20e7c149017611ac13a82ab09562f02063c227055e073c063828a83ab0adc10b87be818f0aec1f48f99056d023e0ea82db04f6150c0638b0b011e09e4347427b82aa089c15d828b05a20b4c15b42278912075c33881d706ce1cca0eac14903aa0aec244858c83ab018c11341cf80c609dc2d986570132075c24487330ce2075413d4149839e161c0a4828b012a15fc1a082e2839f161c21f8657039e20bc2958670844f0af423082ae839f055419c816700e201f430e83830b7a089c0e789230ac50ce60aa831e851f0634146c28f067e062414682e706722fcc37f81c286730a3c19f835e851f0cfc16e428d867e00cc147833906da0a645f9828c86db0ce4139435f867209cc15c43238646070a137c26f05690a36191828c86b73d741eb8f6486b327fc1be435199f20f5c70e433f8b0a0c3419c833f1c360f4c1f08e1d020a33e219fc30d0672161402d85191c3a0f6c3668cf88673062419f833906a200cc3fd435584fe03fc148435189b2016a1a5c0bb068b252c13f434180961e8c15d433f80e60ce60c4803304fe063419c82e6867b09fc19cc0f705210cde13a849085a30abc28382b6859b00cc3b782cd12960b42194c27504d90c86273847e80e313f4038431f89fe01c218ec50100e10c6e20080708633101c0384313881201c2187c51700e105560aa8070860f11ec03842ff8caa01c20abc7bd02ad031e67e80c683c716c4201411d80660472004c0330011064e0f1819284f7207413d42fd95a602ea17ac2ab05e31f1c0e142ef8be60b9a16ec03304fd0a8e54a82871a121a944c3426f852e0a54151409d8c1a027209cc139012e1084137429b855a1fe20b5c32f054a0cac1a8814305360b740b542ed86a62b0a165c35305950a163bb828a80c70a145fb8587035a018c05d42eb8cda16e4037818a845b08b413f42e98bb601c205dc0bb1731020e05d808285cf02ec47942178176085a045c0bb0115044605d811085c702ec5d142e181761eba16ec0bb13d502b605d80ac85b702ec42e42d98176216216bc0bb14250b4605d8992859b02ec4fd42cb81762ae2163c0bb14110b0605d89a0857f02ec57042bd81762eaa15dc0bb16250ae605d8ab2856f02ec5af42af81762e22155c0bb167d0aa605d8984854f02ec55742a3817628fa150c0bb151d0a6e05d8928853302ec48f42918176259a147c0bb12190a3605d8916817b02ec05e878b17310a2e05d8ba880c702ec03142898176274a13fc0bb146909de05d881a82cf0cfc038415982ce056213ac47500e109c632b82a502e508a626f8c98833f194c0cf8228844701bc111426f885a000202ac61900a909b627d807084c30d14038406f80de196c140823680df081c20786550ca607241ad806f1fb609846cb869a84c30a04826425b8b6e19b40c542419eb63d5c2768e9e809f0e9c02781530b7e155211ec74f10e908b663181ad1b6903a60748c2c834703a40d1422b81d233a202ac0e900a908a60748380844b03a41fe422181d2260210dc0e91ad1082607487d683db03a46e941b981d206e20f0c0e91b01075e0748ca883ab03a41af41cd81d23ea20dbc0e91f6106a6074877e834f03a40d4419f81d2301a0cec0e91305063e0748208831703a4331417381d2188a0b6c01b003a15320b4c0e908b20c820adc65b0b6a32ca00fc549003d055e2d7857a829b03a458a413f89ba016a09cc54b0056052c688815a82371f5429f8541074a055a074c11b01d20f641ef8cb1031e32ba074c0e9041e05b4074820f027a32e208dc20f01d3046c1f2811b01d205a432e86610bea0f641ef8bd31a5a2f3a08dc13f023603a40b4865d0cc234f42fa411b87b6334c314862509b614a408d80e902d2197433085f50c4a18a469e8173029a04e46624173823604fe312862917b62f1c09cc13f09c1046e32e84a90a5e32aa084c8f101f62cf2074c19d02e605a431386050c4a18a40cf8bbd019e090c0748bcf074e10540c58211177216340cd856519761bc436386cf154a40cc5d68bf90dee241c1d78bd302362f5c21a83d906e206d461d83f1078a2f6c287858f17be13841c78139179604245d9418b833e32da074c19f196e067c1e98bd30c4e18942c6856f17c610e42b283df17b606740678173177a05a431482111772062c0748bb302f62f7c2948fc8833f06740b986270c520f841ed819f18f631f41d38907087a34b420a8bed18a6322412385e51205067e1ed83e1033e08146578629087a32c20cfc19d04860f941f0817302d2189c31282110b1a067c6308c5f18ce241c696810103162fa46368c69183e300421c817b06dd067e2b283db07ca0f8406686250c5232fc829868521ce048c0cf84e11995067e09186250c52063c2708cd2831f18a431383a70cc2063a0cec169178605a41f08ca10c4e18a433083db074e328c0c7c90704e105ce0b9818f0aea07ec0a6418f83f62f1a0c5c6250c5204e427041738c4e36c20b4c16902e61984369818b04e2241c213418b8c4e18a41d3820b07c232ba0b9c20b029905b63128a6682d3082c1068bc682cf2e542e28b9682b32e2c2fc8b8c829b0f6c65840058066001200ac6570029052e155832a80d71d7403582211b7503160bd80c4828f339c26d40bb8176)) (q (ReplayFast.packedGroup 6 0x241a982be81070ccc19a80bb057a250c0d781b3017a03cc078406784ea14d2004c28f00120abc23182bc809735547ac83d71ec1007e05d828900660d12004c583000200241118289003e161c004401f806602ec171870d04fd0026147800904ee138c00f400986160024033858d00020e7c67385bb1c5a081c0254067851e09da00fc0670001002600f85af0011007e000801f0ca63682038c51f00a5019e0e0858c803f007c00081570b19014e18d8328803f007c029818d003e09da029c28d04ed007e2c380bb05c614cc0008223059900262d6858c8003007c1478143003e0af4175806700a6000416e8009058201c4150400985ba0024029801f01f6059a004c03304fe002400f82f300ce014c000826e80a700cc00f80090116007c004830b0106007c15e806709be014c60b825a81170c2c3fd4083803e0af41758d770066002413f830b0066007c15e82eb00ce1fec04580530f02020a033c00901ce007a004c2bd0b0602b417182fd003e0af400482e7031a007c15e8587017600cc03382c705d60b040d8880f09b63b3a033c097101e019a04bc2bd003e00240c682e680cf0af42c38b190175007e033809d03a602dc04b8067013a0b84139801f054d039625f8b18813b0afc04b82ab013a0b741488833057102f61358356813b019c00f80a4812f025c04e82bf00ce0aac15d80a500ba0ae4019827f0f2e318c17381ad017a098c072828b044a060c33840e598fe02ec2de8236817b0d5c15f409d813a02de04b82bf014b1c441444031813a02ec01881b1051100c66318030813b00cc116803180620ae204bc067057900c605e803080cf025c03382ab055e161c25f85fd0175019e15580970066019c7ef82d680cf025c03389e704e60a4407d818305cd019e2c380bb012e019c0a580a5013a0aa2052c587017619ac1128284813b161c04e4067812e00cc4f38067053206c402e8110813b316c05d40718b0e01c204bc2ab0b0e0e5405d403987b60f8471a81011c61000601c8001004502466928e47024a37da046c4251b2e01340b7831d0756045c1ba8086811309041f081a0810f06841ed8f631d4213b47af407f9c0a2d4a02ec063003f007c02e868f17ba07fc00f805d0d1e02dc3aa8bdd0b6608ec03f80db060a07ac567407f803e01745ee80b7054a0cac00080e5038e021a02ec01f016e2fc42d9800100fe046c7fb805d012e023404e823904c605aa02ec001003e02dc152832b0eaa2fc42d9823b00ba195c04380ed033e0c0430880a501220d0c1fd812b032e17cc1104087854a0cac3aa85b304760c5c0448301010e067a08dc0b7054a0cac17c812a816f000400f80b7006609fc17a8290816f16cc11d80b70c3e0ab42d481391fd20e6c08d808d18e60c4c3f04139816e187c2d985a90bce0e6c08dc5b30272027205bc5b3029e0c9c059825704be08e434781390b4d007e05b8217003d02de152811a803f02dc15e828b038600cc000829100ba02ec13f86ff05ce007c0a1c463055d046e38c82be816f00cc02e80bb000209fc15580b7072a1df202ec587006609fc15f82b100ba0a9438c405d8236000413f82910556070c14a82b700ba0a2c19183b5067a06b40e882e70576050c0ea847107d214c47d38d2102ca2eea0a1c65704ea20bc2f986708237000413f82f10521039e185828c816f0d54155404b85c604bc02581f106b600ea04cc3d907ca33ba047c1a7042102064c381591f020f647c44071990202ea01cc14b0b5e00c632b8039036e01c401882ab011e050c04c4039807202dc15f8711057900e62c3814a8063052c01c81ad0002046c2b183a519ce23d432b8001029600e40d680e70102046c2b183a519ce01c40a88149004606dc01887e1032606aa08dc61f023500e6019865702fe06dc047814300e20b442798a2100720b5a0bfc14b0b0e02dc13f82bf057a0ed40e182a503cd059e0c082e6829700cc1a580b682930b542d480e38896366a063c30f0a5d02f632f80010b6202f205bc001051102b62c382bc81330b44617407182aa01c2047c0990002195c0c580ad0f760d3c011808f029601c40b1831506c206040c78365065a0e1c30f85a30baa11440f482d11cd63ccc7a88ea7112a038c12290cc815b00040118405088e0d840c0832d03de18844919091098a08a204cc0010046023c26180818cae28940db87350476008a038c65700e201f405780b70172289419c81b70a3901c632b818b01021a9c29580708103195c0c580010046023c040831906720c7422881ca811f0cac7f4861f19b9020626186710002008c261808102fe023c0a580990062147c0b340999246424438f8228811f0c1c189831c810331c40aa8275063a052c262831313a900e60a190bd02a900060478189057e1c5404c8155018e023c0c480ad0132054451286570372052405d83270042188414982a5042e180c14580810072116400040ad864e02640aa80ad053e09fc04c829302aa050c0ce828b05663e9c0d68db505750676047829f04fe0a4c04c81890cae06e462080818b6628940408bdc813302647f440c788e20ada04cc657011e1a9c04c85f3031200cc0b884910f7214b40d4819d04620cac52f81dd0b950266063809902e1031e197808f0312031c176808f0292062405d83970595031e51e808f0312061c51281490176) (ReplayFast.packedGroup 6 0xc4c34195800626320c9c0030fd10646001897e831f000c684418d800620520c5c9e90001062600189a4830b000c6024181956e00020bfc003144905f6001859682ef000c2f3416b8006166a0b4c27d0001059e3bd800082cb000c184415780063fca0a8c0031f8d053626c80008297193400041498cce00020a3c6490001051631d8000828718e4000413f80062b1a09cc003158504b600183488257000c1a3411d80062b2a08dc0030321044600188a08217193c00041018ca2000207bc003131103ce0018a4281e3000c56b40ed80062b6a074c00315a1039e325800081cb135c00040e389a60002045c08b12790386188800081ab022c48840cb81162182061c003037902f600181988177000c1a380d902ed02de0ac8395069902b6212818a814b07f4003409d88c61b0a03ac0010b1600cc03a809d00fe2dfc5c38a21053a0e242ac81ad036236d44df409d80062e1c568809d0e2226fa04ecb8700ea2db414e40759442253c03a808b01fe1e042568b4880eb01d404ac003032901d600085851702162400084d700ea2dfa049c00313d90246001800109a636546ef8c94811b14dc000408b80ce022a041c0830001019e0338b1d000200cc5058a5d011a16241888b2d0b0a2ccc1df8925134602443a48aec812300040018667029a16fc2da83470765023645f84bb0259019e000803301162adc2c282fb0b162cf45058067117d022e0008b250107162c1094067800603dc4438ddf0bbe0f3c061820d1991016e17d80008007000c147805b164a118c0018009167a016e000805b051e12a403f80831fba0e540338b7e81070a3c5a480e516a1019e0018067006601fc2bb8bef16a101ce28c8c3680e33b241f08d2480df388c33f8cc880cf00040c48181000604fa002c70d11c5000e000830d0002016c038801f0a32019c26b80730cd2000c61c806f102620bc6198fd30d9a1a7c38e832918e6021a001c00100ce016c00184d70106022c046858b000a21e44b880f711f50236000805b09ae02342c58878811b0004033800300e604744be89ad137625c425b88fa81170004041858501161624000805b09ae01cc046846310e50236000807100ce000c039808d136a25b44bd88f7096e26a2046c38908c61d3c4db408b8002020c033805b09ae001443e809301ee23fa041c00100e20e24033805b0006135c04182f70b12162c002808b0122222c44d8c8111c5022e04a808d0116222a002c00100b601c42c2851909ae303470e800507b6071467c409592a6242c640891c812300042c4809081270004001807303e5020e00085890002020c08e805b000601c42c2851900ce135c0398093012a02740708a2914220efc086811f1cc9027604e8a7312a612dc5a6409d924a202407b8914812b2884535892516f5024e00080830123000c03885850a32019c039809108c6253a048c1f301ee387440484630bae2d22046c0f71465020e041800100b6135c03883890006222c1cf8c5b11c5022e62d88de8107000402d84d700e600240ed407f8b120002038c00100b6135c038806700e6321a038c0010b0a016c327808280cf0004334805b00e2161403384d700e6061404581c50f7203bc106820703fa1274082800508ee0e8c13a90911436075c000823500e6045c2c2805b0c9e0d3c0358007011a038c04782510122159c1e9807f1eb502467328f2d02163d8a047cf5d07a63d92046cdc51329022e000805b00ce193c2c2808381961f2203bc67f0f9101c603386190925019e000805b09ae019c3f7864f030a010c2074067800215742c2805b0c92193c32d8c71091a0e2400184d7030a0014021811f00ce222c0388083050207dc1ae807711c606c411e40779afa22345f5888e80e3000402d84d70cb631c4002855d0b0a1924327848d000619a40b481c7046630e4409867301d205c419281a280cf000402d84d70c9e19a432d8c71000a047c0c2804300e615742c285190c921234001807100ce023403b8ceb19f235440648435011602440b481bb187219cc07581a28117000406f805b0c92193c0d6808306ba07dc572800701fa05e412782c9076e024a041c0010cd2023c35c40778002016c2468669081e1ad40b885cf011901c6686807107c2398a038cd0d00cf00042c2851914a1018e0aa832c80bb1bac46c403d9a9e3d6c7318dc1007a3d72029cd4d1e9e0f741f18f4b0a323d22018ca951fbe342200fc585000100262c5800180a60abc019801f00c600c4004800100ba0a4415c827f00e20b9c26a8def00ce0aea038c03104fe002402e82b900c60cf41394067803e0004052846b04ea37ec03b828a80c700c400f80950576161c05b40538a46007c018800108ba0aec6818cdf01aa27940e48146806302b404e8587003f007c05d80310b060b8c3a482ba8063007c05b82ba803f007c01882b70522002402e806300a60abc56a82b880a7000403180bb00a6019c145406385ba01c40318031003e0af4004805d015a087c0458291017a0adc23880830f060ae2041c17d0176250c0d784710a1a0b6415c8145106e0ccc04184f507da3152038c01f000200cc13f80090062017413a82b9014a0a42031c063003d00c601882dc80a7014c038845103c502de22f82bc815b002415f40a580020a5c15a80f705dd027605282bc812f091406781b48117))) (q (q (ReplayFast.packedGroup 6 0x263a018c003029a1ee40358190805f000c071847d1a9d008e7b280b71ea9008606c80aa801b3fc45ec400b80921ee42aa4003803e000c05f800b02ce034432f800d004200c4017802307ca16d47b04021800602fc00580d1001a008403f83a700631fd41ef83e51a9d00360a281fd0312013a005c003003e00240068389001604bc1c6804080170034001800b03560364010807f003e00241ef804100622f441fd819880830084005800d008201fc23e8b0280830e4422e8b2480630e2421386bf0b62063c05b8f88801b002c010800d029e01d425f8b1c804714646a8400d9eb2000c06c8f4f017e007c03f80211a0e07a4003824f02a6002c0b581230a3204847b08e6915c600540bc800d062a1b9c19d400b8006036401080b5017e01fc00f800902920404307800b0352047c0a181e9004600c47ac83a7008607340d3805e8063008407a402d9eaa010c6a840238016008407a8003017e007c010800b0352050c0f48007023e0524080861501b201fc2188f4f1cd22b8c0c7824f02f20cb40b78e211b8e0dbc6aa820d040e0212005c00301b2008403f80330306002c0a08023040e07f400383df1e9e38847348ecf15c603f406a838b03bd002e0c1807f003e04c4090802d0136002c02540238306048c00180d90042050410381fd000e008c7ac8e631d923d24164819b03b212b406a40238292040430a800301b2008403f801f02a61464063815f065a00c2010c02300420344248802f03fa0624258402f87b2231a010c0030dda008424881410c2602340b5402180060364011801f014e02e410c8021002a057a011c02f00460f941ef801f014e000c21880b51eaa3544021820d03fa048c0988e1d09223cb400384b11cca037c067824301b203740bc8f4a805f008c1f2801f014e000c16180d90dda39946a881fd1825008e00f809e8017060c0a8819f0136002c6a883e31ea9002e1ea83dd1a9d000e0238123003e014c098820d040e07f40018f311c42033c1e78e69003e00240058f61079210d47a78ae304963c52001c01f00a607f40038059040e011c098806d00c601fc1ef83d9000605240dc83cf0c263d547328e1d1d96068404d80df0082066c01783c1074e27dc1b584151ebe028429784330dfa02ac1f7400387b2007c02981fd000e083402381310246000c32f81010c260f3c28f84911cca38747968f63029e037c0678243086e0312001c3d9003e014c0fe8007008e04c4091800900060f24011815f1e2239940fc8e1c8047007c1e7400387b20f7c00f805303fa001c103820d008e04c403680d700c6048c03f80030046029c35886071c363d247318ec906d603f2011c15f049e057c7328f651c3a3cb4164817908720452001c12b00060a6c11b82d50045018e023807f003e002401981670302197c0298189041a081c0fe82df09622b3c19783c90922169411b83530272018c1ef84bf08220472031cc79132203da029c21507be0f941ec8d4f1f5e3542027c2e505be0a94096402f805e181c0694047803e0f3c029804f0a3e06f404a807f003e00cc05e81b1030a02bc0138c990102011c0f48153023e084409381c915fa017419c404f80a6007c1e7807f02920344080811f0c2a013c0c3852f015602ec03181070086071c0938192809f007c1e7805301a2034c0ce81e900fe00cc08d847301b6035c1088c99009e3132029c0b30066014c0c6804680a702440db801f079e047c0e580d700a5072e0db851f037a339413081cb008612520e5c1c7010200ac0d6409180fe00240198657012205fc0e580a3023e073c0bb80bc839f05fc0108df103b6061409341cb83460234055861502aa0caa048c09101290726095801f00a7049c0c9805283871b4c33f826c822b033c08a415f9e960f647a7402d81a2057c1e6802d04d1034e06981c2838f22e41f283d91ab9070e64c820700fe07f40e182830256041a0e1cc99041e07f4004812f0332002c1ec8f54833304bc1e983df016e3e3a063c14918e6031a0a7c4ad09662c92083c1c3020e3df41e98f76820f0f7c1ec8f7281a701fc6834081810235c41ec8d7881030f94403402b8a0e01d2013c0d7005e02d40cc8fd11932006c00f807f07560024069855f004e197c21580b5005e00ac00d82d5020e0cda013c0d7005e02d40cc8fd11932006c00f807f0756036c069802b004e17640e38081016732540d140818066035c03f800902ce05dc2af8c99071202cc04a80e1020218543088c15029e059c04041c781a6036c0158027005e066405a8fd101ae007c64c801b00fe0eac00481670bb205dc2af8389030e075c0198009003e01fc0b3836901031044040419981ae02d4017807f1a0e3f4464c4143805e071c0a1819900fe341c00d81870306127464c41c7829201fc683802f0202007c1078c990333052443b852e831f063c1ca8198832f11343038faf0f6d000e00181968063000c0184081800602020e1c0030545005600182868003005400041c180060c0a0dec003142d011e02380008377364c00041b9845e00020dbc003141d06d62cf800082bf000c0af411980060462068c0d1000106ce00182588363000c6c340d9800603620d7c003066106b60018a94829f000c0a741ab800638020d4c0031bbd069e0018fb88347365400041a19b1a00020cfcd8b0001067600188868333) (ReplayFast.packedGroup 6 0x169a00dc07f003e00c2005c00d0292002c00d83f90049006e006801f031604bc00b807f005a006c018c0b102b1002e00b8001001a01fc0da8003029a00cc3fd800b074e00be70d802d872a3852005c001001a06d4001814d00661fec00b8145078e01fc00f85bf0b6a00b470d815300163322016c0330006053400081b500fe0e543c283510f72083410381fd001e001a012c40f0399006e00081b5029232f47ae81cd074d005e000800d036a00cc5058017000200340a4807f003e06d458e8b2d16660efc0c5812f069a32f47b281cd0a3211f47ae401980ce250200bc001001a06d403f801f165a268c3868b3280230154000400d803e0032007c0010586384409980111bed003600082c30006005c09180e50012006403f801b07b603340128519074e399420a802f1eca00340978f63005a163c21b817b00d203e4342823f20c61be42ef810f0896003c1f88f5e805f005c00c80650036009428c802f0a0a00c401a806e8063005c00c8001000601fc00d80250a3200bc08b843901ca0e9c20a83db1cca03341f0800902460b0c03484130d0a3a8437c82c51ebe0fcc2c7877702b100be21c83db1cca03340918f6302f600b407c824d1e2100b603280351991009606683e1000201940548123028a1f2473183cf1a7a086c33f84311eba0a947ad81c102f62b647a481f104a600dc038401b800604d400b40198006005c072801b022e3fc433f82ff005a112400c8d5100ee354c03f83a7082a30ec0ae8697026a000c000807f01ca0e9c20a80e7028a013c05681f103ee33ac69284651a81006600d8017000600040a28137003200940ab40198006005c09b8019000100b635b80028037000c00b801b005a355c09a8003186a00046a8844100fe0024097858f01ca048c1618d0d02f6127c0898b530d5a41d41dc8bf9005e336c6a987c904920fc2017c0010012353456c81e503ee177c6a0844b012e354a016c001028a002400b8003026e07f456784b105be09c4014c1c10791006e00d82070036005c6ab8d5900fe08046a08029026a000a00dc003002e006c0fb81350002051456784b105be09c4821401b8002000c00b81230586006c6ac8f351ee23b4c09b8e6d1c4a06fc3599033034a029200dc07f0006005c00d8d571a8204d4014c0090006005c07281231a1a00a46a780b704ca1f22014c17b00ae091c2228001058614646a8849f022641d406780c0804b0a940fe82e48037005c09e8002803307f456c401780061374017802d0a9e00040a28033078e0064051801b00f6005c012802900fa07143da8086805f186420780d701dd00b603f8b8f000200cc5a88841077e0024051815b0061006e00184dd000200cc17f826100f6028a00cc0010066045c67682ff014500060018001026a047c000c07f0032007c000802d005e006c004807508c629fa017c001001200ba018c09d00e900be03a846316b900b6001802d16a212a446580e516322c72016c00100ea000c01680e50012118c478402d800201d4041802d0002006403a8bef01fe0024231846d0c66000c2548b9712ca14cc12a8bff1562039c0eb8b10805b006400f8001000612a40198a2713b600b444580e507fd00b60198a150037048c1df810d1cca05ac1e740198032007c00184a9171e239c0728b3308de2d4a00cc019003e000453c801b16a500761ca881e803701d40198a2d0246000c08682cf096e1374553895b018639ac01582e8803304fc00184a9003203c408880e508de04e200cc0f3003e0004019810d01da03a404989090c1604e413a83bf03863992000c01f00060534071803300021fec00c8003029a000470c817702350066019800301c600040a687fb1bc2006467c80730066000c0a680e300021fec6f08cc900331ee40998207041a07f46fb8e110d76001a000c00301c60524019801f0002046400c851900fe341c1d381cd16f202b4355801d003600bc0fb81e904ba01ac0168190805f00cc0a48003029a01fc000801f0032146408c80e31a0e0e9c0e68b790d56007400d8187042205940168193032a294401d402d8292000c0a6800900fe000400f80190a32038c1d381ed03c2238c0ac8a511ab1007606c87371b09006e7a583db1a99006600c8003003e0004071814d00fe006c00e86d3079e10a406c84cf06b23d2200ec0010f91006e0018147003e000408c803302de1f241e683cf045603647f44019800614a4000801902de1f243698089063d006600185290002007c03f87c90da634f403084291b8a001c581824f005e0f840398e63024a00f2000c003029a007c08287b9038a038c0a48033005a00fc018865700023f0466b801b00320074848804102aa036439b80eb064208d4035814700fe05cc0b681e10b4237144b48977131e23e4436403f8d9a000a016c0030d9a000c0a6801f020a1ee40b1852919ae061c01683d31cca370c7b18179019200fc21b81fd0d1a0114003402d80ca000c0a68e631c363b24016804716a60ee40fe80fd000d00c61068030808f000c0a68e631eb6127c01640318256000c0a687b900622db42148cd70da601ac0c880419e920f4c7a54031800605340208cd700610106095800301c605340c98f4900fe0d62018c003029a1ee40e28fc1003200742ec812b000605343dc80e3006600c47a48dbf1c32080c20d896901f6)) (q (ReplayFast.packedGroup 5 0x4a007c007002e0034005800f0002002c03f8b2d13160052007c0010006359c00784631649003e000800f124a2972003c00b000e131c6b3801580fe00144714013800a23c2003c00100fe2cb4386800100fe2cb400b800d000a003c0098999000e24d4241400f800200644d1893508fa1d3a005c001000a01fc4458a271416131c58c400781960006003817f0001001e0088337092a124400a80b5004e2f1403c8007015606ea003c011066e02d424884771b361254026801f014e00140018a4f002e002c006802303ea02040108177004a003c20c80068043008c008801f014e0204002805c802b001405e81a3000200442488621066e000c0108326801f004410e800e8003000c0008523000a05ac28f811f002a007c09583cf005200440b04029802a0d4c09f40158002148c0d6801f002a12cc01580e5014e0cdc08b8028805700040d685230966007c00a816b0a3e0f3c0088337005300ac7c64001803e00a40d780e3014e00540ca86ed003614bc19b8495015602d40008005035a064c25d802d025200e2014c12b00522d24095802f0053038c00f801b0a5e065c014402f8256004400f86ed092a029c0b081c70d3a00060008042805b0efc25d8d6e8053008c0e340258a262be2000c13b0001008e10780008037052c0004017840a0002008c10b0001003e6a38d291abe34d467886bb1a2500361058000801707ec0004007813205d2002c0e10001000e02d80018012001c000800d00fe001400181b5002e0534019800b001e03ec00184a9006617f4242846d1419003e00b80010006003403f81b5000a00cc0a6800b095217f4471400b86b20e541c88938800f0034000807f036a00141d3802f002d00160198003001a053400081b5003e01fc00b8005001e001c005400f8f0a359c432400b99f201cc66440078066000c006814d000206d43dc820d040e07f400387fb001d0016000800d003e000c0a6800503fa00fc008802305be2b3c0b480290016006a011c003029a1ee460481708037000400681b5003e000c0a6810500fe008c0fe8011000e019416f8acf02d205f4294808f07a6159c0238b52801700340a48208800b003400b8149000a0e54104807f003e04bc0ac83e11ab10016005807f003e00cc0028ba1172e27444d58a32800b002c00b800d00fe007c001814d003606cc69e802d004a03ec473800510f9009600f802d00fe00944e5874f1389009603f801f10122d445c7802501e100b60198093145a25d450a802584ce0efc796401b8016005c006801f00060534019802500363d7428c8f651c4a014407d80930e2225d2012c017000612a462e85b10636) (q (ReplayFast.packedGroup 2 0x403f80030016004400d80090046001c364800f001a29cc52c8533072a1d144d58a49039a25f2006c013001e001c00b800d001201fc0058015172e249400e8001011624d44cf40158002002c009800f000e002403f80151652040c57f40158002002c004800f15d2001c0028b3d0212122a009c00f0012) (ReplayFast.packedGroup 1 0x6601fc00f800500060002002c0050016000c5c7800711cd00060008b32800f03ec26388848007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32057 : (runProg 6 (evenMask 217) (s32057,get4 s32057 0) p32057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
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
  have good : Claims4 f s32057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4555 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5376,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1905,(R Z6114 u74 74),Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R (R Z7095 u74 74) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z265,Z4788,Z265,Z265⟩,⟨(R u84 Z1219 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,Z6426,Z2136,Z2136⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩,⟨⟨Z461,Z4941,Z461,Z461⟩,⟨Z1432,Z5741,Z1432,Z1432⟩,⟨(R Z2346 u110 110),(R Z6744 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3689,Z7608,Z3689,Z3689⟩⟩,⟨⟨(R u80 Z796 80),Z5224,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1701 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2697 116),(R (R Z6889 u74 74) u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R Z4218 u107 107),Z7781,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z5402 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1957,Z6180,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R (R Z7133 u28 28) u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R (R Z4837 u63 63) u127 127),Z297,Z297⟩,⟨(R u121 Z1270 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2208,Z6502,Z2208,Z2208⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z4978 u63 63) u127 127),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5770,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6775,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3931,(R Z7661 u85 85),Z3931,Z3931⟩⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R (R Z5867 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2751,(R Z6920 u85 85),Z2751,Z2751⟩,Z4275⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4692 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6252,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7180,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4869 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5615,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2254,Z6578,Z2254,Z2254⟩,⟨Z3489,(R Z7506 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R Z596 u74 74),(R (R Z5020 u63 63) u127 127),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1584,(R Z5794 u107 107),Z1584,Z1584⟩,⟨(R u121 Z2542 121),(R Z6829 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4014 u107 107),Z7712,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨Z897,Z5299,Z897,Z897⟩,⟨Z1776,(R Z5984 u85 85),Z1776,Z1776⟩,⟨Z2821,(R Z6993 u28 28),Z2821,Z2821⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4741,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1177 u85 85),(R Z5474 u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u40 Z2044 40),Z6374,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z3204 126),(R Z7248 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4892,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R Z5652 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6713 u74 74),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3550,(R (R Z7568 u28 28) u85 85),Z3550,Z3550⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5053 u63 63) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u80 Z1642 80),(R (R Z5822 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2602 116),Z6852,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4080,(R Z7750 u28 28),Z4080,Z4080⟩⟩,⟨⟨(R u84 Z944 84),Z5338,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6020,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2877 u127 127),(R (R Z7043 u28 28) u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4578,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1013 84),Z5380,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1914,(R Z6128 u74 74),Z1914,Z1914⟩,⟨(R u121 Z2951 121),(R (R Z7107 u74 74) u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,Z4797,Z270,Z270⟩,⟨Z1223,Z5540,Z1223,Z1223⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7309,Z3353,Z3353⟩⟩,⟨⟨Z499,Z4948,Z499,Z499⟩,⟨Z1436,(R (R Z5746 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2403,Z6751,Z2403,Z2403⟩,⟨Z3756,Z7619,Z3756,Z3756⟩⟩,⟨⟨(R u80 Z800 80),Z5244,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1712,(R (R Z5852 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6893 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4239,Z7793,Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5409,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6196 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7139 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4853,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5581,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3415,(R Z7361 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z555,Z4989,Z555,Z555⟩,⟨(R (R Z1497 u85 85) u94 94),Z5776,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u80 Z2487 80),Z6800,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3976,(R Z7677 u85 85),Z3976,Z3976⟩⟩,⟨⟨(R u65 Z853 65),(R Z5279 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R (R Z5871 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2770 u85 85),Z6926,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4707 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z5461,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6268,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3105 116),Z7208,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4874 u107 107),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1358,(R (R Z5631 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2258,Z6604,Z2258,Z2258⟩,⟨Z3501,(R Z7523 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z620,(R (R Z5035 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),Z6835,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4038,(R Z7733 u28 28),Z4038,Z4038⟩⟩,⟨⟨(R u84 Z903 84),Z5305,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5992 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2848,(R Z7000 u28 28),Z2848,Z2848⟩,Z4358⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4749,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1198,(R (R Z5487 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u40 Z2054 40),Z6390,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z3303 126),(R Z7253 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4898,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5714,Z1393,Z1393⟩,⟨Z2306,Z6720,Z2306,Z2306⟩,⟨Z3610,Z7582,Z3610,Z3610⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5197,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z5828,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6859,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R Z4088 u107 107),(R Z7756 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z969,Z5348,Z969,Z969⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨(R u116 Z2905 116),(R Z7054 u74 74),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4591 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),(R Z5387 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1922,(R Z6144 u74 74),Z1922,Z1922⟩,⟨(R u121 Z2955 121),(R (R Z7118 u28 28) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,Z4811,Z289,Z289⟩,⟨Z1232,(R (R Z5550 u63 63) u127 127),Z1232,Z1232⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6460 u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3375,Z7326,Z3375,Z3375⟩⟩,⟨⟨Z515,Z4956,Z515,Z515⟩,⟨(R u84 Z1440 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2423,Z6757,Z2423,Z2423⟩,⟨Z3823,(R (R Z7645 u28 28) u85 85),Z3823,Z3823⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z5264,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u36 Z1723 36),Z5857,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2731,(R Z6898 u74 74),Z2731,Z2731⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4662,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5414 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1977,Z6210,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7148 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4860,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,(R (R Z5585 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2246,(R Z6542 u28 28),Z2246,Z2246⟩,⟨Z3427,Z7384,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z577 80),Z5010,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1554,Z5781,Z1554,Z1554⟩,⟨Z2507,Z6810,Z2507,Z2507⟩,⟨Z3990,(R Z7693 u28 28),Z3990,Z3990⟩⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨(R Z1764 u100 100),(R Z5960 u74 74),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2806 126),Z6964,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4308⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4719 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1148 7),Z5466,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6292,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3120,Z7221,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z361 71),Z4881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1368,(R (R Z5637 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u36 Z2262 36),Z6632,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3517,(R Z7528 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z631,Z5043,Z631,Z631⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2570,(R Z6841 u28 28),Z2570,Z2570⟩,⟨Z4055,(R Z7738 u28 28),Z4055,Z4055⟩⟩,⟨⟨Z909,(R (R Z5311 u63 63) u127 127),Z909,Z909⟩,⟨(R Z1817 u107 107),Z6000,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2854,Z7006,Z2854,Z2854⟩,Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4775 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),Z5495,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),(R Z6404 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3315 u127 127),Z7259,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z441,(R (R Z4902 u63 63) u127 127),Z441,Z441⟩,⟨Z1424,Z5730,Z1424,Z1424⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6725,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R Z7591 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5205,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5834 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2646 116),Z6866,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4116,(R Z7767 u28 28),Z4116,Z4116⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5364 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,(R Z6056 u85 85),Z1894,Z1894⟩,⟨(R u116 Z2917 116),(R Z7062 u74 74),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4599 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5396 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u40 Z1928 40),(R Z6160 u74 74),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2959 121),(R (R Z7128 u28 28) u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,Z4824,Z293,Z293⟩,⟨(R u57 Z1245 57),Z5563,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,(R Z6484 u85 85),Z2196,Z2196⟩,⟨Z3382,(R Z7337 u85 85),Z3382,Z3382⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4965 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1459,(R Z5757 u107 107),Z1459,Z1459⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6769 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3866,(R Z7652 u85 85),Z3866,Z3866⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5270,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1743,(R (R Z5862 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6910,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5422 u107 107),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6232,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z3046 121),(R Z7159 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4864,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5606,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2250 36),(R Z6554 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3445,Z7495,Z3445,Z3445⟩⟩,⟨⟨Z582,Z5016,Z582,Z582⟩,⟨Z1574,(R (R Z5785 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6818 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4006,Z7698,Z4006,Z4006⟩⟩,⟨⟨(R Z888 u20 20),Z5294,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1768 36),Z5974,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u126 Z2813 126),(R Z6976 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4729 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z5470,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6360,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u126 Z3195 126),(R Z7235 u85 85),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4888 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z5643,Z1384,Z1384⟩,⟨Z2287,Z6664,Z2287,Z2287⟩,⟨Z3524,Z7535,Z3524,Z3524⟩⟩,⟨⟨(R Z646 u79 79),Z5047,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1637,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1637,Z1637⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6847 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4060,(R Z7744 u28 28),Z4060,Z4060⟩⟩,⟨⟨(R Z938 u20 20),Z5324,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6008,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R Z2872 u127 127),Z7023,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4781,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z6416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z7266,Z3320,Z3320⟩⟩,⟨⟨Z453,Z4933,Z453,Z453⟩,⟨(R u84 Z1428 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,(R (R Z6738 u28 28) u74 74),Z2339,Z2339⟩,⟨Z3661,Z7597,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),Z5214,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6878,Z2665,Z2665⟩,⟨Z4192,Z7775,Z4192,Z4192⟩⟩,⟨⟨(R u84 Z1004 84),Z5370,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,Z6076,Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z7086 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4556 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),Z5377,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1908,(R Z6120 u74 74),Z1908,Z1908⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7097 u28 28) u74 74),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z267,Z4791,Z267,Z267⟩,⟨(R u84 Z1220 84),Z5517,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2151,Z6428,Z2151,Z2151⟩,⟨Z3326,Z7279,Z3326,Z3326⟩⟩,⟨⟨Z462,Z4944,Z462,Z462⟩,⟨Z1433,(R (R Z5742 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2347,(R Z6745 u74 74),Z2347,Z2347⟩,⟨Z3691,Z7612,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z797 80),Z5227,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1703 65),Z5848,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6890 u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R Z4220 u107 107),Z7783,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5404,Z1079,Z1079⟩,⟨Z1960,Z6184,Z1960,Z1960⟩,⟨(R u121 Z2964 121),(R (R Z7134 u28 28) u74 74),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,Z4849,Z298,Z298⟩,⟨(R u121 Z1271 121),Z5577,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u171 171),Z6506,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3390,(R Z7356 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z546,Z4980,Z546,Z546⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5772,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2454,(R Z6794 u85 85),Z2454,Z2454⟩,⟨(R Z3939 u107 107),(R Z7667 u85 85),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5276 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z5868 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2766,Z6921,Z2766,Z2766⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4693,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6256 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7181,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z334,(R Z4870 u107 107),Z334,Z334⟩,⟨Z1341,(R (R Z5616 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2255,Z6580,Z2255,Z2255⟩,⟨Z3491,(R Z7512 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z599,(R Z5022 u107 107),Z599,Z599⟩,⟨Z1590,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2544 121),Z6831,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4019,Z7714,Z4019,Z4019⟩⟩,⟨⟨Z899,Z5301,Z899,Z899⟩,⟨Z1777,Z5986,Z1777,Z1777⟩,⟨Z2825,(R Z6994 u28 28),Z2825,Z2825⟩,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4745,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5475 u107 107),Z1182,Z1182⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6376,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7249 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4893 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5710,Z1390,Z1390⟩,⟨(R (R Z2293 u100 100) u107 107),Z6714,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3551,(R Z7572 u85 85),Z3551,Z3551⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨(R u80 Z1649 80),Z5824,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2611,Z6855,Z2611,Z2611⟩,⟨Z4083,(R Z7751 u28 28),Z4083,Z4083⟩⟩,⟨⟨(R u84 Z945 84),Z5341,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1833 36),Z6026,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2878,(R Z7044 u74 74),Z2878,Z2878⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4584,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5381 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1919,(R (R Z6130 u28 28) u74 74),Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R (R (R Z7108 u28 28) u74 74) u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z272,(R (R Z4798 u63 63) u127 127),Z272,Z272⟩,⟨Z1224,(R Z5542 u107 107),Z1224,Z1224⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7314,Z3357,Z3357⟩⟩,⟨⟨Z500,Z4949,Z500,Z500⟩,⟨(R u84 Z1437 84),Z5747,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2405,Z6753,Z2405,Z2405⟩,⟨Z3757,Z7620,Z3757,Z3757⟩⟩,⟨⟨(R u80 Z801 80),Z5245,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u36 Z1715 36),Z5853,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6894 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4240,Z7799,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4647 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6200,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7142 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4856,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z5582,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z6532,Z2243,Z2243⟩,⟨Z3422,Z7364,Z3422,Z3422⟩⟩,⟨⟨Z561,(R (R Z4990 u63 63) u127 127),Z561,Z561⟩,⟨(R (R Z1498 u85 85) u94 94),Z5777,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u80 Z2490 80),(R Z6806 u85 85),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3982,(R Z7688 u28 28),Z3982,Z3982⟩⟩,⟨⟨(R Z859 u85 85),(R Z5281 u107 107),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1761 u100 100),(R (R Z5872 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2771 u85 85),(R Z6949 u28 28),(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4709,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6270,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3114 116),Z7209,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,Z5632,Z1359,Z1359⟩,⟨(R u36 Z2259 36),Z6614,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3503,(R Z7524 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z621,Z5038,Z621,Z621⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5803 u107 107),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2551 121),Z6836,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4042,(R Z7734 u28 28),Z4042,Z4042⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5306 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1814 u100 100),Z5994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2850 u63 63),Z7001,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4364⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4750 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1202,Z5491,Z1202,Z1202⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨(R u126 Z3304 126),(R Z7254 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4899,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1421,Z5715,Z1421,Z1421⟩,⟨Z2308,(R Z6721 u28 28),Z2308,Z2308⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5198,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R (R Z5831 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2635 u52 52) u179 179),Z6860,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4092,(R Z7758 u28 28),Z4092,Z4092⟩⟩,⟨⟨(R u84 Z997 84),Z5350,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6048,Z1885,Z1885⟩,⟨Z2908,(R Z7057 u74 74),Z2908,Z2908⟩,(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4592 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z5388 u107 107),Z1030,Z1030⟩,⟨Z1923,(R Z6146 u74 74),Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R Z7119 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R Z4812 u63 63) u127 127),Z290,Z290⟩,⟨Z1235,(R Z5552 u107 107),Z1235,Z1235⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6464 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3376,(R Z7332 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z518,Z4960,Z518,Z518⟩,⟨Z1443,(R (R Z5752 u63 63) u127 127),Z1443,Z1443⟩,⟨(R Z2425 u63 63),Z6758,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3824,(R (R Z7646 u28 28) u85 85),Z3824,Z3824⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5266,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u36 Z1724 36),Z5858,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2732,(R Z6900 u74 74),Z2732,Z2732⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R (R Z5416 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6212,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3032 57),(R Z7152 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5586 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2247 36),(R Z6544 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3428,Z7385,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z5011 u63 63) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1555,(R (R Z5782 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u57 Z2509 57),Z6811,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3992,(R Z7694 u28 28),Z3992,Z3992⟩⟩,⟨⟨Z884,(R (R Z5291 u63 63) u127 127),Z884,Z884⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨(R u126 Z2807 126),Z6965,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4720 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1149 7),Z5467,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),Z6350,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7231 u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4882 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1372,Z5639,Z1372,Z1372⟩,⟨Z2280,Z6638,Z2280,Z2280⟩,⟨Z3519,(R Z7530 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z632,Z5044,Z632,Z632⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6842 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7740 u28 28),Z4056,Z4056⟩⟩,⟨⟨Z910,(R (R Z5312 u63 63) u127 127),Z910,Z910⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6002,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2855,Z7010,Z2855,Z2855⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4777,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,Z5496,Z1206,Z1206⟩,⟨(R u57 Z2100 57),Z6408,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,Z7261,Z3317,Z3317⟩⟩,⟨⟨Z446,(R (R Z4903 u63 63) u127 127),Z446,Z446⟩,⟨(R u84 Z1425 84),(R (R Z5731 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6727,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R Z7593 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),Z5206,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1680 u161 161),(R (R Z5836 u63 63) u127 127),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u116 Z2647 116),Z6868,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R (R Z4118 u63 63) u127 127),Z7769,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z1001 84),Z5366,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1895,Z6060,Z1895,Z1895⟩,⟨(R u116 Z2922 116),(R (R Z7083 u74 74) u85 85),(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4610 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,Z5397,Z1047,Z1047⟩,⟨(R u40 Z1937 40),(R Z6168 u74 74),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2960 121),(R (R Z7129 u28 28) u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R (R Z4825 u63 63) u127 127),Z294,Z294⟩,⟨(R u57 Z1248 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6492 u85 85),Z2198,Z2198⟩,⟨Z3384,Z7347,Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4969,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1461,(R Z5759 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6771,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3868,(R Z7654 u85 85),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z814 1),Z5271,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5863,Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6911,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4683,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5423,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u7 Z1990 7),Z6240,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7162 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4865,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1336 u94 94),(R (R Z5607 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2251 36),(R Z6560 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3446,(R (R Z7502 u28 28) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z589 80),Z5017,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1579 u63 63),Z5786,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2521 57),(R (R Z6819 u28 28) u85 85),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z4008,Z7699,Z4008,Z4008⟩⟩,⟨⟨(R u84 Z891 84),Z5295,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1770 36),Z5976,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u126 Z2815 126),(R Z6982 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5471,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6364 u28 28),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u126 Z3197 126),(R Z7238 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4889,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1385,(R (R Z5646 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2289 u100 100) u107 107),Z6672,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3545,Z7540,Z3545,Z3545⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5050 u63 63) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u80 Z1638 80),(R Z5814 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2589 116),Z6848,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4064,(R Z7745 u28 28),Z4064,Z4064⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5326 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6014,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2873 u127 127),Z7026,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4782,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,Z5504,Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z6418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7268,Z3321,Z3321⟩⟩,⟨⟨Z456,Z4934,Z456,Z456⟩,⟨(R u84 Z1429 84),Z5738,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2342 u110 110),(R Z6740 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3663,Z7598,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),Z5216,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5840,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),(R Z6884 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4196,Z7776,Z4196,Z4196⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5371,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1900,Z6080,Z1900,Z1900⟩,⟨(R u57 Z2941 57),(R Z7087 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4559,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5378,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1909,(R (R Z6122 u74 74) u85 85),Z1909,Z1909⟩,⟨(R u121 Z2949 121),(R Z7100 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,Z4793,Z268,Z268⟩,⟨(R u84 Z1221 84),Z5532,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6436,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7280,Z3351,Z3351⟩⟩,⟨⟨Z465,Z4946,Z465,Z465⟩,⟨(R u84 Z1434 84),Z5743,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,Z6748,Z2401,Z2401⟩,⟨Z3696,Z7614,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z798 80),Z5233,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1704 65),(R (R Z5849 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6891 u28 28) u74 74),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4224,Z7784,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨Z1969,(R Z6188 u85 85),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7136 u28 28) u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4850 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),Z5578,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u171 171),Z6508,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3412,(R Z7358 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z548,Z4984,Z548,Z548⟩,⟨Z1485,(R (R Z5773 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u40 Z2459 40),(R Z6796 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3967,(R Z7674 u85 85),Z3967,Z3967⟩⟩,⟨⟨(R u65 Z847 65),(R Z5277 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5869,Z1758,Z1758⟩,⟨(R Z2767 u85 85),(R Z6922 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4695,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),Z5454,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6260,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7182,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4871 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,(R Z5618 u107 107),Z1352,Z1352⟩,⟨(R u36 Z2256 36),Z6592,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨Z609,(R Z5025 u107 107),Z609,Z609⟩,⟨(R Z1600 u79 79),(R Z5798 u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2547 121),Z6832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4020,Z7715,Z4020,Z4020⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5302 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z5988,Z1791,Z1791⟩,⟨Z2826,(R Z6995 u28 28),Z2826,Z2826⟩,Z4348⟩⟩,⟨⟨⟨Z141,Z4746,Z141,Z141⟩,⟨Z1196,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1196,Z1196⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6380,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u126 Z3301 126),(R Z7250 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4896,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5712,Z1391,Z1391⟩,⟨(R Z2294 u100 100),Z6717,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3608,(R Z7578 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z657,(R (R Z5055 u63 63) u127 127),Z657,Z657⟩,⟨(R u80 Z1651 80),Z5826,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,⟨Z4084,(R Z7753 u28 28),Z4084,Z4084⟩⟩,⟨⟨(R u84 Z948 84),Z5345,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6028,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u40 Z2888 40),(R Z7046 u74 74),(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4588 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5384 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1920,(R (R Z6132 u28 28) u74 74),Z1920,Z1920⟩,⟨(R u121 Z2953 121),(R (R Z7109 u74 74) u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z285,Z4807,Z285,Z285⟩,⟨(R u84 Z1226 84),Z5545,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2164,(R Z6452 u85 85),Z2164,Z2164⟩,⟨Z3372,(R Z7320 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z503,Z4950,Z503,Z503⟩,⟨(R u84 Z1438 84),Z5748,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2412,(R Z6754 u28 28),Z2412,Z2412⟩,⟨Z3820,(R (R Z7633 u28 28) u85 85),Z3820,Z3820⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5246 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1717,Z5854,Z1717,Z1717⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6895 u74 74),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4243,Z7827,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4648 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5411 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),Z6204,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3020 57),(R Z7145 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4857,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2244 36),(R Z6536 u28 28),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3424,Z7367,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z5002,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨(R Z1499 u85 85),(R (R Z5778 u63 63) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u80 Z2499 80),Z6807,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3984,(R Z7690 u28 28),Z3984,Z3984⟩⟩,⟨⟨Z864,(R Z5282 u107 107),Z864,Z864⟩,⟨(R Z1762 u100 100),Z5954,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2800 126),Z6950,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4711,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6272,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3115 116),(R Z7217 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4877,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1361,Z5634,Z1361,Z1361⟩,⟨(R u36 Z2260 36),Z6620,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3505,(R Z7525 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z623,Z5040,Z623,Z623⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5804 u107 107),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2556,(R Z6839 u28 28),Z2556,Z2556⟩,⟨Z4044,(R Z7735 u28 28),Z4044,Z4044⟩⟩,⟨⟨(R u84 Z905 84),Z5308,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5996,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2851 u63 63),Z7003,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4773,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1203 u20 20),(R (R Z5493 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),Z6398,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3305 126),(R Z7256 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4900 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z6723,Z2310,Z2310⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5202,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z5832,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),Z6863,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4100,(R Z7763 u28 28),Z4100,Z4100⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5351 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z6050,Z1888,Z1888⟩,⟨(R u116 Z2909 116),(R (R Z7058 u28 28) u74 74),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R Z4519 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4594 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1032,Z1032⟩,⟨Z1924,(R Z6148 u74 74),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7121 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,Z4816,Z291,Z291⟩,⟨(R u57 Z1239 57),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6468 u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3378,(R (R Z7333 u28 28) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z519,Z4963,Z519,Z519⟩,⟨Z1447,(R Z5754 u107 107),Z1447,Z1447⟩,⟨(R Z2427 u63 63),Z6760,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3825,(R (R Z7648 u28 28) u85 85),Z3825,Z3825⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R Z5267 u63 63) u127 127),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u36 Z1726 36),(R (R Z5859 u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2735,Z6901,Z2735,Z2735⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4671 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5417 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6220,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3033 57),(R Z7154 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5598,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2248,(R Z6546 u28 28),Z2248,Z2248⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z579 80),Z5013,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1556,Z5783,Z1556,Z1556⟩,⟨(R u57 Z2512 57),Z6812,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3996,(R Z7696 u28 28),Z3996,Z3996⟩⟩,⟨⟨(R Z885 u20 20),Z5292,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1766 36),Z5964,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u126 Z2809 126),(R Z6971 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5468,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6352,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7232 u85 85),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4886,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z5641,Z1373,Z1373⟩,⟨Z2281,Z6644,Z2281,Z2281⟩,⟨Z3521,Z7531,Z3521,Z3521⟩⟩,⟨⟨Z635,Z5045,Z635,Z635⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5811 u107 107),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6844 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4058,(R Z7741 u28 28),Z4058,Z4058⟩⟩,⟨⟨Z915,Z5319,Z915,Z915⟩,⟨(R u36 Z1820 36),Z6004,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2863,Z7016,Z2863,Z2863⟩,Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4779,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),Z5497,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2115 121),(R Z6410 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨Z450,Z4921,Z450,Z450⟩,⟨Z1426,Z5734,Z1426,Z1426⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6728,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R Z7594 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5207 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2649 116),Z6870,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7770,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z1002 84),Z5367,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R Z6064 u28 28),Z1897,Z1897⟩,⟨(R Z2928 u104 104),(R Z7084 u74 74),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4614 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,Z5399,Z1049,Z1049⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6172,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R (R Z7130 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,Z4834,Z295,Z295⟩,⟨(R u121 Z1265 121),(R (R Z5571 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,(R Z6496 u28 28),Z2202,Z2202⟩,⟨Z3385,(R Z7353 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z543 u107 107),Z4976,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1464,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1464,Z1464⟩,⟨(R (R Z2451 u79 79) u127 127),Z6772,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3895,(R Z7656 u85 85),Z3895,Z3895⟩⟩,⟨⟨(R u1 Z817 1),Z5273,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5864,Z1746,Z1746⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6918,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4271⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),Z5427,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z6244,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z7176 u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5610,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2252,(R Z6568 u28 28),Z2252,Z2252⟩,⟨Z3447,(R Z7503 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z590 80),Z5018,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1580,(R (R Z5787 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u121 Z2538 121),(R Z6822 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z4011,Z7701,Z4011,Z4011⟩⟩,⟨⟨(R u84 Z892 84),Z5296,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1771 36),Z5978,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2816 126),Z6986,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6368,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u126 Z3200 126),Z7241,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,Z4890,Z387,Z387⟩,⟨Z1387,(R (R Z5649 u63 63) u127 127),Z1387,Z1387⟩,⟨(R (R Z2290 u100 100) u107 107),Z6692,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3546,Z7546,Z3546,Z3546⟩⟩,⟨⟨(R Z649 u79 79),Z5051,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u80 Z1640 80),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2598 116),Z6849,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4068,(R Z7747 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R Z942 u20 20),Z5330,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1827 36),Z6016,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2875 u127 127),(R Z7037 u74 74),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4783 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R (R Z5505 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z6422,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7272,Z3322,Z3322⟩⟩,⟨⟨Z457,Z4935,Z457,Z457⟩,⟨Z1430,Z5739,Z1430,Z1430⟩,⟨(R Z2344 u110 110),(R Z6741 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3665,Z7599,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),Z5219,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),(R Z6885 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4211,Z7778,Z4211,Z4211⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5372 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1902,Z6092,Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z7088 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5379,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1911,(R (R Z6124 u74 74) u85 85),Z1911,Z1911⟩,⟨(R u121 Z2950 121),(R Z7101 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z269,Z4794,Z269,Z269⟩,⟨Z1222,Z5534,Z1222,Z1222⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6440,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7308 u85 85),Z3352,Z3352⟩⟩,⟨⟨Z493,Z4947,Z493,Z493⟩,⟨(R u84 Z1435 84),Z5745,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,Z6750,Z2402,Z2402⟩,⟨Z3754,Z7615,Z3754,Z3754⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5234 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1706,(R (R Z5851 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6892 u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4228,Z7791,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4623,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5407 u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R Z1971 u104 104) u110 110),Z6192,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7138 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4852,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u171 171),Z6512,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3413,(R Z7359 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z550,Z4985,Z550,Z550⟩,⟨(R (R Z1495 u85 85) u94 94),Z5775,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6799,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3975,(R Z7675 u85 85),Z3975,Z3975⟩⟩,⟨⟨(R u65 Z851 65),(R Z5278 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R (R Z5870 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2769 u85 85),Z6923,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4698,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R Z5455 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6264,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7205 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4872 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1355,Z1355⟩,⟨(R u36 Z2257 36),Z6600,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3500,(R Z7522 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z615,(R (R (R Z5028 u63 63) u107 107) u127 127),Z615,Z615⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5800 u107 107),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z6833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4022,Z7722,Z4022,Z4022⟩⟩,⟨⟨(R u84 Z902 84),Z5303,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,(R Z5990 u28 28),Z1803,Z1803⟩,⟨Z2837,(R Z6997 u28 28),Z2837,Z2837⟩,Z4356⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4747,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1197,Z5484,Z1197,Z1197⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6386,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u126 Z3302 126),(R Z7251 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4897 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z5713,Z1392,Z1392⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3609,Z7581,Z3609,Z3609⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5056 u63 63) u127 127),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1652 80),(R (R Z5827 u63 63) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2632,Z6857,Z2632,Z2632⟩,⟨(R Z4086 u107 107),(R Z7755 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u84 Z952 84),Z5346,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7047 u74 74),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4590 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5386 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1921,(R Z6136 u74 74),Z1921,Z1921⟩,⟨(R u121 Z2954 121),(R (R Z7112 u74 74) u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,Z4808,Z287,Z287⟩,⟨Z1228,Z5549,Z1228,Z1228⟩,⟨(R Z2183 u110 110),(R (R Z6456 u28 28) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z514,(R (R Z4951 u63 63) u127 127),Z514,Z514⟩,⟨Z1439,(R (R Z5749 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2414,Z6756,Z2414,Z2414⟩,⟨Z3821,(R Z7637 u85 85),Z3821,Z3821⟩⟩,⟨⟨(R u80 Z804 80),Z5258,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1718,(R (R Z5856 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2719,(R Z6897 u74 74),Z2719,Z2719⟩,⟨Z4246,Z7829,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u110 110),Z6208,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z3021 57),(R Z7146 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4859 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1282,Z5584,Z1282,Z1282⟩,⟨Z2245,(R Z6538 u28 28),Z2245,Z2245⟩,⟨Z3425,Z7377,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),Z5008,(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨Z1553,Z5779,Z1553,Z1553⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6808 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3988,(R Z7691 u28 28),Z3988,Z3988⟩⟩,⟨⟨Z873,(R (R (R Z5284 u63 63) u107 107) u127 127),Z873,Z873⟩,⟨Z1763,Z5956,Z1763,Z1763⟩,⟨(R u126 Z2803 126),(R Z6961 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z5464 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6284,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3117 116),Z7220,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4878,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5636,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2261,Z6628,Z2261,Z2261⟩,⟨Z3506,(R Z7527 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z625,(R (R Z5041 u63 63) u127 127),Z625,Z625⟩,⟨Z1606,(R Z5805 u107 107),Z1606,Z1606⟩,⟨Z2560,(R Z6840 u28 28),Z2560,Z2560⟩,⟨(R (R Z4048 u63 63) u127 127),(R Z7737 u28 28),(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5309 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5998,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2852,Z7005,Z2852,Z2852⟩,Z4380⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4774,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1204 u20 20),Z5494,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u57 Z2089 57),Z6400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),Z7258,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z436 u74 74),Z4901,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1423,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1423,Z1423⟩,⟨Z2313,Z6724,Z2313,Z2313⟩,⟨Z3644,(R Z7590 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z680 80),Z5204,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),Z5833,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),Z6865,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4108,(R Z7765 u28 28),Z4108,Z4108⟩⟩,⟨⟨(R u84 Z999 84),Z5363,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,Z6052,Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R Z7061 u74 74),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4520 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4595 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z5395,Z1044,Z1044⟩,⟨(R u40 Z1925 40),(R Z6156 u74 74),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2958 121),(R Z7122 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4817 u107 107),Z292,Z292⟩,⟨(R u57 Z1242 57),Z5562,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6472 u85 85),Z2194,Z2194⟩,⟨Z3380,(R Z7334 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z522,Z4964,Z522,Z522⟩,⟨Z1458,(R Z5756 u107 107),Z1458,Z1458⟩,⟨Z2429,Z6761,Z2429,Z2429⟩,⟨Z3854,(R (R Z7649 u28 28) u85 85),Z3854,Z3854⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5268 u107 107),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1729,(R (R Z5861 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2738,Z6909,Z2738,Z2738⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4672 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5420,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6224,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3034 57),(R Z7155 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4863,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5604,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2249,(R Z6548 u28 28),Z2249,Z2249⟩,⟨Z3443,Z7494,Z3443,Z3443⟩⟩,⟨⟨Z581,Z5015,Z581,Z581⟩,⟨Z1559,Z5784,Z1559,Z1559⟩,⟨(R u57 Z2515 57),Z6814,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3998,Z7697,Z3998,Z3998⟩⟩,⟨⟨(R Z887 u20 20),Z5293,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1767 36),Z5968,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u126 Z2812 126),(R (R Z6972 u28 28) u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4727 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5469,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2033 40),(R Z6356 u85 85),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7234 u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4887,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1378,(R (R Z5642 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2284,Z6652,Z2284,Z2284⟩,⟨Z3522,Z7533,Z3522,Z3522⟩⟩,⟨⟨Z644,(R (R Z5046 u63 63) u127 127),Z644,Z644⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5812 u107 107),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6845 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4059,(R Z7742 u28 28),Z4059,Z4059⟩⟩,⟨⟨Z917,Z5321,Z917,Z917⟩,⟨(R u36 Z1822 36),Z6006,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2864,Z7018,Z2864,Z2864⟩,Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4780,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1208 u20 20),(R (R Z5498 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6412 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨Z452,Z4931,Z452,Z452⟩,⟨Z1427,Z5736,Z1427,Z1427⟩,⟨Z2336,(R Z6731 u74 74),Z2336,Z2336⟩,⟨Z3651,(R Z7596 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z720 7),Z5211,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6873,Z2658,Z2658⟩,⟨(R (R Z4120 u63 63) u127 127),Z7772,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5369,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1898,Z6068,Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R (R Z7085 u28 28) u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4616 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5401,Z1076,Z1076⟩,⟨Z1956,Z6178,Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R (R Z7131 u28 28) u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4836,Z296,Z296⟩,⟨(R u121 Z1268 121),Z5575,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6500,Z2207,Z2207⟩,⟨Z3386,(R Z7354 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4977,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5767 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6773,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3915,(R Z7659 u85 85),Z3915,Z3915⟩⟩,⟨⟨(R u1 Z823 1),Z5274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R (R Z5865 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2746,Z6919,Z2746,Z2746⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4691 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6248 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7178 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4867 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5611,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u36 Z2253 36),Z6576,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3449,(R Z7505 u85 85),Z3449,Z3449⟩⟩,⟨⟨(R u80 Z591 80),Z5019,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1581,(R (R Z5788 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2541 121),(R Z6823 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4012,Z7708,Z4012,Z4012⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5297 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1773 36),Z5980,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2818 126),(R Z6992 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4737,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5473 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6370,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u126 Z3201 126),Z7242,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4891,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R Z5651 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2291 u107 107),Z6708,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3547,Z7548,Z3547,Z3547⟩⟩,⟨⟨Z650,Z5052,Z650,Z650⟩,⟨Z1641,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1641,Z1641⟩,⟨(R u116 Z2599 116),Z6850,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4079,(R Z7748 u28 28),Z4079,Z4079⟩⟩,⟨⟨Z943,Z5336,Z943,Z943⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6018,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R Z2876 u127 127),(R (R Z7041 u74 74) u85 85),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4430⟩⟩,⟨⟨⟨Z247,Z4785,Z247,Z247⟩,⟨Z1217,(R (R Z5507 u63 63) u127 127),Z1217,Z1217⟩,⟨(R Z2131 u107 107),Z6424,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3324,Z7274,Z3324,Z3324⟩⟩,⟨⟨Z459,(R (R Z4936 u63 63) u127 127),Z459,Z459⟩,⟨(R u84 Z1431 84),Z5740,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2345 u110 110),(R Z6742 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3670,Z7601,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z5221 u63 63) u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1700 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6888 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4216,Z7779,Z4216,Z4216⟩⟩,⟨⟨(R u84 Z1007 84),Z5374,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1903,Z6100,Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z7089 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4554 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32057 ok32057)
