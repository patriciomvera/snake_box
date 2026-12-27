import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470121500) (lf 999889283538272292) (lf 90117)) (node (lf 99517413531813) (lf 8264952085320225423400) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 15435874362) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 138002668584992) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 100064886997046) (lf 7674755370644922777670) (lf 352267)) (node (lf 33538393350187) (lf 8855473075661373751336) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486623812) (lf 123158188081248) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7449862207) (lf 1130531063778312272) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403111059) (lf 136348770959450) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 7822239241346715402292) (lf 3557187621) (lf 3557187621)) (node (lf 6376087631) (lf 1080980466318475348) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 8781587002582412951560) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 85768618328092) (lf 1286173) (lf 1286173)) (node (lf 12819284126) (lf 1116991671688314932) (lf 12819284126) (lf 12819284126)) (node (lf 62129454243881) (lf 1130525561388253192) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391835) (lf 7969849205141493235732) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 92368036905000) (lf 1044931877552914470) (lf 1138823)) (node (lf 10847144912193109426215) (lf 1008898681950650408) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8707800064226900869260) (lf 1080981565829988410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 138001460477990) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 136348770959418) (lf 112710479093893) (lf 112710479093893)) (node (lf 792728653582860428) (lf 954857684640153644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 131955086458956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 675614713043927048) (lf 3449251) (lf 3449251))) (node (node (lf 12147990677) (lf 8264898035527627112476) (lf 12147990677) (lf 12147990677)) (node (lf 3691307031) (lf 918839889180065844) (lf 3691307031) (lf 3691307031)) (node (lf 1585320401054597152) (lf 1035951066443415642) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 105565330898998) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 1130514566540247052) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408231) (lf 1044917583901671446) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 1044953867785797670) (lf 1409392645)) (node (lf 2751766537) (lf 11275026472) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192781) (lf 13691781196) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 15033491552) (lf 1187979) (lf 1187979)) (node (lf 62125695688749) (lf 117659287601196) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 136353804124246) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 1044909887320227848) (lf 3162383) (lf 3162383))) (node (node (lf 12282159251) (lf 774704904928591900) (lf 12282159251) (lf 12282159251)) (node (lf 8120623145) (lf 126455917625396) (lf 8120623145) (lf 8120623145)) (node (lf 57731139018789) (lf 1080990361923141732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 6272586616372495335436) (lf 3178821) (lf 3178821))) (node (node (lf 14966841503) (lf 963856088875843612) (lf 14966841503) (lf 14966841503)) (node (lf 116561924366530) (lf 8486421108292781178934) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584211023) (lf 1130493676490096662) (lf 7584211023) (lf 7584211023)) (node (lf 3391859) (lf 765696601867157530) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7231862348606289805445) (lf 954862086109429812) (lf 8191291214212866113584) (lf 7231862348606289805445)) (node (lf 1044931881915941000) (lf 9150539916047970631720) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5839167571) (lf 116561118265428) (lf 5839167571) (lf 5839167571)) (node (lf 8121032793) (lf 1130531062570352702) (lf 8121032793) (lf 8121032793))) (node (node (lf 5436219409) (lf 1008922874092453972) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863656) (lf 9150548925446248644652) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1558297154224275530) (lf 131956831289446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 1071931485487153160) (lf 3490077) (lf 3490077))) (node (node (lf 14496727176) (lf 864791194482688028) (lf 14496727176) (lf 14496727176)) (node (lf 11584834534455803985946) (lf 8265105214304626065460) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135805726957799) (lf 138003608412254) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211601) (lf 8560081960708442816524) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 1080949679992946716) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 112163071557690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856716849) (lf 1130507970409906202) (lf 62129856716849) (lf 62129856716849)) (node (lf 3441021) (lf 93461307244576) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 85771235835932) (lf 8191147092427720228900) (lf 155659)) (node (lf 810742502202319010) (lf 9150395800859894513704) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388872717) (lf 963882476215304250) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 137999715450916) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 1105978) (lf 8191291228506517274698) (lf 1400971)) (node (lf 33538393350181) (lf 98967589650476) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311307415701) (lf 1080990367291932774) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 1130534363252768862) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 136348770959460) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 105565196337204) (lf 3557072917) (lf 3557072917)) (node (lf 15034212566) (lf 9150666041026793046100) (lf 15034212566) (lf 15034212566)) (node (lf 3457325) (lf 8560289124092278980616) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 12886179868) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567408) (lf 918834384642457654) (lf 12953567408) (lf 12953567408)) (node (lf 66527500738601) (lf 666609718516678668) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 8781695095570539806740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 11275395112) (lf 1044939574134423590) (lf 1204363)) (node (lf 2751782949) (lf 1080956277062320168) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 7114276922) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 138002668584998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 112163071557643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 94564711350316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441649815) (lf 123159530176596) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 7674521149379438624776) (lf 3383707) (lf 3383707))) (node (node (lf 14295670933) (lf 8855193845887406506012) (lf 14295670933) (lf 14295670933)) (node (lf 65425170161703) (lf 1008911881727639604) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709958095064) (lf 136347495727194) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211577) (lf 8559955859918876213260) (lf 3211577) (lf 3211577))) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1116998272918945846) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 1130485979774369812) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 7453340372176197894166) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 954857688062918700) (lf 1071984262045827110) (lf 4630683653)) (node (lf 7046832169) (lf 11275157544) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461298487312) (lf 15033958496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 126455380754476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136903762043093) (lf 16107044954) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 7231862342004387381256) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 98966515908636) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405189058061565992) (lf 7896125296833490157620) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 13134604255219358924836) (lf 1117024657037197418) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3293509) (lf 765688905285763084) (lf 3293509) (lf 3293509))) (node (node (lf 10625756950164884652048) (lf 1035913683048022044) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561924366468) (lf 9150548930943806783542) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960527) (lf 1130507970141470742) (lf 7449960527) (lf 7449960527)) (node (lf 3252619) (lf 765696601867206682) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 98965375451188) (lf 8781695110963702595632) (lf 1122313)) (node (lf 58827831877675) (lf 8855401018067335692328) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151171) (lf 1117009268706312276) (lf 5839151171) (lf 5839151171)) (node (lf 136905708437720) (lf 1130534361507938372) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11879456905) (lf 1008923973335646294) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1116987273641672748) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 136355548954736) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 8781415865796572561416) (lf 3244321) (lf 3244321))) (node (node (lf 50029725442067) (lf 7896026204447548293148) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124061) (lf 8855401024664405458996) (lf 4094124061) (lf 4094124061)) (node (lf 135805726941383) (lf 1130485978969063432) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 8781587004781436207116) (lf 3375445) (lf 3375445))) (node (node (lf 1017911383730454691) (lf 774711498777133096) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 58829979623499) (lf 123158187999290) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792259289136) (lf 1130517866014703642) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3359103) (lf 114354578309152) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 1080949681536499740) (lf 8560172045895129923620) (lf 548883)) (node (lf 810742502202318980) (lf 7527091329569755938856) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301387) (lf 1080976068271767610) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056437) (lf 1130512369127571492) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 9060433978) (lf 8781695128555888640080) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 8264952087519248678956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9003002017000365523092) (lf 1117024661869101168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 5682227753418909384712) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122323) (lf 6641584557038233780252) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751396) (lf 963869282075623476) (lf 134152566751396) (lf 134152566751396)) (node (lf 14967029918) (lf 1117010363385856086) (lf 14967029918) (lf 14967029918)) (node (lf 3244337) (lf 666609712812425228) (lf 3244337) (lf 3244337))) (node (node (lf 10478020865789331144716) (lf 105563585986588) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033730115) (lf 100062672142390) (lf 5033730115) (lf 5033730115)) (node (lf 136904835915945) (lf 1130488178260787212) (lf 136904835915945) (lf 136904835915945)) (node (lf 3514795) (lf 738672804811276310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 963862688294420520) (lf 999907975236206630) (lf 1597587)) (node (lf 26940786663433) (lf 954868685393788968) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 1130500274902138922) (lf 958517) (lf 958517))) (node (node (lf 253969) (lf 13691314252) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 963875884916981804) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 131955623329876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 6051225685288554807304) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957683957892) (lf 864785696924467228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104465887019158) (lf 1080969475765698612) (lf 104465887019158) (lf 104465887019158)) (node (lf 6913040483) (lf 136347495776346) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 675616912469835788) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 8265060165114212745244) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 12214550582) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 1130496974890811412) (lf 15906480301) (lf 15906480301)) (node (lf 3285391) (lf 7969903249436533407766) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 94567060504620) (lf 8560172049193664806954) (lf 11074084997)) (node (lf 97318121808009) (lf 8265060171711282511912) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556881) (lf 16107700336) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 1130531061630828592) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 16107266160) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 954857685714108460) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 15033253984) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 792708304429432840) (lf 3162391) (lf 3162391))) (node (node (lf 14563860629) (lf 810733700873879580) (lf 14563860629) (lf 14563860629)) (node (lf 34638710399003) (lf 8855355988668131672116) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731273252903) (lf 137999045009434) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 7231862344203410636812) (lf 3260743) (lf 3260743))) (node (node (lf 1297089471455658000) (lf 1008892085552283676) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1468229558850871362) (lf 1080963973643976758) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16108085478) (lf 1130525562327777302) (lf 16108085478) (lf 16108085478)) (node (lf 3449251) (lf 1071941381091803162) (lf 3449251) (lf 3449251)))) (node (node (node (lf 145138219294724) (lf 105565330522123) (lf 8560262132181328658494) (lf 145138219294724)) (node (lf 90068884532267570048622602) (lf 1116985074618417192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 1035945574925123670) (lf 14295916739) (lf 14295916739)) (node (lf 25502318652) (lf 1130531063107223622) (lf 25502318652) (lf 25502318652))) (node (node (lf 1204243) (lf 1035945568885194763) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 1116987273641754668) (lf 3959840787) (lf 3959840787)) (node (lf 14832738461) (lf 9150593979034708475980) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 8560145008904202862600) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 819740901202378780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1008905279289163828) (lf 1564735) (lf 1564735)) (node (lf 1108013067185963206) (lf 137997836402696) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3490133) (lf 6272586620770541846548) (lf 3490133) (lf 3490133))) (node (node (lf 55528357437477) (lf 7895981175048344272936) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 131954281152570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507191877809) (lf 1130534358689366042) (lf 132507191877809) (lf 132507191877809)) (node (lf 3473791) (lf 130849265991712) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 774711504212951080) (lf 855777391849848870) (lf 1138821)) (node (lf 56628540203047) (lf 11274764328) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1080980466318344250) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1130531060825522212) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 9060565050) (lf 8781695136252470034526) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 123158993305676) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 7453115184498247565320) (lf 3293443) (lf 3293443))) (node (node (lf 12147925139) (lf 7527028272577902870556) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 98963160514612) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 117654858530902) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 6493920523659648335884) (lf 3375413) (lf 3375413))) (node (node (lf 120956816408724) (lf 1080969474155085852) (lf 120956816408724) (lf 120956816408724)) (node (lf 5570617411) (lf 954868686333313078) (lf 5570617411) (lf 5570617411)) (node (lf 131957033582760) (lf 1130496974353940492) (lf 131957033582760) (lf 131957033582760)) (node (lf 3457381) (lf 891795194289373206) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 92368305733672) (lf 972891874627551270) (lf 872488965)) (node (lf 57727112241161) (lf 1116998271979421736) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 1080990361923141690) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 1130512369530224682) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 14228217940) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 105564659859500) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 14362116182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 8191047997842755108872) (lf 3195149) (lf 3195149))) (node (node (lf 1252047977422446610) (lf 774704903854850076) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 135252682399894) (lf 117659824472116) (lf 135252682399894) (lf 135252682399894)) (node (lf 7181492323) (lf 1117015860944076896) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7969669056758351577100) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 8265096193911231774748) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 12214681654) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584211051) (lf 1130517865612050452) (lf 7584211051) (lf 7584211051)) (node (lf 3441009) (lf 8781650060673777647638) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221601413) (lf 819754097288069172) (lf 7969849220534656024624) (lf 13221601413)) (node (lf 96768365985928) (lf 8265096200508301541416) (lf 96768365985928) (lf 96768365985928)) (node (lf 123159329734800) (lf 1035940077366984780) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577650871) (lf 1130514569895690302) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 1008918476045942860) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607913) (lf 963864884297777196) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867454570708) (lf 868452) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162395) (lf 936823494652772360) (lf 3162395) (lf 3162395))) (node (node (lf 118757323341960) (lf 810733701947621404) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576050203) (lf 954862083760619572) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 138000521404464) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260747) (lf 972854491231862796) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 1080949679992897564) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 8855473083357955145782) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958118) (lf 1130493676758532122) (lf 1958118) (lf 1958118)) (node (lf 3219847) (lf 8781650062872800903194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 756683911430455428) (lf 12214951990) (lf 7969930296323065118788) (lf 756683911430455428)) (node (lf 94569476931722) (lf 8855446054063609479208) (lf 94569476931722) (lf 94569476931722)) (node (lf 963886882651390098) (lf 123158187999322) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 137455329968348) (lf 1130525565817438282) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3422773267) (lf 123154631229530) (lf 3422773267) (lf 3422773267)) (node (lf 12282388643) (lf 1116987273641803820) (lf 12282388643) (lf 12282388643)) (node (lf 6510338135) (lf 1117009263874228308) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 8560181037701221892104) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 954848888547131420) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11732412989545260630046) (lf 9150593965840568942644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 62129454243941) (lf 1130512367248523272) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424599) (lf 882786895388737556) (lf 3424599) (lf 3424599))) (node (node (lf 88253503491431971867082756) (lf 810740295796162600) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112163810721930) (lf 14362001466) (lf 112163810721930) (lf 112163810721930)) (node (lf 1085498367919587536) (lf 138000520839200) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 810733703893778460) (lf 1071984262045827104) (lf 810733703893778460) (lf 810733703893778460)))))) (node (node (node (node (node (lf 155653) (lf 954848891969896476) (lf 1044925280483065892) (lf 155653)) (node (lf 95119098552453) (lf 8486313014205142695976) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921925) (lf 868410) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 138003608223776) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 100064618643510) (lf 8191264204709729747014) (lf 614411)) (node (lf 26941055131661) (lf 1116985074618548264) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 1080987068757049440) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 210014640652382) (lf 1130534362313244752) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013723795) (lf 1035951068926492768) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 7896026217641687826484) (lf 3557187605) (lf 3557187605)) (node (lf 6376054863) (lf 1117009263874310228) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 8191327221019652587528) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 85769020981276) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567408) (lf 9150666023434607001652) (lf 12953567408) (lf 12953567408)) (node (lf 66527500754985) (lf 1103509461182251016) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473755) (lf 7674755343157132083220) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 92368305340456) (lf 891817184522125350) (lf 1204359)) (node (lf 10847144912193109418018) (lf 92365688094760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854109071898132620) (lf 1117010363385823290) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 138001863180326) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1572999) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 963864884029112364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 136353133035596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 6051207670890045292552) (lf 3482023) (lf 3482023))) (node (node (lf 14295474325) (lf 756690506016423964) (lf 14295474325) (lf 14295474325)) (node (lf 7986405415) (lf 954868686199095348) (lf 7986405415) (lf 7986405415)) (node (lf 123710025212121) (lf 123152416637018) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473719) (lf 7674512144379207122956) (lf 3473719) (lf 3473719))) (node (node (lf 2214846491) (lf 10469720092) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1035933479626129462) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1130517865075179532) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 1071939182068547606) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483134469) (lf 94567328596012) (lf 1071975465952673830) (lf 2483134469)) (node (lf 7046766629) (lf 123156577386536) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 14228652116) (lf 62128917192721) (lf 62128917192721)) (node (lf 974951) (lf 1130531061228175402) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 15033524320) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 11543461932) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 15033172058) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 1071931485487104008) (lf 3211535) (lf 3211535))) (node (node (lf 12282224791) (lf 9150359765465805717532) (lf 12282224791) (lf 12282224791)) (node (lf 8120606761) (lf 12080463924) (lf 8120606761) (lf 8120606761)) (node (lf 13134604255219359170628) (lf 136347495776356) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195205) (lf 7231817308207136849932) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459926) (lf 8486466129995403804700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 954875284410613892) (lf 918834386655871030) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584210991) (lf 137998775926806) (lf 7584210991) (lf 7584210991)) (node (lf 3424627) (lf 882790193923620890) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 954862086377865268) (lf 8560262124484747264048) (lf 1122439)) (node (lf 1400875) (lf 8265105207707556298792) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1035944475413495892) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 1130534361105285182) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 116557293060180) (lf 9731940489) (lf 9731940489)) (node (lf 1080961228892078224) (lf 1008900880974168108) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1558297154224275482) (lf 136354877866086) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 7674611221371986198536) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 963869283015376948) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 131407277777095) (lf 138004682154094) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7969849200743446724620) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 1116978477548781596) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 116561118134330) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 1130511268944838682) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473789) (lf 107756703236128) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 1008892087766876188) (lf 8560081973902582349860) (lf 286731)) (node (lf 774711505958748292) (lf 819747495050919976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1495239061920104516) (lf 112156226453562) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 1130496975964553252) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 1138746) (lf 8781587038866296668234) (lf 1663115)) (node (lf 26941055082509) (lf 7822230229749414133804) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 1117019164310962278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 1130534363923857512) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 131950724382826) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 12080070708) (lf 33538661720085) (lf 33538661720085)) (node (lf 123160269340830) (lf 117654455795798) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522861) (lf 8781695088973470040072) (lf 3522861) (lf 3522861))) (node (node (lf 33537319477269) (lf 918839887569453084) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581232) (lf 100061598400566) (lf 1581232) (lf 1581232)) (node (lf 66528037642281) (lf 1103463281961631756) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 693636808537489430) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 11274616843) (lf 1071961172301299750) (lf 1335435)) (node (lf 22542605918217) (lf 1116985074618155048) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 123152013983802) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 138003608223782) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 123158187999243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 94565114003500) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631495) (lf 14227898452) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 8191029983444245594120) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 9150341751067296202780) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 105565196681268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709958095056) (lf 126450951569498) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227961) (lf 8781316788803793485836) (lf 3227961) (lf 3227961))) (node (node (lf 2080595991) (lf 10469851164) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 112162400469046) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 1130488178797658132) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 7969849206241004863510) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 963864887317676076) (lf 8560081977201117233194) (lf 4630814725)) (node (lf 57727649128457) (lf 131952670539816) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716473473078771728) (lf 1572964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 1130514568956166192) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871083401350) (lf 1106026) (lf 86871083401350) (lf 86871083401350)) (node (lf 11216124826914795094032) (lf 11543593004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384981) (lf 16643981402) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 8191093033839028895752) (lf 3326223) (lf 3326223))) (node (node (lf 118209782210711) (lf 7527082315773431414812) (lf 118209782210711) (lf 118209782210711)) (node (lf 171531867439144) (lf 8265060178308352278580) (lf 171531867439144) (lf 171531867439144)) (node (lf 1892455) (lf 137997837049864) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 882782497342226444) (lf 3162439) (lf 3162439))) (node (node (lf 1297089471455674396) (lf 85769021243420) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1630279) (lf 1008906378532306998) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 1130512368188047382) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 882790193923670042) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188972292932182020) (lf 1116991672963498036) (lf 8781532989073698357310) (lf 1188972292932182020)) (node (lf 58827831894059) (lf 9150548923247225389096) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 117660629811286) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521933528) (lf 1130514570432561222) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14026940553) (lf 1008923973604081750) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 1008900881242652716) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 963882476483821644) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 8191147077034557440008) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 819740900128636956) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 9150548929844295155764) (lf 4094074925) (lf 4094074925)) (node (lf 9076870068535266394310) (lf 1130488177992351752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391829) (lf 8560262104693537964044) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 864785697729773608) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 12885721146) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 1130522264061280282) (lf 132507192107185) (lf 132507192107185)) (node (lf 3383707) (lf 118753161691168) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 1080949681804935196) (lf 8560226089090658467876) (lf 548899)) (node (lf 30239321546787) (lf 7896026211044618059816) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082829) (lf 1117004865827602490) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 1130514568150859812) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 9328869434) (lf 8560289168072744091736) (lf 80999653353768227677749252)) (node (lf 11068316686594672459788) (lf 810742497637990444) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 9003002018649834291348) (lf 116561923440716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 630578716770140168) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 756690503197851676) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751380) (lf 1008905279020417076) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 1008923970986836054) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 6051198665889813790732) (lf 3260721) (lf 3260721))) (node (node (lf 10478020867438799912972) (lf 105563586068508) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5570601027) (lf 1080963973643714614) (lf 5570601027) (lf 5570601027)) (node (lf 136905372803241) (lf 137998104789004) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375461) (lf 7010501420816051503126) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 963862688562855976) (lf 1044943972181000230) (lf 1597603)) (node (lf 57727649128487) (lf 963875884648546344) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 131948912345146) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 855777395541000234) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 13691347020) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 105564659728428) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 136353669906516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 693629111956094984) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 135252682399922) (lf 1116998272784728116) (lf 135252682399922) (lf 135252682399922)) (node (lf 7181475939) (lf 1117024657037197402) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 6272568601973985820684) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 8486421093999130017820) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 123157516910646) (lf 55531042021443) (lf 55531042021443)) (node (lf 131957301805228) (lf 1130500273425743892) (lf 131957301805228) (lf 131957301805228)) (node (lf 3342703) (lf 8560199059796312801302) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 94567328989228) (lf 8191291210914331230250) (lf 13221568645)) (node (lf 128104984289445) (lf 8855355982071061905448) (lf 128104984289445) (lf 128104984289445)) (node (lf 132505178579089) (lf 16644571256) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8486457131592242069548) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 131956428636256) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 855758700152143880) (lf 3227927) (lf 3227927))) (node (node (lf 14563860617) (lf 8264952078723155656732) (lf 14563860617) (lf 14563860617)) (node (lf 33539064422427) (lf 9150503893848021368884) (lf 33539064422427) (lf 33539064422427)) (node (lf 61029808365639) (lf 16845283360) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 7674584201973245181964) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 8855446047466539712540) (lf 1335331) (lf 1335331)) (node (lf 1468229559387742274) (lf 1008906379203444790) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16108085478) (lf 1130531059885998102) (lf 16108085478) (lf 16108085478)) (node (lf 3473785) (lf 7969849208440028119066) (lf 3473785) (lf 3473785)))) (node (node (node (lf 145138219352073) (lf 105565331218486) (lf 8781650082664010203198) (lf 145138219352073)) (node (lf 90068884532267569981440010) (lf 1008898682219397160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 117660629942358) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 1130534361642156102) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 1035945571368353878) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1035922479409578028) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 1117004865827848268) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7453367386077380771848) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 105563585724444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 8486511179185817124916) (lf 4228341815) (lf 4228341815)) (node (lf 1108016365787996358) (lf 1130496974085505032) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3539285) (lf 7231817312605183361044) (lf 3539285) (lf 3539285))) (node (node (lf 55528894308389) (lf 774711500924616744) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 136352327729210) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507057856689) (lf 137999715434528) (lf 132507057856689) (lf 132507057856689)) (node (lf 3506559) (lf 972874282441244704) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 810740300963545128) (lf 1044928579017981990) (lf 1204357)) (node (lf 10846928735012546469922) (lf 918826688061063208) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 130305886822541) (lf 1117009263874179130) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 1130534359360454692) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 7114014731) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 819749697295401004) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 13691027532) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7674476113383164837896) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 7822176177757792567324) (lf 14295408787) (lf 14295408787)) (node (lf 3691405335) (lf 1080962874132086836) (lf 3691405335) (lf 3691405335)) (node (lf 53332287299617) (lf 1080981565830103126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 7010429357724455305228) (lf 3391797) (lf 3391797))) (node (node (lf 120956816408716) (lf 1116998271174115356) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570650179) (lf 963875885588070454) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093864) (lf 1130500272888872972) (lf 136355080093864) (lf 136355080093864)) (node (lf 3506533) (lf 909809593067290646) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 1080956278874701864) (lf 999913472794427430) (lf 1409359877)) (node (lf 3288670245) (lf 112161460944936) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 131948912394298) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 1130514568553513002) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 14362402902) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1116998272247857196) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 126458199326806) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8781343808202534502408) (lf 3244301) (lf 3244301))) (node (node (lf 1252047979033059346) (lf 8264916049926136627228) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1107989974220161174) (lf 12080332852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504007363) (lf 8855473106447699329120) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 8559964867118130970636) (lf 3277119) (lf 3277119))) (node (node (lf 14966579355) (lf 8486457122796149047324) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 131953610063926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856929871) (lf 1130534358286712852) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457393) (lf 8781695096670051434518) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074183301) (lf 98965375107124) (lf 7969885249331675054128) (lf 11074183301)) (node (lf 127555161366692) (lf 954855486690852904) (lf 127555161366692) (lf 127555161366692)) (node (lf 131955422757008) (lf 1080976073640771660) (lf 131955422757008) (lf 131955422757008)) (node (lf 2039929) (lf 1130517868430622782) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 963886877550231636) (lf 5435957257) (lf 5435957257)) (node (lf 132503030800529) (lf 8265105209906579554348) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232909905995) (lf 16107044964) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 972852292208607240) (lf 3195163) (lf 3195163))) (node (node (lf 14496743572) (lf 8855247889082935050268) (lf 14496743572) (lf 14496743572)) (node (lf 32439015923739) (lf 8486457135990288580660) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118798886) (lf 138001460928574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 7453250294686092181516) (lf 3391821) (lf 3391821))) (node (node (lf 3422904355) (lf 1116978477548732444) (lf 3422904355) (lf 3422904355)) (node (lf 117661100425350) (lf 1080963973644107830) (lf 117661100425350) (lf 117661100425350)) (node (lf 1974385) (lf 137999044362266) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 8781695098869074690074) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 918834388870463542) (lf 8560226106682844512324) (lf 1138699)) (node (lf 11476942986) (lf 9150593959243499175976) (lf 11476942986) (lf 11476942986)) (node (lf 1744981) (lf 126456722931802) (lf 1744981) (lf 1744981)) (node (lf 7986864223) (lf 1130531063375659082) (lf 7986864223) (lf 7986864223))) (node (node (lf 5570256915) (lf 126452897726554) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 6510338127) (lf 1008922871475208276) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 7674755336560062316552) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 963856087936090140) (lf 86871888846986) (lf 86871888846986)) (node (lf 106115691372703) (lf 1080962874132430900) (lf 106115691372703) (lf 106115691372703)) (node (lf 66527500755045) (lf 1130514566271811592) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 972858889278373908) (lf 3490135) (lf 3490135))) (node (node (lf 95119098552483) (lf 98967321215016) (lf 95119098552483) (lf 95119098552483)) (node (lf 13691871370) (lf 737338) (lf 13691871370) (lf 13691871370)) (node (lf 1085498367919587504) (lf 138001460477984) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 810733704162213916) (lf 792723697592221732) (lf 810733704162213916) (lf 810733704162213916)))))) (node (node (node (node (node (lf 286725) (lf 954848888546885643) (lf 7453250307880231714852) (lf 286725)) (node (lf 99517145063557) (lf 810740299017388072) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921869) (lf 16107044922) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 138004279394336) (lf 974899) (lf 974899))) (node (node (lf 1155211) (lf 100064887128118) (lf 8781650087062056714310) (lf 1155211)) (node (lf 33538124898341) (lf 9150666016837537234984) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308434414017740820) (lf 136352327729252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652350) (lf 1130534362850115672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 8486322028001467220020) (lf 4094074917) (lf 4094074917)) (node (lf 6376054815) (lf 9150621005030519259220) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 8560262102494514708488) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 1080949679992553500) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567408) (lf 105565330554934) (lf 12953567408) (lf 12953567408)) (node (lf 66528037642341) (lf 1130531058946473992) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490139) (lf 8560226080294565445652) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 105564390883339) (lf 909831583300042790) (lf 1335431)) (node (lf 1384489) (lf 1035920280117526568) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 123151745499194) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 138001997414438) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1572875) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 94564040261676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881991) (lf 117661971955796) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 675614713446580232) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 8486258964412544385052) (lf 12147925125) (lf 12147925125)) (node (lf 34638307680295) (lf 963875885453852724) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025179345) (lf 1080987063388209242) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 7969660049559096819724) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 123155772080156) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 105565330948150) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 1130525561656688652) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 7969786155846221561878) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 11543830572) (lf 1044957166320730150) (lf 4630618117)) (node (lf 57727112224777) (lf 11275108392) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502292496) (lf 14362869846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974935) (lf 1130534359763107882) (lf 974935) (lf 974935))) (node (node (lf 1302673) (lf 1106020) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 123156845821996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987498068) (lf 819290) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244303) (lf 738665108229881864) (lf 3244303) (lf 3244303))) (node (node (lf 14429708439) (lf 6715425576528734748700) (lf 14429708439) (lf 14429708439)) (node (lf 171527438237736) (lf 131953475846196) (lf 171527438237736) (lf 171527438237736)) (node (lf 13134604255219359170596) (lf 1117019159479009382) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227973) (lf 738667307118886924) (lf 3227973) (lf 3227973))) (node (node (lf 53328528793629) (lf 8855401011470265925660) (lf 53328528793629) (lf 53328528793629)) (node (lf 112163408068740) (lf 8265105215404137693238) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449960551) (lf 1130496975025029142) (lf 7449960551) (lf 7449960551)) (node (lf 3473779) (lf 738675003834531866) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1237127) (lf 963869285632622644) (lf 8781623053369664536624) (lf 1237127)) (node (lf 32438747504683) (lf 963862685945610280) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933395) (lf 116561118314580) (lf 5704933395) (lf 5704933395)) (node (lf 136905775456473) (lf 1130512371275055172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 1035922479141044268) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558295504352788506) (lf 16107044970) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 7969759126551875895304) (lf 3178785) (lf 3178785))) (node (node (lf 32437673631771) (lf 7527091322972686172188) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8486466143189543338036) (lf 4094124085) (lf 4094124085)) (node (lf 135805324288199) (lf 1130480481410842632) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293521) (lf 7674755338759085572108) (lf 3293521) (lf 3293521))) (node (node (lf 12013887651) (lf 9150666010240467468316) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 117660629778490) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657386792662138960) (lf 1130512368456482842) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3506557) (lf 108856349081632) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 1035913685531148316) (lf 7969849213937586257956) (lf 548875)) (node (lf 810740302977712260) (lf 864791195287994408) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1495239061920104460) (lf 1035940071326974010) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13651122103079349665842) (lf 1130500274499485732) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155085) (lf 112159514787898) (lf 8560262142076933308496) (lf 1155085)) (node (lf 11068316686594672508964) (lf 7896017206044386557996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9003002018649834406036) (lf 131954281152618) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 136348770959466) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 918833285130829876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15034212510) (lf 1035945568885227606) (lf 15034212510) (lf 15034212510)) (node (lf 3178801) (lf 5534689831825006821388) (lf 3178801) (lf 3178801))) (node (node (lf 10478020867438799962132) (lf 954868684588482588) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 100062269489206) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1130484879725854732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440993) (lf 7010456384819777716246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 11275427880) (lf 936856480001851430) (lf 1597579)) (node (lf 57727112241189) (lf 12886278184) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 1035951066443415610) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 138004279394342) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 12886040676) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 126458065109076) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 8559964864919107715080) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 6641602571436743295004) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 1035933479491911732) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709958062288) (lf 1080990361923141722) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277113) (lf 675616912067182604) (lf 3277113) (lf 3277113))) (node (node (lf 4228112411) (lf 131951865233436) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 116560447045686) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 137998641659924) (lf 16175177933) (lf 16175177933)) (node (lf 3457387) (lf 8560145016600784257046) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 963864887586111532) (lf 8781505956480817807402) (lf 9463472261)) (node (lf 7046766601) (lf 136350717116456) (lf 7046766601) (lf 7046766601)) (node (lf 12396716473473078755344) (lf 15436611686) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986667575) (lf 1130517867491098672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1138794) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 131952938975276) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101272279) (lf 15033204832) (lf 15101272279) (lf 15101272279)) (node (lf 3195157) (lf 8560027915313891016712) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551422750854) (lf 7822230220953321111580) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 171531867422760) (lf 918833286741590068) (lf 171531867422760) (lf 171531867422760)) (node (lf 61029942616135) (lf 137998105485324) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 936825693675978764) (lf 3211591) (lf 3211591))) (node (node (lf 10625756950164884652048) (lf 1116978477548650524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 1035927976699183158) (lf 56630687883331) (lf 56630687883331)) (node (lf 110620845065368920025317422) (lf 1130514567211335702) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408249) (lf 909811792090546202) (lf 3408249) (lf 3408249)))) (node (node (node (lf 145136608681988) (lf 100064886734902) (lf 8560181067388035842110) (lf 145136608681988)) (node (lf 90067113590792198824411146) (lf 1008898681950912552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586579) (lf 1008923977160851542) (lf 6107586579) (lf 6107586579)) (node (lf 136905574121688) (lf 1130517868967493702) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14027202705) (lf 117656804687958) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1008900881645305900) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 9150548943038434689100) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 8560081958509419560968) (lf 3293473) (lf 3293473))) (node (node (lf 50031738740763) (lf 8264961085922410414108) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 1008905279020679220) (lf 4094074909) (lf 4094074909)) (node (lf 1108016365787996386) (lf 137997836353544) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424597) (lf 8781695091172493295628) (lf 3424597) (lf 3424597))) (node (node (lf 55528894275619) (lf 94569274638376) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 126456722931770) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192074449) (lf 1130525562596212762) (lf 132507192074449) (lf 132507192074449)) (node (lf 3408255) (lf 122052099227680) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 9518817198302440800260) (lf 1116978478823964700) (lf 8560262117887677497380) (lf 9518817198302440800260)) (node (lf 30239724216359) (lf 819747497198403624) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 963886874261880890) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1130525563267301412) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 123154631229498) (lf 8781650096957661364312) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 117661435084876) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 630578717172793352) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122309) (lf 864783497901178908) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098977826827436180) (lf 98962757861428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690018385) (lf 8486511197877514797142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 666609713215078412) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 1035933477881298972) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 12886392886) (lf 6644342851) (lf 6644342851)) (node (lf 136355549880550) (lf 1130493675819008012) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391845) (lf 7453223278585886048278) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 92368305602600) (lf 972888576092618790) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1008911880922333224) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 136347495727162) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130507971483648042) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1008911881190768684) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 14362034262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 6272586614173472079880) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 7822194192156302082076) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161174) (lf 112162266251316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778806339) (lf 1035951066443448416) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 6493929530858903093260) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 918820093004709916) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 12214632502) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 1130507970007253012) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 8191327228716233981974) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 1080958477897957420) (lf 8560262121186212380714) (lf 10000375941)) (node (lf 128104447385737) (lf 9150503887250951602216) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353681) (lf 963882483328925772) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781975) (lf 1130511271360757822) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 16644137080) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 8855392013067104190508) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 136354475212896) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 891787497707978760) (lf 3277079) (lf 3277079))) (node (node (lf 14563844233) (lf 810733701544968220) (lf 14563844233) (lf 14563844233)) (node (lf 34638576115755) (lf 7896161325630509187124) (lf 34638576115755) (lf 34638576115755)) (node (lf 56631493189671) (lf 137999716098084) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 8560027917512914272268) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 1468229559387799623) (lf 9150593966940080570422) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1966319) (lf 1130534358420930582) (lf 1966319) (lf 1966319)) (node (lf 3506553) (lf 7674728324857902694426) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11342520453) (lf 12214919222) (lf 8781695118660283990078) (lf 11342520453)) (node (lf 94569476931722) (lf 8486511172588747358248) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 1080981571198910550) (lf 14430134467) (lf 14430134467)) (node (lf 2056413) (lf 1130517869235929162) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 9150620983040286703660) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 9150666036628746534988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7674728314962298044424) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 10469457948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 1008905279691817012) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846534) (lf 1130500272620437512) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359063) (lf 738671705165398036) (lf 3359063) (lf 3359063))) (node (node (lf 55528894341157) (lf 8264916056523206393896) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 13690830906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057660081) (lf 16844636192) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539327) (lf 972881979022753824) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 810740301231980584) (lf 972874282441244710) (lf 1335429)) (node (lf 10847144907794660253730) (lf 954855485616898088) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8707854109071898132676) (lf 117653784674362) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 138000118136870) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 9329000506) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 105564659466284) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 126457528238156) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 8559919828922833928200) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 7895963154052764991516) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 1116991671687921716) (lf 4228309031) (lf 4228309031)) (node (lf 1585320401457315920) (lf 8855473100950141190230) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 7231790286609372577804) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644392003) (lf 105565330817078) (lf 6644392003) (lf 6644392003)) (node (lf 1117024664621465768) (lf 1130507969470382092) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539301) (lf 972859988790001686) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 1116985074618007563) (lf 1044949469739221030) (lf 2483101701)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 136347495776314) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1130517867088445482) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 14362435670) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 112161729380396) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 14362165334) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 74769341087752) (lf 3260685) (lf 3260685))) (node (node (lf 1252047979033116695) (lf 774704904525938716) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3691421737) (lf 123157382692916) (lf 3691421737) (lf 3691421737)) (node (lf 15504007331) (lf 1080987063388291168) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 6051225687487578062860) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 8855392004271011168284) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 136351656640566) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929839) (lf 1130488178931875862) (lf 62129856929839) (lf 62129856929839)) (node (lf 3482023) (lf 738675003700281370) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 7969903263730184568880) (lf 13221666949)) (node (lf 127554691563656) (lf 954855487093506088) (lf 127554691563656) (lf 127554691563656)) (node (lf 131956429430928) (lf 963886881375436884) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147497) (lf 1130522266477199422) (lf 8121147497) (lf 8121147497))) (node (node (lf 3288604689) (lf 963886877818667092) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 963864884968865836) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 16643981412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 999873890375483400) (lf 3244315) (lf 3244315))) (node (node (lf 118757323341960) (lf 9150395794262824747036) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834534455804051498) (lf 8855392017465150701620) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 131407277777123) (lf 138001997799494) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 8560054939110678544396) (lf 3490125) (lf 3490125))) (node (node (lf 6644129827) (lf 1035913683316555804) (lf 6644129827) (lf 6644129827)) (node (lf 126457193447558) (lf 1116992771199942710) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913489) (lf 1130496975293464602) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391869) (lf 90162503909408) (lf 3391869) (lf 3391869)))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 8560262135479863541828) (lf 106507)) (node (lf 1417261) (lf 1035920280117870632) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 12885770330) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986864191) (lf 1130534361910591562) (lf 7986864191) (lf 7986864191))) (node (node (lf 10134659219) (lf 126453166162010) (lf 10134659219) (lf 10134659219)) (node (lf 819754100241744018) (lf 864791196093300788) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510338079) (lf 9150593983432754987092) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 7969903241739952013320) (lf 3326247) (lf 3326247))) (node (node (lf 85772310036618) (lf 85767947239452) (lf 85772310036618) (lf 85772310036618)) (node (lf 12886466742) (lf 1116991671688265780) (lf 12886466742) (lf 12886466742)) (node (lf 57731273498665) (lf 1130517864806744072) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227993) (lf 999880487445250068) (lf 3227993) (lf 3227993))) (node (node (lf 99517145063587) (lf 7822230227550390878248) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163810721930) (lf 15033172026) (lf 112163810721930) (lf 112163810721930)) (node (lf 1085498367919390896) (lf 138001997414432) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 85771235573788) (lf 882795691481808932) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 548869) (lf 963856091224653852) (lf 8560054952304818077732) (lf 548869)) (node (lf 6641602578041397330052) (lf 8855247895680004816936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 16643981370) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 138004682096672) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 12885377035) (lf 8781695123058330501190) (lf 1269899)) (node (lf 24741897609229) (lf 864790096044785708) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486509076) (lf 126456722964582) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640521278) (lf 1130531064717836382) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013756563) (lf 131950724382820) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 819754095341912116) (lf 4094074901) (lf 4094074901)) (node (lf 123710025162911) (lf 1117009263874359380) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 8781623031379431981064) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 1116978477548388380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581246) (lf 12214288438) (lf 1581246) (lf 1581246)) (node (lf 62129454227497) (lf 1130534357481406472) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539291) (lf 8560289130689348747284) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 105564391694376) (lf 972881979022753830) (lf 1597575)) (node (lf 26940786663461) (lf 92366090747944) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 126450683035706) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 138002265882662) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 1573003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 1008900880973905964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 14227816532) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 7453160220494521352200) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 756690506419077148) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 105565196599348) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709890961617) (lf 1117015860944044122) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 8191020978444014092300) (lf 3178809) (lf 3178809))) (node (node (lf 4228128799) (lf 10469802012) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1080969475899916342) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 1130534357749841932) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 7305766419586253045782) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 11543863340) (lf 1071978764487606310) (lf 2483200005)) (node (lf 3288670217) (lf 126455112319016) (lf 3288670217) (lf 3288670217)) (node (lf 12396716465226540220432) (lf 1572954) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974903) (lf 1130507971886301232) (lf 974903) (lf 974903))) (node (node (lf 1302667) (lf 1138788) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 11543543852) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 868442) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 6493992579054663139336) (lf 3260687) (lf 3260687))) (node (node (lf 14429905047) (lf 864790094971043868) (lf 14429905047) (lf 14429905047)) (node (lf 171531867439156) (lf 136351522422836) (lf 171531867439156) (lf 171531867439156)) (node (lf 13134604253569890156580) (lf 9150666050922397696102) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260741) (lf 76968364343308) (lf 3260741) (lf 3260741))) (node (node (lf 1297054836638056464) (lf 9150548916650155622428) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 116561454579844) (lf 963870382929657910) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076833871) (lf 1130500273559961622) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539315) (lf 6272631660065350516762) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 8560289146082511536176) (lf 1630343)) (node (lf 58827026571307) (lf 963862686348263464) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 1080980471687282772) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437736) (lf 1103509465208782916) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14026940557) (lf 117656804606038) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564830864) (lf 94565114265644) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101305045) (lf 16643981418) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 8560054936911655288840) (lf 3211553) (lf 3211553))) (node (node (lf 50029859676187) (lf 7822239228152575868956) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 963869283418030132) (lf 4094124077) (lf 4094124077)) (node (lf 131407143526599) (lf 1130484879457419272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 8781559983183671934988) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 6641602578033813061672) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 12885639226) (lf 58829040083011) (lf 58829040083011)) (node (lf 1657386792662138928) (lf 1130514567479771162) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3539325) (lf 111055640772640) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 85771235967004) (lf 8781505953182282924068) (lf 286739)) (node (lf 810742502000967812) (lf 100066832859176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 112157300195386) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 1130507971080994852) (lf 2023669) (lf 2023669))) (node (node (lf 24740152582149) (lf 116557292929082) (lf 8560289163674697580624) (lf 24740152582149)) (node (lf 11068316686594672508940) (lf 810742496966901804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 9002984002601856041108) (lf 136352327729258) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3219847) (lf 5534653800828964536328) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465171) (lf 6346436651858344083484) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 954862082686664756) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269340830) (lf 117654858448982) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211569) (lf 5682263784414951669772) (lf 3211569) (lf 3211569))) (node (node (lf 10478020867438799962124) (lf 963875883843239964) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 1035927976698921014) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404841) (lf 1130485979237498892) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490145) (lf 82465922482198) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 954855489039663144) (lf 972886377069330470) (lf 1335443)) (node (lf 3288670247) (lf 918839888374759464) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 1080987063388209210) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 138004682096678) (lf 958549) (lf 958549))) (node (node (lf 7527046286980775231620) (lf 12886040682) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 12886310956) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 14227947604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 693629111553441800) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 774704901707366428) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 105565196730420) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709823844560) (lf 131948912394330) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359035) (lf 6051207673089068548108) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 117659958689846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 137998641709076) (lf 16175177901) (lf 16175177901)) (node (lf 3539307) (lf 7674728322658879438870) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 94567328858156) (lf 7674728333653995716650) (lf 10000343173)) (node (lf 89464347790445215167578120) (lf 918826689000734760) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 132506252353741) (lf 1572970) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 16107233392) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833321) (lf 136350985551916) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711885015) (lf 126458870415456) (lf 16711885015) (lf 16711885015)) (node (lf 3277077) (lf 765686706262556680) (lf 3277077) (lf 3277077))) (node (node (lf 10134659209) (lf 7896017197248293535772) (lf 10134659209) (lf 10134659209)) (node (lf 34638710399019) (lf 8486421107193269551156) (lf 34638710399019) (lf 34638710399019)) (node (lf 61029942616103) (lf 137998776573974) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 738667307253137420) (lf 3227975) (lf 3227975))) (node (node (lf 1297089471455674384) (lf 1008892085149630492) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1468220762757849154) (lf 100062672404534) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16108085478) (lf 1130517865746268182) (lf 16108085478) (lf 16108085478)) (node (lf 3424633) (lf 936833390257422362) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188972292932182020) (lf 105565331185718) (lf 8781587032269226901566) (lf 1188972292932182020)) (node (lf 90068884478223274941366282) (lf 92366091010088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 117660629893206) (lf 14430150867) (lf 14430150867)) (node (lf 958525) (lf 1130525565549002822) (lf 958525) (lf 958525))) (node (node (lf 936845489248239752) (lf 1035945571099918422) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 1117004865827717196) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 7969849198544423469064) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 8486322014807327686684) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094009373) (lf 98963160776756) (lf 4094009373) (lf 4094009373)) (node (lf 1071984270166999238) (lf 1130493675550572552) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473749) (lf 6051225691885624573972) (lf 3473749) (lf 3473749))) (node (node (lf 29140078370853) (lf 7822194198753371848744) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 12885770298) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074417) (lf 1130531060154433562) (lf 132507192074417) (lf 132507192074417)) (node (lf 3441023) (lf 127550328455200) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 774711503944515624) (lf 8560289139485441769508) (lf 1106053)) (node (lf 56628540153895) (lf 105564391030824) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 116554944118842) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 1103509463061299236) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 126453166161978) (lf 8781695132953935151192) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 864791195556429868) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 13690945612) (lf 52232775721031) (lf 52232775721031)) (node (lf 3285391) (lf 7231754255613330292744) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 92369446043676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566636692) (lf 1035926877187293236) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332690018337) (lf 9150593984532266614870) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326257) (lf 6272559594774731063308) (lf 3326257) (lf 3326257))) (node (node (lf 86321998758028) (lf 105563586117660) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 918839889314283574) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664621465768) (lf 137998104838156) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424613) (lf 8560027923010472411158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 92368305684520) (lf 1044946171204288550) (lf 1089541)) (node (lf 7046766631) (lf 105564391424040) (lf 7046766631) (lf 7046766631)) (node (lf 6375989319) (lf 126450951569466) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 1130511270018580522) (lf 2007221) (lf 2007221))) (node (node (lf 385035) (lf 14227767307) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1035933478955040812) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 7305604282303086018568) (lf 3178765) (lf 3178765))) (node (node (lf 1252030385236402194) (lf 7895981168451274506268) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 135252212596886) (lf 116560312827956) (lf 135252212596886) (lf 135252212596886)) (node (lf 6778806307) (lf 1080987063388242016) (lf 6778806307) (lf 6778806307)) (node (lf 3522875) (lf 7010438364923710062604) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 9150503880653881835548) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 126456051843126) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856929895) (lf 1130514567077117972) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408241) (lf 8560262110191096102934) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 8781695107665167712298) (lf 11074117765)) (node (lf 128104984289417) (lf 7896161319033439420456) (lf 128104984289417) (lf 128104984289417)) (node (lf 131956429430988) (lf 1008918479602712652) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577781943) (lf 1130512370872401982) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 112159514902604) (lf 2214731785) (lf 2214731785)) (node (lf 106114751733905) (lf 9150539918246993887276) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950553) (lf 15435874404) (lf 16711950553) (lf 16711950553)) (node (lf 3293463) (lf 909801896485896200) (lf 3293463) (lf 3293463))) (node (node (lf 10067542152) (lf 8486313007608072929308) (lf 10067542152) (lf 10067542152)) (node (lf 34638576115739) (lf 8265096207105371308084) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029808136231) (lf 138000118751274) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 882782497342275596) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 1035913683048103964) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511682) (lf 1035927976967716918) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16108085478) (lf 137999044313114) (lf 16108085478) (lf 16108085478)) (node (lf 3187075) (lf 8560262112390119358490) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342585993) (lf 12214255627) (lf 8560199085085080240196) (lf 11342585993)) (node (lf 11544125578) (lf 1008898682622050344) (lf 11544125578) (lf 11544125578)) (node (lf 14430134419) (lf 1117010368217940054) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 1130522267282505802) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 1117010364392734806) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1080958476085968940) (lf 12148170899) (lf 12148170899)) (node (lf 6510338139) (lf 9150548947436481200212) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 8191246156226359771144) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 918820090991296540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 8855446060660679245876) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 1130507969201946632) (lf 1908841) (lf 1908841)) (node (lf 3408215) (lf 765693303332274196) (lf 3408215) (lf 3408215))) (node (node (lf 55528894275589) (lf 9150359772062875484200) (lf 55528894275589) (lf 55528894275589)) (node (lf 13691871426) (lf 14227767354) (lf 13691871426) (lf 13691871426)) (node (lf 132506789224625) (lf 138000118136864) (lf 132506789224625) (lf 132506789224625)) (node (lf 774704907143184412) (lf 1044953867785797664) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1597573) (lf 819747500218302504) (lf 999895880608120870) (lf 1597573)) (node (lf 10847144912192706764834) (lf 963862685005856808) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8117504253868195217548) (lf 117654455763002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 138000520839206) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 131950724382778) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 11543199788) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 13691076684) (lf 52232641372183) (lf 52232641372183)) (node (lf 3416479) (lf 5682272789415183171592) (lf 3416479) (lf 3416479))) (node (node (lf 10537312389) (lf 756690505345335324) (lf 10537312389) (lf 10537312389)) (node (lf 4228309015) (lf 12886376500) (lf 4228309015) (lf 4228309015)) (node (lf 1585320401457315872) (lf 1117010363385987158) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473717) (lf 7305577262904345001996) (lf 3473717) (lf 3473717))) (node (node (lf 120956816359564) (lf 116558702215196) (lf 120956816359564) (lf 120956816359564)) (node (lf 13356277955) (lf 1008911881861857334) (lf 13356277955) (lf 13356277955)) (node (lf 136355549880488) (lf 1130512367516958732) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359079) (lf 999881586956877846) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630585349) (lf 810742499986800684) (lf 999917870841004070) (lf 4630585349)) (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192783) (lf 1117024657037197370) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 1130522265135022122) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105864873607178) (lf 1138778) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 131955757547606) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 936823494652723208) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044239291965458) (lf 8486276978811053899804) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8120623157) (lf 12080414772) (lf 8120623157) (lf 8120623157)) (node (lf 57731139264581) (lf 1117015860944126048) (lf 57731139264581) (lf 57731139264581)) (node (lf 3547567) (lf 693631310979350540) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 918834385582129206) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211047) (lf 137998775877654) (lf 7584211047) (lf 7584211047)) (node (lf 3359091) (lf 84664945737754) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 12080734260) (lf 7969930285327948841008) (lf 13221798021)) (node (lf 127555161366664) (lf 8855392010868080934952) (lf 127555161366664) (lf 127555161366664)) (node (lf 1728595) (lf 1008922877649223764) (lf 1728595) (lf 1728595)) (node (lf 8121147481) (lf 1130525565012131902) (lf 8121147481) (lf 8121147481))) (node (node (lf 5436088337) (lf 1008922873824018516) (lf 5436088337) (lf 5436088337)) (node (lf 864788446778294416) (lf 963864885371519020) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 50033349713947) (lf 15435907174) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 1044909887320277000) (lf 3277083) (lf 3277083))) (node (node (lf 14496743560) (lf 819740897981153308) (lf 14496743560) (lf 14496743560)) (node (lf 11584834534455804051482) (lf 963869282344288308) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 128108608643271) (lf 138002266234954) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 7674638245168773726220) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121478) (lf 1572922) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856913457) (lf 1130500273828397082) (lf 62129856913457) (lf 62129856913457)) (node (lf 3416479) (lf 1044925280483049504) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 963870384875814966) (lf 8781695121958818873412) (lf 221195)) (node (lf 26941055131685) (lf 1080956277062664232) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 136352327729242) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986733119) (lf 1130525566220091472) (lf 7986733119) (lf 7986733119))) (node (node (lf 10403094675) (lf 9329000538) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 6376087639) (lf 116555346903124) (lf 6376087639) (lf 6376087639)) (node (lf 3408169) (lf 8560199052099731406856) (lf 3408169) (lf 3408169))) (node (node (lf 86871821664394) (lf 1008892084880883740) (lf 86871821664394) (lf 86871821664394)) (node (lf 12886466718) (lf 9150620987438333214772) (lf 12886466718) (lf 12886466718)) (node (lf 66528037642343) (lf 1130522262853320712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359067) (lf 1044916484390043668) (lf 3359067) (lf 3359067))) (node (node (lf 99517413499043) (lf 7896017203845363302440) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624688778) (lf 819258) (lf 13624688778) (lf 13624688778)) (node (lf 1085497268139327664) (lf 138002265882656) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 10470088732) (lf 936838887815561252) (lf 10470088732) (lf 10470088732)))))))
set_option maxRecDepth 524288 in
private def p38045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4614722868f038206f40dc8e891baa37c40c2912d227e458c05f82b31c5d1a3e1338e071b4e09f41c083190d1e06040c2916b1be11a3e068913f00fa071c37286e70d161a3c36886b90126000c0208039026e36ec6c3814f1ba946263ec86daa30b099c8c2829504f600bc8b08e1b04ce09f46d380431c0e034489f807d1be2061404986b90d1e461e37381c6a30b19cc15282a9230702248bf5181855245fe0ef827aa2fb099c062837f05a20e2a863c40121c610542098e731cd23a0c215838f0eb23a2428685110a261254863516d8fae1d2a3acc42b035e02fc36086c50d161a4c3af874f088a13d41e746df8fb21b0a34bc3190701099e34b914f1c8a0204703913f22da031406381c1037a06e47448dd51be244b489880f704ce034406b80df1b4e361c741804d0156100420984191cfa39a426e839102e60fbc36f87b10eb1099e07b808122c602fc132826702e230a436c84f722f71a2c37281c8a2c703dc8b1517981ba45d28b6ce0722f245b488f5139a2721b228bcd14f1c8a0e0471782b303b20c64703913f22f203341bf838b038e03a43728d870d1608d4379821aa2f3453c72286970ffa45de8b480ca8ffb19d404280870336203c13487fca2eb071c05f917395ce1b928b8c14f033145be0268078a2db06048b58df1226206140728da6a2d7021c0bd5131a26206140428da6a2d3188430a8065066e44a28b3c68b0d5601aa8b2c0f7017e458e36086c30d8a1a2c34786930dca1b6c36981c902e613d409c5161837244528afc21b22b71b548a6c7b10df1213e09b806b107f1b443eb86aa902f071c08b86e70d9b1f6436646978d2e205c1128ac7109e082470d81f3048208ec41f88411b0e394c4f8c0e90195213e34b88170c42185430883131c5e0e0419b8235029e361a34bc9f10d2d205e8a68697102e0dfa34bc84f0422453c722861f0c2a03140e081bd03723a246ea8df101ee1a5c73e90e322b5205e40b914aa2bb0334065515b9ce612e424f8ad8a2b31fac3df515581ba44da8a7c08904ed45368a7914d13e2205e032881707160b5c8aa80caa2af037c74151559c0e19d404280871b4e066c6f881850fed454e04280caa2a3104c1fd514f93e20dfa8a6c9f12297188430a83370701452604583fea2830c2402381f8a273086c889c69b0df527ce0bf803107fd27c633a861f0c2a031406381c1037a06e47448df11c0e13fc27b84dd226239f487183fb097224dc56d819b082614aa40bc61f0c2a27cc89c8817038206e47448df109fe13744f88e7d21c612e240bc81706fd243e3f687a98fbe1ea240bc90f1032205c31086110716444c0bf801b005e03fc1058dbb0626386c18489e6a22719d48a3819a921f20644f489f3121e05ec889513993d2206440b89f30cea06f489c8df102d6243c0cd9141071606f48a3c0e50195451637d9143817e1a6c3645141837a0dfa108d13f1c0d0826104801d042144fe0d081a3034a37c46ea913d810e44e289dc1d9043544e6080817ea26f0b1489ac0bf22671c34573c7d70d811a5e6f88e07226244b403f867509ba2b9c552826b127205cc0cd81990db61b7c02a80ab0d1e1a5c20086c30eb20fbc05f839101be39a420c8e82a26306040c181851b76369c897c055014d44b621b8433225739cc8718e7ca25303241c05127818a0e02891c063224544963f887bb8bce1a8e35187baa24701e4890c0c501d2447e1c5837ea23b18ec34290a1a142198a88dc61d0c2a15b288cc0532175445e0718078a22b021c0bf511382d637c2392c6210c2a0cda353c6a70e49444626a90ea8d4b1a943ea510f8c6a19e2886c2d90715442e03b815ea213051c19b51078c761a1a882c6630c561a7c3e6471b8fbe1c6a881c12121ff18dc87f46a98d5244063ed86708fbb1f7428e50ff85e60c4a87ec1c106fd43ee32990eaa1f3147c3eec78b0d3f1a7c3ee8670a1ef078401a50f580ae082a879c6470d0d43c60918198a1df18d423784cb09de048c24650ed8ca2133c875c6330cd11f0e3e1860c8edb1f443b650e98c66163432786668eff1e143c887348eeb1fac3bf471d8fd61dd2350c7d10e3911b616e80ca872719c43ed87e10d521a843bf879f0f2e13842a185450c060e4c025855b03aa118c2368689877200543a087d70d11439e34185e50fd21fac3da50e58a3a1e363e787d10f1909d604481df04e9042e25684ab0215438e04583a707fd438631b8310a1bf1bcc3eb870ca1bb1ec436a456587ba157c2b28628a1b718b42a490d98ce21e5c3e887e083c307840f18628a1af019c1ee50d580ce0f6a869c64f0cd543462148448a19f13a421350cd8b6219e2336c6330cd9432e03180e904a201e2864c06304aa01e2863c3cf088a43163a584b78fae1d7a1fcc08b07f112c625b86190961430e33a852ea1831174062850ca17f35ec26e8d80a16f022c1d090b6a17b019c1cf83dca177018c0758078a173018c1ee50b7881e0fe285ac4f10cf142ce27086710efe42c63f587daa15f1f343cac7df0f2942b614690ab8ce21c243de87e2a15316c4853c4e90cf142963138619066d428e3138619036e06e419a50a18f96427e3f587e8a13b11c423980348b7b16ec2de80bea13713d423384e0973f31142608c4897372ebc2608bb2946b28d41a08b9b09822e7a51aca33098228d2331c62b0cc5) (ReplayFast.packedGroup 6 0x188430a833525062e941b9927ca5072aac1668beea50317542b642658c4218549408265113744f419b927484cb4a0413e914f04ca226c6ee8ddb25060acc0ec81bd04e60e0438283190f921bdc89d52839b7a188430a8ddb066e0c845c8528184ca49fe1c38beea4fb37241908e20a4ef19cc22785fca2970b2c3edc5db0b9d1cbe1bf81bd066d0d860dc911e84cb09948b4836103720dfc1c5808703720dfc16b80ca86c30d8439787eb0fb60d9c8a552738c8a13e4343514b9aa219c2132d2732296378489e8dc904fa49e471a82651c4244ec37d87890dae188430a833b179e49dc88a81a10376397c27f813ca4ef452c9398de1227a372413e92791c6a0994710913b0df61e2436b83610e6e1cfc3fa80f1026e04ec0d986450d0d49ce8a5927324ee0c6493a913d0642372293dce59086a398a93cc08704ed49de18c8e2124eb06e41c052738632452c6f0838124e306f4937cdbd0642376a936c1d304f10d868a58360a4cf453c6ee514b86e20dcc8a55265807e01ba8a5c6210c2a0ccc890c38717490d861b3835f06c20bc417782ed04ca499c936914b1ad609f489086750c2218849328199062647ac9278958a4cb49bc0d081bd1b7a04dc93286d4a4df188430a8381029e0cda936cde1227a37246fd81a5026e1b543d886f924d9499e9338de11bf6035c937513d836e44f2937d26b00d61aac3eb86f324db44ec7105269810e49a2935c087007200ec6ce8db524d303fc0ca817ca4cf452c1a2872d24cb1ec437c913b1bb5452e0dc913d2295498e177837306bd1e1e39b873f0f0e138a930c35f0d531aa4397525f8bda17523f4c7eb0fd2441a92ecddd0b46379a92dc22f1c4d473e1178ddaa17f42fc6b5513f857e44fc15f86210c2a473c19b52598c3a18542ec85d50b1e15c292bc2ab055a3872914c437086648a292ac23d1c11494e07191eaa4a303fc8b0512f818a031c897524fa49e49446c681831b2149460c481851b55493e6d68dd7030e364a926c0dd1b25492e6ff81a51b9949260d08df7034606946ee913d1b89491e09b80f701e636aa2e5c6c70df202fc2e58222a46b02fc36f8702a42748d49098d98a48b10e421a842f00c6104c6d0804d222d1a4e71d90e31c711a2e15880bf0d8a1a4c37b86c10d161c348fd91d2a487022413b827d231949061fd8413080200e404a523f83b2155c111523da27608842ab8e38a47702fc8d1913aa4731f2437b5237844e08c46b7523585160a0c70552338dd248c63e486aea30b08c48c2407b80f601fc0408ddb1c3a06e48dd522fa43604e424a81cf0a26142427c8e2aa45b168c713522b886a10e4914ce2721c63892913c0bf234a04fa90dc0f101ee486a912c495093e144471552238e1a0b2a910c0e1017d487e3f5872e9ce3153c2ab8e70a43b0e84213521ba2c2376a90cc32117ad104e04590e307f6367c2098e6ca42f037406c8d6ca42b321c2df8c88a42709fc6ca4bdb97b616fc5eb52119c4e155c735520f8fb21ae2906d135058d482e6ed8de70aae438c6f2520981ba37d2858c60d0ce242c43df5207a4061a1a902c62b220e480e33890b10fd1480684f8792a3ff39b48dc8e7ea2b3151430691590f2547f686c85448fc31f8433851fb8b7e0b2a8fcc0e723ef015c05351f5a2e247aa8f9c08103b2474c13786f523e31f6438151a3a3461bda8f7c1a3030a02fc04a91ed8d821f5c35b51eb810a013405351e9927e255c0fa89d6a3cf16e461b51718cea45c28f2c675009a013c0ce51e380721a6c037821d0d56004c345874b07a1466e21a84391cd51b2e3aa869d817e1a74365469b8de61bec345869b0d561d4c8cd51e180de001410e51df8d26477636280bea337466c03751db8f921d3a8ecc29904ed38fe72186611c7d475e37d87890ea547560e9827aa3a7076410e51d1a386473e0de911ea39b037c6fc51cb872e0f428e4d1b522a2392c28891b9092a39242ab839707ad45460429150a38f471410d519fa33e1be28e2c6f901ee467a8e1c6210c2a0cdc89f51c1872e46fe24f83d6a37b155c1e851bba22a00bc13d51b9895a14428dbc03900d546d621a84392367392c8718e48a363438c73751af9bca438c6f351ad80d6000c09b50c980a24322164c2c9017d1c3e35c87d90e1d46ae07b91a0a353022c06551a7a34a02fa8d0d1a1017d32363e486d2991332342e28c88a34b1b4c8d1c7c90d894686363919fa1ba04da164c6c90592467634d8714a337001c1e8519980fe02046ee5197861246561a281370e4e46463eb86d0a31f01ac05f8ae795ce1aaa8bec0c5223d44fe1c5837c8e4b035c035426783821432108d13f1c3638bc114821104cd1a3e86f82c484cf38bc347808522fa463c729872522ee099c34782971c8a0acc04081c1037a3a246ea912d017e1b1434986f7064244ea392c2670d1e463c7298e0722fa035c06f8d871d06018c0269191037a1c941be9193859a01e28c8c37f059a42ea8c7d13f1c5e1a3c042826704fa19cc15f82a304f600bc8b08df100fe463c8c680dd1c0d463e347808504f600948be912d01960704744518d855a44da89fc68f04ce09f414c829b1c8a394c04082ab227e06840e08e891c0e44b406e8e2f045e44da8c5c1ab026d461601d806aa2c71f5c379513f8d1e099c14d911e8d1f44fc063868ea27f369c70380d100fa)) (q (ReplayFast.packedGroup 6 0x1a0470d52c383764a647208e43258a17bc96152c5a5321754961c6811c894b066fb92991be54ade06280d7019e036c6f98e051b26380414d92b38bee0b8a957c21302c64a0c0dd81a1255a1ec436a86eb042a380c7028681254a381a10ac1a1018e08528dfc21302c64a0c0dd81b90342031c6fd8e0f01ae4a6471a92ad0f621b543758215826e071c07892b68427058c94181bb037206840638213064e4acc6fd8e5f046208ac11c8215042e035c7238e0f1cc24a6471a8081255e1754731843b0b4602fc72c86c521c60ffc3e48e57071a1d3c8df52af8bde17dc7318e5b0876487628c9173817e45cc0e7488787f648741ff4213837244f46df8dc901ae0ae41098389256208c45ba8373110d2dd689e81b91b9206ec6e892b9034202fc36087d70e1a0b2c2ed8b7487cf373c5378dd4842744f49578d8f007206ec6e892b90372372415c8dbf01ae068495e80bf0d861f6434686c10fae1b9435586b702c64a0c063806b04260f9c0be92bf8302071a1f3d13d1b7e031c01880f101fe0ffc00a8da91b9a0f9c0c48094a55f44f40dd8dd1257206e46e482b91b7e035c0d092bd017e1b043eb86e50d5649a46d4803b00d608ac6e092af22414af6040807d1b8a4aee14b8d8ea57310cc21b8dcd21c6372a959c1b9018e0c9c9358dfb01ae01ac35586ad0fae1f6436086d10d724acc05b82ad0566391c71a9279052e09ec13e8d9d005e024c95bc18102f94ace0dc8dfb01ae06ec72f81a1256636d40798139093e395c8718e5901064ad621980bea56706e46fd80d70376397c0d080c724d203fc6ce817d00fa060405f8433085a10dc9208e58a563391c1938dc6a55f060489e81a1038e36fa956c2b303b2020436386f9017e088c2a585c70bb244b474452ab81ee06ac0408359064e05c49478c8d0db91b7e00a80bf0dbe1a32954c5ef0ba1460e70691831c614a9e9538df0a533077c94c52a786b239123a2c7c90e890a5e042829704ed4a962f785d4a3db47b405f52a38fb24a8636180be896f02fc22584b70d814a7e06b8df4a53b03d40798ddb227a370a923d247026e021c078817ca53738c41ac8e46a533022414a8278a46748cc0e352818c3a18549405295819e4a5294bc0c505bd4a56049806d252348c435d528f81ee04da945c46709ea138a54dca9b017d4a1e88a80ff033d4a0e24c82f100d244f4310861502ae494419a47318fbe1cc28fbc0d7034a071c09b890d991a1ba2178c90d1bbe473c178490d921a36ac178822523ee49c6031804f01d201e28fbc2f11ad608d46ed51f38daa1ec43a883d4a32b1f246f5c74f07a12f4e6ec89d181ca0a6c16f490d821a0bc433a8bd3068637ac0cc890d0716323c4cb84d502263192486c675021a0bc45e983431bd606641848dd9121a133c26b85091bda448492789cb09ee2742890c0852241243633a8199121a278c927912181ca0a6c8fb4deb821a19d430886150c3e12343348d07022606644f14bd3821a1884308831316851a7634e8766978f1844310831297031e2434c4b75a27a06ec2ea8dd116df1a046ea4ae7817e2b9c0364b67803601340cf817c95371ec4363449989324a24541c371070d29be2f885d4944f16d42ba46a58d4a1dc224cc499144e2e4224cca6f144e0bc430886210c2a187c5418b07062649446ed82351ad60e040aa814f038237ac2598dbd1bda12645e34a83944e0bc41b282ed06be1cdc39f87f506862f7430886150cd2133c26b8bc724e62f4a537d121144f2a0c1be8de1115e18443108a2714de0c4a541c387070206e49384a6f823204840be4a2785e2184430a8341067a2dbc5c08669099e135c5b38b7508ce13fc9398a0589c61fb43c0c7df0f011f3e3e887ce924f1b2405f43619bc244f46e442f182f60bc41b8836085e305ec51386110c422a6c1788dd724a22a0c18987ed140a1f7c1b282ed0e620d7a178ca9b02f6249c1788a270c22188454183810fda1f7c398878114de04341898265140929be0bd8a6f232a051c533846709fe138a8cacdbd24a236a23bdc77b0f221fca3b5c7df0ed5249e0bd8a6f0cea06e40e092831bd90bc60d2817b144e18443108a830fda1f7c39882f106d20d944938a0502420c4a178c17b144e498c1af82f105da4652541ca6f0cea47cc541910709e64a0e27b84ff14ee299c2668528a3e7184430a8669099e135c533927314ed2a6e0bd8361870e28da132c36505da0d7a0bdc26515360d849439283227a4a2c7238dc91bf606940bd81bb1cbe47cc71a827b006638841ff82ad1cb2020c2199154a3e70aac9478e630bb2152c8f98e20a51f10ec948417ba27a4a2c6e48dfb034a391c943867502fe05ec0178023006203fc0cf827b1c6a4a3c7319291086a4a4e1ff8e58a5230aac0409154a51f19cc06585d50bb2039c2c785fea51b09ec71a528ba27a4a2c310861506694a2e1c29289974a2fba941ca9b06c20e1494152878ce6022404282a510a54a0e5f78361250e378293ed13b043647546ee436195360d8489f8dde9537099431086151536226c1328a9b24fa4a0c1be527d84ca2a6c93e9283859a0b648a78af71bba376c15991f30a9616fc2e88210a4fb099454d86210c2a1cba54dd28324fa378454d82cd250f2e94942c6210c2a0cca54dd27d1bc24a0c310861506e60ccc54d4ba586e62e9293ed13d070e) (q (ReplayFast.packedGroup 6 0x1ee10981a1018e19d406b826f038216ec6ed807b1c5648a44438a1506320df45738e2f17a20b348978e1d04f60a5c94c80331b2e066c70483ff030a090471384dd123d44be03d82b7017e1b0436287d70f921b94369922e97a348a40d080c704ee387415b91650302060c0c28daf225e365a573ce2b018e19d42ea85ef05a617c416c8e2d04ee38a4295824d1c3a14644fa8a2104d229da50ac88704de16ec0e08e2b2452486c03d82131bb6035c0d0928f23ee1b4436a81850fae1ec46cb86e50d8e0a5c0e780bf1c3a146415b8e2914de38ba443c26f0266470a2ddc32101ae084c0d085cb0b7646b46ef8dd9253237741598235109d16ee0d085cb01ae01fc07b928f23ee1b4436a81850fae1ec435586c70df21af42dd8ae68d7b08ac01e806a8b77035c0d085bb1b2a4a6411a8d990566213a2ddc235142909be06b82130342221c35e85cb04de378472380f7251e47dc3688181030a1f5c6ce86ab00da448401e8e0e84df068444386bd0b96035c06382b9109e089411582390b7609dc5e880f7251e47dc3698181030a1f24137873907120de41ac8d992242382a5e8c213018e09dc8cc81a1018a4a0c6ef8def1bba0b8c0ec85f70bde37a46f8842f0b4602fc90586c52472088a2ddc6bd0342221c06b82b9109e08ac2e581330c42185419d82130c3a16ec9418ddf1bb24a646ee826f05a617546f8925d0b46438c90585750b722f622ddc1a101ae0ae4427822b00fe03dc94791f70daa1b4c3d887c904de1b1c39c838905a602fc1bc85d506b205ac4e88bcf0b762f4235ec8870266084c0e180d70342376c71080f7251e1af48fb86d31b2e06040c187c91b5e1ce4897929f1c3a0ad4956c35906f1221e1908886a53f09f414b82991c3e38241578bd3847a00f4162806b24621c4235ec2131bb601fc06b81a1018e06140e38bd30dd60d643d88e1d0d7a09dc13e803901252f4e07b807f17a605c2946c0c703a607649464bd38dba1b6c3e487d90da61b9c09c81c9092a144c2844887863e388235cc03917a509be06b82130342031406386750ce61ae42e5826f1bbe4a0c8d68dd925323774159884f044a08e41738def0bee17bc6f8888724b946b606b8213034208ac0ea884f235a0aec3c48df10df64a7a137c1a10b961ae406b807f251e1b4436a87d70f621aac36386f904de366c5738039045601aa2e5c0d704620ab4427426f83424a3c36a87b10df21b443eb86ab0d6e1ae406b826f0b96213c03582bb000a00f44e8929f843e46d62a585d88b97035c0628225045608e416f82e704fa46d42e582bb13a217bc72192991c3146d603f80c703a6001413d8d9917a7061404945cb80fe068437c82230a9617642e589d19c8a4a6470d426f83424a3c36a87b10e0e1be4363807f01ae03140ec82b3017e213c11182250a960b7c2ec827d04de09b495685c706b2070473146b981ae068406286b900fe4a3c36886d50fae1ec435586c70df21c1c50a8225046208ac11c8ae7052e0b7c17389d104fa382c70c81d9056617bc13780bf0446171c70d4ae78342460c0ec82b3017e088c8da854b0bb2394a50ac0d70342213c03582ad05660aec002803d2306087c14b854b0bb2391235cc0d70426068435c884f055a0acc6ef82971bb91ae61098225046208ac5e98dde8427068406381bb0426285435c8e2b1bea2b9c70e927904f609f4017803302fa0ffc0c08e2701064af494f81c723ee1bac94e87b11b5e1af493480931b2d4b2615a82ab1c8d4b1e6c992691b591ae650a81bb03721ae418f8e5ea30f168c73c46b9842606e40d080c7253e38846fa9229257a2b9c70e927904f609f4017803303be05f41ff8e090302389c04191870fb21ae40498d97052e387c157823d226d2b9e10992bd245206e4710929f0342020415a8ae6a57b00e401d8d9724d236ba95bc03f00d949ae15e8e4496df0c7c72c4a15a27a084c6e142158a32112a109c1bb037244f40d08213042a36fc6e48dd101ae0ae495c8a15257a02fc36287c90dee47541158dc1253237140ec82230a9617645b751d5818e44ec10d91d51b89285689e81b9042a372415c8dbf01ae084c310861506760e246e3823110e22dd210ac069142a085406b92171bf1085650a821302c64a0c0dd81a124d608c41158df923064ab43d886d50dd60852935c213034249ac15c884ea37f031c89d821b23aa37da427d1ad0f121bec10d800f000a213a50ac2130376068406391bf24d60ae495b8a15235a1e2437d913b04364b168ea8e40a35b1acc36b91aca56f46fc93582b90426068406b80cf1b2649a414b8dad1bee03cc8cf913a942b46fc93582b90426068450a87b10d8e1be410d82210016152c05f85d9255f10ec8964a15a37e49ac1098a15256e4aba8d1d1a304414abe109913d0372188430a833b037619d434084f71c0e17542f8852b1765285637586d5237e49ac109913d0372188430a833b142a1a045ce821505b21754703526b842606e40dd81a1018e49ac6fd8e5f01ae01ac35586af0fae1f2436886e9026e04f407884f9255d381670285ef1c0d4b0e6ff90e31bf94ade37586d50342031c09b813d01e213d4957c17d030207228dfc0c5044a4b14173822b04724adc0dd91bf255e4b0c70a8e190d0217bc70d52c5844a08ac11c92b7037646fc95792c31c16385493c82d30baa) (ReplayFast.packedGroup 6 0xb1e1098df100fe068489680bf0d861f6438186db018a031c1ac81d904da09f4898817102ea004400184dd1cfa438c1fd8e73080247bc6d391510eb23a0a137c5bd073a06f41f3821304de38ac72f8ded058e39041ac8353086a10e41add1b11cf10d4e1638e4103b2084c6f6807f0342031c05f86c30d8a1f643e487030e9e09cc2d18e7921c60ffc737838d23790b1e1098ded00fe068406480c704f600cc0e981df07fe385473c822b086a1ce42a5855707ba39ba137c5bd073a06f41ad8353073609bc33d82c7046208ac8c1467b837a1a0494642c78876068403f80bf0d821f5c38681bd0e721a040638e351c8e09dc13e85bf058d0e6e1ce81bd04261a046f04353873a06f41ad83890876084c0d0808106a6376c6ef81d9046246b21adc43b0b7a084c0d080c706b64a0c6ed839b2332377492e80bf0b46438c1ff86c524161afc6f2439b8426068406480c704f60a5c94c803303a636446ec807d04561ce42a5855707ba37921adc43b0b7a068403f80bf0d821f5c355835306b637d435e92c086b710ec2de81a100fe02fc1a986c10fae1adc1ce81bd0d0201fc0638e3504ee0a5c13e86b91b390d4e21d85bd034201fc05f86c50f921d3c36187d90eae1b043eb86b7073a06f4063835321c60fec1ff8401071a0d6c1d0843d22a20e6c33d91bd1b3e0614920467b80fe388c6cb803f030a02521adc0c7073a06f421d81a100fe02fc36187d90eae0d4c1ff838d21c61b143e4874f06b60e6e6fa91bd1bf90d6e1ce80c7037a10ec0d0807f017e1b0c3ec875706a60fec20086c10fae1d7c3408e5b0a3211121a9c07f08761a046ad8e5909ba168c61483f506a60d6c33d839a910f168c61445bd873a06f41f3821301ae036406780db1bae37ec7018e071bf2364c700829722a237dc6ff83590b461374614439d87ce01ec10981a1018e36f46e18dd100fe16f495c839d1b8a09ec01981df1b8208ac4438dd50576284439c80d9019e4aec6e34a118192152c2ab83dd1b95221e03d82131b7a0f9c6e880c7073a371413d803307fe373426e8dc303be37041158277257216f403f81a10cea17642ea854b110e1ce41568dc70be20b3c6df8dcf0a5614645364739a28a08721cec07b07ce374495c8dc30b7a084c6de807f03420acc1ce8dd50bb217542a58739043a1bec3c486c9017e221e06c80db1b8e17c46e74739846208e46e392a51ba50e7603d8dc305660f9c6e892b9042636f403f8d4f03421ce46e684dd0b4630a433d835306b636fc06b80bf0d861f643ab83f507370e6c1ce90b08e7316f406390e307fe372c1c6855707a21d4c3c486fb046a08721f3c07b0426188430a81c1037e0cec6e48dbd1b860f9c118822b0472371c6e08dd3253237141ac92a51baa1ce410b85c517211ce603d81bf1b860f9c1188dc70472374c95282131b7a07046e4822b1b824a646e283590b7a01fc15c8dbf01ae068439c8dd50c3a18541398c370e0615d43ec90e30d86373421a80be8e7306fc03d8dc307ce08c46e382391ba64a946ea82131b7a07046e4822b1b824a646e2807f057236fc06b81a1018e168c2e48dcd017e438c1ff86c51b961afe1c691948b8f10a405f43e780f606fc6e185bd042636f403f81c11b920ae46df80d70c42185419d81a107ce08742a585c70bb2371c6ea85571b96438c6e68435017e1b0436187d70fb21adc38187391b8a0d642d182728b8f16f41098dbd00fe36fc06b8dc903420afc1c49289225e37542e391ac8b7b031c0e981d904f637121f3c07b037e07046e482131b7a370c6df80d707ce01fc15c86210c2a0cec0d086fb0de61e243eb86c90e1a1afc958838905964a242ed85bd0baa375235fc1bf00f636fc06b82131b7a01fc6e181c11b920ae40d086fb0f121b2405f86f70f921c1435f861d0c2a1ce46e281d906b209cc2e48dd50bb217542f785f10ae2373c87184291b991ce610981bf1b7a01fc6df80d7018e09dc14b827d0d72363a1f3c07f0572068406391d50df61bcc37b87890fae1f24364870d0e7202fc1bc83591b8a09ec13b803304fa0ffc1628dcd1b8e10d421483e680f7068403d888714220ae41938235149e48bc0678a15237e364c37b82970f9237dc39c92aca45f0c9c11a82b90342213a50aca4f06e20e2450a521b84fa09da90ac5d90baa152c2ed90dfa1be0882527c2131bad284644382350426293c6f088870266188430a8a10a38f168c71a51ad8576036405f86c10d8a1f5c3e4870d0dee0b2c10e85db0b6e152c90a512f855a17642ea854b0bb6087486fd0df0595293e03d914d1c06221c1098dd7046a293c89782ad05660aec6fc8df71c0e453c16985d4a25f084c6eb8321225d459613d8df6a29b07046fd4a1186760c845084bd18fbe1f063e0860c94234a340d091c7018e19d433982ad05660aec7238e351cc609ec13b82970baa00cc6ce85f1059e0ffc72d84231cb210145084a4f81ee221c03d86750ce60df418c8bd11bfe137489782ad05660aec6fc8df71c0e453c14b85d51b2617c41678e0108461014527512f834247148df4bd18342031c87183ff1bfa00cc24f827b027e37dc36a82b3229a44ea573c0d9109d285603f832705720684062928f0daa1ec437c8707237e0894118822b1bf24b0416f81d906b209f4136488780f637d22ddcb9d06e62f9a137c6811c41)))) (q (q (ReplayFast.packedGroup 6 0x459634991651b8946568be84dd0eb205bc0b5807b259e39641c0831923ee37fa8bec4dd06b24b8c0128021004e09ec8ca475982d605b403d80650eb2463472f8381063238ac11a917d0baa17642ed85f10a964bc4727517d846a01ec1c0831906fe39fc06d923b22fa39e291dce7f00fe10a49218e41056648ea921ce7f08520f8c03f81630cea19cc04482772486393c14b82cd1b4a108c0cd84051231463603f807b0ce60d64720808904ee4bac13d8e2b1cf2074c0ef82b91c2a08ac8c692ef1cfd463606d842925cd1d66032807b09ba4b8c3ac92b907020c648c692e524be17542ec90e31cf6176c2f8854b1c4e08e472592f181b20ab486f518d80ca4b8c3ac92b900f60dfc26e816d00fe4634978917d8116032c2ea82dd22f94bc673a842d25e546363ac806525c613740b5816d231a4a7c21692eb1ce91d661e592e502da05ac26e806525c60f2c21b92f10ce601fc0b684dd086e4bcc04583fb0cea0ffc1d08427071a1004032807b0196039404e826b22fa396a135c16b0eb209ac4d552f380f6396473a80db07020c6471382b32273076411a9139017d4bc6972918ca5d3022c1fd85d508a6032a8c6c06500f619d4339918d01160fec97583ff1c6a0e8421380cb01ca45f28c6c07f02c601ec33a86731c76396473a808904ee0dfc06d8e2704fa08d48c68e4b052e0b4c166819b084624a4295892108822462971c4dd02da01fc03d867306b24b8c94f808904ee09ec0e981df25d64ba4977c5d5019617c4976c0e705514bae044827b00660ffa974ce751c4e384c06d842d057208ac973c5d90a961ce2971c35902da4b8a970ce3b1cea022406d92e0a5c70f2c97192e58c3a18542ea85d90bda15c2971c43709ba01fc03d86750ce64b8c04583fb07fe1004019838d0742109c04692e50eb209ec96d475980fe036c3ac52e5855e032c13d80e51c614b8e6ff8e3b01ae0224970c27b1c4e077c15c8e130d7302fc115803d0d714b7e6d291511cfd4b766d391511d054b6e7208d991c7a13748a88e3aa5b339cc6fe839d085e061420952d7800e01b296acdc91b9a44b48f951878d02461a969d2411c694b463408e78a59f374426e8dcca59b3a2426e912aa59739cc3408e6ea58b375421a8dcc8d231f2434852c38d2610d472252bb8f921abc03952b99cae397c87184dd1cb14a7e34984dd1c8149ae24f8138a4bb031406386750ce6029c056801f00b20ffc20e5241a3623912917d283245349746f851f38b460fd28eac6811cf946f61ab8351216146c63408e40a35f0ad493551ad892a466e07b8138a32b0ffc71d44b78a3212da8b3d14d1c05459621b849f23e604e2899c18512e944c61b790b0a25b0ad41ac8011002605dc1f682729c470c7c09b4e058d02393a35fd0e31cf10f9e2d19292873b466c73984311cf90d4e72f81bf1b9109be36080be84270d6454e407b84260684063867507ce0e740de826f0baa176c1a9807b1bb637d47108e2b245201fc06b80bf0d821f5c38686bf0712387c16582c9049609f471682770bda38742958e2906b214645f446bf80f637d406b82131bb601fc1a981a107ce38ac91480bf0d821f5c3af826f0baa176c2f882151c5101ee1a9826f0bb2152c1f38213018e01ec6f68e0300fe035c7118e051ca2393c89781d303b21afa728c5d50bb2187430a92a50be215c473f90e3085239e2711c07b04de0f9c11882391c9e4a947434e05834202fc36287c90dee031c39c91d325891afe13d8e4080f70d4c13785d90a96084c0d080c70d7e01ec6eb80d7149e356c13d803303a60ffc39c80831bcd356e8cc8ddd1a9f076439c4a4f886610dc8d7407b8d7e0d4c13785d90a9617540d0807f00f619ec5278739086610dc9614a4f81b2036c6fc85f11c0119ee06381d303b2459203dc07f0d7e0d4c13785d90a9617540d080c70c3a185406b807b0aee15c41e590e30cf6074c00281d904f61a4c219918e8d73459c360467b8bb61ce410e842d08661bcc73a87d70be21c341658e4a80f7035c03f86bf06a609bc2ec854b0baa068403d81d50e7210b452792a50be23a0203dc0d700fe1afc03d835304de17542ed83e7034219ec52786b914db02fc89982ca949f17640638433086e285489781d303b209ec3494a159ca2158c72446bf80f609bc2ea85b507ce084c118822b04721afc508867b1ca2035c2f686b9085a393235cc21304de284403f85b50baa1afc1a981a10d3a1ae2508cddf254a37ba35fce051bf11ae613785d50bb60f9c33d8e510bda0854726467b8baa176433a861d0c2a4a942f885711c3214ac74090e32532146473d8e4309ba16f61ac8c2480f70d4c13785d90a960e740de83e700f606841b08dfb251a397c03f80d707361ce411882391c8e4a94730439b886610dc72c90e31cad0d4e13785d5073a06f41f3807b0426031c33a839b05720ab415983611bf6397c71a8e4704ee4a9414b85f1059e39840cd8d9d0a56396c11c8352873709bc2ea839d037a0f9c10980c70cea376c6fa8e211c560ad41578e1d1c3e09dc9528297253217c41678e2d0336365c704852b1c5209141a9c1850a322482137c39d037a09bc163c2c705760af471042c79c5e0ae4731426f8b7a0e740de83e704260684063826f1c5e37c47038e631d1244b403f80bf0d821f5c35582c71c8a09ec0ef86bd1c35) (q (ReplayFast.packedGroup 6 0x2fc36287c90e9e01ec71d8e1d262638e48dc93111b894c4e03d839723ef155c1eb84950a21476601092e106e201ec31086151cfa38bc8ec839d07d646e419d8dd501ee0c9c7038b9102d647da8ecce451c5e0dc416381ad00fe02fc36087d70d564c3c729823123b14c4628880f7064e125491351d9811201bc01c803d1b4e476470d530f8d821f5c3558e2f0d7a2742970c07b035a4b7c98292e1261246e49818e1d1c623714986c23126170c9c4275309a60e39ac21492e51cd94c1e1e5843108564b9473a5305855e0ae470f52e180f64b7c0d6807f017e1b143e4874f0dee4b849829301a36a4c02982c511092a06b403f91b9260638741fe8dc4a60719cc2ea85d90ac609ac2ff53019c4a38e4724808904f608c40e9821ca5c301ec288849525c24bde1cb83cea5c30f2c97292e0a5bf144428686b98cea187430a85d50bb217c42f785710d17129429743fd81ee0c9c913402180420ff434590e31cde1ae496f92f71cbe3a2471582b7087237aa97bd2df00fe06b497b52df819e036c96f52f79d120adc8718e6f087202fc36086c50fae1f24355874f25ed4bfe339843d0bc217f497dc5c518754bde7448e6f087238ac2ab92d707a11ae601083fd1d121a2c8718e6f087201fc72092f71a7a397c0d686b8a5ef4bdc34546b981161ae2345c3fd0d16035c70152f98a9a30da8efce2b1d12187430a8e6f0aea44e62ab8c368d1700841fe8e891cf210d43458e5f1c5600841fe8e891a7a390415b8deb80fe01ec1c08e030632068c89c4d3d80fe01ec0448e2b04f60e0415d81d303be0c6470a822b04361bec3c486c925e202fa345c02107fa3a2421a807f035a0af405f86c30fb21c0c715868b1c82168c1ac81d904e51a2e1fe8e2b00423a2421a807f035a0af405f868b1c9e08c453685e11a7a39fa6d0c5a1216134f603d826a94db0af4536468b81121b0c3ec868d0d821f5c35b83fd00fe0a5c13b827b1b4a09f40e9803907cb4bd404983e502d305a400a43fd9b4201ec1fe845381ae036406d92f9082b44fc70043fda3be00841fe8e63056e368487192af035e01fc05f86c10d8a1f5c3e4875f25fe1a2c37b874f011601ec27b92fb082a114c1fd83ff004e0e340658deb08a217142df8d3c8d17398c712868b1c914bfe01092af00fe06bc8ef83fd1cc60adc05f86c50f921bdc3a786c10fae1d7c3728da121c601ec89f92ff21c613dc97d81cf1bf94bfe20a8e6ca5fb071c6fa513f811644fa20ac2b700f638a472d81d90aae0e0418c822287fb00846d091df035e01fc1ac868107fa033c06d92dc87fb38bc0ec82b501164abc05f86c10d861b143eb87d90f921aac3af87030e9e09b497e8e531cd20a0c1d08da7082a0ff297ed0e31ce6022c957807b25f63a0c89fc0ed227e0ffa97dc08b09fe13dc1e78445071a10041fe51dfa3be4bac6d052ef8b7216fc8f3816b13b9398e1088e62a3bf4bbc6d090e300424abc0d7807f1c8a387471a82bb25ee477c37b82bb00f60e0418c823524794be697691511c9939a67178e531cd208c493252ef9b424bbc97bc08b00f6033406780db25b609ec01280caa5df00841b882c71b424abc0d7807f017e1b043eb86b70d024bba97ac039012d4bbe045807f00f6391413b827b04fa00cc0ef83fd1c361004863803d012e369a6d0c02109ba39f46d08e3b056e4abc0d7807f25de02fc06b8dfea5df008426e8e7d1b4238ec15b807b0d8a1f2437b91d525de39626d0c02109ba39f495781af00fe4bd406c80cf1c960a5c6d0468b84621a2a97ac08904f6389c012803303a6077c15d8e1304561ce42a583dd24214bbe1c083191c4e08d489d523b863a389a010c07b2476008404590e307f60ffc7378401071a026c73f92e981160ffc01392e8813710ac06d85d50bb2176c2a58447218a0f42010c09b247639e4010807f00f617542f885ed1c9e09ac7438e4125e20aac12580d90bb2152c71581d923a61ce437b83eb0f921c14139409ba47639e473f84290136390497885d90a9648ec73c842901b601fc97791cb1cde158c7158e8705660764979c2390e71472e21491ca813717542ed85d9247639fc06d802100fe01ec339808904ee09ec715827d004a077c0658e1505aa08ac72785ff05520ab4906858f0136059c48952f18346380a977ce790852036c03f874f0f921b1405f82b31c551ae613d8e2b03be0ae435c8e14a5db03640678d9aa31f00fc8c752e78ebe111a971c1d9248708c439c523b89ba01ec91d85d50bb2176c2f885ed0a9609ac2298e3b1c9639ec06c82ab04960b2c38887c90dee474c713523b804219d429584f717f9465628c8894a31b45a4236482180f617542f8826b0bda392c8c68e7b04964654065806724b220828cace4b0ce64652135c08904f600941355195810a36841528283108546367258e3b06e219cc073838922fb368415287598506084a135c673011209dc13d80cb03be4bb20b7c42d01b6112c27a83d4804305b40b5816f0eb209ac6e8807b0042397c1c0831923ee380a8b2c5d50bb60b2a010c359231a3904012802104f509ae135807b0baa4654229c08b07f60ffc229913f804e032a135c673232a022c1fd867507fe0e84213838d004e100497590e322fa13743ac816f02da01ec2ec80cb0a96039404e9165247609ac72d913f1c9948ee95c913f1c91) (ReplayFast.packedGroup 6 0x5a41e581db1cc610e403f807b218e44cc01083e50e9e1f2436280bf02ce05b40d1874b0fae1adc0b1867507c61c04357808d007202541f4819b13050f9621c83cb00f6144424a83e5071a0e5c8a4921107a944ce15b82bb058e3874714808901da45da1f2c43907c9431e0b483cb03b6398c21c802100f614342898511092a01fc86383f72266155c8d782b7017e068c6fa5133804201ec28884950a1a144c0b483cb03b6398c86383f70872185430e857500fe0f548d6874b02da05ac3eb80bf0dca44ca8d7c3cb2422155c04583ff1c3a00cc13d51ad8872479c862c3d5218a112a1fbc43907961b0436287d70f921d7c3a78445079e0f54200838d07ee4842863c1690796076c73184390c2a18742ba802100f614342898511092a01fc1cb83cf0e961d3c3eb87c90dca1d7c362844b218e05b40b580bf22670aec97e50c78bb616fc61c4c3b987216fc61d50b38d8a1f243a786c10fae1d7c1cb91cb079e155c24a8e1f0a12178498a4e658aae4bfc70f4c39a3ce30e2607c2b10576387a606c6750ce6023420284230e87303c2e28c0c82d3008403d86210c2a0dc40b480d701b2033c06d8df90d5e0d646c980850e86104c6ff8dfd1bea019c8dc8821067636fc7038da3864e35762d18b908e8705a406b80cf01b6364c06c8df90d5e0d6430e86150796076c38092dd0aea4544714855718011c061e5861d0c2a076c2ba8dff1c0e37d42d191388d5f37dc14b8d92889b368c14b8e3c8727391414b8da683b7187430a931283af1b6c381875703ad05a60b482b506b2076c85990c7011600841ff83a121c639946ae807b0a1a144c1c6802707f610041f1826309e601fc0b186750ce6389489985b5104239241c98413011a0a0c1528dfd0336061449743938462076401f806f0d561ab435787d70fb21f2437987010e861d8c10e827304da0eec2268539050215e41c9513381160fec87183e302c619d430e8615225615d421784131cda023422792d903364bbc4c250c7a16600840ed816906b20ad421c842b218e434604583ff004e01ec1ac837110420e245ef50c7811601ec1fd807f02c619d486392dd1c0e066c89950b3804201ec0ed850d0a26144424a808b07fe0e841c683fb0802438c0b482b5035a01fc05f86c10d8a1f5c3e486b70ebe1d3c1e78e65007e2264724844508260a0c04b489981160ffc1d0802707f619cc89f80cb01ca433a0edc169035a008403d81db0a22143424a851303ba226473591b91b9a03dc09c86d10fae1b940e78dfe913300840b481db03ba0d6421a83eb1131114622880ca9133227444c807b06e2188430a90b310420e741fe8e2f23720c9c19d8b90a1670dc41c48bee9043187430a85d50bb2365497441dd86b20f2c218842b073a208473a41db82d20ad40d6802100fe01ec05f86c30d8a1f643e486db0e061d5c36981db03ba075c73591b9235a37320eec1db02d20ad403f81ad017e1b143e486d3004201ec2888495263207741cc8e6b237237326afc07b0a2212548cd83fc83bb008403d850d0a26144424a8169056a01fc0d680bf0d8a1f2436986c30fb21c0c36087d70ebe0d64279931903b209cc1f4839907fa07746a685cf0bb643446aa844f17e935568ff8dce9a9b152c39c8231047228521fece73237237521ccc1ad00fe0ff20eec0bf0d821f5c3af837100f6188430a81dd04e239cc03391b91b2a0cec6ea832710d909c62ea85d90be217bc2a592f31d01077603d850d0a2611120edc169056a01fc0d680bf0d8a1f243a786c30fb21d5c38186db06b20084279807b235e075c6af8511092a0f3c38186db00fe0044009839902e209b41b790b283af0d6415a81ad00fe137c89685a307e209cc44e82710802003c0eb81dd03b609f433e817103020dbc04890b11a9a355402b80aea35f05a415a807f035a02fc36087d70ebe0d64010807b235e39f42ea88210a1a176c73a93158a26112a989c5d50bb24ba62f78570a35f05a415a807f035a02fc36287c90e9e1b0c3ec87030db6008489683e482d306b4010807f02d2022c1ff8033235e09ec8ec52c3a522025a8ecc07b07c61a4c21c842b1c8a4ba471e51af81160ffc019827b00f61434289808b07fe0e341fd840107c61a4c1f2874b0e9e1f5c3e4875f0d8a111405f8e3d25d246ba0b4c1ad004201ec97091d902d210e41ce84352586019c8dc8089258a48ac1938dff0b96365472543e580f64c4a0b4d1d9057a06b4010931102d20f9401081ad057a01fc05f86c50f921b4c98a931980f638948dc8dc3235b46b42885315857a4c5405f5317a56204f46e35315811201ec33a827704fa4c54288850d04d61a2a98ac6c10fae1c3415e8e4904620b121f2c2bd00fe06b405f86c50f921bdc36087d70d560f2c1f28e272422392c11891e087cb01fc05f83e523ee387a989c511092a0f3a8fbc0890d821f5c355827b03be382401e823d00d50f961cb80bf0d8a1f243a7807b23ed05a6044807f017e008403d9299052e09dc13d827d004a074c0b48d9507ca39aa6cac6750a22143406584a501da14ba1f2c6c30fb21a3436087d70d6e01fc7088d9f007a0f920b4c07f017e1b0c3ec868d0d821f5c35b8d95007a4c4c7138d97072e05a2989c55704561ce26cac6c30fb21a3436087d70d6e01fc7098d95072e00e40b4c16901254c4615e807f035a))) (q (ReplayFast.packedGroup 6 0x8430e9187042244cc0d18d631c02144425680ed1bfa15d4065855711f944ce0e48021230e44cc108518780f6461c1bf4d3d839201ec1bf80210cea10f486f852b1a7a37d471585191a4623e48c685d51a4a16e41084d3d9ac601ec1bf8371004234f473191878baa463416c8235106944ce03d8381063201fc15d80bf22631b0436287d70f921aac37b823500d637ae002821a9a7b0aec03f80bf0d8a1f2437b9133226237ac69e8e40a26701ec1c08319046a086c89d81d5258144c603f82bb243944b68d180be9ac706bc9784215856644ea0e4c2150392396c076802100f629bc73186bf1cae019c8718e5911f7032c04491c711fd1afe7318e210c3a18541e585570aea23ec47e80ca83930854010807b0c4218540d681c90d7e143496f85131ac6384487191b906764b14896922b064e17245e7512d9abe1b4470387d702cd384601081630cea0e74736915103364b644d14d6380f60f2c21c839d227e3a0a35fc271255e3a2421c84350d7e4b2a138c1db0baa438c2f88e7f086639d20e4c1ad00fe01ec13892df058e02fc36287c90e9e1b4c6b183e5263209c40d6807f00f64b7c16380bf0d8a1f243a786d31ac60f9436087d70dca1aac28685130a2212541cc81c92372073c6df41c99bfa072435e8181030a38448908d9e9ac701ec2888495218e357a2aac2d304ed09c60d6821500fe09c496b81ad00fe085413882c7017e00842aa83cb21c6358c8968359230e30a2896c06700f61a0473f8e41218b03b49744d63835a01fc05f86c30fb21d5c38186db00423a0c987912b01da0d640ec912d07de224c0ba826d080202440c0827d015a369a2aac2c7004201ec30e86150aea4b2c2aa855711f634ac61383590d0216e472082d51a59155636187d90e061b6c0d6802100fe3a246b1930f06b207640ba817704da309c33f80fb01f20dbc2aa90b084e301ec0ed85d500ce17c416a8e291c7a0ae40ec82708eab0764614817502ee09b42d2867f01f603e48984215842a4314215842f08521d5489550c5a266388410a802100fe01ec288850d0eaa125428982c71cc6431430e86150796431c2ab85750e9634ac3eb85b923494bce3ec8756a267085403d9133085610bc21492df225544ce10a843d00f619d4288850d25be0b1c3459132a5d30224065513380f6144424a92df00fe06b405f86c50f921d3c86386c30fb21d5c38186db0d821f5c3af86ab0a1a144c7128e73088a10048998e6b235f022c1fd5133804201fc899840523e6367c14b8e38842b10f4010807f042a4b748d78e5f1c42395c0d7806721c6396498982c71cc602fc36086c30fae1f6435586db0eae4ba4979531380f617542ec82d50a9638d415992fea5bb10b4214835aa35f085498982c725964b5c03f81ad235e02fa8f3c31d044546be36187d90db61b043eb86ab035a008403f91e725ba0d640bb8003235d4b7687186c30fb21d5c010807f25ba4c3a989c02100f6076c2ea85d900ce152c16a931307ea3872989c1ad00fe0ae497fc23525fb02fc36087d70d5601bc002873885ab022413b82d501954bce8f983ef1c6a101414b8d9ca5d3438c72c802100fe19d4339838d000e00441c8806f02e6395411581811c1e017c890842307894b763408e791c820fbc14b84051b494b5e71586811c5d479e36087d70d56001c8d7c23500dd44ce0d6807f000e44b40378e3904564a647084215804201fc30e8615079610ac0ed82c70aea085472f8e211cc606bc2ab80bf1a561b0436285b90fae1f243af874f089613e486342158796076c163842b00fe06b410a80be8b7b387414b8d9687eb0d645fd421588560f2c0ed86c50f921d3c36187d90eae1b043eb875f0d5616f410a808b07f60ffc200838d088e16fc1e8421588560f2c010807f25ae0f44908855707ea38ac6fa85b7042916f621e86750a5600847448e07261e14642de50c787960f3c1ea838d072e45249088e7c82d3367414b8e34804301ec0b48021019a035c0678dfb0d73364c042917682cf1b940e7402182ce008403d85110c421854884838082cf1ae42da816702d2395c89990e324f51ae6010807b0a1a14440b48e630d72431c88fc07b223d431e010816900f6144428686b902ce144c24a807f1c42395c7238dfb21c646e49819257034639646e48e35218e0fac07b81d902721b4436a87d70f621b9438381c902d609ca8d6c4cd096946963af844aa2670b1c86350df8a1a144433a86210c2a0e0429784a7066d431e0b3802100f6144424a816900fe431672b91b91b9242ce07b81ab1ccb02fc8d28138981f01ec33983810baa176418c85db0bfe152c2bb8563142a389411890de8eab10f403d850d0a2219d434581da87ef01b400383ce82cf059c0b4802100fe0fdc731843907ca303c3a787c90d8a02fc0d191d11bf50fde0b383f7004201ec2888495079642cc30e86150baa17642ed854b0ae217b47148e4d1cca08c43aa83d2a167187430a85d50bb215c42f68e29055a39323aac75505961cf438b4e65871a0e5c8a48e7487ef10ac0b3802100f614342898511092a05a403f84151cc6303c732816d017e42cc1fb4e658c2a0f2c30e85751cca46b2380c4cd0a5d105621585d50bb2176c2a590c482cf0f2c0b4802100fe01ec0ed8e630872431c89983e50e9e1f2436280bf0346059c20a8dfe82cf) (q (ReplayFast.packedGroup 6 0xf9400381771cae388473190e3046239648e991f30a960e44209d0bd1ca905de01080af058e0fd403f8359185205dc007826d0506104c3e0922d1c5d1f061fa807f00420d640bb8003046201aa003c0af039201ec0038e5b04d638d2003c3e507ea01fc07d82c7017e1b143e486d3000e38bc98c92ca800f0f941fa807f01f60b1c05f86c10fae1c3415e82311a9a02243e091fb057a08c403f80bf0d821f5c3558007225535361f280fb0042391434983e32622358a3e0c089017e1b043eb870d0e72074c13c827d05890f9605783f500fe03ec16380bf0d8a1f2437b86c30fb21c0c36d86c10fae1aac15e81c900420f2c1f287c11a9a0d647108e630462155c8e94d4d8c2a18742ba81c9004201fc614889302ee05d4613800f01ea06042e2826d1b7639a413e828300ba369c07380a68f83185407d861d079615d416383f5057a008403f87c11c4238d473182310112155c695873903a616e4696c27904fa48323e0c0fb07ea01fc16380bf057a1f048fb8e1c8f8300840e480af01f60f9430a861d079615d41fa807f058e02fc36287c90dee0af403d823104d60f2c722923d0aae0dcc61343e58c2a18741e585750ce638a42fe8e830aae468c69640fb87ea0af40e4807f07ca03ec96480bf0d821f5c3558d5f0f82395c710823103b2353485e92651ca91f0603f80bf0d861f6438186db057a07240108359112605dc0ba800f030209b413e828304fe1f04607c0bf0d821f5c3868231181d357e05783f500fe072407d92c9017e1b043eb870d07ca0af4714823103b2303e6a6914a81f70fd41f281c900f603ec72b8755a60638d207dc3f507ca0af40e4807f055e02fc36086c50fae1f2438686f701f63874118916487eb06b40d18dfa87cb0f941fa81c925920af4010807f017e1b0c3ec86db0e061d547108359112605dc0ba800f030209b413e828304fe1f066cb91f91c111d5636287c90dee1b043eb870d046244fc8e943f5839202bc0108e5b07df0d641c28be687cb0f2c97282bd015e38a471e8e5b0572022413b81ad04fa4b1215ec2bd0392447a15ec1c900fe391c0d683ef1ca60af405f86c50f921b4c1f28e491c8e394c0d68e051c3d0f960e48e47035a01fc1f78e53057a02fc36287c90e9e394c1f291c687df072472381ad1ab2008403f807b260a387c05f86c30d8a1f643e486db0e061b4c1f78e4923664c0c7378e3125361d5472743ef839202bc72683cb25c902be0e4802100f6188430a843d015e02f4215842f08524b748958c0f07ea438c8dc8e591c4e0fbc97043f5885610a40108e571cd64bac1fa91d887df0cec6e680f986b20c9c5c540af839247448d2843d039219cc07c85fd218e008403d9257015e06b40d587c1035d02be07c82c7234a10f40e486730bfa431c010807f015e398c71091330bc2487411880890a96483439c827d24d902be07c82c700fe02fc36287c90da61b043eb870d234a431c05785e10d020b2c11893191c5502be6af808901f20b1c03f80bf0d821f5c35590c7234a44ac7178231000f01bc03f80bf0d861f643ab86db004200dc003800300720fbc0b992c51b4e10040c0827d015d357e07c82c700fe02fc36287c90da61b0c3ec87570e061b6c01090c7087a072433985fd234a495c871807b231a144498c8d5f262212b424a839925a944ce7318e571c6a17848719132a5971a0471552c580fe4b061189136a31b03e4863802102c6221c34092a72319495e30e86151ce615d490e51a5839203e4863807f1c8e392472981ad057a02fc70f86c50f921b4c702ce051cdf01ec28884ad092a4c5a07cd0c7087a03e40e48e6f00f6303c92b82ad26063892737c07b1c924c0c6078e6f1c6103e6863807b01f206b40d581af1cae1f068dc8dc881f3431c21e80f9039201fc03d87c11cae388498182ad1c6a07646a685d88f831f048c3c35923191f060e4843d00fe431c07c82af017e1b143e486f7230e03ee03d9303260103e62da81c9004201fc03d86731c8e39246ac81ad21c64c0c7258e312536387c98281d91852353405f85a50b9e309c36185ff0c861f642bb85590db61e840bb87df01f603e43e050c7887a0724010861d0c2a19cc1e591a50bfa431c1088575243a3a0470f8557234716e469550c7887a072433991a50bfa0f2c010807f0c3a18541638575218e02fc0d68e63243a391a863c3cb0c2a18742ba843d0ce617f403d86c10d8a1f5c3e486ab0e9e431c24a8511238e468c90ec5e11d01468e8d18e2ea38f391c7028e52a34b0f2c0e4802124b2290412382351c3d468e1188072a31b00845fd518780fe02fc36087d70e1a387411892fd227f152c8a551339cb2168c69750df9c9e127c6e34e819a5e17146964e6f8566387a44cce7f1cea22642864d638d02221a41ac07b06fe175453785ef231a0b6441a8e809a47146447c4835849a20d2443ce6f1c823a248718359110e39e220ac07b0a22143424a85130829235e20288d6921b24340e74d0f9a4613e468748fd984a13e460e41af835a06bc72f42718d5601ca0e4c07b0c4218540e48381066e23f447f8d3d03b646e41384d3d84224abc21c843523fe44fc1ce91b91cf123fe21e842b21be4b7247ec1c900f645a40108d3d11fa38a4076913f14de032c7138211011223fc2d18e1c91fb34f40e4807b22d218543108381066e) (ReplayFast.packedGroup 6 0xe7419292410652392c04081d92422490a04dc3cb073a001c6f88de71bb605bc2ab8083000e377c11880d9063a44b2010c02101f601ec3a08087227a45ac0bf839b004603fc04d47c1864e04fa04dd30500f619cc2ec85d50196026c2ff85770ac6285471283ff0e974c346e5409b8cea026a3a0d305000e01ec6ef8de71bca376c06c82310e8214442568dbd03624c2a3a0c00700f637949818ddd03b2020c6ef80d9039237b45278c0e88cb136c858409b81ce067a010c09b227a03ec31086150676008220ace27261a37321ffc1b1034e36fa1cdc0d701b237e2192c3970862020c982808700f605fc078913d017e1b0436186c50fae1f643e486ab0d1a1b4c37b832507360f9e6e1922502710e6e043807b02fe03fc078913d03b2005401d8db31b5208c4193913a864b021c03d817f01fe38c46d891851c390086043807b02fe008c017913d0796187430a861f0bb2175492c80cb04f6152c2b880cd0bda00840eec511235a1432010d3050796001c30a861f039212e40108e4b1c4e373473c8231093e0c9c5094021810610c40108e3d1c524b8c726409b800e026c6f3416f834e375a04dc0fb000e377c0038ddb04620e5c1e580072506187430a85d90baa49642b885ed1bd2026c1f48a4081f7001c941807b01f605bc6f08e63010e05fc01883e7073605be003807b064a05bc04590e307fe3794018817e82df0c9407d807b02de07721eecdd51c8a38bc73981b1064e07643e086d50f621be4111854b07b90fee043807b02fe03c489e80072506020c21a85a31c3a371419381370daa1ec436380bf01ae37da194c0070392021c03d817f01e244f47228e890f82020495786d50f621b1c44880be83bb001c03d8de51be2208403380891b2a0772192c0fb058e001c03d84150a22125444c83e301160fec1ff8401006600c41c683a1222a378c6f88ddb241600fc21c83d70e961d343a987d70fb21e243a0868d0df60eec1dc827b000e4a0c2998d51233237740ec91d3247e005411c822b06520c942329158913301ec20a8511092a14341e580fb058e185430f8899227a46b244cc3cb073a001c6f88ddb1bce20842ab839725320f5c6ec875303aa08ac3c486fb0439105607d807b02de1052448c0d71c0d05be33a816e9043001c917435b8d020d6a3e0cdd50d9638ba3abc5a31b891b2e19381368d7339142ab8e1c889b001c94c82971bb2364411591e2882b001c6f881dd8d0237b207dc00700f619d420a8a6f000e01ec33a81dd01f629bc003807b0d5e1ae40ed844d00ce365496e444d8baa17bc2ec854b01f629bc226800700f6188430a81db00ce365416a846d039216ec19d913d1bb637bc15c82391ab51ae61e581da8d5f19d43398087010a022c6c8842311ae379a349c2b91c3903ee003807b0cea03ec20ac16f1bc103ee537800700f619d407d81dd9bd205be043916b02fe008c07f8413019503ee537844d0baa17bc2ec854b03ba0ad41318007250619d433981db21c603ec04380851bb6379c6f7842308520fa411c888d06ee356a07dca6f089a076c871806701f617542ec854b03ba0ad4040800700f620840e492dd017e1b043eb875f02de4bfc713416f8bb629bc226800725060fa422340fb94de11342ea85db0bb2152c0ee82b50102001c2158415039202fc07d86c10d8a1f5c3e4875f0e9e05bc2238ded1cf2100404383fa889b035c06d8e0083bb29bc0ee441381ca067a1f7c3cf07cb45b4355439b800e01ec6f08e35010e46ea0eec1dd000e01ec0ed85d90baa019c1e5854b05aa1a4c71e8ddd1c3a020c2148087057236540e492fe83bb033c06d844c81f7001c94183e901f507260d881b51ba244f46f640fb8106008405f854b0d8217443eb85db25cd02be71d92991c25008604186cb2395001e0108007019e035c066807b0d7100860ee81c9015e398c03d8021000e036406780db01f636748a88e590b46331a135ce211cc6187430a85751cae155c69541dda30e072600380d901ae37e400380cf01ae1aba07dce4d1cb63a0c22683590d0230a42d18898815f01ec0578a6f000e036c06c80fb1c8e0d6401080cd25da021444880ca815f001c06d80cf01b2393472d91870899001e0e4911f0392008413583ef000e0774057927b1cc6438c21c8e1083bb0f941358007017602f403d81dd0eae0e6c7108e5f1cae08c428884ad092a372407b81390da21b543eb87b10d561be403591d3007e152c2094757804207241fad285070a16ea0eec3f507ca09ac003802102c619d421881dd1cb237ec8a8819b1b3a06144d141dd800e10dc21881c900420d643ab90d103b91d5e13186731cf245441528da505062a921fac26b000e02bc010807b0c42185472d83591c520fd473690e31cea10cc6aa91ff064e0cec5c543f5800e02bc21884371cea434473f43e58392391c1358007004201ec310861507ca39248d984331c9e46e41c4833b0b750f9600381c9086210dc72590d11c9d09ae00380af0392008403d86210c2a09ac95782bd087210d41ad8e110712438c8dc833b0b76396215ec6210c2a398c1c483330b7509ae00381c900f605dc71a826b0d260f8c21992e11c8109ae8ec930682ef4bac981930881f739341358e30800f072488f83f5057a008403f80fb058e02fc36086c30d8a1f5c3ec87c90d561b6c38187570dee))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec19d835901f2389c6e68e7d24220c9c5c740f98d9e0f742e780fb01f2185430f81dc8e970c7c6e14741864e372c6ea832522711bce12b80788da3001c6b88d691b46361a07cc3ff01f11b3e1ee85cf01f6026c0038d731c6a38ec70e8dc51c8a018c07480f7064e10d48d88511092a0e6409f86d50f621be46fb80d11b32013403c90cb044a1afe70586b983aa086a357c07904ae15b2345ce451aae187430a8e390aea1ae45c78bcd17ae11961ab835109be0fbe33e8da087bb188430a80fb0676001c33a867314de0fbc1788de11bce35ac6ed8dbd1bd2018c0748327019602141ee86ae889b19fc1a7835508c90fbe53780fb0cea0fbc0ed806707961134286868b0a21113653786210c2a0cec33a867301f203a406580850846113472c92b91cb6235c6ce444d86b221b4449889d111a4b3c1f483271c4d03e631086150676001c6b88d691aee42fc07c43ef94de188430a833b000e19d43398d731c6a38ec70e8dc500c603a419380cb010a221444083dd88460fa443d40fb81f60f742e7844d23720f2c1f780e900ca1afc72c92b911f6398a35fd1b90796173c35f835b06b203a403285a3113a032a35fc35923720f2c0748065259a224c0654693830a369a20ace890cea1052226c6150c3a15d41f780e90d2639647108e571cc61afc2ab85a308991a4e30a861d0aea01941ac86931c4e39ac73e85571872225c2368bec8d270d6430a861d0aea19d41ff850d0a22129c29783fb0d26168c61b8e711c4a153471646938c2a18742ba8e2f1ce63a2c2a88c0087ff0d641ff85a30d02477a1ffc6150c3a15d433a8e731d1213741ff83fb082b14ac20a8e828b9f48a41784453863a38ba226cc3702d645c44ee41d7a546075a20ac3590d02309428c8e0687ff0d643408c271c5e154474543fb84ae17dc2cc43ef800e187430a8d711aee35ec6c383590b4630a485f91b90aea44e46bc43dd94de019400386750ce60f741788de71ad637a46eb80e903b6032c8dc80850d5e14ac6f6842307d2146446c43dd94de03ec04d919903b617648dc854b0ac60f747158e791c0639fc74381d908520f9e11b80df0e710f765378675237214ac1e58065000e0f7485f92b909ba03a41ac8e751bfe465406543dd94de19d48dc852b00ca001c1ee83591aee396c6fd80e90a3223e406543dd94de01940038893184a23f406584a901d235fc28a8d7c873739d406f8dfe8653396c06f8dfa856b001c6b680df1af903ee71d80fb1c8a10d40038d7301d2019404d91991bee0ad405f80d122a6366215ace45086a1b143e4874f25a646e42888e39092a0e5c35c83d681f729bc71e80071ae603a46ee8e3b00ca19d46fb92df019614ac72084dd1a45026e04d82b50566388204dc6931c6901ee18c85bb2476137418e8e2a80df4a042e840218f621b3a003c021223e01bc05d80b101720084003807b0c42185404d8381066e44f46ed8dd7035237b48dc8de503b608444108557089901be03780fb00f6114a07dc06f0137022c010800700f6188430a838106320cdc89e8ddb046a01cc35587d70de649f415992eb1bb901be01086210c2a01bc44d80d7000e375a037c02100f6188430a806f0702026c89e8336813702dc0038de71bb60ab415982bb1bbe37746f89299052e453c5378dd91b2209f46f4803d0d7a1014961406f80de447c010406f8042001c941807b0c4218541c08319066e44f46f38ddb010644c405f88ff07d620d469e4021800e01ec0108de1010e05fc018929300423884003802106c201bc0d28dfa80df03ec0108e47000e0d846f0808700f605fc07f8db50736461435587d70da21b04156808301e202fc09c8433092a144472f40218042438c07d800700f6026c05880bb039214448a483ff092a0e341d0913d1bc6377c6f28ddb007e08c41f7806e813703ec982802121c60f8c003809b2366379471280d9227a1d2a04dc0fb0042022c03d89f3260a026c1f180071be2377c6ed920b0872036411892fd0d360af6005821c8137438c003807b25d6452401883a1222a378c6ef8de51bb646646ee803f01b208c403786ab0fae1b0437980bf23a610ac2a585511bd2173c2f68dee8043026c01080fb058e0ca489e83ff01f6008404d82c706520e6c89e82bd082a46ca15ec021058e03ec04d8329000e4a0c1ee83e7086a0fac15e43e7a4f209f4041808700f605fc078916b03020e6c89e80bf0d821b143eb87c90d6e1aac36983e707f64af40498d9700d60a6492a43fb81061d021f3cdc70d96387a1eec08700f605fc0788031004644f41fd83dc8653001c03d8df11042377c6f38de51bb6020c21a8329036207248dc8dbc865308c406c8089000e4a0c05f86c10d8a1f5c3e486ab0dee0ca46de8327225a086c2db81d31a590ca611880d9000e0ca407e91851b550ca60338089000e1af40358dd9006e00fc0ef8035073e378a192c7571ba905be7258e310b46394a04dc02101f60b1c04d913d07fe03ec01082c7013601ec30a913d0796187c0ee8021058e03ec04d8087227a0e6c03d817f01e20f2c1ce8329017e1b143e486d307ce008407d82c7013644f4194808700f605fc078839b07960e740b7832524f21d0613e92c08653187c30a83cb097218742ba80831cfa373473c9211093e23c2192ce4b2562371c86f8083244d05be04d839b0796) (ReplayFast.packedGroup 6 0x9dc11682d3059e28320e4ce75079606840df8dff073639e496e84b6811f01ec2ea92a514de031c33a86210c2a19cc047833b07264a6414b827708460b4c167819b03921d2c1938dbf1ba6363c6e08185045a24520e4c5bb039205ac4b043938c421854047833b00f617642a585d514de03ec03f81a1018a0324003809b03ba0d4c1ac83931b8635c47148df501ee013421480df017e1b0c3ec86db02e2060492e82cf00f10e4e18e81d90bb2152c53780c90cea19cc0e48223083a1bdc1cf80590f921c14136827d24ba0f6c87783c686a701fc0d080c50192001c6b98e3d1bee38746e2804d0852037c19387072259077633a86730846066c1a9835903920e4c1938e291bea07746cb43939b7e373c0ee8d8e86a738f46fb8e1d1b3237142028185064e2592047c07b0baa29bc06280c9018e06fc1a99299052e09dc13d82cf003a01e403f80071ae235946c08d7d1ada0ad46b782b908661014047435380f606fc53780fb079601fc04d928506a60e7471581d907250e7626e83870b750e4e0df85d90a964a9453781a11ca2380c73f83e71d0d0d4e33a852b1c7a37dc94f8e410a322f2c1b98c2484d736947018e7f03bb0614202897683af19d42958007217e36046be8d6d0a3230920e4cb9117160fa45c440fb80fe01ec0d081db073a0b1c07d8e591c42398c72b928d072e155c0e48dc901ee075c2d18e3502d24a647078043002a1a343ec86c30e9a02fc8e080d122cd075e0e48dc90c42185419d8e2103b6398c72b85570c3a15d490c41c99c42076c7318e570aae185430e85750cea04cc1a98dfb09ba09ac2d18e3502d20a5c0c2819b139103ee30a807b03b618742ba80c70c42075c07d807b03b60b1c30a861d0aea0e7403f81a1018e19d431081dd067615541c9826325320a5c13b827b033609f40e983ff07f638946e18df50b7a38241cb80f7030a010c06880150392024a1fdc007064e35a46e58dbf1b82363c1fd855701a2374c116873887ff001c2ee83ff1c4a35c42a683fb1c590ffe2ee83ff07f639c22eecb8f179a05ac4b743ff800e35e46b28d6d0aae06144b743938c2a18742ba82d507260fec1ff8e251c3a38b41ac85a325f1155630a861d0aea001c33a8d871c5e375473983fb064e3a2c2a88b8f179a4a9c0b58297033625ba0eec0fb0c2a01ec0ed861d0aea18840df86cf07f60ccc1c385bb09ba38ac18e867c81f7185403d81db0c3a15d4063862101f6075e7138e7d242206bc19d8dcd064e2e3c5eb83590b7238ec5d1855517b106be0df92d081f701ec0ed82c70c2a18742ba839d00fe068431080fb067606bc046829703ba0e4c1ff85bd1c5237d41ac85a301be075c61443ff864e1d041ac8dc487271a2c1adc3591ab90b560038d7306b21b420eece2f1baa4a9c1938b86835f185430e8575073a19d43398423033606bc0ee8e291b2e37d42028c0d030a0dcc4b241dd8ce619d4211887b10da20d20d7ce2f1baa3a0c6d381af064e10141ac8b8881f701ec0ed82c7073a01fc3108615037e1b3c1ff92d325320ccc1c385bb09ba385473f8e03052e03ec6d241af80fe3a0c1c989d11c0e03ee20280d5011f010c8f7407b811e022413d8025000e01ec4f88d6a80f7023c044827b004a001c03d89f11aed01ee03f82d5011e022413d8025003a09dc13e82972532098c3108615035a20841e58d950e9e03ec03d833b110a22340d7835b1cf906be33985f90cea108c0d78881112607741938e811c5217747164893906a22462e28bda910338bc1938880911b03a4012801d0de5221607486af8c3a185435748819d060e4c9668405177d03ee00380fb1af501ee047808904f600944108d95052e19d431086150666053c0ce8387249e01ec4b040fb800e361c21a80fa90f70c9c6e78d8f06e6303241ac835179921b62ab8e6d1b3e10142e28bc2906b2f5c1f48bc09043023c044827b004a4a6414b827704fa0b5403f81ad13e2208233ec4dd09be3a246b08e7117ae2e3c2d0835186ae0d4433e90b090430e740038d7b01f61d3e07680ca8d9f001c6c386918d02360216ac2d5011d0f7624f8cea85ab022413d802505aa17520e4c6910d7506be339867508464b3c6e78d8f080a302c1b98bbe81f7001c6b88d7d1ade359415c8043080a035407cd1ed012d023e30e8615011e03e42e781ad035606bc72c8e211c6a398c6e491b90b4615d472b826b0aae05b461b40f981f637840d881c901f236f207dc1ad035606bc6e480f9a372076a047c09b2332001c310861501f60cec1ee85cf0d9e03e40478d771cb238847318dc901d2168c190874e8eaf001c6bb83cb00ce4ae403c804f009a479492789ca8e9f03dc0038d770796019c5c88bcf02d64ae44b8851123ca125409f86d50f621be489d8707844a01e2047c6210c2a0cec04d8359011e389c6e68e7d03b203dc1938b910d02171473c82230a221bec36ec4950f121b5c09f408f8c42185419d809b06b21b44074808f0d2b0c743a5445383ba221c340845283bb137496783271c55023e1ac886d17162e441f584dd064a168c1f680f71c5e3a240ec8511092a0e6409f86d50da61ec43e486950e0e1b7400a826d02e200dc047827d0302029c6d340f98d9e0f74310861501f60cec30e857501f239647108e571cc637242ab85a3243103e630a83dd0c3a15d436785cf0c42)) (q (ReplayFast.packedGroup 6 0x19cc044827704f6077c154802504fa05dc98281ad00fe09b40ee8353800e35c490b9237226d09b60038d7503bb038c065408f80f6023c0ee8e271c76076472580071af617542ec80c501920e246ff80dd07ea44bc20a82331cf5077604785d50bb617642a580c5019201ec98281ad00fe188430a8389072606fc19d85bb03ba0d4c1ac85bd009a01e411285dd04da48241658bef0e2a0fac8a1426d86b206b403f81d923a61bec37b87890f921b24382827304da0fac13e80bf23d603740c092ab1b7d177698281ad1c3e371c95891c523a516f60038d711ad20c9c5c24415809a15521a9c1bf0bb2152c2ea930506a617b42de41dd80f60e243108615011e032406285d90baa0e4c0df833b0b76152c98281ad00fe19d433982a5033607742f685bd06b210542ee867d8eb2365a2eec1d90bba474c1118233064e374a2eec1d90df61bdc3c487c90d921c14139826d07d60a0c92680be882b188430a833b1c3e37e495884151b3516f69828e311c3a37dc6e28e4301ba0c9c1199214872701ec1c4867307360ffc02685550bfe09ae1c9826a8aab163c03c41af80f60e2470e8393035d023e03d86210c2a023c71d835906660e1491d8b8487eb38ec725867322f9023e03d9305035a01fc1c4808f1c3a387c6fa835901ba2fbc5f383eb09ba02fc71581cd8d8214343eb851302cd023e03d808f07260e240e6835917bd0736286851307124c147188df701ba0fd45ef81ad00fe188430a816b039a1bac3d886c7017e0fac9848ba523720cea109c495035a01fc33a8673054a066c2aa835903b216f45f382131b260a0c0698aab04da0fac91a42138bba0d645f38675033603741098bef12e60a0c1f5924f0732053c6c745dd800e1d646b245bd86b237e46cd818512e515560d6807f1c6236646fb818501a607344cb89910dd60fac54d44538d8e02fa1c9c07b07124c140d6807f07fe114c1ac854d07ea137470180dd17de0fac05f86c70f621cec1c9454d81f6393a229c08d087a4b6c1fa43ff8cea19cc152819b07fe0d642298be709ba1d646d244539bf2366c727818509ba25f21ffcd991bee39041fdc18509ba26421cdc0071ae642fc1ac8be684d703ec715408f811e38741ac807b0cea0e245f384dd04d638aa1c9c31d25590b56214922081f713741fa408f80f6023c9828675071203ec0ba826b8a1a1c04288417581c606b403f81af06b2076413586c30fb21b6c381826d04fa47ac0eb818102ea05c407b92ce84d709ac7268e011cfe037495a426b885202fc07091cc83af038c8fa41af8cea14ac6fb8e411c7a137428c8c7881f701ec1c486750c4218543398423033603ec28685110a5e129c19d81dc81f703ec1ac826b09ba2f9a07dc6750a5636646fb8e411c7a101428c8c56811f4c140d6807f000e35c46be8d731aea038421480bf0d8e1ec439d8359035a001c33a81d70a1a1444956852f064e129c6b4407b80f6031c06281a1011e37846f38ddb01060ae407d85cf1be24a6414b827704f610d46ec8d9104fa007402181af01f203446eb41af800e35ac20084051bd242ec167845a81f7376c15c8de70106068406382bf14de17645088de90a9610a407d9299052e09ec6ec8d9103a608b41c940fb9bce29bc6f484290bb2152c15f8a111bb6068407d80df1bad03ee15c82371ab5023e03d80c7000e187430a80fb011e35dc0d782d5073638d21c9c0d50e710b5604781af1cc601ec7108e59000e35dc07d83cb018a0324310861d0c2a168c16a833b1b920e4c8a683fb009a1bcc2b68e610a9e48621fdc6751b3a066c0c2839d864225c21c9cdc925720c845e742d59cc638840038d770796031430e8615037e4ae43ab82570ada39842a78d2a835f023c0038d7700f6031406480c70baa06bc13b827b059e007403c41af811e39645378e5b085201ec2ec854b254a3984710928d00fe068404d8329046e1ce2047c0fb00f6031c00386210c3a185404782c705aa35ec71381af0676373419383931c760e6e13d803307f50e4e7138e7d00fe068430e861506b207645c885c90b7217145c98b8f044615b437d85f70f120e6c49341af811e0b5473e81af00f50b5604782c701f601ec06386750c42187430a839d06760b5494c829704f6066c01983fb00fe001c6b88d691b0e35b46b78d65064e10d4021818501a225c48f783e912d50b5603d83930c4218541ce833b011e03ec06280c90cea184430e861f05aa0ffc02686f3219615b485c90bd07be0c441c38031094a122c0ad81310302114c1ac854d0b462fba2a6ce2f25563752229c6110c2a199c7218e0b1c6e38fc2a08cdc87ff188430a833b0cea066c1ff835908a6168c93f44539c5e381c6d38dd5064e10560c2895e87ff39146ab8e1d1b3237146fb8327030a25ac4af846512e10e4e3108615073a0cec04780fb079601ec063861d072609ec01986cf07f722342b690b8872749041ac845307250e7604780fb079601ec06381bf0d9e45c41fd801d009a09ec1ce43fb818a032430e861500f2051412b856d07bd0e769208359073a221c340897d0d26381a1cec4dd259a380c6d285a3030a260a1c9cb911716168c96641c989ba1a0420a408f81f601fc03d81a1018e188430a8a6f254a17642ea854b0bb6023c7138e7b0572072419d8dcd01ee0c9c05781d9233e088a057ce3b015e) (q (ReplayFast.packedGroup 6 0x72405f86c50f921b4c09b82c9864e38742d18e2e815f01ec89e86210c2a0cec1368a6f015e0894128825700de0b3c93c8213870e01ec0b1913d0c42185419d84990136084c71d923b0591084e2dd913d02c6126433a867301060fac1f4821306a206c418f8b97084649a41ab913b0df61e241a94357863e06c46d78e09253a465a1a9c6c90dae02fc09b80f31b5a037c6dc43519b860c74164cb8504d22a5a109c6110c2a199c70e8df72492371471e8e0b1c860c9c06f81d50e722ea42bd8ba0815f29bc03d913d0c42185419d81630932021c33a86730426098c14b8423254a17541c385bb015e0a661f48299063e2e5a057ce27247602bc73d421380f644f43108615067609b407480630ce60b241c3821305bd0b2603d913d0c42185419d826d056b014486542999b860c745cb4277801e46d4111426d82c6126489e8087000e35c46bd8d6d1ad20ae40d3832704d6361c2d18d7304f600bc88a81bb0d2109ae041800714de35f415a8429017e1b143e486f7236a088c0e981d904f635ca109d16f054d07360908bc6839310a421a8e8282df03740688d9a811b455c703407b811a376c6f3808300f637849828ddf05e20e246eb81a701ba084c0e485cf1be2022421a80bf0d821f5c386816f039a44dc165827d0b6e09e40e9873882df37c46ef8de10c42187430a86730bfa37a42f08c8902de15d419d81bf2371072606e8de11bb60bc40e4842907d637a42dd81cd063248520e4c083039203740d380bf0d8e1ec439d86c10fae1c3416582c904fa499c1198def000e35ac03182f104d20a0c1bc8bf11b22085c071841517d9084e03d808d1bbe375c06e8de1034e0e246ed8de701064c1431086151bda293c05f86c50f921bdc19991cf063a21cc93e41dd8a96356a0e6c0071ad603ac11382331bb243246f7408d811a388403d8e47055a396403f8dfb034603740ee8e6324f602fc36087d70dca1c340e6822f0596176c2f08e5b042643020e6cdfb034601fc72380dd1c420ab493d80bf0d821f5c3868e63071239640038d771cbe137413580eb04da43240e68e0f03aa1ce416585b718f909b67318e470c3a185433985fb0ada39842ef8e8084d7397c7318dfb1c8e19d433985fd1cb614ac28c85e11a4907767238dfb01ba068c71082ad00fe08bc0ee80bf0862395c1a981d9251a1d520eec0dd055a1b043eb870d22c907360038d7700c60894113807900a2383a0e4c5db0ba905be5f88373174d03ee07d837325f630e207dc89117b1023e14580d3226d0236047807b260a06b403f86210c2a0e2404680c701f6389c7258e7d1bfe03748ea8e79037e0cec6e69289064e2e141ac85c90b7238ec90d82c881f70234063807b0712023c310861501f606fc19d816f04ee06bc14c81c91bea354c1a88e06839309f43108615067616ec98281ad00fe072406e928907d607342dc82c8839b38bc70d8227226d072631086150676387c6ac8e53256216ec26f826d251105be310861506760e24982816f039237d46fb8e071b7e0c9c1ad41c98b76137c0d6807f01ba4a241f58325017e1b1c3d8873b0392168c2d08d571c3a0c9c1cc8b850c8a46f20e4c1ad1c5e391419392ac81f701ec07d854c82eb168c744408d80f6023c98281ad00fe001c0ba8d7b1c9639f46ff80dd0392475473c81af011a143410986eb0f621b1c38980bf248a170411282ca8393001c6bd8063071207241fa417580f60e24047817503ba03ec0e68e071aa637d4310861504d646e419d83519b7e16ec944832709be09b62d08351170909ae7038d531bea187430a85751bfa155c63d8bed08ca321a0e6d305035a01fc06e826b1c5e48ac0e6426b81ba06b403f826b086a07360e680be84d703740d6807f0a1a144424a82130dd21bac3e487b10da61b1c05f843107fa03dc3e042138a26073a07dc07b011e084c367826b01c6013413681ad00fe03749828435017e1b043eb870d0dca03ec031835700f208940e782cb0a26176c22e4357886a018c0d6807f1cfe17843838a6c84db03ec7444213871219d40cd821304d703ec7014213842603ec6b08da5030a26444b98465132d084e74483fb1b4d077698281ad000e19d46ba8e1f1ca6018c07d8e4f035e0134071850d0a221254266852f03ba084c8dc8dc7256201e407b822522be04fa109c6150c3e392425a85572392475c8f341dd8112074c0ea8279053238320d7c0890ce6460413b417580f60e2404781af00c605d40e4c08503b905d603d808f071205bc33a8673054a066c0e4867d02ea01ec1c493050a1a14442898212839319cc1528e451aae37dc6cc8185132224c44b9899709be0d9c1ab83ee835f001c6c38d730b460d645f7417580f6023c1c481af04d60ffc1cd930502ea0724715416f82de4a6c5f7408f811e022413d81df03a601ec1368e271c96384c6ff822706a70374897426d80f6023c044827704f6077c0e98025003a09f413680c50bb217541a981bf072616f42aa825b00f116f60038d71242e48dc89743938a96074c0198025003a4c140d680070c3a18546ba8e1f1b8e4ac42aa80f7044615c437d86dd07b50d4e06283890066009400e9305035a01fc30e861503860e4c1a985550ae205141ed4353800e36042198352872703140198025003a001c30e86151aea393c2aa84dd0ae216ec0a583da84db) (ReplayFast.packedGroup 6 0x30ec0b592ef13c105fe33a819b029e05fc927880e83af3a040e4c5bf1a5505fe074817e835f01bc30a8621066e45a40eb806f037a03a4026919306fd03e603786150c420cdc0de91690cea1874339819b01f246e40ed85750422173c2d18e1d1bee366471c81850aae20344e4874f07d2108c4d940f98cea066c0b486150c420cdc33980f91bae37b42e78d9114de108c6f4852b0a3210140e489b081f319d4037819b02d218543108337037a0dfc0d780f90426380a07cc675033603e4109c4dd101207260a7924e81f3390404d80f91b4906be037816901d21854310833702ff06f48bb417b8ada08440bbc5b91d0105d670e8d99030a247c11b82291c864324705416980de18543108337037a0dfc8b481690112453c0b9c2d1019505a603786150c420cdc0de837f22d20c640b48173010a451a0b9c0071ada35ac33a8673033635940c2880f0e9e35f42118405136905a60038d731ad635b40d1867500f6168c0428d870336359407cc5d5030a0b4c3fe87f6817f001c6b682f10cea066c6b28185139502360038d6b1ada42fc6b78d6501ee010c0c280d1012605cc35b87d70db101ee0038d711ae60acc2d1826b1b0d01be0468dff011a01bc725925b1c4e0e14310861500f644f419a8dcd16de39645c2887103620abc2dd81630932037405f8e3b24f209f48aa85010b9239e473e81bb02ed02fe89d82690d1d023603d86210c2a44f419a806f070a05a4112808d1bf6391c710816306c20694041849906420ab45ce8b8507d6455413e826924f238d2046c07b02c6188430a913d066a126403783850b760fac0b4822501f2020c0438695260a072404681eb04aa05d40d081bb02f605fc0d7821322fe02fa109c1a11bea36b48df80f3233d02fe06e9137017e2e1436282690f9236c436980ae835f018c310861500f644f419a806f070a19d4339861f24d206bc2128155072612cc92c839f07b505fe2dd8d592306393c2d284db170a0d3c1aa867f216105ee89e8dbf1b8e03745ba4175a27a058c24c81c90592021c33a86110c4245ac0bf802f01fe067c18980a5041d05a603d806f01f201ec164806302d2031403c416f8cea19cc85d842282d301ec1648063010e19d48b5817f01fe445c0cf40f98c42185489e8335070a001c6bb8d751ad205a418f8a0d045e35c2046c389227a188430a833b02d2020c112816302f64c142dd83eb07da0fa40ba81b104da031407c8df91bea37cc193867b237e1bec3c486c90d3202fc06992c701e6023207cc1b1260a44f407c92690426037405f91370d8209f43eb91eb0dca4afa07cc16f035e03e4909913681f3366c7068e31050e010c07c426da60a05d4043817f01e203fc1368df51be636b419381d5008e086c00a8b810df509b6043817f01fe45ac0c081b1260a44f48bc82139c3e36cc70692b103aa457c0574175a27a36fc6e38dc1034e037489b827d04fe49e46e24169810608940b1817b227a001c31086151aee35d46b482af03620e2490b816924f209f419d913707d616ea0b4c083227a001c6ba92171ad235b40d881691ace03cc0ba81bb1b0210cc05f86c10d8a1f5c3e486e50da6073c09b8139063213d42dd4175800e44f46b4808322d606040e386e90dd61f243d886d30d8e04e405f8495086614446c04169800e35cc6ba8d4b0ce649a407f8d65054a44541418ab9156606ec54e85a5089a360207dc0dd01060b5428d917b0d8102be0798136813705d4720408d808e0052037c07b227a058c310861506761264003808d06c235dc72c8e211bf6069404180af044a094412b8e0f1cc20c840ea809b04c649e40b482cf01a201bc1638e6324f6153c39c409b8106388404d8e352276168c37d8e630f1229bc3648e5b0652171a057c0071aee37ec710816306c244f431086150676021c33a86110c3e02bc14b827b005e44540be81bb033e397c1c381551cba19a429484b3064228d428b8bd4815f020c6fd816306c20694710913d0c42185419d8499013638d42d18e6314de396c1948429017e1b143e486d30dee0c8413b8136811b01ec0b1913d0c42185419d8499010e19d430e826d01d202bc1ad8257070e15b40469279052e09ec167802f222a05f40dd819f01f60554294845c81f719d4339842301f6072614c85ba811b184403d913d0c42185419d826d06b6095c333861d015e15b41288311070e0894163808d04260e4c0ad81c91c4e39f47098db71cf60c242a78b2c839344f40b184990cea184430f8325039206c418f8357089e0de40cf84190922136424a813d0daa1ec437c913b0d7d0e4e30886150cce058c24c80ff222a06ec0aa92410732168c73d83931ced0e6630886150cce3a2c74283938cc2314a109c61d0c2a09b412b856d04a208940b18499042603ee07d8e7c842703a4109913d02c6126433a832503920c7c1ab8379033e02941724379836245ac92381bb0daa1ec492086f92275084e3399269054e0b92046c2c700f6058c89e86210c2a0cec24c867304260a9c934808d2496384c6e6923b1b6e03cc8cb435b80f644f43108615067609b4164835381d20d4603180788593013c043867516cd03ee2dc80fa839316ec19283e905922e5a046c083064a07240d883530b4636ec04680f306a10d4e0d88e1d1bee391471e8e0b1c860c9c06f854f045a44b21a8c083064a)))) (q (q (ReplayFast.packedGroup 6 0x5e239ec5b108491cee12992b28da71b4c1714737820e05e2382c0e900a61c12365c1b10d95129e0a684a702c11cb6104820b05ea0b22395c0d5008a102404b47218e4210b421b90808e43422421590828acf159c2b486288e2b13bc33c43ab87560ea4314470b89d21072384c32722be03e2383c4ef03351c1612b83508e070bcc8704701885e3d9a37dc23500e51bde01c840900da4a4404a46f3864204da378c01906a11bbe2fa86788dd7033c01c806c8dc713b433c46e1853e19e236ec5af054d1b6e0e0874e8db3070406546d5871e0f3a369c5ad0cf11b4607e814c8d9f1a8c1aa46c980be0f0a363c1bd00ca032a362c54b21ad1b0e90786e68d8301441a846a9808e0c2408b4175807206140ba435d8d520d7235fc21d00260f4235bc39f21a91abe8ad82208ceb19d410a469986420cea34ac2ed06b91a4e20480948d230334039468f80660f12346c1e104151a2e31986788cff1004223467d8632489a33dc1e1041d19d637c839b068919ce86c85468ce308548ad833a8cd7038c1a84669873e0f12333c0e7083202aa1d2c39f078d0e8e1d283a30c511876918806a8c23480c341460d882a14722efd1130d6601aa1fdc3fb06c10ce688986b300e50cc6198861b0671177611085cfa3ae0f422e5c6610695023e03e808e8acb019c2b245c9855e0b2a2e3c07d252902be0d280ae8b7b019c37945bb80ce1d3a2d2c1a5027116860d285ca8aab01f497a4007800e42fa2a3c62d0a8d05c603f8170812f01f404b409380fa024a1f8c08307e10fce04183f2812b01f404a409980fa0262205c44108150c36318830c890f18bc24344858c5e1212241c62f090509ce0408272890318bc24045498c5a15222a1c62d0a85151631685448a9b1f443e145018fa21e8a26dc7d10ef112663e8879689271f7c3ad44918f921df2247c7c90e5509be3eb826e891b1cfc39b448b8e7e1c82232c73f0e15113639f86e2882b1e443c743ff8f221e121fec7910ee10fee3c8875c87eb1e4437043ef8f7a1eb21f6c7bd0f490fae3de8798869f1fac1a743e78fd61e9a1f0c7eb0f3d0f7e39e87b287b71cf43b3439d8f121bc21cdc7b10e590e663d886ea802b1f6400a43938fb21bba1bcc7e70ce10d863f2867086b71f8c33843578f8e18321aac7c50c190d3e3df860c802b1a3400a417581ae05d219dc0f723150ca627790f0864b18cc86940ab810a02aa18ac637062909e60448278862f18d4246414d80ca0532054c0850151029e04280a6815b021405643138c6a124a188c635091d0bc631a848a85ab18d424842c98c6e0c4a163c637062d0a663198666852f18cc3354179810e05e20bec08702f909ee03383de80f30f8c03c4277811209ea136c3a721a909ae07590c88427001c6c04211800e35fa0eec0071af5075e0038d788393001c6ba41af800e35c20bfc0071ad105ee0038d6a82ef001c6c24175a46601aa0b7c7bd0e1105a62d882a281f306b4193928e817f019c1f0409b84622b9a046c321109d01ee18e831f1f3501e603786210c2a226c03780830cea03e41c0912722520df406381a1037a070403c9299052e453c13d819b04fa0b4c00e85d504220234357807b03ae0bc203dc06f01f2449c894838106fa01e48a782d30baa031c13d801d010606840de81c125320a5c13e808d0d5e084403d8176811b001c0468d6880f701bc07c838106fa01e48a782d30baa0844063827b003a0b3433a829703364a640e081bd2252449c00390bf07d205bc3578743112649bc0b5817e80f301bc07c8381037a0df430e861500f201ec04d8bcf017e05a416c82570baa34bc2b681c9042105a60378381037a2f3c0ba80bf800e35a41908d70813701e4178806f01f20e040de81c10342001c33a86110c2a42fc96784dd1c5639041598321251e2e4436a816b0f6225c437c8199024244ec0aa8b070cd20d0c5ee407b80f20bc403780f9070207040de86750c2a187c0cd807b0136272c927821302aa12cc2948d0e813701bc1c081c1037a4b3c26e8e2b04260e7203dc007217e02fa03cc06f01f20e040e081bd0342031c1be9129224e01ec0b4804d02f6026c2e785d505b201e20bdc06f01f20e0406381a1037a01ec1be861d0c2a05ec03780f90702031c0d081bd00f605a40bac04d2252449c03c409b8342020c1f584dd1c0638ac720809b0566076453792a50bb239fc743854b07cd05a603780f9070207040d082bf02d2376c6eb8ded1bba173c6c882b3149e28442ec80d1046e07720b4c67500de066c07c8381018e06840de807b06fa187430a816902ea05ee16c82570baa05ea0bac0f90cea01bc0cd81690702031c0d081bd00f607041be912702ea168c1088a6f0baa14ac16981af12fa09a449c41af8c2a187c9278213035e0554259417582ea37da109ce03030a36920d7c8fd04d22b8c27c8ad882d301bc1c081c1037a19d433983e9259e13747018e2b013636941908a6f030a108c4b2407b800e35a46b8832100f503e603783710cea18443108615066e06f41bf816901f2022494c8297229e09ec188819b059a00740a7816f249e054c33481af05e2260c4e5895913c613741b29204835f18843088311035e0fa44a589b7068624620d7c951123e0d0c4e6417f89ba0fa47158e150452246207cc16900de18543108337035e03e40bf41d783ae) (q (ReplayFast.packedGroup 6 0x135c294831709e62c8c8798461165e1fb429c8bd08ed3194c2a9861b05921b3c1b4836506ce194432786390c1e18543fc8b2d164a251c57e8a8709f20dcc93987ed0fe61dac3c084150ed219e42d785b116622c843fd8b2a8ed313bc2788b2316421da459347f986ce0d941b487f9101224b23fcc36906ca1f944a447e389ae056c1c381bd07011b6e36d838a8d9f1b3c2a986530fc60db41b587f9125e20261c38381018a06e40de8199032e055c278804d01551fe63f1836d0d9e154c32987e512e91f8e2a9861b05922c2a367c61b0aa60b2458487e30d9e2fa23f1c36b153a0db44b9865117ca193c60086390c1e185427c87f90d061fb43f9876b0f0210543f186790b5e16c45f88be117d61fee2bc87fa8ff317145f747e389de13c45f18be117ce1da623084bd0902426c201851c8d9f186c2a982c916120dac54e836d12e6193c600860f0c2a13ac33c85af0fc5154e3288639021a1b3c3fc88930aa6203c1b6897317ca2fc409185bf17c61da44048be88ed321cc27c8769112f427c34148098d9e1fe44498553101e1f8e5f885bf06da25cc31c84d709d61fdc29784f3087a20245f545538fc61fe44498b090ff2224c367810d0ca6194433786390c1e18541b6836b12e62a745c28be5024616bc1758be30cf211842758be717d213d443984bd0ed2427c38e834f0d06154c25048938ff2043432986511126048c1c3838103821fdc5fe8bf7111a2fe2449c7f9101e22461b689749103135c336484f8a5214b4274845a901f1f8c3fc8b0a8ff716fc44047f98fc61b3c32986510cde18e41b48365101e213c09184d50ff6253c4a287f906e60bbc3df895324e61fb44a8846717a214c44aa48818882439a3dfc4e70f7d1b6e36d852e909f1b3c3f1880f06ce0d941b4810d0ca61944427892d129e25144a683730ffa254c26b838707160b441668381037a057c436c04f06a1213e36787e3101e0d9c1b2810d0ca6194431c838707160dc415f838103821fdc43682d3059a22044278b010ffa2c0a427c65106ca0d9c1b8884f10db2a4454687fd1515213e15f83710ca2193c31c82d3059a175c4278b6910da27fa427c63911021ff4427488196ee2804436c5bf0b024494342484f96ae2d744fe84f910d9203e1b3836506d2043432986510c72183c30a8a8715fa251c592837302462c8c3fe8b2909ae13ac33c85290a5e16bc279843d16622cac2df88098af2439a3f1c6cf0ca6194431c861b0fbe04a487081eb0fc62f7c1b48367131a25844c7893105de11841008915132615f440447e38c36438409486cf021a194431c880f06de0da43f1884f11022a8c446ca830ff9220631c86510d9e04a430d90e1101e0dbc1b487e3109e07ac100838b021a0afc1698a830ffa287c60f857d11022212443c31f1f392216298854491031e6c3ca83fd0f6e21cc610887b8b7e179a439c461097a120a427c1eb182a2a8410084f9143a305c2be85310a8a1e4c84f92730d060dc42df838505a630623f1c80f06d20dbc30d90e103d604a436786530c7221cc10087e3143a305c2be85310a8a0e1c1c5879306e20b4c84f887b18311f8e31c86530d9e186c87081eb101e0da41b78873040222043278651109e1f8c2318c1c9103282c5c6857d0a620e1c1c5854506e20b4c3c98b93213e21ee2df868490e72a9c26b866d070e0e2c1c080c503821cec296484f88c208043f1c1eb070e0e2c1698381038206f42eb87e3144230ac6178581042e16fc404831b1f45203e30d90e103d604a43ef86cf021a194c328864f0c720e1c1c58371070207040de87e3101e0d9c4278873137225b449d846105de08041698921139e274c2c0880890e70d9c1b887fd12ce24d427c820105a6246c4de85d710db085c2df9046909f07ac4b4893704020b4c48e89c1138a160410b88358a6216fc2a2855b10430f843c9480f92f625e43fe897e8fc7135c33687e30a591ff623087fc901319bc3f3c53122b11b3e32986510c9e18e430d87e706d20d9c40487df025243844b7893f132a270c4dd82ef08c21b3a406c4150fe51b3e4eb8201124a19bc1c582bf05a6277c2c389dd0b7214cc36785e690130d941b4810d165a2d944ab8b0502460dcc1c38b5b08c20e040e087f716e61ff625e927309061db43f747f789ae1fae27585288fcf193c60047e5870e0e2c16882cd070206e40de819702ae027c1a847e384d6057a3efc12105911d76277875c8fb3186c3e847d78b12198a3e8c12905911f2630d82c88f8f139c17847c581fe05e23e1c5b90d091f061d390d68f7f14bc294838b0db60e1a3dec4990f550f2631787ad090d0f061e0801f07911ece1ad86a30bd11ec607380aa8f5b0ff41b047a78ca243aa3d2c76b0f2a150c30384808f47196425c479f88de0c423ccc46f062d1e5e17983148f2319640a383348f1f18dc33c47898cb2051c26584b28f0b1db4241477d84021c0a096c12d05a91de62618483021a067a3b8c60f0cf11d9e09783148ebb048c18b474185a60e2a206c08300fa1104206407b8e8201ec19090248ea704bc18b42bd8ea6476c88982bd23b91d6e041843504dd0d562ad83ed06a91b0e0e386c301251d6602c80a88eaf46bc8a483a1219d1d5606d80cf01b23d7a1f2c3d107ca01aa3a6c4eb033d1d2e1f2806c8e870134054474180f63ea239fc1b70202) (ReplayFast.packedGroup 6 0x6c471145c781aa1bda2dec0dd0b91155601c85c6884f06ec28641dd837605e20ebc9cb17c101060208bda839313c421341af8af222120bfc0e90b7905ee067855481ef05f4018916b229206e40374007804a09dc01180c9222a4664032806302fe05ec07b806703ae009c8a481dd086207240d782ad000e084c2888495035601bc90b867d070104260dd81088cd701343354d5580ae083a6a9c5570d353546220851c9a9b07d414849b983e626e26a5c2bf071534f62c88a0a9a5f1edc2f349978afa265a696c02f00360832695c32118f50f961f2821e9a4b18942b84d2381b21a6a2efc5df0441343e190887499d720fc0364c89871e0f4a63ec6d102c11a6e1f2869a98f70754114821a960b07645824c7980b604c262bc36d06de2a5261dc4e7062d30e6076852c986f16fc2dc8cde8b0316042bf858b148d1606526858119c530ae32c84ad066d30a666e858b1489309e1da8a3a984b15e42c28ce291b3337446c8cd6812700e40494c21a2b604f260ec1d50572086a3a1c0e30e85077e0ef820a981f14f401a4c0d8c76428434146c38986441205cc0b90166061414380430d85302e2b190d68127033c049806a8213042488a4541809615041dd4bcb89d62f2a5f7c0d900d523a602c80a691bf007c86a48db91d2237c26088da91d3130c25f88e896cf155c5b34bed89e2067a5f4c4ed05a92f9e231848097cb149c33c4be180ca019c25880c90a192f760d9926a97b706240688094979f009c00b84e7179d001e27980c900ce019403180270046187c30a817f2292445425c849f000e239a34ec023002e134c09844498d3a11225ecc5bf0ab11a96352866297af036411882ad04de3994355800300d52da62ab8b6897ab0acc8e9492f8cb224ba5e7c4e907852f2e2d786788393018c5e581c8979b06940e74bcb80c6009c8a4807980f207723a8cefb080e3a6a09cc75123b643748ee800902712e065c08ede8ae70ae4985456f8ae6185c2b74bc789da1e625e1cf11178306947864bbf834a3efa5d3c63b0d052e9619382b90ed1109e2d880a5084d2e8e0fa8548972f16b41fc43e5802600141f24b8b91462e2c26a8b96973b14c42a14b9797162e44460810d116a133c44688ba972301940318156971b194414c4b8b971a01945c58fb5207e0c8487d8874971f11842404b8d971a20a45c590eb00ca019c258864f0cda164c2eb88bb171e233c2df88c8971b019c0328b8b09622e448188b8d1f3d2e460328067096208d45c888ba9727019c032846f09692e46033806500c63c0c755849b1ded2e3e0338065212a421424d8fb8971b126c45d4b8b81921e9c287413f8446456c09f460d8d0e18343f94b898ca60a625c0c2271dd92dd603282f3066d0fde358875107ed2dbe15687388d371a6c10e4b6983aa2d9e15d821c8c3b18743b14b2b834e45d2593c24905952c260d580f7027d2c1e0d880f31c452c161598222960718dc86640ff83361d3407f911496030d6c1f785a695fb0f8c2d34ae780ca018c0ac4ad98c7a198a55cc4710789243e29985428d9f13ac295440b89ee102c30386030b4e243c341440b89ee1b3c2054ab38c76198a552c60708fa151a205c4f709c10fee1fd840a954716dc29c85a6953b16c405282a495370e1454bc2bf0bcd2a362e2855a94df12643dc4a6da1b22212527c08501120b3410082a0946b02140438196943f0dbc34f4a158e3a128a4fec08b010a00b400c89fc93c318bc17789e0942704342414a118a6218b48584175834605d2505c64f053127fe22087dc93fb0f1c20f49f389ae43aa4e1c4e9138527861b981e693bf0ed42a149dd83d6436a4ebc3fd09011c1e04280870e0d274e16c8381070927460b5896f92de0de24e1c5ad13851c7e1f5871e939b021404482d31361272e27384c70f3127267ba81851e2527161bc844d0321270e0458085089e108a4e0c5330a89264e0448993138206140c38f769383264c04280891e2e060c7a449b98b0e15124dac46309051dce24587728abb157431449b386b61a8c2f249b18b5e0a923ddc7bb06b5268e1ad83eb0a85265e0f888849327021404480871e823f040c48f7093230fbc2d4497da4061a120f3c36703cd25ee063897387020e1a41dc5890b0a20ea4b8c201054d25be246926292db0b1c4b5c2b5071525a60b5926092cf1174211495f9fa63fd40c28f6292a300e403692910aa9251633b819a927f021404384eb033524ee3528482927315343f747858f0a1f823d6c7ad090124de1d890da925f051c23782f1217a12d21aec5c50d3e1fb447d41e784d20d720f2c1e503ce18a2496c55707a9247e041843304dd23fe15c81b523b907e611581d503f123f609282c691f7190c34248f18b0a338246cc57f0af6336a3f4c7e90f951d4e27584c708de1d4a46bc5330a8d226e45883b51189226620284031e39224e35187d28e971d2c1e747018e023da421a8f648e0310a43804093a522024a407c0f301ee3c3a404c10722291fee02f80348ff314ec32b86288fcb178416547e3836e04040a64783894a09ea3b4c1a5234e04f2367c3ff0fe61e0c1f785b90b4e1804341466f89e202940cf45538c36194c2a982c90d9e0da41b283670ed219bc3f189530fca2a42337c36506d2186c16486530ca2193c33786390c322cb4592894715fa2ca4275837305de))) (q (ReplayFast.packedGroup 6 0x3142884e85893e42ca543ce85150e33e285cca3d0ffa290a850cbad1766130c5de41c38286070a84ac657208e18a250bca171419129e253815694670d0c5195085818a0dfa08ec11d0069420e17a82f70069411e17c90468ccf01643335081837e057a823c2fb00693be6756849f1df1285e1b98a1697532fcc1b98ba89a2313e46884d599ab22cda6ecc1471bb212c423a90d6a07f051c198503182420b1a812c62706653f066298fb99886130c624473d89e21cf22aacf050aaa3daa7dac06501920dfc1984fa98b72439a7d1cabf097e2b026ddcdbb195d3e7e65384bf19693e6e2bb866c9eef19542b64f718b0a31422d5c2630b553da630c82f08b570f8c2d54f6783ea07cc4fb4f658c3643aa7afc5890b0a292a7a4c6570ad93c0e1da8ca28b6716cc33c47ab84c61eaa77bce4722013bb63228e770d05284e3b58a12979319143238bc89d17352c2f34e89a40635aa743c3b5192d3a16231846719ed0a062bc85b705010a161428ab29d07188c740c4711c49303e29d8c0e9cff383401a4e7d877a0b5273dc05f078a39e6019820a9cef1dec2514e7589822b02305c60b09c539c60868e7087cf16e41f34e73855e038489b4a15942a1f2a738c3b1062539be0fe8205006936be32c910887cf161414042859bde1f32140c62d05021a7c8808daf0f6e0f9c2f3827f0b510a0614087b70f2a1ea44e082850b511eae3d585a89cdb198c85789c09cd71c743e54e69876a328272fc3b519312816322846709fe28143434bed81422fb272ec5b90b0e1a0c72dd20113811ef625e8db68d1713c4345428986d62aba140c5330bce0a0414487bd0b5139661d885469cab18b472a4e578246135418b45a98a6616a272ad0d9121d26461ad85331321394e10b855a9ca3019c0654e4f890a365c4874e4d967207d45604de78c5a379a725c62d1b5d2f9e1da8be71b2e1522724c50d0965224e44985e89c8f1dd42714e4589f235fa721c441196139063218cba9c1f383c5994d7b85860a3258ccb3d16322cda4b3c085011603044b34be19c822f846bd8cb29c8332a466a84bf196d38fe86a856e9c3b13bc09184d51c3a0c5a71ec441166938ee2608b389c7314e42db85a89c6f19048824b5f89f213dc5af4e35810e02140ce4e31a2921092717c5b9174d102e1f4840a9c5b13543364e1589de3852715c123033d38a632984d5052d389e2df857f0bc9389686a85709c4709fc2f34e2182c6139270ac4d51c290c962c883249c3f07d41b590da9b2714c40d7879307d6427c1f087d31afe2c9c24b8d929c3b18648884897a202190c2df84f9112d386e672858519b1385609183128d1716b43454e13898232f255bc36b156d27d60fa81f313e91a863508e118c120c32707c36b1575383632b853d0c51382e02a80e5014d345e27f84f71a2d3826277812305a9381e85786629c0b12ec8824e0389a61efa700c3b1021a0b526ffd0e5156537f648789d793ae1e6a6fdc463150f11846884947950e251a498c36d06d624c26fcc3b5193d14fe29f90b09bef0ed43d64df5821a0c326f9c3b5166937c62e286430d0537be1da87a49bcf0dac6f34303860642c2595c0df165537b622791ae9bd30cfc54c4de783ea36ba58dc4bb163537066e0879a9b8712fc6e14de589f21a0a6f1c2eb0c960d3a6f0c2d90709377e26189a49bbb195c19b47ad8c5e1eb26edc371240d376632c81470965375e227852a9bab11b41c54dd38ca637226e8c36f1511373e22785f89b9b0b6c0654dcb8c360a626e4c5930531371e07682de950f0dbc5434dc580ae02a26e1c543215e2aca6e0c3fd090d28be1a18a2e9b7f0dc41c24dbb897e32f26dcc4610f0936de1da8b8e9b6b13e487c4db388c6342e2308d0a9b6313dc9034daf8a6647f2580c533160136b61b489489b5705ac4d34da98b0a2d126d3c64509fe481a3c6c51f0f1a198a6d2c58519cd368e6d18b1e825b13b41df812c8f571eac24c890e96fb18ac3168b7c9b470d945ef477f8efe0d8a5f8c36517e136861b28bf29b3f007c1064d9d890e12041848aa49acf0434337477989e21f343b5877892b3359c4ac4d9b8452156a6ccc4851b2f0ff43cd4d958cae0cca6c9c57f15b136462618cd29b1f16fc2bf911c9b0f0db44cd4d858b0a179a6c0c5310af2268a6bfc6430b7e1a0a4dcc533137115ae327856a93330db44cc4d7d8b7217146704d7b8982329268ac4ff1a2934fe02f83c69a6334fc27b8d309af3130c2434c7d98fa057a616cc2f035e30b26bbc3fd0faa2aca6bacc3719c935ce09984a29ae316e488e4d6f8c62044c3c24d6d93ca044c6844d6b8b7e23ea6b4c02f04ed25fe1b2836d12fd359e1b2836d13052c6e34f87cd1565256e4ad836916351ef63de85449acb26bc6b1c585135935862618cdc946f0d0c51b4d5f8f9a198a6aec11313c52636591836d1319356e25e8c449ab312f459c4d57818a09dc017817897c3130c25e8cc097b7239419f887c92f30d941b6897897b32c541b489549633130c5a3495996320da44ac40ff89d603fa253c1bf094d20d62bc8834964f190c5ec43f781b60fda046c235011927f61578b268fcb03843f2492f899624ba496c0dd05891c2615c870881370ab404d440b8b72102a478c4e913f907e601e81f88e7710e449646f78af623c2349c0d50d2519f6076873a8b93) (q (ReplayFast.packedGroup 6 0x1a1a7bfc4610c8a49cc27c84bd1ced0a96275817881c719dc152404d809a038a7bdc0570f611e2623787889ef3272c27384c71ee701741784f5989de0b527a5c5790b7e190c873470b889e1c2a7a1c31d1e770ae41104f398c3240926a9c4391aa53cde1348bf507d22fea79ac4ed06253cce2c9866c9e6318bc34f4f2f9e5e061c0c18f4a9e5f3d0c0c48fc290af3e8c42b4dbd81d6435401680ca9a833dcc0c28f7894fb3c7478a8f1f087207541c785ce8b0316046a08dbd14fe15fc53e4dbd8af616145404d418b0616242c58d408b03160467449099212215c0fa886a96fb11fc65644c587321c4a20bc02d0789010626280d10082139c244852f16fa139c244852f0c6a105a5bed0b700f20e2a0f2c1e504f1105e1c58679082e2df260ec399039d2df637787bf81da116a3adc33d15311316068804109891d0e320863f175d199e062845a898b134c0b0449185de0d7a23dca8324090b06040807f1e8105c615891350fc90106020807b81d20e2a029c1a5121a04da020c06309a6010404387be8083139c03d84d30a5e4464112852900c6144c23d8041092a1e648778507029e199c3a181a3039e1ba43768491233a014c79c84c50cc23cec86482571e623cbc79a82ad25d20b1413f8f3280a7139c28987430346073c373920f23121b94269852f008242dc3cc814f025243bc876807b223210f40c290190802113c04c8053012a2df4001817106ce26b44d78c1d06b61a8c1608d63134d0b062f485e505821d6a60ecfb11f2a198412a8fb28e87139c269852f2232406427384d300821e640a7807b0a5e36f487c466788321d0a020c4e700f6134c29791190a52018c289838b05b20b34128804108b6199c18c84011eb225ec0a79023019606840e786e7241e307479b8f7b00a60c747c54f7b863a3e4279bc31d1e6130767c68f371f26014e0c2804301290106273807b09a614a42898041039e069c0d18f59029e408c7c640418dd248e427384d30a5e4464112852900a6018c12b82d9059a094422d866708020ef486a80411eb2053c08d9023066225ec60e803503a6087c10d855105723e9a60ecf97183a3eb27acc4e709a614a40ad81bf0a210106373920f0dd2123c1a280410b963e84801814f06123dfa020cf9d1eb2053c0208f7a80f7139c26981a50a52144c0e786e90dce323403d813d092a0e1c811c1c10a214066886845a80f7139c269852f0a520e2c18c92f30266446403182d9059a116c20083bd081e25ec8c380cb00f6141c86a9023072e10c41f8914f0baa0c8418f90190b4640aa811c3212045473e1d380bea39b0af41e891cb801a004c39c51c9887610bc28e51c78b8213ec34151c5828e057a8e0c46b002946fe8dd90471b5d111e2148446a37b017c10751bb8a760f642b851b988c212fc6bbcd77090546d61798daea36716148d8c62d220a18048fe493992721a1a3fcc6370ff12a6e2df888523261e541b887b7153529be2f28a6f0a8546b66f687c2a34f100c2f251a58b7e06bc8d1ca6f1b09364e2bf8d92a33f10b40da8e72a3330dec1c1519786e20cca8cac3ed0fe137b61b88deca32735ac90081ae8b5314cc1f583ef0b5215128c6c5b90c760e1c1b887c323171fc43518e8a932318b44c8508b886610b421d908a9a470ab4691430b8f2a1dac34f8549061612128c3c0eb00c61b628c2c43125ed460e167820ea2f7019403191829f6b0da4882486f917645ec8be88e710ba0cfc8c28fb510dd4616460833f068621d427c84bb00ce0194198916f06e21fa42bb857123092e2e5c588c0a2fb0194031815e91cf239c4515177887207542e748e7a2ee239c42e917d06860cfc43a865723020dc43f48577230b018c46488291b1e097c16c88cea2ef23048be9177098222ea8c1c12302ad46060328330a2ff05ac94548e7a2ee239a5c5c4f91715408e18f902291cf239c460517da2ee45ee46988c11716239e27c84f711cd45d68ba885ca2ef1944469885d0cb245d619f887496eb19645ba517189e61fa28b7c0650c4a185c19b516b85da0d3a8b4c25d059a083a49dc93b0cc516a62d481eb04c60a8a8b3c65716e937b615f8384920b195c2ba48e5892a236c47284bd12091d5e8d785ad1bda1d5a8b2c1c10701457e0f28276a1a343fc1064d879b0e2cca41ac64310691f9615887e481370c8404d4e5789e6434239ec0a50e79251e2778e56926324c44a34b7d8c622df2887c65313e543e620b910e884318b487c441f884219dc20f5159863a30724fec2af124e46744fe45cf8aae173c5b3474b8df21ac48f043f787ee43742d2801100061d2a8abc07f2165454e02890f6a2a318b434f514d840243828a5c4d31875451e1b4869ea287134c294513f8bb217e23f4c7e9156544ee27b90f2884b021404584248293052486b84b4a273050419b51378cae3892071c0e3015544ce58f833f172944c60a1837ea25f195c2b8512b88e64452894c37f0372066a68bc2fb2229344668b8d111a4d449e0618458a24b13e43ee511f83ce347a88bcb1f068628b2517ca2f16411fe617987f8851b09a41464f77988612fc62242df81820b7a71fcf771c7d43c6943819a8d27011434950e586ce441286fcbfd09862fda869c36b06ca2a9a868c4330e411a561b28694a19718ec88250c7806600bc8b0914900dd430631382c8a17f) (ReplayFast.packedGroup 6 0xab419d8c7aa167022c36c80cb1e4e06e424f8f0f00fe42cc8f6c2ad25523c626c4c1d5043e0cee19d86f8938b07545b38c7b043e3cac15691d51e311c2678881a50e123c8c21580df23d63c5219dcf1101be06946c490dd07320e6c19d81c7068a0db44e251eb863e075411482b904361be491c90dd23ba002409b4709863e3c440d28f1503aa08a415c821b0e121be478790dd027a125424f8f27037614928f3c31f1e19479679491e389be032a5f1cbe30439477e63d8f128d5f1abc09e440f8f823c8209fc40f08b5003e0d88327001647749139239001e088a005c009001604fa6abc1a91e2112de21684b681f7019c0e092e9019a03ec78c80e91d1a023478a40fb81f64bac79040fb83824ba407d8f25094a4354019827681f703ec0c08d568a9f125415d91e323be153c794826b1a563c4a8f1c6f921ba0c8409e51df85760c841104561844a03ac3608560a3b301442b051d58a9615442eb85ef1e5127c603189f0a3a709bc005821aa3a303b47918f11019a031478e8899256e1ad41ed84450a2614642858f269047069c157826e8bbf208c0b088231d1a02d405e814706324744791842b08523c7c79086b70bbe473a8e8c8231d1a02d405e8147028646a478f84370a4a3c9a8d4c3190d6e09ec2efcf1d0a9600fc78a82350bbd208e0a98822a18b0ab41598f19218a3c5a292c5250a1d208e8d488231e4546a60a3842b08523c7c8c4c26d1e41208e41180eb02c1208e0b08147028601946de8f1f08621fee8d48f2087470e8c3fd43d1834a054c786417181be10a404183d11e32469c0b8876323ba069478691891046460a8c4c5db0bc21c162ea8f2a87a310f41f18705083e22640748257219228ec78982291e2905c68ed918502e246247934171a34e10a41cb91db07a2152c8c284952472018c0b881a7034a068c78d8f0d1e1e021c3f183191e2a155c117821b042a3cac0e98f170bae1b6413c8741210905c68d3842923b6461424a80df010609bc37281711e2643240e780c50fb7144c2854171a34e020c21480df04de1c341cb91db07a2152c11d817105961f6c79551a7855a3c528c4c49f092e3c348c1c1531e492fae21b8beb1e4d44d6007821a889703842f1844aa1cf054c7464d4f8102353a85ac08121634ba478b50058466089c1188f291e263a347e3826b1e453f1e1178f830e221f927c1c5570872476c91c83d100262d9a7a0c0e1057608c46a94e4180c603ac36c84df1c6b497c7944beb886210ac7908f230116461a207c40f1e392f8e0e981d9174309dc78b409b81363c3250ad30b1e19264e0d18f108ac308a4789455d8ac215724b8c36517c525465d0837317d523ae634899b02262cca456c14502b9052e0a58659096521b6278841c880f21b47c184071e4521b620484031e41187606d861d088d216e50a8ab2907321b40ad4837834a126c09e48238856146c225481d828e13623b0c43b04dd183e067895087e3100c22385a30ec24bcc1f844478806111a125c60f0c260cda122c3a1078d0046732813900220f3a11fc23f20060934762423f8482090c76f422b845608fc125881d045608fc1258ec6847f08ac11f8245045a3b4240ec2331d8919763228e408b17135c267850889bf216c42388bf21ce20dc42d85890c56022c00c80890056021c2c582ff03ea0dac107881d107214cc41182ed04d240147e384df0cba42c240ec8a7003200ac42d858b05fe083c4c9857705b2096a2c5c9930b164434453458ba1ce20dc2c488270b162072434c12f11d5216e4c989cd114d20de456883710b6264c00c802b0aee273416c820f04b520de42d886921ce0d0c41b485b90b622b42c5c0190056162c4b8897a90b7264c88688ac9087210c42d8367108126c6089848491d713bc71a48e1824238d241dc6dd107626c246ec8dd097e130c47548dd91ba13044704993a1ce23442c288c68a431104290489f88c212fc2414813810a021c0cb8813113e264a527d0ff12f525c61058702913b09a444e4907810a02244b8489d81160214044808701223d6c7a083e902d62272421c36506d6210a36ec08501121b7241dc0190056460c106458ba1ce2734527883b106e162c483483b9076439a580c62d16013ef62d890b49363021404489b09eeb191c6d84f6f8ca60a5a4e4c9c91edd240e7a28fbd030e3dd2479c8f309f2240a125c239049609147fd50e7a1ce44d2692c61b1a4944d64bd88a68f931f2414c50f982aa0b22378c0c10de1439e2bb8b8911a9242e76785a31dc1227e42a890b04d2227a72cc45f0c0e39647ac50af840240c2703ce07121d42ae091866ea05742ac149502586e21fa2810c32100a540661b8917098ef42bc0d74a33946631da7e1c5750b3527d65008b7103e22a420f7c9f515d607bc5394a6d860e0c245364fb384ae0e2a20cc4190eb13ec69078094934714c44d14fa781b64ada7d1c5110a5123de19f8b1891b7236c47b4d61999a35846554f9786d62b3a7caccab0b0a32c272dc66b02c105c6070817086c70bb413483629ca7396c3e14aa38c96394a2dbc5b7234e2a8a2d4c2bf0b511c5631a8714970307c44e0468f894a09b2146c367051908f63d28d5e803b0074347422b84562e04766422b847a08c4115900a847b400c11e90209f2706ac0d18ea09f2311bc7c6c659028e12d273bc6451cee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6940298f1b028a353c8ab8f1701f63c3a05ac0031e463c4486a84ad1e1a069424a90d70a9602f42178f2b18163ca401b83210d5d014e1938c211e7500de11682331e260ad478c4003a1aa12b4031800101d6000c7958c0b23c9000e7888f0d034a15842a74001816a3c8c00084291e4210b479380f91e3e000c3478f2480073c5405a8f23000210b479381c11e3606fc78683271e2206ec40781450a36014a000c0b51e46051478880011e3606f478681c11e4e14640dc880f20423c52000c0b51e46051409e80011d1a000c7888f1503420ae42298399006e3c340df8f270a32073a01bcf15016a3c8c0a2800303420ae407c8f1f064e003c8968495044a237a001c0b51e46051407c8f1f1e2a020c03f80b71e423c3c1d381b703723c3478d800f092a4352000c0b51e46051478a800300fe00040048f0f036e06e47868f1b19d61b2a001c0b51e46051409e8f150342000c794823925fa0ae478d81bd03723c3478780730d56464434c400381f23c7c78a80031e56158c8f680b51e46051409e8f1503424bfa001c0b51e46051407c8f1f1e2a068415d91dd24624adc0368f1d006e000c1cf90d5074a0f1424a8bc71cca12a4786414581be3c4209ec54b1e2203e478f80b51e463c5486b827b0f820e7c24a8f21083e020c44c81451e1a2e9478d81b903823c3c79384dd192d03e678a80f91e1a06f478d82b9016a3c8c78880df027a3a3421582fd0aae086c79542fd846a1a6a10dc0b51e4603e47868f1101be06dc787807f03423c540de8f1b057206fc79384b702e3176c2a585d6827b03e47868153016a3c8c07c8f0d1e2206fc79385191e4a14b424b8145196d03e605a8f2308563c540d08f1101be03e424f8f27038206ec78d8f0f101e0ae419390b281f302d47918f1101be10ac07c8f1b03723c3c8ab8f15055a3c6407c8f1b016a3c8c788842b01be0fdc7468f15056a3c4c114832102e103e605a8f231e2210ac06f83f71d1a03e47928f15018a0ae400785511e5243243848f1281f33c4405a8f230342037c28d890d027902d678a80f91e5208dc05a413d9e2a20dc4968be2816b04f42b98f19016a3a3478a821b1e1a06f478d9159056a3c4a10dc21b052b04cc0ad421b827a15cc78c80b51d1a3c5406282b51e2645640ea8f1b037a3c34190821b043e271415d854b1e3e3cac13d85f1099a117209ecf15034236346c586f921ba0e6c2bf8f0d052a1a641908f271e1e04dc09e81b901e2125424f8f1b06623c7c13d90d5068a00cc1d4868105fe0bf42b38f2a8aff06f478d85c90afe3c922e4c0b521cd15fe37c839b01f23ca478a831d0b9515ce78880dd01f23ca478a8233034203142e4845d0a2615cc33e86bd1e36073c374848f063a3d0c2bf834a8d7b144c78880dd1e2a06f40dc8f0d101e408233ecf1101ba0684333cc1d0df117262ed85739e2a02d474680f91e5208cc2b945a5857e096a2b9cf1101ba3c5415681a105961c443898c8d24720e640e782951e4e145c79281531e1a0c8489a8136852b07042e48f1a81f302d47468f111e2a36346c582951e320ab406e80f8852b031412b85f705c61174854866681f33c5407c8f270cfa15cc03f80091e1e06dc0dc8f0d1e360a5419385a481f303e40df8f0c81f306ec78781c11e363c5419380f90b4b456c2d2467d886e19f478f45a59e2a02d4746826b23bd15ce05a8e8d04d63c4c0d08453124e437488985a50ae63c322d2cf15037a3c6c18e8c7a8ae702d4746826b1e263c540d08295101e06e48f58f1a852b3c540d086f2816b3c542b98f1b037a06e47868f0f016a437434c40b5816a3ca42b98f1b03823c9c0dc8f1101ae169478f867d1e1e01fc78a81a10d621af4789829508a519f621d84331e5616f479042959e2a0acc15682948b4b15cc78d81b91e1e01fc78880d703823c9c0de8f0d101e02d47948f15034210dc24f8bdd17ae3a1486e8f1905661ac478b86bd04e23c4a2b9c0b51e523c540d080c5057215cc78681b7037e3c3c7938f1100fe035c2d28f190bee19f437281cf0a26117233ec1a1123e09bc790843b086e3cac78f85bd874e302a2d2c5731e1a3c4406b81b71e1e01fc0df8f27016a3ca478a81a1018a08c42d281cf0a26117478a82b90342176c2f685bd1e561d8438645a58ae63c3478880d7036e3c3c03f81bf1e4e3c5415c81a10dca0e64137874b086e152c8fb8f1e8ae73c5415c81a11e22035c04642959e2e3c64138c2950cf902d605a80d71e2102d605a8f15047206841388f1f0aa2473415c8f1b125a20fc0394271a1c63c840418f15047215cc79380b5034209c495b86bd00d63c747898005217a152c39c8b6f05663c6494c8f1684e3020c78a86ab2462464447f8f1b037a06e478686991e1d02d678a8239016a15cc79384371e3e169413845739e2a06840df81c11e1a15cc78d4be3864e3c6a2d2d163017a3c542d2854b17c516968c880b51e2a06842d28f1b23ee3c9c0df85731e1916960de81b903823c44786880f1e4e16942198495239e3c828fbc433081d47d633b85fea3e7031422e51ef81ba3c422e4c1bf03763c3440785c8925b06840de81b903823c34407926b1e4d0aae155827f1259237e06288df06a142ce03f91a09b1304cc0ab433b837a05320b8cf1101be018c6c4854b0aae15447958f2902e23c8485980e91e32) (ReplayFast.packedGroup 6 0x1f0405a8f211e4e247c28c8166801b014c78680050002003424a849f1e4e004403f8f0f03ba1d342854011857a3c648d380531e1a3c440d2800f1e460514215826f0dca003424f8f27092a00043ed81ce801b3c440298f0d001e3c8c0a282bd1e32469c21581a500220af478c91a700a63c340078f2308563c440d28145027200dc79280031e5600341eb854b01f6174a01bc42b034a126c01b800d0021000e15e8f190006003c1558f228007003c79182bd1e323c440298f0d034a000c793851905fa1bb48ce81bb0fc9003e19385771c6a3cac0298f0d1e2203ac0078f27087609ac78981a500c600048f791a71e2a0c8463d9239216a4772029d183027a3c8c075800f1e4e05c41358f131e22018c0008517016e3c6411d82fd0dda46740294327816e3c6217ed1ef039d05c678881a9001e3c9a09ecf11000a000409e81a3020104f60b8813d1e310af6378800113e105c615c91a71e22051421e81711e3e054c00181cf1e4e14b4372842d057a09b448f8f20857b3c440e786e5234e0afc0a3826f00fe22ac787927507050ae6788851b230505c60a98f110856469c0a28f250a36073c78a86e90dda08bc7c1919d239a0b2c0b88f2a806f069424d803685573c7c7e38f14852b174c06685db0529088e11891ef2575002e78e803f0462002c30e840e837f3c340d88a14836701cc746409b81363a320d6c45b09d21172080d1151e1d0236016808b09be3c84794843118163c7a002c0010052008c01880051e3e02347878101086e10c42158f271e423c8c1fc8451084d04060d683590366040478682ab01e23c440d28e64836712540d98f27004600a400090bf019506ce0808f0d0366001478f849f055603c41ac8e65035b00bc0408ba08277155c802810b857a472c1eb4105886e3a12046c1051e36023478c80011e2a04040028f1f1e1a042c5f58e8d1e221a5c2d0410b820a3c6c0008697011a3c648f7810a811b3c540808f0d03560aac014800106b227c40468e8c82170404786807f035603c415591a0820b001478f81011e1a008c0148001020a10ac0658f2301d63622082c10106b23c340d5807f055603c422990dd020a04da002c0050216041478d410b800a0c6400083808017176c2f081be800b00040028f2300160ae4746400b801604ec78c400b800a3c8c01480010b75001601890d70a964354155814500163c9c0018e8d02161b5c86e91130d623c540368005044504ee01890d50556042c36b90dd22261ac409d8f148017051401890d70a96435424a81011e1a0aac07881b3085a489c0058f14827708c46f5822c8217040478680f1092a04ea082d1e702033c440828f2b0216040478781a3064e3c7c01886c51e2a0404787807f055600a401180010196033417e81ad07a23c6a193c1051e560bf401480230002032c0668f1502023c3c15585570872101a082c105020600c46c68d8b0bb2152c2b38f1f064e0bf401480230002032c0668f1502023c3c1558431080f264c8e643d18d2e44b217ec0291e2a041408180311b1a362c11c8f2905fa159478f42fd8052000478a83d11e56401478c89f105f90f460818105005236346c58f1504723ca42ae85d70bde08bc78c42fd846a3a320d6c2fd06b204047878f15020a040c014802f1b1a362c1e8854b0ace157478f8f2904722e840d682ab0062353c21883268473000411982391e3227c474643d18bb20bf21acc023005200048ae42fd804600a4000915d1e56040478781ad1e2a0aac018802f04ee3c5c0ec835905fa09cc2d18327a2923c82085c103020200c421d84391e4e3c7c08590d485fb01fc15591f1254210e421a8f1f21c63c8215cc023005203ac06542ab9e2a0acc6b48f16852b19fc1fc4271828a1bea116c23117dd05fe00089f10032137c0bf8f28816f000403180ed016d086e78982711e2d06fe2eb8f2a827b000412b86f113e103ee09e8f190bde03ea09ec13d037708bc78a413da34e176c78883d1085605140a98f0d1e2a0b2c19087110e1a48e48e940fb9e56155c78a40f9811602f600080ca801f03ac031800123ca03ac0318001001e3c6405bc2570de2032a007c26b1e2603ac0018f1f1e2203740079119044a3c5405b8f2b1c8217b478d845d034e45642898666816f3c440ea806300022d9c91c871100a70aac858400f81d6018c000800f0ff500de09c83ce801f000c8d38f1101ba09ac789823b1e3e10c40418f111e2a29f47958e411e36069c8a291588007018c0008003006e3ca405a800f00a6056a05ac01f02fe3c648d38f1101ba0e9c7908083073e3c740188f23080e10a405a8f250a3611143af826f1046068c78d91611e1d02d68d38f1101ba1e0c1e885631e563c542f0826f045e488a01bc003074e3c84041839f1e3a0e340168f11000200dc791841f080e10a405a83d113e23c8c0a280631e32178c12489fd14763c6c03b86d8816b3c8c0a285771e223c9428d8c99088a1d8c3a285411e260ad478c85e3194247d4297403780c6000401b8f0d00a712b46de403780020a54007c4a50a49000e78a90d5095a3c34255849521ae152c7888063000236346c580031e4602d40a280371e52157c2b18f2b0576455c00780531e1e3c6c8ec8087212a0e0201bc0b500063c8c788800109be00dc02982ad13e23c62029d0d70a96435424a84ad1e1a)) (q (ReplayFast.packedGroup 6 0x43415c82bd09762a7c818893306d21e1215ecf6521c10ae63168ac6856f01340ab42ab8316147a14ac2ef17a10a2e28a8d7e850f07d43ca871b1c221512141c0130ad9061e277819e82ff061c0bf427f9cd232c2139c4610c7e24ea138c42b07ed09ae16785fa847f441c11cc7ed0e621e04305835e84670dbc1b48aac808b3bd42028ef2808700e402180451d9108c61d590d4845b2cfc59a83b5166d088e5228c27147908762c88b888437452420f41dd9e7e3f241438fc480ab066c02a819883b309a471c41bf9ed6423483e85c71e0906ee17987f91cfd06ce32a9109207e051c31384b3210a1b620d6c5750ae216d42bb8c0c830f08dc11f417f847e08d41148ecc82e300cc13c416d805e006c1054167888217920aec5ad214d05362378471226d05162d782d30bfd04fe1df8be8827b0bcc09283148277016c028815c827318ac3dd41378b620aa2085c4e70a5d040621e852c801300247b08f5504fe3d7207dcd0d09f2348207cc6190c4e0cd2077c5af0b62116a05dc5790a6229ba05bc2ed06da07d41b182691a9a061c18640b589961e6204dc4bf1b6d02361b38b1280a7186c3ef4037806a42741de8f588027189430b8332801b13741ee40098012412c143900a80130a2c1419006800b06e40cb400391b21bdc6128ce88003000478680031b11000678a800100060014009916d001200340768f2300021254215873b006e0f52009cf150d56000c74682350012033400181b2801b000c7468f191e2a088c3748001001a3c7c2568f2709523c9478c8f110352145c17e400d9e323c5415680031d1a08c40008495001a1aac8b6916300a6026c10e801307a5014e0008495001a1aac8b691851e423c6478a82ad00063a3400480cd0462354c79586b507b63c8c2158d23079e152c1c68294801b000c7468f191e2a08c43488008800b3c7c254816080033c54029800d1e3e00240018001013603ba000c0531e320ab40018e8d0462003478f8005000205342ef8009019a1a6a029c00d1e3e0014000814d0bbe0c6400480cd00063a3478a823500e61aac8b183e50aae00de8ea8f2a801b0014000814d0bbe00240018e8d0d6e003407791d1231100360028001029a002406680c300063a348d490c51e29002e26084c318b9002601b8f1f00ce000c74680091e2a08c48f7800125d23c5c005854b0019002e0298f23006e3c7c0018e8d00123c5485e800a80a700dc78f80670002014c8f18e3480a700dc78f80530a9609ec05a808d1aae3c9a046c4ad1785014e0468f211e5600dc78f800100ce02d49748f170b463c540ec805300120ab40018e8d046200145ea86f50dfa47c497983df04e617342ed845b08020fcc0b68100816b02347908083016a002478a82ad23de0234790808300063a3402980371e3e08c42a590bd231e3c7205ac05300123c5415680031d1a08c48f792fc811b00dc78f806700063a340048f15046200049748f170f82152c85b8bd51e3a458c01f86ab0459014e00080371e3e019c0298f2b086a1fea029c0531e4e002478a82ad23de000c7468231016a06fc78d80371e3e019c04686d880a700dc78f80670002014a05ac0371e3e019c00280010bbe05342568f2700a710cc3fd4037800a000401b80bb00a602d424a85df029900de78a80371e46026c00482ad00063a3411891ef0d35026e2ab809a816b014c03280b5086203e479040b5806e3c8c0048f15055a000c746823123de042c09d809b8aa238d4795405380123c54001809a806f3c540018e8d001208c4156842b23de1a6c2a58f410bb23caa004cf1500063a3411a80531e2e3c6401b8bd522c61aac0048f23000609c474640539e3202d4033800125d1002678c8f1500123ca42fb80b51b16363407d8e351e56000403392e91e2e0adc01b82e303b2000c746822504a608747899163007a014a05ac0091e5236346c58f1f016a38d42fb8f2b1e2a03ec09b82e3044a02da09bc397071e04fc79040fb88b606b486640b78872173c8bb81d9043502d679180b51e2a3c7c05b8704817b48e458240b59e2a3c8c78f80091e52000c74685ef016a3caa05bc0031d1a02d615d823500063a340a28d5280a71aac3928f10806f00247948f15006e014c78f40378a9600da029c54b0aae4aa479540378002003a008c39d0d65003e03380cb005a435a004cf150012137c00085511ca23c7a004c0091192002403380650aee34946ee80091e2a01946878f0c801b0ce45ea400989be02f2001c00d1e3e000c79484df1e223c542a8800f019a03a407582391e323c8c00482ad08560ae45e091cc801b000c794817f1e32003c0758f230bc63c54156823300221d948ce800c802300440018f2902fe3c6400780eb1e46178c8f7803721ad00460018f2902fe3c6400780eb1e46178c8f784df00c600142a58f15055a08cc00887110e2e48e41ed821d03a607547898051006a00de1cf83a71e3a111c790401182fe3c640018f291e2a08cc156800f01d63c8c2f1800c801f000c79484df00c602f2006d1ef05950026156842b0aa2112c3b191db24721afa001cf1100a63c340d2800f1e460514001822504ae095478c8f151e26469c1908c7b0df248e488990dd07321c4409b82fd0596002421f89268007003c79181451e22014c78681a5057a3c648d380031e56003478f85631816) (q (ReplayFast.packedGroup 6 0x43fc35a86270c42186c31282f703d612ec26984d509960adc73784b30aba45ec46088d30df6032439d89d30eb51cee3b086630e761d14513875e8ec318fc320887e8ebf1f343e987950d4615240b383b117d222c23adc8f5102218fc7da47458e761d1456c86630c7e23ba3a2c7cd0f2a2214464473b91062144476864d21c91bee2bb825f0ae20b6400142b78e12132c2698311058e07ac3e886270d6a43fc28d82b70df6443439d862b0e8a16144d38c9b158e352c1af47458afe0da43158bbb19a632fc213c64d084d1cee87f870909aa1f44313851b0d6a0adc18887370e8a18b438484cb09aa2ef4660864d0e751d1638484d519b91bee38484cb09aa43fc37d8bc919ba1c2426a84cb21fe2ef4660862d06221ad438484d50fa2189c28d82b70e6e1cee38484d509a60c4439cc42719a91cde1b3836912851bee38484cb21fe1d0c35a87d10c4e146c15b870909760c4437d91048e472934671857d19b91c7e15a81568e370e7483a4717a03608d4773471382520b1c3e8870905ee0e2c15a90ff0996055c19d83868e1b04a4527470982520b1c382c96b02c11bf664d844119b51bee1b383691265154666c81e7158d05162bb81450d2d0c46094888b0622380c2698ae686231f4430d9111180e04a4163870d0fa21c145fe888b0df60c445ff85850df90c460948bfb040a0bdc3138311099612ec5fc87090c7e198c3e687810c4a189c2a8909b07960f8c1d7470d82521f4430d911121fe1c2c60347058fa2186c8888c07025243fc38286b50e1728641a08b868e0b2ffc3e8861b2222301c09482c700be222c3e883b103d60bdc31386fb0e12146c3828a9f056e25d41b7866121b51c2644480348e0b04a416386fb0fa2189c02f820b03d6146c54f82b712ea0dbc8d986fda21a301215bc12921fe13bc8778199033e1f8c15b46fb85ea1f422f2c4ef0625169e2d385e483df07bc4fa41838306272237bc6f10b9a1614379c33f17751bc659f86ed867e2ed20c4ce1b1a8636946a44183920606240c18f3c8d4f2d7c3538b6c8dcb0dec1c346db828e056a23cc4e708f11b66232828c8daf0d9455046978d2e3d7c6148cda8d2f33a46148587149910ee34b8ace886b10bc21d8435211114b685f852c80ff01fc8d54083818e0dfa040c62d0c5e340a03ec08100fa020c7ad410580fe041219ac2f306691b5648a89610682266a365c4bf0986298a362c2410e491afe32991108d7b2c841b6898a8bfb0da41b2895c88ab11542fe46b79df23c220d5c6b7034606ac7c746b7977e3e2a0d2cf931d5e069474f46b584020b1a357c1b90e6d177e27f85de8d4f13fc5b045a78806169a34dd07f20a2168c83b469789862b12348c06300ee032a347c0510e591a0e0de8387252d065e8b081968d0303b422e45ff89d2113c2ff842301ca107233fc62708e211cc73787668cfb0ed46e089de8ccf186c312856c883b108c474841c8cab16d42a0464b8c5a451a30ec4410bd1105e00c84168c1713dc11f414b8a0e052a2f6c0850541178e88c91c4803f00c400f81308bc3162462545df82d6118c3c38490847f05ac11f44c583f6080c01a40dd81ba0b1426281ce8bbb033c8db45d388de1f1a2e7c0d1012d17366d48b468b9716fc0b345c9889e17fa2ddc8e7172516863b9830c8ac3186c30985608aff358c4ec457392b6159e1b2836d130915962c28bff06d2269a2b1c36d06d22c42081c10306751586310862722bd157e4bf895312fe0da45894107820e05f22aec4cb21a9155e1b2869e8aa318fc23384f50cc639ac250454f8236049c01a43638c860d8a193c579064d09ae2c9826a8a8319146f2440789ce101a292c42b0da9146e2768e7c89c316b438544dd83c646f2268c4cb1f21132632a91ba896f08a48ac42c180fa0b0220cc46f1ef1039e07384188967018c8a944ad85f23832255c39f07520b52254ccb509f2330a252c05b21ed12760d5919a88a713a4297439785760e5a225c5310af6370a11ec3b5098608f2223c51d09c210f41f1886c888b11843bc4439857e10f42f444378a621ef42bc8d9713bd10c627c860c885b0b5c1c5442789f20dcc90340f988be35cc07c440f8c5e1e12203c4d1062d101627586db070d0fde091816087e7134c3ae43e582d63bda1efc2ef12d10f7632790ea87b70dbc3f043d789ce450a1eac4e91bad0f4e0fa888487a3151438f8358874f323c51b8b2e873b0e746a385c51a910e762dc85bf1a890e5e21c85570bb90d8e29c8a8c834f06a40d387e886bf0dbc048902a86af18b43178caa865714f413b43278a6235fc8ca8b26817716fc05d42fd89da0bc215cc2b9021a2abc8768e2d0cda2b0455f84d7111a2b1215cc35f13da0bf4544832715320bac15c85770b2616445668ac7159214c4325832b0e461a9c1f687f521da2b042df8b270d0612741ab432b864e2a641af89ed0b222b245638593159a15dc17e8a8906c614c417582b9155e16fc54d830506560c74744432b8c960cac2ad83710a020e143dc8a9686c70c9c54c835f13da1644564864b158e14c42c98acd0aee0c7c19085bf1ad646542ad435f85fa2a243ad832785fa0c9c557435985da0d941864327a1f62a2419384c909a22b1454f8365158213e432282b90673376c1c34327821a2afc88790ed158a223456042fda1da04a455f8ac108c2) (ReplayFast.packedGroup 6 0x177c660485986ae3ddc6658da7198121465d88da7175d1ffe3ff899e8e871d943a1484b872e12ec3b288450e870d5c34f87cd0e86314a424c4e916050e5e369837d024240c4625839717c213640b08255077241c21cbc7df20620814090822509d624fc3ed8199071a44f40ab85d504aa199c001827b1f5a41d4814906d06420e5a422c3b918951b4e3698b9482b313ac3a681990cd644f40ac483f89b213ac3a684e5833219ac27246d386e62f7a1f4c2ef04d20fa221cc4390da62c2a3bfc123033e066402684e5a27a055a1f4c3e908ce05ac3bf84e48b07160c66b4837867e2d12418c2d701950ade1a08a4502520ada1fdc62d06c20ffc0948c4722fe31145e3879f18820ec41fd83e9189d1e5e0948796905f04a487f47658eca2f7a414c989228e2f7a3a8d13318a5009601287510806102474c412d825a27ea40dc4ef062e0c4c238881a88730d941b58a9e85cf0b9c15041c988720722096c1f513d900de096803690472b240fa8b408e871d0c331481f9c762cf240dc3c5102301640cf4807900e2d1a407cccf098232ea0e8c1d117bd1a6e34d8c06829b188c0a6480783ea2b3a401c1b90331042627783f30246134c2948109033116262c4857b148d1ffe4d784bf13411fee1b68dd0894b03940564007800e129233fc0070cfd131600384c48a9f001c2a74405800e10123fcc0071b991fd60038c0e8367001c0d947e5800e46fa0ddc00703750e8e00383a28e9f001c3a74037800e00da0b9c00702e51f6e003908288a3001c22847d1800e411a3e0c0071ba91eee0038e0288db001c23640cb800e032a01ac00700691e0e003909c8ef326241b78aae8ecb0da44c4444b876a112a142c58505091d8e6208c531f820ee411e8c488ebf181c4ef475b8c6e0bcc118423d876a08f4300860313ae150a386cdef1abd18ce319815c8e13135c2974453889e114a36cc0c3170d0676052873d033a0f8c71044e188c644043d68775076213941f184e08da70d9c1b28a888d3b0d946d6438f871e270234dcbff0b0a30122ddca9915fe07d45d191b308fe0d622d4c5b1014a0a9a293c6a30b52179a25ac371207d0f6e5dd858517790ee6628858518a50e3e36c879c84970cfc59b42079c8632a20ebc2cd071507461b38aae828b0394172411d99663c0c66e40ef93be365c6db40c9876a310a061c33f1615019e2d690ce80c70ef417e4045800e04ac08e402798a62e5419f8121163d00960228e96804715e454d4007800e43b445d80070eca2e2c0034017871e0ee2003c0271052008c00b88d3000e15dc0e88253004a030c064806300cd03264518023002e12ec3bc870910dd018e55987cd0c5616ec03188028187008c00b80c2804b0744003825311460b34011801711a615dc01280c38ebe21ba012c8c109862acc3e6876b0f9e00940868067858e21ba012c62b10e6212c1ed88068047001c0e888a30192008c129802500cb1c0c4b94063a28e223a012c0070aee234c00b917d09762acc3e681d11146008c1668b91021a1d8c012886110920dac14388e2804b1f343b5889f1175008e01380070aee234c00b8b91021a45f425d8763106209cc4174017828a075c46088d3000e15dc0e880271146005c41782cd04a6212401188610d36081c5ed402383ae019c032875f16ea4384401887d0c4e186c1b786411c0a12d200bc8d3000e15dc46084c3002e1d7c31d86630f9a18ac3ff91471111005e47388c111a6130c003857700ce01940318157021a005c22f84b909e61fa41b8833122e9005e003857711a6130c6bb400791a645f4003875f0976074401388a300c620a43ff82d9059a0974467884503d60dbc8d988c4800f12ec4518067000e008c5c8869d0d9e0e1c279837122ea45bc897801680471c3425d806709b245d48c0916f0eb60dc489784f3002f008c0e88027002e228a011c0030fd1001e0038022802f0b64414400783a2228c0318017004a1b4c293916903a2009c00380c310360cfc40f824b0cf21bbc07782e28da7228c0e88027000e030c340912705b20b4c278881b0da60cfc125881e804701940318023002e055c34e81310e1b075c437469b898622d22ddc12910dd081e032833120321d6a0e8c38b1145009e01388d2828b13348be4027868221d445185bb0f760d041a1917d00c601940ab81d107160894013870322ce1e0c94c8bcf09d2149c1fc85d9044a228c00b802504161c342cd81450d36232a0e8c8a3000e216434e824b09d619e41c582070b5e07423ddc5bb00ca018c3dd84d902bd1eee1a08875068646d442e45bb8f761d8c0eb886f068204a487f887e83af132c2dd81d68f771d8c24a886f068204a487f88748f4704bc3b38627062d1e0e4518007002e00943c1878e8f0f090411a90008f0b08a4765478387160a74105477991ca236a3b9c36907c9081e11280c300c6005c01282e3040e17cc0bf400d88120032125c065049507468b7822500ce018c14e85d502fe24142cb41cb83a202c40e5475f80ca018c3af476589ae45f23b1c4d322f91d863c98884879f10ac1e7422b8b2e08aa09bc0a5026d16ee09485ba8a7f14fc3d6475f8242055a3adc06700ca42943d14745825e43047ac473b8c5e36e2386c89b11691bee1178ec68abb0f742cc44b38a6215e42a143118c5a360215bc6350fa20b1c18887090e1a)))) (q (q (ReplayFast.packedGroup 6 0x840478c07018633743168bbd0c8e23543a880270cfe43bc8a5873919810566010808f180e030c2778bbd06e623540ac823f824643bc3dd8cc10332335493981630fda1cc493141598ea20084097808f180e030c66e8745058e0ec44ee40c386ca314c3898b46811f056437b82b702b2030c315802104961b64047833f1292274459d408f8db21bc43158bbb12c6023c1b8823f1766192c3f68bb109ee38bc5dc423f9776139c269852f070610f415f87b2811f2bfc1a182ed177618ec4b1862b219608fc08683151766192c90383790f6e1fb427d84fd0a2e1454226848b0bd21a140c9830d0562023a18ac8790f750ade0ac86f70042056412586d9062a0dcc19f885f21de1eec59c8b3d103e0ada18aca8310f243bc3dd8baf17662e6c15bc4f90fd1092e3a8815980421c4c42280210e260adc0ac824b018600841dc8c4b18a204a425d831513120fec62443158c6a139c61d83130c32187c313847306820c544538a2d03fa0e8a1dcc2b70c8205641a7c6630f9a18ac41442b782b2092c06180210e261b4c094823f92c618ac5d8823f09ee21444e58bb282b3008415b81590e260ee20acc159004204bc27780c31c6e12ec18b85e51036061c30f841b0f1d056601080c3056e0f6c8658869025e13bc25d83170f3219fc0ac8b9a856f0adc5da424b80421c4c5ef40c38186092c34e88911615092e06187650e260082061c24b00420d3c21c80c306ca2cfc5a285cd07be12ec091839687bf0dcc1f240c3869e030c1254397903602940c3434f804213bc125812f10d20adc1a7839709761e8c2f2881b062e061c02f867f014a1cb21cbc3970e2631421cbc3730b0a2acc3f48d710f96427c663913b09fe33443a98cbc869f0084125869b072e12ec1a78bfa872f21a409784ef062e19fc385434f869e1c4c369434f95661f2c84f87e9227613fc5fe875317f10ade15b8c4a849700845c38365172a1c4c57f40218042092c6748c07168e0d945de8357069d092e010824b072e0d5c010843b0de2101441b802108760e5c1ef86f106ae101431d8490880b2eec57f83db06860de41ad8a0f09160fac3a881d70b75092e1258bac87bf0084202852707be0cfc2e643df804210ec20290cb067e0f7c3a844058a4e008421d83db219610143a8452780421bc221dc0211b460e5c34e8365167e2d1457f85cd06e60f7c1f2cd7116850f7e25d83e716310e5e01086d8869f0dcc3239101213e1e020cec5b90a4d00ee21d8abe804300ec0108bbd180e26bc1b983690e95008601d802106ae06741a7869b0e863e5431d82ef072e1614664846307be14fa1a7c19d007600841ab90cb069e0f941ef8ca713a2267a1efc3730c7612ec2488cc9135a36441ef823e89230dcc880909f243e1f0c2488cc702d626aa1cbc39712dd0f96010803b033a432c1a784bb06ae2eb48508bb112c6118c1f283df871613cc61c884e869f12ec1ab90df180a2e1c34f83870fda0e2c1b890f302030afc27981010f65067601d819d0d3615941b489ac833b00ec010819d06d226b48c689aa833b30148c68c02822f2e1c1b48962807700840ce86970d361d0c1b985df007632cc6748ccb022e118c1b38acf0ffe1ad450987ec8077191c1b982ef06ae3e541a783df0b0a00ec66443dfa15e15421a7c367069e16148578acc869f42bc563419d86ae06741ef8cb319ba2ef46038ccb0c8e0bbc2319101069e1c162998ce687bf067401085df2195067601085df07be33a45de8c0719960dcc1b38acf0ffe06743f645df89760484382903087cf24fc1f344058976428443c83e7880a1faa1efc3570bbe19041a086630f9a1f2c84f83df07ce0d9c3b189ed147a37bc090866f1475177e5da8ab30bbe1f323ffc6470f031f0c673419d9966118c66e876b0f021e944da83b1023a04340ce43e78f021dac5fb8c0517f61e946f78463136a0ec45fa810d033a2a7c1f38c02833b13c40ce476386ce1d8c6538ac30f4a0b3410081371d0d1d8e3b181d7157d1d8e3b58463136a0a5408685330d6a2b2a2efc7810ed62eb45c38bb10bbe1e941b38463136a13c41d88a99021a06721efccdb17fe2ed431d83730f863362010c84500410e5e6d58cc48043008436987650e960d5c1cb8c4b0cbe1d8c5ef8c4707be26223b1c6d317761d8c3f687c317711d8e5c3864b12c50e5e36980210eca0e5c3a5c357177a301c66583df135d0e5e3b290ca804300841cb84bb004e05647e043978da60df401086970b3e0e5c31b9071099a1d2c41f8c528e9739840e88c4b18863ef43b1474387b62ed2010c8450041045e1ab8cb319ba2ef466582ef0c8e00ee231853e80431b4c1ab802109761d0c01380f5214200ec42540f589d6066489e815a80771ffc8504021872e1b4c1be8357004221648384021844a06041cb86d306fa0bfc2ca854b10ba009c7c082c7059209541299027115a3bbc82c82ad101200ec06c874b1fa6008407a811690bb0e5c369835710b31d0c266883f177a212e6658f7519a920fe5ca87ff8c82310c3618c488e8742bc0e845df975a2eec1428baa872f1b4c1cb859f0d2e20fc3b287430ffe3ddc2ef8bbc8e870e5c2cf86970e8620fe369837d107e41c45f0812102b120fe090883e872f211442e884b072e1d94369837d10b241c242ec3970eca1b4c2bb88590e85177e6598c071996) (q (ReplayFast.packedGroup 6 0xbfc11285650db2001418c865705e636bc19b87050e0643fc389827502a20e2c12986cb0e0607ac2c44705877200122c4c5650b121bde7258dba8db3001432b82f306660dc46d783b90e061c4c0f586d90de315948c68dba8db3159431591b3220a181431f8c1f15ba079c68c46d7825243048a546cba0aa19d4820469b8b721edc3f691ad0bcd1a463488a8b06ce2c3a348c36b0dad1a3e55b8b2c8cff19fc4c0836f155119fe1b383691279199e5f88b308c970e1c0decc7d037a057a320c20511f9182e089889e8bff130c25f8b608bc329e42608a688b13340425f8d1a836f2cb41b6899481fb058407e815e832b06dc0ca815681f703ec27b8d1483fb162448a412b8d5e06e43e282c8808b04ac10281fd0089177e06f844882574384163812b0fb5160e2c18b1506ce2a4a022c7db008a0b222e9cacd06de26b22e6c4cb08de13b4031854f0169172626984528b770cfc50745a18ff624cc1b589488b130dbc4f542ef86da0bba047c6370fbe04848188621011d160e1b2836b155115b63fa856c8aff0d0c59f456580b2001632d80048aa301340cf447780ae016c0cf414988ee05222a0c7830a2d14fe0a790a48a57280c1b28a24880b1b2c2024527851a05bc3b745178a9e452a005c00b18da12fc62f41498cb2052228ac3db0b5a17fc2da8afc89fb0db46b7413388c213e473b87fd021a362202cc13300b2312a099c57b0266016462644a78c7625f202cc4a7221a0162270c63b0c5612ae013920689532dc41a18a72894f04cc250c5890b06291223dc37b0f8110ee0ad815f009e42ea099c059026610ec1bd847a8923056c0af811f06a1106620c836b06ca27a2085c4d3021511ee26f87c088770e1c099441b9c26334220cc9f906ce279a202ca57098229621fdc4ed07f60c5c17883bd0a9d0fee27684710f06153c1df831287cb14f4311853b0a9e0c5a1efccb9097e32aa141ca3f097e28f2099c13305050f6e2d68dce879710641e543d59ee60c5a141c5e1145904ce141813287970f142e942838cae137c2bb81470fca01d412e805b02ad04ce02c83d507960a0c25d81331eed0a0e02c83d5188a15dc1418c468267195c17d84df0aee04ca1eac57705b2097c26f91990d210f2e1e583b9163d0f2e17f805907960dc46248c4509f2368c9024037824600da1e5c4df0aee0cc40a180cb0ff201dc12f43b98cae0e8a02cc65b000601642bb8daf0baa199a1d1c2f30e5e0cca02cc3b90b0a016465f428388ce195c1ea84ff0c4a0f2a02cc0590772161432d862b0d3633240d6c46709fe1dca099c14d22961f1c09387f5226e0e7c8974059826601641dc85850cb632fc6b283e70976440c2e68059077218ec32d862b02121a6c7ca836505da0f6a099cf71077101661d183b90b0a18ec669865b197e18ac2bb8133196201642bf882f0b9a0db4141869a80b315dc6698cbf026632c40a6865705f6130427c84df09de048c704819f00b21fd489b84ab03590a0e27c8657228e481c3f6837105061502099c46109f2130432b83cb0c4a004c19b837102663dfa1e5c63b0cae44bc2b683cb0b6a12843bd8ba687b7118429f41bb8baa15ba09ec65705f618dc09e81ba87ab13fc2338333066e0dc40998e7685f70bec89c43b98772196c34b43b998960e1c1bd838b09be20c2141c5b505050e8e32d8002862b07ac086835885df118408985a1090504f6102813c85d32e541a08a2c856f26241b68b1e85130a2458f423988c20dbc207420793520dbc564418d840e324a020c9a906da2d02010c005177a301c08b8021135e010466a8ccb00ab0da41b9913b09ee05ac11c4041935e301c66e805519960da41b9816b24c61cd41fa8041140a3302020c9cb098e174c086804080ab26bc6598ccb06d20bbc316864702d6118c93187330e0a1532010c021022e00145de8c0700aa335466e818d168e0cf48868a4c831b332c0c68cb319ce14cc09782ef0c5a0dcc323913b09ee079c3f68939159e1e542d787151cb218840f58766831b0bbc1b9818d1995092e67389e1159d0636316864709ee118c382893880ab045c02a8020822f0014629408f85ee023a061d10d1489001601080c3000a045c177838706e20d04315910d0e8227b40f38a48822f443438540058186001408b8bb312c62e1c5d88a830319045e0028963022e2e1c5da80210186092c1eb84f308f5092e3158bad049612ec3a0910d15320e2c2298a0f057e2eac0f8835e84972ec4315846302d637dc2708baa818700143b28b9517be18ac061896e847f16b42e44191898e174a0c6c3690c1501060c68041032105666ef899e818726240b58c46800b0084061800502b20cfc1a0910d0e2627ea0acc005018600848868713141e0d0c57f40058042030c02a80050976428412588f6800b0084061823f067e0d0488689fb0e820e1c09087df058e0e040ac8004847f0084061863b176a2e1c8868a0f0e821f5c54c823f0f99015627583870e820e040e081b90d9e0f540cd80550f61092e8868121058e1d043478160847f0d9c8a8415985ea43d2061c7510fbe0ba4369862b172a0d045ef8a2d215e2abc0f38c4e811f13ac3a68bcb02ba3dec02684a70a55009e25484f709fe32da010c08f19ba2ef4603862d004226bc1b489d1199500860478bbd180e0dcc46a802109de030c11f81590d2e) (ReplayFast.packedGroup 6 0x2f84782810303be415482082350cea0c6418e833b20e1040e0218565027a196c5f08f0505fe07fc081838320c606f4123831904ee1b2a081c27d0086159409e865b17c23c148908f6b02060f04200860e82072f847b58f05020641f4356920f0e5605ec846840108ad06ee02184bb0aca06ea0e0c5651afa44720ddc1eb0c7646347368cda827b196c2ca85890b3d01ae0e0884e80bf3edc82083210d95010e02f806b008618dc11c8225040a080416b842d07160e1c05382b5020e0c3c09e864b02be0cbc2ea873f0376000c1ce8ff91eda3c2c0ba8fda837719f488d853b046104f61c381070a260bfc112834d091e1ba4035804302a204f4001839d0ba23fe47dd8f0b01ae2f3209ec38b008601ac33e802d037609b41d48079027a008233ed0d503750b5e4b582d6846308c42b842d7847201ac12f8043047201ac16b9121044a0bfc1a6839b0d622f8426c83a509be0e1c363815e874b3c142ee8f6a8473010c34b806b05fe25ac1d2868307160e1c0839299021a08e43258319073a174482b90491e1608d433a423980861a5c03584bb047212ec0bb884919d232cc6718cdd0cfa328a341c38b008601ac4b58be109b23c1417f868320820c6411a92990d950e9603580430d2e190434183870c96041c02d83a5041600cc0f185d51c7d0e9625d817703d60e92320c69702ee195c2ea875b0add189687f851982a20cda1d2c849196633746658be71945040e5f084d91ed61bac782406b8a32017e3818043004100f6166864105ae029c12b8595044a0bfc1a6839b0d62123c374870321c2189430d86830a260e1c09581030baa017c2ba806b0bba0e9401e468389b2192a28cc81b0a31173e163804f0b4701ec1a845198086167a11cccc1135e32cc11c8ace852b057c3418c7c817314642e740438086077405c82990c360b240868a0b0fae0e1c1b882950b45173e3ff823700c9168e2e88d7d01b63c2c11b8ee0852b0dc408682948a33093411a87172092168c81b42958ba235f406d824d04a708d482441dd92d6077205cc04301721662082c247048208d47fd4095848208d47ee8f4f1ffe3ff47e281850b8d00f601e809481731754082405d80ba3acc7678e9501723af2082c10521c2010c1c385610fae438430d86250aea09b43818371058e04348b280db004e1e1c3c28064820b04141c3417199a61f144d64105871604142ea8107023204943eb8371021a05a43fa830f0c9e18dc2ba826d00f208c20b4c8b911861ff445e41078592040c0ab41058086166202ece951db2035402e40dba17228fa054cee51e0e168c77e405d9d4a3acc76a81051db9010e02182990c3643844b5805c80cb242c76b405d8086075c14c861b21c2081416487f9171219b469e82250fae05441c3805d23e60e0202ec2ff069a0e6c358805d0dd601cc06d80d71e990176164810d05fe0d3424786e90e4e46441b885d1070204ac0d086990ff6017c06887b1038e30dc0c28eba8087173c02187d700c9010e021822505fe1904216834d07361ac4375807100e600f402e80a902d2029a02ec0db0eaa094c7a940438086206c15e404380ba15dc69e85d1044a0bfc320842d03ae0d3405387290e4e123c907919122c61ba440d90e10e060b1c17a8279021a05441c382b906e21abc02f869904f61ec414a80910085017602e83c7074215dc69e85d1044a0bfc21681d7069a029c393848f23221ba440d90e10e060b1c08387a302e204340a883870ff61a64404805f06e21ec414a8519030a3ae240dc253071502ce06b81ce80d70d34393839b22c61ac4392806b0bba02cc7a28f2d1a563d1a02fc1a5069a1c9c8c887fb0d3203440e7405d80ba017c16345cf84aa077615e8155058d01968f9838b04a6019204ac03f1ea1010e34c87fb008603442e78095030a077475d8eb716d23ac234cce8f1d2a1a6474848099e023bec2d18ee28fff3bfc77385a31e151fee7508ebd0d323aba3fcc42d014d0ebe31283ae8fd7305c1348ad08fcb09a456b47d78716443c26b82bd056a192a14ac9631342267c4ba8357134e191c2308533052a1a6a3e2cc051776015466447b1997e1ff465847a3a2ca0e1a3c0c713081e341a3bdccbd195e12f46684767997a32bc3fe8cd08cfb15e4298867c87e7048c1f9463d8c7a18fc638475f8c7e1d7a3b1c7150cc51d7e26091048ea712fc88247158f9e1c523a8c5430c0e1212185c75f061506a622081670a4235442f491c9056206a48bc474d897e1c323a5c089010a0a9a399c3b10e651d0e265846f05f914e629c85c515451cf659c84bf166d17fe2ff8b5509822d5a39cc18b0a410fce275819f013e19bc1f984d30e6b2ae42f2473383d60722398cc551bde31720e4c1c9026d023e881808e8e4718c48b543f789a60fda11ec4c3047912862508722850f0dac143427181ae09c2384c53d1e911b16275870880cf113c033432d807a1b12135c5af04d50206315808082070cb4081451b88e2146a185c63106151cb63188a6c8e2b18b43f047058cb21f921f8c42907e119fe06c8bd28b5718c46f145a98b5216ac39e45898aca162438280050cae0bcc3be870322060ccc0f5870b0cfe0dc488685d30c76394a385c70b06de0d9c4c1470b95560da44a04169a29a0804166856102d116262c4877d00091b6613b85a88b13162488687048b13))) (q (ReplayFast.packedGroup 6 0x45a06ac36f1335034629880cf8c5a47f205cc0c505c902ce6fd840e81630ed468440a99a22426204ad15f054101fe820822f20c501f666c8cdf2326339203dce5f195101e62638191073e0f2a02ec59f00b901b639b8233130d003603691b5001901b601090ed001901ae25c8151095d017634b8176801b00344b6805c801b0484006406799d2328c2208cd480cb13bc27883c080bb0034090805c801b1c4c006404381820b8a01ecd7d1ae9009678482352089004600881f8801b00f4012800d00861c0c870861b05320082021c03d00ba4434021405d820e0e1a021c10d007a1d041c583870086057c16e805d08a601f4363405d86e205a436340438086176401e8065001a1d0402187d7097609d402d810d07b6082c250803307f2025405c870b2196339a021c03d001a04643a0838b070e01943eb815122420afc13a830f00b604340f5863700ce01ac2f5807b058201b40ed815d0f1e148c02e807d0eae11b41bd80430aca2ef46038ce7198226bc5678ca319960da41f440438086395c3908429211d01b613690d50ad201e41d5406b8ade082c01990d480cf17d42f88be50ade09b403c4065807a0e1c1b8838b05ba1d0413a805b021a003431b84d90532282c30a80db0ece01942ec80668087010c11a903d206641147f78fa1093e09c2033c5f9041600cc5cb80b880cb1bbc2f880b908221162021cedf1dce3b0474e8ead0d6e0acc06883210ed1003601e800d004b25ac163804f221a168a006c03d221a00343818043004100361c5800d21fe0b2417b806a801b00340958386801b00f4169800d02a20e1c0ba832f004a09b403c875a804b00f4169800d02a205d41c3832f00b6070408c810d04ea44842fb85ef057e07ac02185db0c6e02cc289852f00ce430c02e91af00fe11e41c68065046a00946518c9f1926325425f80a880cb02c4036806504623b6a058c0b1019e068c7f38fe31fe23fa41f88fe0819f3f347e58fd11f920fc47e740b385a617bc31b8be1042201fc3118fc280ff016c346400d807a0b4c02d81c1021a09d489085f70bde0afc0f580430bb6057c00684d904da144c033805d00fe08d40128c9f157a2fd44ce8c9704d205ac75a407f835601fc036c06d1fce3f8c7f88f471fd23f841c880cf07e1003601e82d300b6070413a91210086057c26c8067001a39e41fc405d949227b451f8a3d14322934293889e801b00f4021815f09b2019c2898387058204342fb85ef0be60b4c2bb85db00f21e3c291807d08da0dec00681a1012a08d402e4095947e28f48dc8a4c801b06ac006806d00ff01940128c9e801b3f947df8f8f1fda3f8c7a38fe9001a3f9a036c0d701661ba491886eb00da00fc7ab407d919a22cc44588471002227445f407b870e057c04a84d880bb0174012807b1d263b0c75f843501aa112203dc05d034a01f403d83211d4e3aa475584330bbd01ee03e807b12ca1c0421a908b030a3f6203dc1a500ba03b403d8ea11d5e3afc06a807e81db06947498e911d1e3a6c06f807e812b03dc0dc82a50f1d01ee068917280bb0acc15d8ee8808715dc01e87d70b1a010c38190e1058e0af417b82f512f60434092838702a200d43a0838b06e2158435782bf05ba17bc2fb80a70ece09ec1b8810d01b6459402e83a1004e1e1c03d806480bb017403dc23504523a8c19080ec80bb025402e4043871600f4169816d008643fc03540438fae06ec01e8043071612ec87d82d30529010e01e804321f61d040ba405f80be0c8418e8faa80bf221c81340438716010c02f866500f605b4035c06b070d03b654c8bb5071e2e1a02fc03d0cca010c0f58577021a016c187820b03820e2c01981e30bee448415f863704360fe403c862908be017c6558bf7071e2afa02fc4830ede0fac0b789c117fe0a3456340438e8200f601e81dd008603b41c5805f19cd03b601e8fb3007a173c4b5803d807a1f5c0768387020e04340eb8043031208c438581de807b00f4076825d00861dec09e84d901da00f40c48021044a0bfc18c834507361ac41d2912104bd04f601e8043037900f607681e102f61f5c1c5813d007905ee0f082c7021a010c0bd41e1903603b20efd0cb1a3e341c230878081db078407681df008606242cf81ff046336ec67341ff8ba235d484b41e181da077c325859f0c81077e2ae866c838339e41e340ed8976010c0768565070e041c0868cbd04e632ba0dec2990c360b240ddc10d02f70e1c1b8876681db010c6738cbd195e135c66884bb111a300c099810d06e643fc5dc407ba1fe0bcc28c406b86761c7a021c04301da05ec4b582c7024a01ec1a8825b00bf25ac16381250e0601ec1a8822502aa053c2b2865b05fe0b348a7805f17c20e1c035838081db010c0768703000905ee09e804280bb01747624175837a0a541c1410381b20ab41628711246248e48f040ed808604f40f585650c560bfc07682010206057c12f817507be270437884990ba61f820bacf051fee08948908f6b253205d43658fd706321f8a081c0ed008616241c3837109760702076c0430aca04f40bb86370376057c0b080fd021a016c081838b070e192c19785d502f6082c171803303c203b423c852e82f70e1c1b8864b0aca04f40bb88490eb615bc0e083df0de23e7c658827f08c6393a081c1bb02c2016c07e815f008604f42b2865b05fe) (q (ReplayFast.packedGroup 6 0x16432d82231caa08c486542978202016414a8b1516c625545ac863b06d21d4a14ac245020201641b741b98c761d4a080c295071503ae002910d052e03ac0eb87030b420164315863b070e0dc488284bb03720e2c080920481d7042c1eb84d301d6057c1c0c1430a210dbe39e835d8e2a2aca1abcd7f092e2c9a14bc7030cb2133413b91c50716013c14b82fb02610d3616c858f04b50d161738bd881d703ac22d42ef85da0bba197c5a121950236869808c829300c40a442918a7a0a42031c47100c50c862bd872c83f307e433d43178c8a10c2102c20513490c3e33b829f033649440cf430b8c561f3417b823d0abe1c5216dc2db16a10bde4a5914716190bd61b68365122500262cf800885a71e5416942e786da0d944c042dd94ce46e452e42d78f2a2d0c48785330f520b5c5a242db96ee08f45ae42d78b72169a169c3b50615039e3ac80e70a590b0685f8c38836b2fdc25f8bf881bb06d406e42bd823e204215dc4e7125d0ae64cc8b308567384c53b42a589de38aa150c4ef0efd0a5e3df810a852b051c13b84cd24e2057a0abc161103a055a148c2f903d10a3e28883d6851b11bc2658659028e3922140c1550aa109ee85e8f8c84ef133436d42758c56129a046c08d1521015e02b829084e71f5420a87cd0ed6130c39c8d7884e3158c4a7424b929a451c58742458d3a2c2a11cc0911ea508ce71e8b3c843714a48118382842308441b6836b12690846545836f129908161b7836d1521037615780dc80af08ec14740538332067c02b805283b3076451c42018c7e216a0ffc089010a030417341f9808a18dc34641e589961e7a0ecc1d91921078626c859d20c504665148a1d1446288408c8a1a825729fc0958a5283bf30bc6088c33047a30620eec9231242246c11e891883b30b0c55d41c1982a0a1460441a583e2033a0c4c46b0d1104ae52f8a6908962a02040c78322950116040800d07720112076cddd016744c46ca40a793360da45f94081808a06940ee81df008a46d40ec812b001a01143be877901da07040d2810d0312081404080a717c21f84880876d0eea078405981e4814f16b405340b38166078a095c0ed001a01143be812a83cb26fc4e3887313a9078e67b8cf922fe33f20f0cc1b184621cc61841c18382077e8818044838301140e081dd0349070607680450efa00340ec811d010206240f58779038233720eec65305e60cdc0a890fa83b718b433941d982520692058c0b119e900067978d410001070686c81ab8a8e235c2988d4482573244642812b191505b657c8e5515e104f6298811681db05b43be8044814f13a405380ed05b604f2053c0a701ca04f20b6c045105e01148da8045220600340228059031207ac3bc81ab02d906f619b814f04b9004e04180128377465c8c941b9996212fc65f41ab8dee0f7a0d2d0ff0089068632d8be083131c0c022417b8c02033a0bac5310ab505b60068779008a05a602c90ca827b176422a40d581aa2aea097c4e70f8e0f54334412b991e0a0455d4117876a36644ef4107835a31fa07ac3170f32186474140ed889e433c122841c81b71354799408fa10231f2037c1750a91019603a8258808b03b4022808f00c9014e029819e80cb019402280ed0242135c07a406582d21744006800506fa2ea409540538156031488a404581da00340328045003205b44708677000a241c278870700560f0c08380531a7a1b4c0374065801a03b40328053022d01960b680ed00ca05a409e800d06fa00140958dcb0fbd01f668387e5183501960068c4b001a04f403280ed0066036c0b4857703a204bc0f5807c825f40c407640db84021b62032c16900ca0e7c0768745001a00cc0b6813d215e01be13c817a80cb03b4006837d01b601bc097863700c904be06d80ed03121f7a032c065078204bc35a85b28313189c1d7417b86fa115c01e817b20de41ac8268c43189637e42018f37157905ee369818881b703b4857816d075a036c0bd80ed07421d141f1800d027a06261be81d1007a310c6258b011bf241aa0bdc5910ad505c61ad83c90f5a0fac552405380a637220b6c0ed01b604843e480db01da1f7c30d8dc90b22175a076c0ed0402036c15e80ed229a186c06d8dc902f617441008171001a05b20bdc0ed0d6a080406d8591064a055412e417189ae0af2095c59500061c6a076c0ed0256036c26b8f32825703b436b800d02e204ac26b82bd0cda07ac13a85770ef20df40c4895102f61de41ad83ef19ae33645ff8ac703b2336a0c4c6d300fb392c03e412b801a00143bc80810255061672590db1bf232ba095c39d1752440484f88fb025505d646b818882e305c419280da82e3003407684d7022d03b6006877906fa03b406d81710b263ccc6e48b8d0976186c31c82c921c2043413a817512a205ec3f0876d18c2103c4da8d0a82eb1de431686d3095505c6076800d01b61de40ba8325030a036c0068175064a17443bc837d0c5a0d6c35186d3007a05c40f5807d1f36392a0b8ce630c6e0b1c87082b9201e189c30d81e5052e05c482685771c4506164a8835719ae0d7466c417b8c5e38cc3f58cfe82eb036c0068d3d0ba205b6267837d0a121b4c013803d20e505a669e80da827b0034369412b800a322a08cc5850479041e5de8cb30496301a07bcc23223e2b82076c1290592186c88880db801a) (ReplayFast.packedGroup 6 0x2d3a09cc0450c7a016400586630f96427c3e6876b044a1cc41198239113e0c1c09c423398c6319c1198c5e86df0c1417343699b7e49ca155cb7316ca2d6c4ab84f9055621ca1afc0590cc61f343ca888522a2255c1b48b1685cf1dac3ca88850a8a4544303836d060e120c4dd42339c8a0b9a0dbc885036e46c2048c04500ae07ac02c82330d7a263411c8090846708cc06790db0a620ed46314359811217b20f4c6190c2e0bc40f483b10f550c8633187cf0f1a157c3f0430b8fc21a8406742f791262aca173cab30fa61a8c1f687cd0f2a18ec2988885173a389c6c785bf0ab6156425b91d70a49005e00b82c5233a1d2216bc6150ee1047e08f8bec85a710141a185fe856300cc6cf41df8c5a155c0ef409b96c22d5c04d8b4a852f31dc56c4205840a2842145c22f1069067631d8ab3220a1f4c0ce857284eb18b40fa90ac84e700748de423d96e608f45ad40fd81fa31e202bc0050e06015a11cc63f0e990246592836d131d015e02b82b7012108ce31e8a2f044a04e631588a91642315462c8c5b0b7e364c13a8611136604e40fa85030a0a39ca102c301019d0246048800500b2015c8658205173d08b6594875f1649081600282050f1213cc25a9204840b015c048800500b23ee486541b987ca163c2b8814d025d03ae79c87c6812318ac002809100ae01e40d4409180ae001402c90cb0976024431380eb1eed007e02c90cb09763ddc0a3801f2216189c0a5800f801e3e3203cc07909a106a64c48bdf188a06b46234193989a2c7c1e98aae803f051c3c886db003e43f486b84b081d7052c056c37f207d02466d78f7680af064c0028703068a064c056800501d606e402b870306862dec02c81a880af0014381819303721d041a18b4d12aa2a4c048862b162a0de4232805704d22d0a0dcc0ad148a064e002819303721c0c1a1824483bb25341b48b0e837300140c980ad05ea1c0c488836913f1069e500836d124104660ee83690231064e05680eb000a1c0c0c981a700b20d0c5a281a98686196c315859f08ae08cc3d9823b2025069e3a0800500b21c0c0c983430c561f8424c8a8917022d0a0c9c0ad147602b407580050326069c02c823d0c561a7c3af87b7147a292c30e82bf23320a3451f41a781d602b452141938e82001402c80ad0e0627ec4f68de71491037602c827d01ba064c1a180590c561a7c8658b45034e2d020c9c27d00b218ac34f81931495069e3f687b70516389a0c9c7ed0f6e291c415822c81bb18ac06e834316ee2dcc31d85bf0fc2063629884990a02366c44240dd940224845288a7501ba29e2056c565015a064c173818c815b03ac0c980ad034e1d7c65c80050f121b9428641a781d633340c9c1a70cc203ac0d380ad03260b340d484c1037200141398c948373069c0d484c103260b340dc80ad01d600148cc828d197e32d42058e128353064c16681a901d626941b6863b0372069c056862b2202427c669800523320e0c1b8828d0f86106a0d4c0eb0372069c022862b03522cd410287b7048a1a7a116c5bf1c4e35ac6bf919f0271064e02285a1034e064c260822d015a03ac31580050dca08e41468ac0847307d40678607051a268465a80270ee62fe20c9c0eb0472326206ec62b0d3e1edc1b083f52202427c2df8e2706220c846b58d7f0272102406e8192847303ac11689a5015a2b1431581f506be0afc002919919860a345fe81ad196d08b60dc81a7008a16840228b35035203ac315869f0f6e081625d8045168a207c42f80050c3a051c15f823883731d0402285a10372069c11684c1040a0b6405680eb1bd22b04139d199051908b60758ac5040b18ac075835b07d60de424581a7097602b40dc82d903ea2e8c06783b10c120c34086879f070a0dc427041b9835218ec022862b1bc20dc46d88b3a835303ac0228b3c834f15941b780eb03520d941b689a5221a25dc1b58ab30faa10543e5909f0fa61a8c3e684930c7608940dc840d238e148430e8167034e0ac48aa41a995661f34022862b05ee443455987d30d461f3402282d682b307d48d840ad815a05640c680590dd906360228b3e82b302b4075865b1ac202b40ac82e721950566056830b01d601145b88b7b169a25545ac8ab3219608b413940ad8aca0a5c07581a902b203ac0d482970c560d6c1b0833f07fa06341f580eb035202b41668297040a12ec32d8be1214222e40a38239a332084688580ca840b130c1da89df134a181c4d840ad8352011407580ad0422130c10240ad852e0c2c19f81a901d602b40c6cc9309863262056c62b01d60d6c1f5865b05a612ec22b8be1007642840a381f5221602b44cf818d04710b4e32d83b5174600ea0d4c29701d60c2c865836506da269455989770faa10543e986a30f9a0b4c4de880503510a5e18580451b520a5a185c56506160d6417380eb0cb60d646b0836e86b303ac2b2830b071a0d640acc36d02b10d660758565069a437c3a0865b0c5600ec1bc835b03ea122c1f590db110a2df41ac438d81d61594185836f06ca0db44d28979047a25da1b7c56521950c2e0228b3f052f03ac022865b1632092e559862b0f9a0c2c12541b9808a15ca075c0eb000a06e408583d7052e144406387ba852f134c2f18190837303ac00280590e06040414b834305ea0dbc53281b914b50dbe07580050e060a5c1a182f50202))))) (q (q (q (ReplayFast.packedGroup 6 0x1782075c63b01d6198c3e986a31b0a16fc5a08343148d03ae31d862d0976207c40785bf234a14c46c283010f6e2f443ca845f09660ec417e40e38026037402b81dd0e8216c432d82a90cd608ac525805904fa03cc00980dd03ba015c2d882a90cd60a8c32d8741045618ec07186630f9a1e5407580590026015c31d86630f96427c32d87410b620aa4335822b148e05a418281a71c8a09c2075d00b1d9a400c442810281c7098c40f880f05660bd42e2899081bb18d40ee80f300b207ac071829d056a0a6c0bb82a50dc60372071c1dd0562004c8cc80e3215613bc1948477078a44ac70440e383ba038c02c80130c7608cc31d86630f96427c3e6879503d622143a080ea846707ac02c829706be08cc8d840e383ba07ac02c881f101e14c411f80ce81bb18ec009874100b20374071823f06bd038e40f880f01c60d0c1b68d93123908fe1a182f484670d0c1b689248403197c729841a829319640a48e4908ea00d20d4c63b035107760eb8012801f051c852800e83631dac31687e106de0aaa0d4c0590cc61f34173835e81d734ec1b48d1c81c7015c0f5881f101e14c42b380ce8177013c09f409983f6096a048c6031bf9007e1f28e248027445c00f80f301220b3c12d8203002620ec382401381e6007c04c802d0025026600f8091059e03cc02c865705f6096c0f5820304be026411f80770196050c6ee833123860f2c3098bcb056e371407183ab09a60eb204ccb9f15661f343e58795213e27046398c81115e19542b64091803e195c17d80f30122132481f8083098a06a2048c3e901220fcc7bb805907c502461f4801f00b20d7404880f309a6018c1d08013802644da048c0eb0509007e88b80990122051c266910b003e24fc6ec85070195007e04c809105760adc00f4091a22e03cc04882cf0b5e17642fd4091a22e026404880f300b20fcc0ee4091a22e026404885b109d206c4042808b084a108c1d8843d18a202ec62641b1812203cc02c81b103bb3ddc55987cd0fa61e5435181b703d606ee6288c4d0b7e16946c241b798a206bc62641b1836201861018060836303cc04c84d300c613a42a081fb04b6097415f813907623144626803d234612ca09cc2fd0a7e0c4a048c09900ae07ac0fd82030122134c2738139082e0bc430c862718a206ec626413980ae07ac04c80590c5a134c273878305e20ec42a48499056e1f8204cd117027202640db80a509e244a40d88790836f026409c90ef07dd06c631086131f7906a66d783a504b904e609c8059073d04e604c80c91f71034e276892e81931e24133903e8133026488b409b8352015a04cc0f300b206c40db809b01920b3c05284f108020604005822504fa196c89484d920c63dac83880d3055e0b143878098819306c400580f300b2196c26c83c1019241f204dc1b70362002c31e80590cc61f343e987950d46026c052835704661e941d881c903d606bc7368c86813704e404d41b78362002c02c82b8836306c40db82cf078506de31e8059173e198c3e687d30f2a1ea43518c4f0a66270448781eb076216a46268c510b6e31020d8c059173e0ae2030c07500c106a60f581b681e706a48da80f2835303cc00680f30e0607ac87f8129021a01647bb818b8c7639b43528c65136a227c63540f3835203cc3a0911681e706a432d859e808f0b4c31690cb054e0c142af857304e2011c0ee86a71bfe18fc230820106421fa422180f30362062c40b42a785a6432c182827123720772125c087011202144a282a6823307ac02c82d3236204641a1824a84ab00ac00c820c8353075c12a81a9029713340a3903f214a052c1bf425583ae06a41f683f5059e0fc432d840304aa0fe454e44038b620a8c1fcc5611b5d095632c804504aa0bec63c815687eb06a40a3804507e23ee41f680590cb616546ee86210c263ef41cf43f187da16c40d484ed0e8613443c4892f077a0efc615858f12ce1f421f6c3ed07df016462080451f7218ec386910507de0c1459b43ef808a368c8d843ed87da43bc0d443ed8352011402c805703d609541f682b71f7246c21f6c1470996057a0d4c1d7035201641f483f31eee0f8e55983e30f9903260648c4087c701141f143e980b201145cf8ab30f9a0f8e31683db9b461a7a1eac3d302460e5c0a98ddd1a2e0ca21e9c4ef0246050c40183308797050c2b0833687872e7c091863d00b2313c7368e0703d60ec412c8e090bca054c85243b98ae635c44ac41a983ae06a21d7c05703d60ebc0ced1b1033a25621d7c05703d6207c20d8e4b0abe0db426089a086bb3ddc15c4285808a3ddc02c805703d6310414283ac85730adc1ae4285931a0a1415c43ad9eee46c21d0c4d300c60e841bf814307510eae87e8528875337740af83a580ea1f421d0cd951e720be428b439f856e432a075c04500b20e7c27384d30742031c20b837f01d50e8602b820303f607ac02280590f060bc41d882b721b50e7e15b839180ae07ac5cf91b080c3028c09383bf00c10e367258b42835318b40d4438390ce130c431423d8bfe0b6c6c781df847a2d3a0e0c63b0cc61f2c84f87cd03be1e5431691050aae0c140e0927318590d5e6418c67088a31d2119c7d30d461f343ca8c630466319a11cc7a10fda0d5a119c8850e662e7204dc63d00b2002c33187cb213e1f343b582db01362c8c3868b491c8a) (ReplayFast.packedGroup 6 0x461c19840fd81fa0582095c3d7003e047e372851081eb0d0c07a83091c96436c23f8a5c823307d407940e38cb6038c0658b19019612ec00380bb01c6068436d810d0b42016432d810381e607d401d40e3800e007c05d80cb0c5a040c071881e820739d44d28ae3154e06b456d40e380b2379c20d40cb800e02ec06540dd95e62bb47228ade8197016419740bb8016016405d838b07ce0e1c25d837106f61d3c06540bb81ba001c02c865b017612ec07182d3028e056c0868b1901eb0d0c20c80f303de07d426189ee81e718b418540e38246396c15240dd801603261c3837b0191032e8b886ce819310b406540bb800e016421c90ca8137048c27781990dca4452028c795050e38045d1400b801646d4005814b0016007c7dc800700b2014200fc01f0b9a014e17c8dae803f01e4064400b8016007c31d91031eee011400380590cc61f340298a3103fa3cc2029caaf03e202ea00fc82f0017026c88b80dd0016172400f863d00b22e7c071401f81ba001c029893100160164316858f1636007a06ed117000e002c32d80dd0742165407581eb188a31446c98c4c81d7096c12e807705c9038e33187cd000e014c498915081bb2e7c00380531262016406e815900b208b206ecab10ebe2ad2029d1170016014c084800700b200dc5cf863d0cc61f343ca8192806f048c28d86570b1e053489b82fb0a7a00da029d11702122e7c003805900a618f433187cd0f2a03748d888850d1d03760f5805900a618f433187d30d460372029c0070016016402980a281bb196c2ca81ba8147048c28d865700260efc3e8872f1b29002e00380590016028c881805703d63ddc05dc7792361028e005809b80b2001c7bb80518512432a005c0070016134c2738051008a1e5c0948e7b06250146005800700a2015c26982730f8e016e79c91312149014627381230aa20fda005c82f0016014431e8b9f000e0164144876280a32e7c003805900a2014e0f58289236101460038057222e011e27781230b1e097414080f48027048c70485e5214a054c0c3814504b1002e00380590016011c028911700a6004c12c405389de048c2a8401389de048c009405180b2001c02384ef0246195c17d8052808f24c41c8400b8cb6001c02c863d0b2a2e7c33187cd0f2a026c00581eb222e13bc091804700ea0a0439a875c808f0984009c41305c9002e33187cd0f2a06da003c007001a016400391b52206002c31d8f77069d002e00586d7000d002e003800d000e43fc09480590e0646d400581eb021a062a003c01301e6016400381d707160e1c1bd805100b6015c1f9830f008d016e1c585b10e9605ca028c013000e075c1c3837b071601640f5825505361eec07f8101052a0d0c17a90cb1c96436c52e847f05b9011e1e084eb01fe19ac0bb86791cce385c6c18241044500c62288d3f219d001e0098031000e0e1c1c5824b0175001e018800703ba004c079865b008e028c06e805100b6055a06ec2550e09028e00981dd000e00c402382b101e61d0416980e305a20a6c051811f041a175438440a3808e0604079874100b2196c36484570d8213640df40478c6a0a940918329013e0a6c86890c7233244ac2564031800e004c0798031008e0e1c02b80a30b621d2c05dc37b02e5028e2d8874b0552028c382405d828e20e48e2404783ba03cc0038031008e051c6968c7902b612ec0f58059236208fc1224047808e015c2d887430e960efc38240478996051c12a813b0e0900c60ee801301e61d0402c865b00620b4c02e84d9202a0164023405d83ba00c416980130e8207ac08c85b100261d0402c819c8063001c0ee801301e61d0402c865b01ba015c2d884ed0e9603ac02e80310176028c1df8e308177195c3e88332806300c40be8509038605ca02ec4ed0c6a19e430f805d0176448a075c5b105520a8c33581770c6a195c1958e8122bd007e031801e81bb18d4079805901d616c427680dd056a05dc33c401f89da195c00f40eb80261d0402c80dd053a0eba06ec01303d6016406e84bb236212ec3a0838500b20dc41dc40dd802607740798059070a142406e9093219608fc35340dd83d6004c3a0810300b20dc41004007802603ac00380dd04960e2c168903f06f6032a06ec00701d6004c02b85b10e9640fc1bd81730805001e07581470cb203740ee801301e6016432d8d2d056209541c582b51b5e42940bb81570c26001a075c0dd03ba03cc009874100b2196c26c81a901d604dc0e082d102561244337814f02fe292a075c0dd0cb62f84079805903520774009874100ae16c431d86630f9a1dac0ef82bf01d6069c0d841df97c2136480a827d03c20aa43358f0520820ab433f41a98cb6037426c8be101e609f402c81eb0352060407182b5053615520d4c65b17c206a2095c2db068604aa0e0c137057e077400980dd038216c43a586e502e5070602c863b05a6198c3e986a31b0a16fc1698059219614ac1a181de826f004c0ee80dd05a61d0402c8389026e0dc40e0823c836324a45038a690c16297a075c0590c760b4c33187d30d4636142df863b05a6198c3ea84150f9a1f3c0d840e38716004a06ec1dd01ba43bc26880d321ae0ac402b40dd8c6a077400980f300b2037415284ef0cd605dc370838a81bb03740ee80130e82016402b80e3057e03ac52581a786862d12081c81f0686)) (q (ReplayFast.packedGroup 6 0xe74001859501320fec0aa84891e1641fc7fc803f0e4901b6166810d0d7e01b40aa814f00c60ea2036c0450152015e2fe8c0680271afc01782cd0d7e089418c854b0156115c0338012808f002c00380090276015c069810d0d7e011a02bc11b024e1afc05587f500da195c276810d00de015c0548155027102a6022825f01ea096202bce0b00ad01be02283b1077a039405140578baa15d41368681083d011e02285a1008d00d6022825901e2097a005c00701360024005874100ae0b648cc80450cae0d342c7828d05f6097c03a820f0fea00cc89b400b81361afc003822506320d2c393916323221ca41c9800b059a01bc28d80610152000c2ca85d1073a02647c4803502823eec0578ff8815313b405a80610a3609f411283190a96195c17d84c5006a142468881d3043e3df48a0900080df466435f82250632115c033802f0a960a34009c5091a2240ec83082ad0441002e00386bf001204ec27680b50016000c2ca85d1073a02a2005c6bf09da02d4316806d1a220d6c1f5800b03d601bc1d88012801718b432b82fb09da02d428d914f052200d409f8f3900160dc4302864501ed04ee04d80070d7e019c22b813b005d015e35f8057020504ee112831906961c9c8b1854b0dca0a3468885092076085410f905303a609e209bc1270fa206f2081c62d198226bc66581ad180d02a628480a881f7268c67140f58aee07ac72580f3168503c60f585770111011e3168003011244040f5909f008e2bbc57d8ae11c8a2bd206ed203168607d406e8af6801f000c00740e58aee44da065c4d5064902ee6768cf1182626dc8bf8cee8157014c26883d90a9d028e72a80bb02d90286001805081371afc01b40898c5a0d6c1f5888501e62dfa028c05119c5015e23784cb04f60792028c62d06b60fac4038884802718b416a814d0aee05ec005400f8c5a003c4d18af4801300240eb8009002607ec1018783128e00de0038c52805f115c2ca8003073a174403390908027387400490ef000e1424688802f006e0b3c091839707a609641bf8012806f1654001839d0ba24262017d0ef1a22142409184ef0c6a0f5410982590cf20a7c0cf4009808a002415280371aaa00bc04d403782460a8428d8009054a02843e88007044a0c641a587290d9a443470e90ef03021424688809b01e205046ee85950006405c3548f86801300240038057006e028c2bb8e29008a383c8778d1100a20222051c5771c523352028c1eb0246146c2bb8e2921de18b41ad915122020fac3c587751cb2014470485e5029a12ec00185ad088d01460f580450762137489b81aa806f015c00485771c52001c0228e0f00a200dc02d812317d20ec4316835b07d62ccc0fa81aa806f43bc01b80a2811315dc7148cca80af00242bb8e29000e011470781230c5a015c0f5835b22020fac72c8007008a02242bb8e2921de02cc6718531168e301c32e87228113048c1398f5880af002402d812309de1d747ac85770502067c15e80ab01ca0982004c00900a3001c0288ace8013001c0048057011211cc09184ef1e7245840cc40b38c4e02cc8524089808a0a240f58123126e2fa202bc05b21de015c01b8051008a383c0918be90762003a02bc05121de0114051804680a3251c1e9837f1e71011e2848d110b2a405c0fa8b468027054c198400f8c5a387c4d18b7e8013048c87784ef008a001c00780091576135470a8947064a0ec422f819902c60a24316910113461dd457280fb09c5003e87780450c5a07ac0078e0f1a22033c86d86010a620ec4704800b19c5003e02282731c29002e3138ddb1b29002609184ef008a001c316800b09760c4c1d880091ba6383c0074009800e387402280091665002e02280070016374c599862d008a374c707835b07d607d4442804719c5003e4d18e1f008e2dfa005ce1d21de01147078d1122a21e2c0048b8316f235445a940099c3e0ec40094007801603040428019011200ac00380590cb6003c10580510e06040c49f805713860b8c0044051800e002c00c802b001e082c02c870300a2210c86580f507050146007800b018e0214152828d000e002c00c802b04161c0c02c80cb00a1040e40c83431081032e421862d028a432a028c83306862192007c00f000e002c00c8045026e24fc01480590cb6040c32f8051026209dc11888570e7a06d41c581f5057e0e3a028c01900560114107893f00ae13a408184bb0a5213cc297843d13860164065814708de06441d8833106e2014442a8fa910a5014688387ed0f2a01444878b42820700640158045041e24fc02b89c300520164081813111e2204c21e838b057e0bda081c05907ae13cc0658147204a0cc2065c0c7051d003e09b8007001600640158045041e031c060808b010a00b4065813b097623740818057078e107c22e834d001d040e02283831086016432d8a35021a040a09dc00b000e04ea065c00b000e011442180190056083c063808500b218b4152805709da0a3409d84bb028a2194065884c828b130444a88f9035a202a09dc045108605a209bc8a70015038e31687e6819707d470f8e7101e502ee70f8b428017002c00680e3001602ec09b8101019504de08583d7003e134c07ec3810875032e065873d06860a0a05dc00b0176038c09580cb0976047c274838b00ae094407e411f8a5214bc08f8147238a) (q (ReplayFast.packedGroup 6 0x46440048045005e00cc0288b8921f615dc25d80630c5a012c88087e1213e1c7424c80771976118439d864509f2004c939404b99c214c40258b4480a333546718ce900de3302019c04519662e242bb862d00662d6c5ab8b5d112e2d52019cca9195a14c4019806f194900ce01a8ad4805f0024003822506320d2c39391910c5a34f45f08cb322021f8484f871d0eda3354660927310e6118427c864500272c1c251400b80a2001c0198d3d002618b413f83b50016397c44b8c94802700bc0094051800e00cc87d84bb008a014403d8b3680a309fc0288ca880f7001c0198b890aee34f431689a31c3e2b4a019c4570782136401940018002374c01b40018002016e0228da2800300dc876800080972b3401ac1f5019d000602d8035000200240228c51009601e40328063999e32dc59e84610c92018a03ccc4d00de3112025c401195a329445b804b166d01de0d78e4d00df18b444b406d89f20c9a031c5310409012e2bc85310c92033c02581ed060228442348188809b1184181873a808f16fc4d94035806e43b401a8009006e0114023821d009a3134298857909661e6c3ca83fd00c631b411c8b8e80c712cc3cd83fd008a356c5c78487060e2ce201ac03721da00dc031821d006a01b41888cce80db18b4188836107fa01b42308cba80db120425e8cba806b002401b821d002500be022831100da00bc25d8823006901b6188882321b501962bc8cce80c7002402d8cb1062232b2030c5791959016e10e8036807f18b41e4830902e100060048045000200fc13f821d1b46002c2bc862d00f60d6c351805b076a310202dc5cb192501463168c93194a13e44ff403f800200fc10e804721da31342598793213e31247228c44809b25c45914047808a199a01fc001001208748768013007e436c01784bb006900fe022862d06b61f8418883eb0eda00fc01784bb195a36745a0403f8c5a1f843b6835b07d60c442a18607007e32b42428309008d00fe2a18607090232b2009c0450c5a0d6c3f083eb0eda33845ce802f0976004a000c0451b460024003811d0782115c033862d009a00fc00084bb02e232ca026c595000641ea000c007001204741e0845700ce18b4880921f000209f411283190a9600fc81684bb09b2075424a8147207e087c7d783710dea1be41c990dd0736450424e83490792099460d400f8c5a0d6c3f083eb0eda0134259800e809b2e0c6ce8d08801f34146ce8b7e8003001c0048001001d00be2bb8f6f0005003e01f800f0cb243ac017400f808a003c13f800b0a6215e4144807b019e01345608abf086e2af2026c1f5163d003e0228289009a3dbc007404da1f61652023cd5916e500fe22b83c103660c94019c11d17c2019c83c4013996236745a24001800e0024009803309b200045c440358c5a0d6c1f581710a8e14c4656403388ae0f041128319028e014c81f8daf099e09e4357811d00ce3ebc8168fd50ce2413a000c5770012004c0228931078218b426c86650b2200cc0aa925302a60cc419b83710d5e00d40004033801213642c8857700260114498803304b207ac01ed0db01a2002a019c00909b219942c88577002600ca01ac00b04fe18b474440338172129415f82fb008a0dfc0bc833102a200cc13f800b007a1a8c43d4033808a24c41e0862d0003000486d89a323d1004e0048045000e004c03a815500ee01340a982e50066096c5c4820f00a61362019c0450aee00cc267811d1c1e028a019c33109b2199417d819680270024009825f017202b45c484d88027001c00480450aee004c12c81eb0066164401a800b110a0fac01ec62d05120d6a01ac28921b500ce08e8e0f21b5004e2bb8009017202b426c8591001202e405682bf008a18b4009827f07b600f46974013851218b40c28e5501b9002e64e83b51959002600484e709a6047c00484d30016114c004800b000e004c16780330132097c03a8051010100ce167803300a2452c239803e8067163c8878109059e01146c3825903f6080c01a80808027001c004800b00f2134c022801300a2011c3e3803304e60972023c4d309ce42940a18fa2806700cc084804680a301e426984e7029e14a48118330808f01142bb910f1b0e0142019c4d309ce195c0dc4013a21e01140848d8709a6139c8a5831308e209cc1e2807504ba15dc2c7805080170024003800b0026018426980630fa20fec02981fb221e139c1d085d1073a000c2ca80bf210e425c12e805b229604dc0a781e91f76126c68f4013800e00240058013221e134c27380450c5a0fcc00185951b0e019409380330f06011c3e34033806607ec00e8f69026d019626984e70c5a0c4c023c3b101f5004e88784d309ce18d4022865702960f941f98d87002602cc3e3812f0762039c89780ed0aee188486d81eb012900fe26984e722960c4c23884c500ca0f12009d10f008a0fcc6c384e709a60f9432b862d057e02cc1ad87c7025e0fac35183b1225e15d42bb85b5121e179c6a4400b800e0024005910f008a383c050400b8016049c0a58657221e04340228e0f09a618d400980a9029e429419891c30f8e07e41d880eb0aee028a009c2c105c9002e02d914a8013001c004809b0026002a01ac10d0069004e16c91990d7e0a34081400b8016026c35f8007044a0c641a5839b0d621c9c8b18009008e0b34009806d0ba2) (ReplayFast.packedGroup 6 0xd942ab837900061edc24583b1076a29540e483150cdd007615283292156027c0158123003200040038f590b3e0074033845721a23e1418490128057428c8954015805600ec0008019000e361c00a804383e6293201dc02b000e00644cd8019000e361c3168001010207cc07990db17e604341d881e5020e28ca016c1130e7500ae00c80070056000402b802d150a35b40f980f2805b0064003802b135e0064003862d00ae0d6c1f5802d03e626e407981131a0d00b600c800700022932015c00f0032001c01580570c5a392c8a880f3019e436c3bb87b7021a180430383b113c60794688803b03ca34441b083ff240e0dc4021802d0c3a02ec79a8be9198212ec07c404398621dcc693402d857e36fc903402b80320004003831903e60c14542834b12561ca4247920f145618b41b083ff06f2113434f87b703e629ec41e81f704fa00ac3d985e70c3a10fc22185c323ba025c0e28165031d00ae0f982bf233229ec538828d22fe29aa007c019000e003c5c1802b030200640038a950002282418c807b001207c4316915106b6436c0b7803e80570064003800f0002282454a81f112ba315c1c6401591d603ca007c00f0032001c0158009000e00640008f67063200b48a88e4b030218b4079835b019e436c024816f0a6a14dc29880151a9200fe3db86ff058635ec2f482930d26171c35d80bd049d00561a5883d14c21ca40888014805b00640038ace8057003c003801900020c647b3862d001203cc0158e4b06b605bc0168d6d1af6357403e402d95ae044c4a1400f800e0064000800f14122a540f88b8316f2082418c83470e4e0e6c03d91630d6200b487784ef02460a945b5819909f2167c3359017032a143a016ca9503e20b0c316895d18ae287c86d87b3215a1bfc7d38b05049d003e000800f09de048c27282a4801f001c00c800900020824016800e807730fc4f287731a6500b67b3859f0232387c08683b103ca14246889016801f3d9c31680f321b604341d881e5001d00ae7b3834b107a27dc49587291c3e03cc0678049021e14d429b8014805309a4176836b0c5a079c6f68274804f13dc3b940198ca643ac00c803f001a194c87f815101060cd200cc03f018200640008255004e00ac016835100521b7416f402d8002009c01f825503fe0144038402b807e009c0008826804f1afc000803f04aa443c26f80c70182022c042802d00322e248768351078e20b401389cd21d200a42fb841f0076143c01588f3110a1e6c1fe88c3117a22e43de88b2804f00fc35f910f000243b4416802700c6230a013c0c70a160064060835104aa010c0238026807f443c01f804d001a3122026c65321d600fc87f865302a2055419a8371099e12ec006882f188604cc622403f80ea00fc58f8653053215dc0f98da300b500fe0268741007d01d6026803f00021d04516404da1da1afc03c8c49010201d46218c511ab6311458f81f30c5a2c7c45284f90c8a368c5ef90db1b6a01343ee873b0c22481c1bb83b70766037c29b843f0222170c36f4081800228b203cc6bf007e018c6698b890aee2cf43168cb717fa19142ab869b19a1018e040808700c62d1465f862d0111018e87d84bb171215dc316806316722c2c44680770d3a043403c866f1be5018e5c485770c5a07cc044806306ca2fe2044c077060e2232043cb370c5a329403b836517ed02060008a3d0c5a28fc4468077060e27ea03dc5870c8616fc0c687b90bce08ec14540798f4a2d0c048869a80ef13e43228338807f00fc029c65321d60bcc3298624807f00fc028807121d2194c14c85770512014a038c001145a01c403ac58718a101c6144805b9c96313a029c0d1189900fe3298b8921f615dc25d911107160e1c372805306e200344f8805b011a00fa02dd0ed00b6003487681330872018e7258cbc80b70034348862d0d3e1fb49398ca480a70034028c001009700ec096403f9c963342013c027007d011e0f781f1047609040f98a8f09ee3baa01fd009048e3b2a01dc1f103e62a22015c7871d9500a601481050df63b12014c23b04520904768400f95d2250c55681ad15c1002e30085331a621a1a000c001001e016c000c00109be021401480190056021c02280070076002c887893f03ae21ac45088151212083c0c182ed021a04c41e8830d07ae2404303871909e605ac723400b800200ec26f80c1011602140168019007e374c8768653222211741e3841f00160b341ac81eb030900ee01d910f007d00ee01f90ed000200fc6e980070076234403c88c2807f000400388d48077087446a400181920002019c6e5028e133410840138b7e25f2001c62d21b61f8418484990eda1d42000c0070002443c62940018002000c007c1d7008a10e2004cf97152a0d9c58e4003800244340038225063200041a5872722da00240228013092a43b40a38053007e16540018cb30066003c25d8b190db6043404481eb03ea00ec166919904c201d40a4400f8c5a44041f08003001e0ecc67180470a620f3c5934033800e00ca01fc0010026001c8768147092a089418c834b07361ac43939163232245b400480450c5a152c1988ddd0dca0dc410884bb1966440490f8b47180e00fc132869519120edc584821500e23e6475283d9074900ce8768ce8802700040eb8012805f118427e4013800e089418c834b0e4e)))) (q (q (ReplayFast.packedGroup 6 0x2bfc5a08b37167a16fc23084f91c8a3bb43f6831b17a214c459f403b80022eb419e8a3c807300046558cad00c22eb455f802d03ea1d82011c029001a38b40078881053219440098a0b004e00e46558cad1952008c182807680730034716800f11020a643288013141600de0198089199900ce230800101122ecc0328ccf05d600ae298802e8053009c0148b1f006600ac6258b8d0026368c0198001172a2204624833d145a191c452863109f200dc62184bd08c218449038421224a13f42e085c3165500de4408c49019601bc626403380022e5419f8c52805715dc58f863100022e5419e8a2d0b22312c626802d0f2600ac0d7402d8b7e191c84f83e1005a35aa017c5bf0c8e15341aa87ef063a35aa016c31d02e900a60008b95000201141748027145a314c625807b189a193c4f98c49004e312c3168045145a000403d8c4d005207ac32385870da6394c6274029800201141748c530c9e191c45382c721c240c43b28bdf0da6049431387db084e481c00984f307b201aa013c027168a00346284027804e33a400086f2804f009c0148cd321da004c93987ed19b618b4628800d168a155c602402999b600a44d68c51001a00045a28bbb05d60db432384d721da27cc1ee866d0026186467085770b32075c56681f501c62214230879d1962122c6fa84068053314426b83e6804f00045dd83731809004e00980271671004e0008baf188a2fe41b98029147e0d94016865d197618c48868013197d00b60138b39005a28fc0008baf067e34f4660402d804e2ce4014c001067a2eba013c00d1889007e00f80198002006200fc343000216ea00ec00115fd00665de8a4d067a2d1a004c237049a3b4a003c0d700e5001615682270d71000e0028001800600044634003800e46d40014007800600040038009003243fc0868c8500b231bc8dc8c60803320bc001400980a6000a003c00d000700040048003221e0072001c00300120004876801c800700046258019000600240038001003a000487490fb09761b941c38371003e333465c86fd062d007e05284f121e100660008c4b0012001c0008019003b007466e401997121d042cc40038002312c014800100120064013801f0005009e25490ed1a71000e00090ed0d2e35840008003068a432c6948c3513b6340c2318026803f0064004828d0996031402e40198012000400e80190002312c32990fb222212ec000802d003e344a016c345000632ac6d989a709fa01dc59c40298e82001a00fcb71139e00bc67d40098012075c003c0011896001c0148101003d00a60038033003f000400f800702560f7c2c18168803f001c8878018803b15fc5224007800e000466640078002001c59f863b158e0dac02c86c31956007c3af8cb8800f001c00cc00119b9003e3178631166d002e28e880d1afd001e00380098002312a003c001000e43ec32985832222000c69e90e921da152c25d8b890aee0c640048181070e0dc40058cfb1a2634dc0f78a7315d6118434f83790f5a119401f400b8006002a004d0fb0ca600042c19111000643b425d800919f62dc44e7802d1a25002e34f87ed24e632e2003c00708f60e1a003c001070e0dc432991110006160c880909f000e43b4004c0771971001e69b8d6b1a69000e317863116b1000600191b500060bcc000800d01d90006001800900320004003800b005243fc0868129001e2a1c00e84a1023a00e47278c68803b16bc27482d70745003e00c8007000200742cb8581149a17441ce904904a608bc78582b5001d00a600e81eb0016000c8818009003218dc0008007005204a42ec8037007a05742d6803b24ed00f606a84a1007900ee6e3859b227d00e66838d45027a33ca01bc5810b2e0764170800e8013000c8da800321fe043400c800b000e440c0948a870c5a029c88087e10eea1db40048be1090500c61179066801f17440074029a1fe000a00ec7030005003e1ce9068801700340014009937e078c60d4003800e006446a8019000e2d1c01b800b0032000400380090e821eec1c5838706f6007434b859f0006003c14d80fe80071d040f98003150900760058009070e0dec00c80070002015c1c587bb0e821a5c2cf8043001e0ac4890829d00620072007ce171c3242a401440098016144c00c8001000e08247b3800907161b9408487c103021a5c2cf82e31fbe00a44f880cd013a072c2008ecd1eaa1b9c01c8fb08013002c00c8001000e00ec080800f1ece002201dc01900021a5c00580010202000400380191ece002c004c0090076392c023400f8aee3d9c01d80470a66012428a811d0a8e003c3ce4049801e1eba023c231187a278c68f82ef1a0d00ee269810b01fa0f5a014c11d07824042005c019000e2d1c01b80070032002c00086970e822b3c603802919cd00de00c8036801f12342458465135e2b3c67380b7180d002e0038019168e002c007402b860a4402007c0010032001c6d083a71c9607cc51c400b801e0064000800700161d045048a9503e200241c6400b801e00640008007070e1d041b88f670012454406787ed0015007608e90da802b044c08c400f800e003c00c8b46801f003c00a801d000e0064000802b150a30fc0f9836521b603cc6b380b0805700ac1b28019000e301a015c0070002006400181f321b603cc086866f0239000e3168a611456) (q (ReplayFast.packedGroup 5 0x17c191873f1fa6068c00386ab0d621acc1378399233a073c16584fb087e1832008c06906fa005450b902705fe3fd400880210cb61b540af873f12bd008600a8a1706fa0bfc8138ff500223d8c2ee86b10736008402f83488043285c1be8f630e7e257c01080930f4e09f494b86d080234484705900d04fa0044196401b86fa053c02f8a0c802b0df400a86d300450056027835306fa053c02f8871170a013c08682ff003601fc85d802906ea0ddc016901d20723fac7ce80e102522e640158429085610bc81a8015205d00b600d807f10e2043417f822f1fe63e9482f80df02522e640158429085610bc82e905b002b16f400a402b8ed209bc8dc8727068d00a6813822f20b1008e81382351ddd00861be86d51752257a00dc249046e407200bc7a706a2006c027833b02b50056821822f20c9003e00082e8800b0014005c00100410016014800d0002009c0078577000a2bfc005864f07ba12ec32390ed222227cc0098b37167a118427c8017002a1ee43da84db213e128c18f9272802f00340008d3d13f643b4009864f13e62cf427c8aff0c8e2cfc11d8e5d168500562f385b91685002e0148005001e009c006800115fe2d042bb8b3f0b7e00b43da8e8a800b00148768012800b00a40028d3d07ba135c26a800b007618c4044400b80022ecc19e8a42800b009c014800f0c62001417580150016005c0078577004e135c26a8ca908c200ac666401789ae333a005c0050c62144c00584d519ae00cc656400b897615dc00b800b09aa32aa005c5bf1c8a1fc435181670fe610543f784db0fda1dac00b84f90c9a0bac318846110e62e3c01784a30a3e002c08a8113072a04d406f83bb038e0e643a34015804e0054014800f000a18c40068023006e32b470e8041084e300201bc5130c6200da011c00f002a144c0148027000a18c42bb8017004600dc6554023804e18c470e89a706da225a00bc5310c9a0cf4175863109f239142df802d00da00bc7a587ef0f261ed423084410886140425981af0bce05d40fa81f70432005a00ac027001e00143268495002a00a400785770002009c2cc8039199e16fc011403989ce0f5c0478257043500560138029001e001419e8015147a075c01c4015804e00a40078005067a15dc01e8ccf148e075c1f38ac9040e26a400a8cd6807b009c00780050c9a16fc014800f0aee009c011d18b15061a12002c577000221dc5db8023000a2ed2011cd7f09fe2ec2002c5bf0a62192431887ed0fde1fc43ca85010d4606bc593855b0bce0c040f681f7079a00145e891c10de9003e01482990ca2004c31c866d0976282c0068001004e38b4440800f0046) (ReplayFast.packedGroup 4 0xc00f80110aee00140008aff000243a400d8bb700461d0454c4011803e135c00190ed0aee00c4002801321d20cf459e84f51682085c0088b42803f089400f822500022bfc1a080188007089400180190062000487684d70b160094353833d09ee13fc5e24025806a08dc1148025202d00d68228243049a09248008edd056a407a018c031067a311c0068b3a806300045d84025804a411415a80308067135c00b402f8a6215f40d2402386d6008a00bc66d000a164c3d390fb070e192c1c580e9002d00a62bc8026804714c401a401f85fe007a007c00f148600bc4fd8a1906ca00a4009863100ee28b2007c0290046003c88786c509ae00cc3fb84d7221e13ac0cd866b011d00ce01487e3087500be0068a2c805b0734345402b8bb60012014d0ed001d008e516800f0046135c011800f0052133c00940299486245c00689fb005228f4089888c8053008c26a800e804700344fd800f21f6283c175864721da0f743368013148e15dc002801b0e82012c07184671481003e007800d003e27ea004c0091de208d4814401b8042006c59f4021801a312a00dc001176a001419e80c3189500562be8997104214e2007c00f149900466f8919506c5001e090837d002a285c003801b1ddd001e1be8015142e409c0089059055a03647fa8a0d104a))) (q (ReplayFast.packedGroup 3 0xac874802680070014001800d002e0d046298003002a186c003866d21f2001c000837d0da60022003c0150cca000c30d8651002208940008c43003231246ad8006803300648748c4d0a62005432880130006004462184610aee186c30a82c9021a045c3198c40803300840014015800600848748c4d21d6133c00980030022310c298801721d612ec00189f3053215dc0778c49188200b44c4803100aa2f7a001c003163e000c00b801900361d045a18a89002a2d0200cc017068208948748018802f000400b800d1729005e001801c800f001c16440118fb24442001c2ff0006000419e8b948007000c00b801e8007) (q (ReplayFast.packedGroup 2 0x372487685531802109c0094009800a002c00d862d0c860024001800f008a1d041358dd30b6a1b4c6d1897c8013000c004800f221a0012004c00b155e006c316853100120a2458f802f06f2440401181f5001e122c01481db1ba62e5417585ab061a11f406d8c428013006c5578045001e074401740078016) (ReplayFast.packedGroup 1 0xb000200cc0038009189900060008007003618b40048ccf176e002c0018005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38045 : (runProg 6 (evenMask 217) (s38045,get4 s38045 0) p38045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h32 h36 h46 h54 h63 h64 h76 h80 h83 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4076 u36 36) u100 100),(R Z7498 u83 83),(R u1 Z4 1)⟩,⟨Z901,Z5081,Z901,Z901⟩,⟨Z1924,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6332 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4340 u109 109),Z7818,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1078,Z5184,Z1078,Z1078⟩,⟨(R Z2157 u46 46),(R (R Z5634 u32 32) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3231 63),Z6684,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4644 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),Z5317,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2415 63),(R Z5776 u114 114),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z6877,Z3517,Z3517⟩⟩,⟨⟨Z652,(R (R Z4973 u93 93) u114 114),Z652,Z652⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5413 u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2673,Z6020,Z2673,Z2673⟩,⟨Z3735,Z7141,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4134 u93 93),(R Z7586 u83 83),(R u65 Z24 65)⟩,⟨(R Z942 u3 3),(R Z5108 u93 93),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1973,(R Z5556 u93 93),Z1973,Z1973⟩,⟨(R u121 Z2960 121),(R Z6416 u83 83),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,(R Z4416 u93 93),Z291,Z291⟩,⟨(R Z1123 u94 94),(R Z5225 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R (R Z5660 u36 36) u100 100),Z2210,Z2210⟩,⟨Z3333,(R Z6749 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z478 76),Z4914,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1349 28),(R Z5341 u32 32),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5818 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R Z4993 u36 36) u100 100),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5437 u32 32) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6080,Z2731,Z2731⟩,⟨Z3786,(R Z7225 u83 83),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R Z7628 u83 83),(R u1 Z40 1)⟩,⟨(R u28 Z984 28),(R (R (R Z5130 u36 36) u100 100) u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2044,(R (R (R Z5587 u32 32) u36 36) u100 100),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4486 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1186,(R (R Z5249 u36 36) u100 100),Z1186,Z1186⟩,⟨Z2248,(R (R Z5678 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3382,(R Z6791 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z522 76),(R Z4933 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1403 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2576,(R Z5854 u114 114),Z2576,Z2576⟩,⟨Z3632,Z6920,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z751 71),(R Z5023 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5459,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2833 63),Z6180,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3835,(R Z7295 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z87,Z4274,Z7724,Z87⟩,⟨(R Z1022 u92 92),Z5155,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2086 57),(R (R Z5611 u32 32) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u28 Z3091 28),Z6596,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z344 7),Z4564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u87 87),Z5283,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5699 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,(R Z6817 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4953 u32 32),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1471 u61 61),Z5383,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2644,Z5942,Z2644,Z2644⟩,⟨Z3690,Z6990,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R Z5051 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),(R (R Z5510 u32 32) u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2888,Z6260,Z2888,Z2888⟩,⟨Z3876,(R (R Z7411 u80 80) u83 83),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4092 u109 109),Z7519,(R u1 Z12 1)⟩,⟨(R Z912 u114 114),Z5086,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1937,(R Z5533 u93 93),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z6352 u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4374 u36 36) u93 93) u100 100),Z7834,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1087,(R (R Z5196 u36 36) u100 100),Z1087,Z1087⟩,⟨Z2177,(R Z5644 u32 32),Z2177,Z2177⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4688 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),(R (R Z5327 u32 32) u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5786,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3531,Z6881,Z3531,Z3531⟩⟩,⟨⟨Z663,(R (R (R Z4979 u32 32) u36 36) u100 100),Z663,Z663⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2681,Z6029,Z2681,Z2681⟩,⟨Z3756,Z7172,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4142 u36 36) u100 100),(R Z7603 u83 83),(R u65 Z28 65)⟩,⟨(R u28 Z972 28),(R Z5112 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z6432 u83 83),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R Z4427 u32 32),Z295,Z295⟩,⟨(R Z1128 u94 94),(R (R Z5229 u93 93) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2224,(R (R Z5665 u36 36) u100 100),Z2224,Z2224⟩,⟨Z3341,Z6759,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z482 76),Z4918,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1359,(R Z5345 u32 32),Z1359,Z1359⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5826 u109 109) u114 114),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3582,Z6899,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4997 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5441 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6104,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z7259,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4214,(R Z7632 u83 83),(R u1 Z44 1)⟩,⟨(R u28 Z988 28),(R (R (R Z5134 u36 36) u100 100) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2054,(R (R (R Z5591 u32 32) u36 36) u100 100),Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4494 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u32 32),(R (R Z5253 u36 36) u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2271,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2271,Z2271⟩,⟨Z3388,Z6798,Z3388,Z3388⟩⟩,⟨⟨Z535,(R (R Z4940 u36 36) u100 100),Z535,Z535⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5364,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2586 u54 54),(R Z5869 u117 117),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3639,(R Z6934 u80 80),Z3639,Z3639⟩⟩,⟨⟨(R Z780 u12 12),(R Z5031 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5479,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2839 63),Z6200,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3854,(R Z7320 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4292 u114 114),Z7732,Z141⟩,⟨Z1032,Z5162,Z1032,Z1032⟩,⟨(R u57 Z2097 57),(R Z5615 u32 32),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6628,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4594,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5290 u109 109),Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R (R Z5705 u36 36) u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z6828,Z3471,Z3471⟩⟩,⟨⟨Z606,Z4957,Z606,Z606⟩,⟨(R u62 Z1510 62),Z5387,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2656,Z5964,Z2656,Z2656⟩,⟨Z3707,Z7030,Z3707,Z3707⟩⟩,⟨⟨(R Z859 u83 83),(R Z5059 u93 93),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1879,(R (R Z5514 u32 32) u93 93),Z1879,Z1879⟩,⟨(R (R Z2904 u54 54) u64 64),Z6276,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z3880,(R (R Z7418 u80 80) u83 83),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4110,Z7544,(R u1 Z16 1)⟩,⟨(R Z916 u114 114),Z5091,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1952,(R Z5539 u93 93),Z1952,Z1952⟩,⟨(R u121 Z2950 121),Z6376,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,(R (R Z4390 u93 93) u109 109),Z7848,Z267⟩,⟨(R Z1101 u54 54),Z5201,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2187,(R Z5650 u32 32),Z2187,Z2187⟩,⟨Z3321,Z6715,Z3321,Z3321⟩⟩,⟨⟨Z450,Z4905,Z450,Z450⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5331 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z5794 u109 109),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3547,(R Z6886 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4983 u32 32) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2701,Z6040,Z2701,Z2701⟩,⟨Z3763,(R Z7202 u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4154,(R Z7615 u83 83),(R u65 Z32 65)⟩,⟨Z976,(R Z5117 u32 32),Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6452,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4470 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5238 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,(R (R Z5669 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3355,Z6765,Z3355,Z3355⟩⟩,⟨⟨Z491,(R Z4924 u32 32),Z491,Z491⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5349 u32 32),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u57 Z2509 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z6904 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z5005,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1712,Z1712⟩,⟨(R u126 Z2818 126),Z6124,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3823,Z7279,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4230 u114 114),Z7665,(R u65 Z64 65)⟩,⟨Z1008,Z5141,Z1008,Z1008⟩,⟨Z2071,(R (R (R Z5595 u32 32) u36 36) u100 100),Z2071,Z2071⟩,⟨(R u121 Z3047 121),Z6528,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4504 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5271 u114 114),Z1222,Z1222⟩,⟨Z2280,(R (R (R Z5689 u36 36) u100 100) u117 117),Z2280,Z2280⟩,⟨Z3422,(R Z6807 u83 83),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z576 76),(R Z4944 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1450,Z5370,Z1450,Z1450⟩,⟨Z2623,Z5890,Z2623,Z2623⟩,⟨Z3647,Z6951,Z3647,Z3647⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5038 u117 117),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5485 u109 109),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6224,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3861,(R Z7331 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R Z4319 u32 32),Z7792,(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1047,(R Z5170 u109 109),Z1047,Z1047⟩,⟨(R u121 Z2117 121),(R Z5620 u32 32),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6648,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z387,Z4603,Z387,Z387⟩,⟨(R u57 Z1254 57),(R Z5301 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2394 126),Z5736,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,Z6854,Z3495,Z3495⟩⟩,⟨⟨Z620,(R Z4962 u117 117),Z620,Z620⟩,⟨Z1553,(R Z5397 u114 114),Z1553,Z1553⟩,⟨(R Z2663 u83 83),(R Z5980 u83 83),(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3713,Z7056,Z3713,Z3713⟩⟩,⟨⟨Z877,Z5064,Z877,Z877⟩,⟨Z1894,(R (R Z5518 u32 32) u93 93),Z1894,Z1894⟩,⟨Z2914,Z6292,Z2914,Z2914⟩,⟨Z3884,(R (R Z7422 u80 80) u83 83),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R Z7569 u83 83),(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z5103 u36 36) u93 93) u100 100),Z935,Z935⟩,⟨Z1963,(R Z5548 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6396,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R (R Z4406 u93 93) u117 117),Z7852,Z271⟩,⟨Z1108,(R (R Z5210 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2196,(R (R Z5656 u36 36) u100 100),Z2196,Z2196⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z469 76),Z4910,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1341,(R (R Z5336 u93 93) u117 117),Z1341,Z1341⟩,⟨Z2463,(R (R Z5803 u114 114) u117 117),Z2463,Z2463⟩,⟨Z3563,Z6890,Z3563,Z3563⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4988 u32 32),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R Z5433 u32 32),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6056,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3780,(R Z7220 u83 83),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u117 117),(R Z7623 u83 83),(R u1 Z36 1)⟩,⟨Z980,(R Z5125 u32 32),Z980,Z980⟩,⟨(R u7 Z1996 7),(R Z5578 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4476 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5243 u32 32) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2241,Z2241⟩,⟨Z3373,Z6776,Z3373,Z3373⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4929 u109 109),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5354 u36 36) u100 100),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u57 Z2518 57),(R Z5841 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z6913,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),Z5014,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),(R (R (R Z5450 u36 36) u100 100) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2827 63),Z6152,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3828,Z7291,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4254,Z7701,(R u65 Z68 65)⟩,⟨(R (R Z1017 u83 83) u92 92),Z5150,(R (R Z1017 u83 83) u92 92),(R (R Z1017 u83 83) u92 92)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5603 u32 32),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z3060 121),Z6580,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4528,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1226,(R Z5277 u109 109),Z1226,Z1226⟩,⟨(R Z2289 u100 100),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3441,(R Z6813 u83 83),Z3441,Z3441⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4948 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1461,(R Z5376 u114 114),Z1461,Z1461⟩,⟨Z2634,Z5910,Z2634,Z2634⟩,⟨Z3666,(R Z6967 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),(R Z5044 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5500,Z1805,Z1805⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6240,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3868,Z7396,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4324 u36 36) u100 100),Z7808,(R Z190 u100 100)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5175,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2131 u109 109),(R (R Z5625 u32 32) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6664,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4624 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1276 121),(R Z5308 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2407 63),(R Z5766 u109 109),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3503,Z6867,Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R Z4969 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1574 u32 32),Z5401,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2667,Z6004,Z2667,Z2667⟩,⟨Z3719,(R Z7074 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z885,(R Z5074 u93 93),Z885,Z885⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R (R Z5523 u36 36) u93 93) u100 100),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R Z2925 u128 128),(R Z6308 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨Z4058,(R Z7488 u80 80),Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R Z7499 u83 83),(R u1 Z5 1)⟩,⟨Z902,Z5083,Z902,Z902⟩,⟨Z1925,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z6340 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4346 u114 114),Z7820,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5188 u117 117),Z1079,Z1079⟩,⟨(R Z2159 u46 46),(R Z5635 u32 32),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6688,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4656,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z5318,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2418 63),(R Z5777 u114 114),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3519,Z6878,Z3519,Z3519⟩⟩,⟨⟨Z653,(R (R Z4975 u93 93) u117 117),Z653,Z653⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5415,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2675,Z6022,Z2675,Z2675⟩,⟨Z3738,Z7158,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4136 u93 93),(R Z7598 u83 83),(R u65 Z25 65)⟩,⟨(R Z943 u3 3),(R (R Z5109 u93 93) u114 114),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1974,(R Z5557 u93 93),Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z6420 u83 83),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R (R (R Z4422 u32 32) u36 36) u100 100),Z292,Z292⟩,⟨(R Z1124 u94 94),(R Z5226 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,(R (R Z5661 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3335,Z6750,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z479 76),(R Z4915 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1350 28),(R Z5342 u32 32),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2481,(R (R Z5819 u109 109) u117 117),Z2481,Z2481⟩,⟨Z3577,Z6896,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5438 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6084,Z2735,Z2735⟩,⟨Z3787,(R Z7226 u83 83),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4200 u93 93),(R Z7629 u83 83),(R u1 Z41 1)⟩,⟨(R u28 Z985 28),(R (R Z5131 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2050,(R (R (R Z5588 u32 32) u36 36) u100 100),Z2050,Z2050⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6488,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4488 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1195,Z1195⟩,⟨Z2254,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2254,Z2254⟩,⟨Z3384,(R Z6792 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z525 76),Z4935,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1409 28),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2581 u54 54),(R (R Z5858 u114 114) u117 117),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3633,Z6924,Z3633,Z3633⟩⟩,⟨⟨(R Z754 u80 80),Z5024,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1760 u100 100),(R Z5460 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2834 63),(R Z6184 u83 83),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3837,(R Z7299 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4276,Z7728,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5158,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5612 u32 32),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),Z6600,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4566 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u87 87),(R Z5285 u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5700 u36 36) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z6824,Z3458,Z3458⟩⟩,⟨⟨Z599,(R (R Z4954 u36 36) u100 100),Z599,Z599⟩,⟨(R Z1472 u61 61),(R Z5384 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2645,Z5950,Z2645,Z2645⟩,⟨Z3691,Z7005,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R Z5052 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5511 u32 32) u93 93),Z1871,Z1871⟩,⟨Z2897,Z6264,Z2897,Z2897⟩,⟨Z3877,(R (R Z7415 u80 80) u83 83),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4096,Z7520,(R u1 Z13 1)⟩,⟨(R Z913 u114 114),(R Z5088 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5534 u93 93) u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6356,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4376 u36 36) u93 93) u100 100),Z7836,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z5198,Z1088,Z1088⟩,⟨Z2183,(R Z5645 u32 32),Z2183,Z2183⟩,⟨Z3318,Z6712,Z3318,Z3318⟩⟩,⟨⟨Z436,(R Z4712 u117 117),Z436,Z436⟩,⟨Z1305,(R (R (R Z5328 u36 36) u93 93) u100 100),Z1305,Z1305⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z5790 u109 109) u114 114),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3534,Z6883,Z3534,Z3534⟩⟩,⟨⟨Z664,(R Z4980 u32 32),Z664,Z664⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5423 u93 93) u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2684,Z6030,Z2684,Z2684⟩,⟨Z3759,(R Z7175 u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4143 u36 36) u100 100),(R Z7604 u83 83),(R u65 Z29 65)⟩,⟨Z973,(R Z5113 u93 93),Z973,Z973⟩,⟨(R u7 Z1984 7),(R (R Z5566 u93 93) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6440 u83 83),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R Z4443 u32 32),Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2226,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2226,Z2226⟩,⟨Z3351,Z6761,Z3351,Z3351⟩⟩,⟨⟨Z483,Z4919,Z483,Z483⟩,⟨Z1367,(R (R Z5346 u32 32) u114 114),Z1367,Z1367⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z5828 u109 109) u117 117),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3583,Z6900,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5443 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6108,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,Z7261,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4218,Z7641,(R u1 Z45 1)⟩,⟨Z989,(R (R Z5135 u36 36) u100 100),Z989,Z989⟩,⟨(R Z2055 u36 36),(R (R (R (R Z5592 u32 32) u36 36) u100 100) u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3033 57),Z6512,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R Z4498 u36 36) u100 100) u117 117),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1207 u32 32),(R (R (R Z5254 u36 36) u100 100) u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2272 76),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3390,Z6803,Z3390,Z3390⟩⟩,⟨⟨Z538,Z4941,Z538,Z538⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5366,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2613,Z5874,Z2613,Z2613⟩,⟨Z3642,(R Z6938 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5032 u109 109) u117 117),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1765,(R Z5481 u109 109),Z1765,Z1765⟩,⟨(R u63 Z2842 63),Z6208,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3858,(R Z7324 u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4308,Z7775,(R (R Z162 u3 3) u12 12)⟩,⟨Z1038,Z5163,Z1038,Z1038⟩,⟨(R u57 Z2099 57),(R (R Z5617 u32 32) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3121 u92 92),Z6632,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z367 71),Z4596,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5292 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),(R Z5717 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6836,Z3472,Z3472⟩⟩,⟨⟨Z609,(R Z4958 u109 109),Z609,Z609⟩,⟨(R u62 Z1518 62),Z5388,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2660,Z5968,Z2660,Z2660⟩,⟨Z3708,Z7032,Z3708,Z3708⟩⟩,⟨⟨Z864,(R Z5060 u32 32),Z864,Z864⟩,⟨Z1885,(R (R (R Z5515 u32 32) u93 93) u114 114),Z1885,Z1885⟩,⟨Z2908,Z6280,Z2908,Z2908⟩,⟨Z3881,(R (R Z7419 u80 80) u83 83),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4112,Z7559,(R u1 Z17 1)⟩,⟨Z919,Z5093,Z919,Z919⟩,⟨Z1954,(R Z5540 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z6380,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,(R (R Z4392 u93 93) u109 109),Z7849,Z268⟩,⟨(R Z1102 u54 54),(R Z5202 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2188,(R (R Z5653 u36 36) u100 100),Z2188,Z2188⟩,⟨Z3322,(R Z6716 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z459,(R Z4907 u93 93),Z459,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5333 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2454,(R Z5796 u114 114),Z2454,Z2454⟩,⟨Z3548,Z6887,Z3548,Z3548⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4985 u32 32) u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1668 1),(R Z5428 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2710,(R Z6044 u80 80),Z2710,Z2710⟩,⟨Z3775,Z7206,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4156,(R Z7616 u83 83),(R u65 Z33 65)⟩,⟨Z977,(R Z5118 u32 32),Z977,Z977⟩,⟨(R u7 Z1992 7),(R (R Z5574 u93 93) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6457,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4472 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5239 u32 32) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R (R Z5670 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3357,(R Z6766 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4925 u36 36) u100 100),Z493,Z493⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5350 u32 32),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u57 Z2512 57),(R Z5835 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z6905,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),Z5007,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R Z5447 u36 36) u100 100),Z1720,Z1720⟩,⟨(R (R Z2821 u114 114) u117 117),Z6128,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3825,Z7281,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4240 u117 117),Z7679,(R u65 Z65 65)⟩,⟨Z1009,Z5145,Z1009,Z1009⟩,⟨Z2072,(R (R (R Z5596 u32 32) u36 36) u100 100),Z2072,Z2072⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4506 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5272,Z1223,Z1223⟩,⟨(R u76 Z2281 76),(R (R Z5690 u36 36) u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3425,(R Z6809 u83 83),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z581 76),Z4945,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1455,Z5371,Z1455,Z1455⟩,⟨Z2625,(R Z5894 u80 80),Z2625,Z2625⟩,⟨Z3649,Z6954,Z3649,Z3649⟩⟩,⟨⟨Z811,Z5039,Z811,Z811⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5490 u117 117),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6228,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3862,Z7366,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R Z4320 u32 32),Z7795,(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1049,(R Z5172 u114 114),Z1049,Z1049⟩,⟨(R u121 Z2119 121),(R (R Z5621 u32 32) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),Z6652,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4604,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5303 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,(R Z5748 u117 117),Z2401,Z2401⟩,⟨Z3498,Z6857,Z3498,Z3498⟩⟩,⟨⟨Z621,(R (R Z4966 u32 32) u93 93),Z621,Z621⟩,⟨(R u63 Z1566 63),Z5398,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2664 u83 83),Z5984,(R Z2664 u83 83),(R Z2664 u83 83)⟩,⟨Z3715,Z7060,Z3715,Z3715⟩⟩,⟨⟨Z879,(R Z5065 u109 109),Z879,Z879⟩,⟨Z1895,(R (R Z5519 u32 32) u93 93),Z1895,Z1895⟩,⟨Z2917,(R Z6296 u80 80),Z2917,Z2917⟩,⟨Z3885,(R Z7440 u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R Z7576 u83 83),(R u65 Z21 65)⟩,⟨(R Z938 u3 3),(R Z5104 u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1969,(R Z5549 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R (R Z4407 u93 93) u117 117),Z287,Z287⟩,⟨Z1114,(R Z5218 u117 117),Z1114,Z1114⟩,⟨Z2198,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2198,Z2198⟩,⟨Z3326,Z6726,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z470 76),Z4911,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1344 28),(R Z5337 u93 93),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2472,(R Z5804 u114 114),Z2472,Z2472⟩,⟨Z3564,Z6892,Z3564,Z3564⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4989 u32 32),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1677 1),(R Z5434 u32 32),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6060,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3782,(R Z7221 u83 83),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4180,(R Z7624 u83 83),(R u1 Z37 1)⟩,⟨(R u28 Z981 28),(R (R Z5127 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1997 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6472,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4478 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5245 u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R (R Z5675 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4930,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1393 u83 83),(R (R (R Z5355 u36 36) u100 100) u109 109),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u121 Z2547 121),Z5844,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z6915,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z746 71),Z5016,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),(R (R Z5451 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2828,Z6168,Z2828,Z2828⟩,⟨Z3829,Z7292,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4260 u93 93),Z7714,(R u65 Z69 65)⟩,⟨(R (R Z1018 u83 83) u92 92),(R Z5151 u114 114),(R (R Z1018 u83 83) u92 92),(R (R Z1018 u83 83) u92 92)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5605 u32 32),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3071,Z6584,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4554,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1227,Z5278,Z1227,Z1227⟩,⟨Z2306,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2306,Z2306⟩,⟨Z3443,(R Z6814 u83 83),Z3443,Z3443⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4949,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1464,Z5377,Z1464,Z1464⟩,⟨Z2635,Z5918,Z2635,Z2635⟩,⟨Z3672,Z6976,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z828 1),(R Z5045 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5503 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2878,(R Z6244 u83 83),Z2878,Z2878⟩,⟨Z3873,Z7397,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z194,Z4328,Z7810,Z194⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5176,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2136,(R (R Z5627 u32 32) u109 109),Z2136,Z2136⟩,⟨(R u63 Z3228 63),Z6668,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4630 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2409 63),(R Z5768 u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3505,Z6869,Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4970 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1585,(R Z5405 u114 114),Z1585,Z1585⟩,⟨Z2668,Z6008,Z2668,Z2668⟩,⟨Z3722,(R Z7103 u83 83),Z3722,Z3722⟩⟩,⟨⟨Z891,(R (R Z5076 u36 36) u100 100),Z891,Z891⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R Z2926 u128 128),(R Z6316 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨Z4060,(R Z7490 u83 83),Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,Z7506,(R u1 Z6 1)⟩,⟨Z904,(R Z5084 u117 117),Z904,Z904⟩,⟨Z1928,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6344 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4356 u117 117),Z7831,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1081,Z5190,Z1081,Z1081⟩,⟨(R Z2161 u46 46),(R (R Z5641 u32 32) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6700,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1299 28),Z5322,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2420 63),Z5781,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3521,Z6879,Z3521,Z3521⟩⟩,⟨⟨Z654,(R Z4976 u93 93),Z654,Z654⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5418 u32 32) u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2677,Z6024,Z2677,Z2677⟩,⟨Z3739,Z7165,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4139 u32 32),(R Z7599 u83 83),(R u65 Z26 65)⟩,⟨Z970,(R Z5110 u93 93),Z970,Z970⟩,⟨Z1975,(R (R Z5559 u93 93) u109 109),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z6424 u83 83),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R (R (R Z4423 u32 32) u36 36) u100 100),Z293,Z293⟩,⟨(R Z1126 u94 94),(R (R Z5227 u93 93) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2220,(R (R Z5663 u36 36) u100 100),Z2220,Z2220⟩,⟨Z3337,(R Z6751 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z480 76),Z4916,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1352,(R Z5343 u32 32),Z1352,Z1352⟩,⟨Z2485,(R Z5820 u109 109),Z2485,Z2485⟩,⟨Z3579,Z6897,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4995 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5439 u32 32) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z6092,Z2738,Z2738⟩,⟨Z3789,Z7244,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4206 u36 36) u100 100),(R Z7630 u83 83),(R u1 Z42 1)⟩,⟨Z986,(R (R (R Z5132 u36 36) u100 100) u114 114),Z986,Z986⟩,⟨(R Z2052 u36 36),(R (R (R Z5589 u32 32) u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6492,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4490 u36 36) u100 100) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u32 32),(R (R Z5251 u36 36) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2265 u12 12),(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3385,(R Z6793 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z526 76),Z4937,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5360 u36 36) u100 100),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R Z2582 u54 54),(R Z5864 u117 117),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3635,(R Z6932 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z762,Z5026,Z762,Z762⟩,⟨(R (R Z1761 u100 100) u114 114),Z5474,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2836 63),Z6188,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3839,(R Z7307 u83 83),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4280,Z7729,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5159 u114 114),Z1025,Z1025⟩,⟨(R u57 Z2093 57),(R (R Z5613 u32 32) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3105,Z6604,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u87 87),(R Z5287 u109 109),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5702 u36 36) u100 100) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,Z6825,Z3469,Z3469⟩⟩,⟨⟨Z602,Z4955,Z602,Z602⟩,⟨(R u62 Z1507 62),Z5385,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2647,Z5956,Z2647,Z2647⟩,⟨Z3694,Z7022,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z854 65),Z5054,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R (R Z5512 u32 32) u93 93),Z1876,Z1876⟩,⟨(R (R Z2899 u54 54) u64 64),Z6268,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3878,(R (R Z7416 u80 80) u83 83),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4104,Z7535,(R u1 Z14 1)⟩,⟨(R Z914 u114 114),(R Z5089 u32 32),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5537 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6360,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z247,(R Z4380 u93 93),Z7844,Z247⟩,⟨(R Z1098 u54 54),Z5199,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2185,(R (R Z5647 u32 32) u117 117),Z2185,Z2185⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨Z440,(R Z4716 u117 117),Z440,Z440⟩,⟨Z1313,(R Z5329 u93 93),Z1313,Z1313⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5791 u109 109),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3545,Z6884,Z3545,Z3545⟩⟩,⟨⟨(R Z675 u46 46),(R Z4981 u32 32),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1659,(R (R Z5425 u93 93) u114 114),Z1659,Z1659⟩,⟨Z2697,Z6032,Z2697,Z2697⟩,⟨Z3760,Z7179,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4144 u36 36) u100 100),(R Z7607 u83 83),(R u65 Z30 65)⟩,⟨Z974,(R (R (R Z5115 u32 32) u36 36) u100 100),Z974,Z974⟩,⟨(R u7 Z1986 7),(R Z5567 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6444 u83 83),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,(R (R Z4448 u32 32) u114 114),Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R (R Z5667 u36 36) u100 100),Z2233,Z2233⟩,⟨Z3352,Z6762,Z3352,Z3352⟩⟩,⟨⟨Z484,Z4921,Z484,Z484⟩,⟨Z1379,(R Z5347 u32 32),Z1379,Z1379⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5829 u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3585,(R Z6902 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4999 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5444 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R Z6112 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3806,Z7263,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,Z7659,(R u65 Z62 65)⟩,⟨(R u28 Z990 28),(R (R Z5136 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2056 u36 36),(R (R (R Z5593 u32 32) u36 36) u100 100),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3034 57),Z6516,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R (R (R Z4500 u36 36) u100 100) u117 117),Z334,Z334⟩,⟨Z1219,(R (R Z5255 u36 36) u100 100),Z1219,Z1219⟩,⟨(R u76 Z2275 76),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3413,Z6804,Z3413,Z3413⟩⟩,⟨⟨Z545,Z4942,Z545,Z545⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R Z5367 u114 114),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2619,Z5878,Z2619,Z2619⟩,⟨Z3644,(R Z6941 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z782 u32 32),(R Z5034 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1779,(R Z5483 u109 109),Z1779,Z1779⟩,⟨Z2848,Z6212,Z2848,Z2848⟩,⟨Z3859,(R Z7326 u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R Z4316 u93 93),Z7780,(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1044,(R Z5165 u109 109),Z1044,Z1044⟩,⟨(R u57 Z2102 57),(R Z5618 u32 32),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6636,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4598 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5294 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z5723,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z6837,Z3473,Z3473⟩⟩,⟨⟨Z615,Z4959,Z615,Z615⟩,⟨(R u62 Z1519 62),(R Z5390 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2661 u83 83),(R Z5972 u80 80),(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3710,Z7036,Z3710,Z3710⟩⟩,⟨⟨Z873,(R (R Z5061 u36 36) u100 100),Z873,Z873⟩,⟨Z1888,(R (R Z5516 u32 32) u93 93),Z1888,Z1888⟩,⟨Z2910,Z6284,Z2910,Z2910⟩,⟨Z3882,(R (R Z7420 u80 80) u83 83),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4116,Z7562,(R (R u1 Z18 1) u3 3)⟩,⟨Z922,(R Z5094 u109 109),Z922,Z922⟩,⟨Z1957,(R Z5542 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6392,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4396 u93 93),Z7850,Z269⟩,⟨Z1103,Z5206,Z1103,Z1103⟩,⟨Z2189,(R (R Z5654 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3323,(R Z6718 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z460,(R Z4908 u32 32),Z460,Z460⟩,⟨(R Z1339 u94 94),(R (R Z5334 u93 93) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2459,Z5797,Z2459,Z2459⟩,⟨Z3550,(R Z6888 u83 83),Z3550,Z3550⟩⟩,⟨⟨Z683,(R Z4986 u32 32),Z683,Z683⟩,⟨(R u1 Z1669 1),(R (R (R Z5431 u32 32) u36 36) u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6048,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3776,Z7209,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4160 u109 109),(R Z7619 u83 83),(R u65 Z34 65)⟩,⟨(R u28 Z978 28),(R Z5120 u32 32),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1993 7),(R (R Z5575 u93 93) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6460,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4474 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5240 u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2239,Z2239⟩,⟨Z3359,Z6767,Z3359,Z3359⟩⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨(R Z1390 u92 92),(R (R Z5352 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2515 57),(R Z5838 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,Z6906,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R Z5008 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1729,Z1729⟩,⟨Z2825,Z6136,Z2825,Z2825⟩,⟨Z3826,Z7287,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4244,Z7683,(R u65 Z66 65)⟩,⟨Z1012,Z5146,Z1012,Z1012⟩,⟨Z2076,(R Z5599 u32 32),Z2076,Z2076⟩,⟨(R u121 Z3058 121),Z6572,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4508 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5274,Z1224,Z1224⟩,⟨(R u76 Z2284 76),(R (R Z5691 u36 36) u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,(R Z6811 u83 83),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z587 76),(R Z4946 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1458,Z5373,Z1458,Z1458⟩,⟨Z2629,Z5898,Z2629,Z2629⟩,⟨Z3651,Z6957,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5492,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6232,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3863,Z7372,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4322 u36 36) u100 100),Z7796,(R u76 Z181 76)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5173,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5622 u32 32),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3198 126),Z6656,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4610,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5305,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,Z5750,Z2402,Z2402⟩,⟨Z3500,Z6858,Z3500,Z3500⟩⟩,⟨⟨Z623,(R (R (R Z4967 u36 36) u93 93) u100 100),Z623,Z623⟩,⟨(R u63 Z1568 63),(R Z5399 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2665 u83 83),Z5988,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3716,(R Z7068 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z882,Z5066,Z882,Z882⟩,⟨Z1897,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1897,Z1897⟩,⟨Z2920,(R (R Z6300 u80 80) u83 83),Z2920,Z2920⟩,⟨Z3886,(R Z7457 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R Z7584 u83 83),(R u65 Z22 65)⟩,⟨(R Z940 u3 3),(R Z5105 u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1971,(R (R Z5551 u93 93) u109 109),Z1971,Z1971⟩,⟨(R u121 Z2958 121),(R Z6404 u83 83),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,(R (R Z4408 u93 93) u117 117),Z288,Z288⟩,⟨Z1115,(R (R Z5222 u32 32) u93 93),Z1115,Z1115⟩,⟨Z2200,(R (R Z5658 u36 36) u100 100),Z2200,Z2200⟩,⟨Z3328,Z6729,Z3328,Z3328⟩⟩,⟨⟨Z472,Z4912,Z472,Z472⟩,⟨(R u28 Z1346 28),(R Z5338 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5808,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3566,Z6893,Z3566,Z3566⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4991 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1678 1),(R (R Z5435 u32 32) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2717 u100 100),Z6068,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3783,(R Z7223 u83 83),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4183,(R Z7625 u83 83),(R u1 Z38 1)⟩,⟨Z982,(R (R Z5128 u36 36) u100 100),Z982,Z982⟩,⟨Z2030,(R (R Z5582 u93 93) u117 117),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6476,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4480 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5247 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R (R (R Z5676 u36 36) u100 100) u117 117),Z2243,Z2243⟩,⟨Z3376,(R (R Z6780 u80 80) u83 83),Z3376,Z3376⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4931 u114 114),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 Z1396 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u121 Z2548 121),(R Z5847 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6918,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z5018,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R (R Z5452 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2829,Z6172,Z2829,Z2829⟩,⟨Z3830,(R Z7293 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4266 u36 36) u100 100),Z7719,(R u65 Z70 65)⟩,⟨(R (R Z1020 u83 83) u92 92),(R Z5153 u117 117),(R (R Z1020 u83 83) u92 92),(R (R Z1020 u83 83) u92 92)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5608 u32 32),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u28 Z3080 28),Z6588,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z342 7),Z4556,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,(R Z5279 u114 114),Z1228,Z1228⟩,⟨Z2310,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2310,Z2310⟩,⟨Z3445,(R Z6815 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4950,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1469 u61 61),Z5379,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2640,Z5926,Z2640,Z2640⟩,⟨Z3677,Z6980,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z830 1),(R Z5047 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5504 u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2884,Z6248,Z2884,Z2884⟩,⟨Z3874,(R (R Z7398 u80 80) u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,Z7813,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5178 u114 114),Z1076,Z1076⟩,⟨Z2145,(R (R (R Z5628 u32 32) u109 109) u117 117),Z2145,Z2145⟩,⟨(R u63 Z3229 63),Z6672,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4632 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u93 93),(R Z5314 u32 32),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u63 Z2411 63),Z5772,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3506,Z6870,Z3506,Z3506⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4971 u93 93) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5406 u114 114),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2670,Z6012,Z2670,Z2670⟩,⟨Z3727,(R Z7104 u83 83),Z3727,Z3727⟩⟩,⟨⟨Z892,Z5078,Z892,Z892⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5525 u36 36) u93 93) u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2928 u128 128),(R Z6324 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4068 u93 93),(R Z7493 u83 83),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4086,Z7510,(R u1 Z7 1)⟩,⟨Z911,Z5085,Z911,Z911⟩,⟨Z1931,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z6348 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4371 u32 32) u93 93),Z7832,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5195 u32 32),Z1082,Z1082⟩,⟨(R Z2162 u46 46),(R (R Z5643 u32 32) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6704,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4684 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1300 28),(R Z5323 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2434,(R Z5784 u117 117),Z2434,Z2434⟩,⟨Z3522,Z6880,Z3522,Z3522⟩⟩,⟨⟨Z657,(R Z4977 u93 93),Z657,Z657⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5419 u36 36) u93 93) u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2679,Z6028,Z2679,Z2679⟩,⟨Z3741,Z7170,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4140 u32 32),(R Z7601 u83 83),(R u65 Z27 65)⟩,⟨Z971,(R (R Z5111 u93 93) u117 117),Z971,Z971⟩,⟨Z1976,(R (R Z5561 u93 93) u109 109),Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R Z6428 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R (R (R Z4424 u32 32) u36 36) u100 100),Z294,Z294⟩,⟨(R Z1127 u94 94),(R Z5228 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2222,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2222,Z2222⟩,⟨Z3339,Z6758,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z481 76),(R Z4917 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R (R Z5344 u32 32) u109 109),Z1358,Z1358⟩,⟨Z2491,(R Z5821 u109 109),Z2491,Z2491⟩,⟨Z3581,Z6898,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5440 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6100,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z7258,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4208 u36 36) u100 100),(R Z7631 u83 83),(R u1 Z43 1)⟩,⟨(R u28 Z987 28),(R (R Z5133 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2053 u36 36),(R (R (R (R Z5590 u32 32) u36 36) u100 100) u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6500,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,(R (R (R Z5252 u36 36) u100 100) u114 114),Z1205,Z1205⟩,⟨Z2269,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z2269,Z2269⟩,⟨Z3386,Z6795,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z529 76),(R Z4939 u32 32),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R Z5361 u36 36) u100 100),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R Z2585 u54 54),Z5866,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3637,(R (R Z6933 u80 80) u83 83),Z3637,Z3637⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5027,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5477 u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2837,Z6192,Z2837,Z2837⟩,⟨Z3841,Z7308,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,Z7730,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R Z5161 u117 117),Z1027,Z1027⟩,⟨(R u57 Z2095 57),(R Z5614 u32 32),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6622,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4590 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1233 u87 87),(R (R Z5288 u109 109) u117 117),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u126 Z2386 126),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z6827,Z3470,Z3470⟩⟩,⟨⟨Z603,Z4956,Z603,Z603⟩,⟨(R u62 Z1509 62),(R Z5386 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2651,Z5960,Z2651,Z2651⟩,⟨Z3696,Z7026,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),Z5057,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,(R (R (R Z5513 u32 32) u93 93) u109 109),Z1877,Z1877⟩,⟨(R (R Z2900 u54 54) u64 64),Z6272,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3879,(R (R Z7417 u80 80) u83 83),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u117 117),Z7538,(R u1 Z15 1)⟩,⟨(R Z915 u114 114),(R (R Z5090 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1951,(R (R Z5538 u93 93) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2949 121),Z6368,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z259,(R Z4382 u93 93),Z7846,Z259⟩,⟨(R Z1100 u54 54),(R Z5200 u109 109),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2186,(R (R Z5648 u32 32) u117 117),Z2186,Z2186⟩,⟨Z3320,Z6714,Z3320,Z3320⟩⟩,⟨⟨Z446,Z4904,Z446,Z446⟩,⟨Z1322,(R Z5330 u93 93),Z1322,Z1322⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5792 u109 109) u117 117),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3546,Z6885,Z3546,Z3546⟩⟩,⟨⟨(R Z676 u46 46),(R Z4982 u32 32),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),(R Z5426 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2699,Z6036,Z2699,Z2699⟩,⟨Z3762,(R (R Z7189 u80 80) u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4150,(R Z7614 u83 83),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),(R Z5116 u32 32),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1987 7),(R Z5569 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6448 u83 83),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z298,(R (R Z4456 u32 32) u117 117),Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R (R Z5235 u32 32) u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,(R (R (R Z5668 u36 36) u100 100) u117 117),Z2236,Z2236⟩,⟨Z3353,(R Z6764 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z485,(R Z4923 u93 93),Z485,Z485⟩,⟨Z1386,(R (R Z5348 u32 32) u117 117),Z1386,Z1386⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5832 u109 109) u117 117),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3589,Z6903,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5000 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R (R Z5445 u36 36) u100 100),Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R Z6120 u83 83),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3809,Z7267,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u109 109),Z7662,(R u65 Z63 65)⟩,⟨Z993,(R Z5140 u109 109),Z993,Z993⟩,⟨Z2070,(R (R (R (R Z5594 u32 32) u36 36) u100 100) u117 117),Z2070,Z2070⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4502 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1221,(R (R Z5256 u36 36) u100 100),Z1221,Z1221⟩,⟨(R u76 Z2278 76),(R (R Z5688 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3417,(R Z6806 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z574 76),Z4943,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1449,Z5368,Z1449,Z1449⟩,⟨Z2620,Z5886,Z2620,Z2620⟩,⟨Z3645,(R Z6946 u83 83),Z3645,Z3645⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5036 u114 114),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5484 u109 109) u117 117),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6216,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3860,(R Z7327 u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z4318 u32 32),Z7790,(R (R Z164 u3 3) u36 36)⟩,⟨Z1046,(R (R Z5168 u109 109) u117 117),Z1046,Z1046⟩,⟨(R u121 Z2112 121),(R (R Z5619 u32 32) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3190 62),Z6644,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z386 u80 80),Z4602,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2393 126),(R Z5730 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z6852,Z3489,Z3489⟩⟩,⟨⟨Z618,Z4961,Z618,Z618⟩,⟨(R u62 Z1520 62),(R (R Z5393 u109 109) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2662 u83 83),Z5976,(R Z2662 u83 83),(R Z2662 u83 83)⟩,⟨Z3712,Z7054,Z3712,Z3712⟩⟩,⟨⟨Z875,Z5063,Z875,Z875⟩,⟨Z1893,(R (R (R Z5517 u32 32) u93 93) u117 117),Z1893,Z1893⟩,⟨Z2911,Z6288,Z2911,Z2911⟩,⟨Z3883,(R (R Z7421 u80 80) u83 83),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4122,Z7564,(R u65 Z19 65)⟩,⟨Z926,(R (R Z5102 u32 32) u93 93),Z926,Z926⟩,⟨Z1962,(R (R Z5545 u93 93) u114 114),Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z6394,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4404 u93 93),Z7851,Z270⟩,⟨Z1105,(R Z5209 u32 32),Z1105,Z1105⟩,⟨Z2194,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2194,Z2194⟩,⟨Z3324,Z6723,Z3324,Z3324⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4909 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5335 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2461,Z5800,Z2461,Z2461⟩,⟨Z3551,Z6889,Z3551,Z3551⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4987 u32 32) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5432 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2714 u114 114),(R Z6052 u83 83),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3778,Z7213,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4168 u114 114),(R Z7621 u83 83),Z35⟩,⟨(R u28 Z979 28),(R (R Z5123 u32 32) u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1995 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6464,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4475 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5242 u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,(R (R Z5673 u36 36) u100 100),Z2240,Z2240⟩,⟨Z3372,Z6772,Z3372,Z3372⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4928,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R Z5353 u36 36) u100 100),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨(R u57 Z2516 57),(R Z5840 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3596,Z6908,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),Z5010,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R (R Z5449 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2826,Z6148,Z2826,Z2826⟩,⟨Z3827,Z7288,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,Z7687,(R u65 Z67 65)⟩,⟨Z1015,Z5148,Z1015,Z1015⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5601 u32 32),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z3059 121),Z6576,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4524 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1225,Z5275,Z1225,Z1225⟩,⟨(R u76 Z2287 76),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3428,(R Z6812 u83 83),Z3428,Z3428⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4947,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1459,Z5375,Z1459,Z1459⟩,⟨Z2632,Z5906,Z2632,Z2632⟩,⟨Z3663,(R Z6963 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R Z5042 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u3 3),(R Z5499 u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6236 u80 80),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3866,Z7393,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4323 u36 36) u100 100),Z7806,(R u76 Z184 76)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5174 u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z5623 u32 32),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z6660,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4614,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z5307 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2404 63),Z5759,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,Z6866,Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4968 u93 93),Z625,Z625⟩,⟨(R u63 Z1569 63),Z5400,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2666,Z5996,Z2666,Z2666⟩,⟨Z3718,(R Z7070 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z884,Z5071,Z884,Z884⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z5522 u36 36) u93 93) u100 100),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2923,(R Z6304 u80 80),Z2923,Z2923⟩,⟨Z4056,(R Z7484 u80 80),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R Z7585 u83 83),(R u65 Z23 65)⟩,⟨(R Z941 u3 3),(R Z5106 u93 93),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1972,(R (R Z5553 u93 93) u114 114),Z1972,Z1972⟩,⟨(R u121 Z2959 121),(R Z6408 u83 83),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R Z4412 u93 93),Z290,Z290⟩,⟨Z1118,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1118,Z1118⟩,⟨Z2207,(R (R (R Z5659 u36 36) u100 100) u117 117),Z2207,Z2207⟩,⟨Z3331,Z6748,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z477 76),(R Z4913 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1347 28),(R (R (R Z5340 u32 32) u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5812 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3568,Z6894,Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4992 u36 36) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5436 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6076,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3784,(R Z7224 u83 83),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4190,(R Z7627 u83 83),(R u1 Z39 1)⟩,⟨Z983,(R (R Z5129 u36 36) u100 100),Z983,Z983⟩,⟨Z2038,(R Z5584 u93 93),Z2038,Z2038⟩,⟨(R u57 Z3021 57),Z6480,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4484 u36 36) u100 100) u109 109),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1182,(R (R Z5248 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2245,(R (R Z5677 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3378,(R Z6788 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z519 u3 3),Z4932,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1398 28),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2563,(R Z5848 u117 117),Z2563,Z2563⟩,⟨Z3620,(R Z6919 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R Z5456 u109 109),Z1756,Z1756⟩,⟨(R u63 Z2830 63),(R Z6176 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3833,(R (R Z7294 u80 80) u83 83),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4268 u36 36) u100 100),Z7723,(R u65 Z71 65)⟩,⟨(R (R Z1021 u83 83) u92 92),Z5154,(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨Z2083,(R Z5610 u32 32),Z2083,Z2083⟩,⟨(R u28 Z3081 28),Z6592,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z343 7),Z4562,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u87 87),(R Z5281 u117 117),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2313,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2313,Z2313⟩,⟨Z3446,(R Z6816 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4952 u93 93),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R Z1470 u61 61),(R Z5382 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2642,Z5930,Z2642,Z2642⟩,⟨Z3689,Z6987,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R (R (R Z5509 u32 32) u36 36) u93 93) u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2885,Z6252,Z2885,Z2885⟩,⟨Z3875,(R Z7409 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,Z7817,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5180 u114 114),Z1077,Z1077⟩,⟨Z2151,(R (R Z5630 u32 32) u109 109),Z2151,Z2151⟩,⟨(R u63 Z3230 63),Z6680,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4636 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R Z5315 u36 36) u100 100),Z1288,Z1288⟩,⟨(R u63 Z2413 63),(R (R Z5775 u114 114) u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3509,Z6872,Z3509,Z3509⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4972 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5410,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2671,Z6016,Z2671,Z2671⟩,⟨Z3733,(R Z7105 u83 83),Z3733,Z3733⟩⟩,⟨⟨Z895,Z5079,Z895,Z895⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R Z2930 u128 128),(R Z6328 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R (R Z4074 u36 36) u100 100),(R Z7496 u83 83),(R (R Z4074 u36 36) u100 100),(R (R Z4074 u36 36) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38045 ok38045)
